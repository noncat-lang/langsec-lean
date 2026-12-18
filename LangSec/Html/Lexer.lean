import LangSec.Core.Spec

/-!
# HTML tokenizer model

A token-level model of HTML, following the tokenizer of the WHATWG HTML
standard (section 13.2.5, "Tokenization") where it covers a construct, and
failing closed everywhere else. The security property is about tokens: the
document has exactly the intended tags, attributes, comments and text, and each
hole's value is part of exactly one text token or one quoted attribute value.

## Tokens

* `text s`: character data, with character references decoded. A text token is
  emitted before every `<` and at the end of the input, even when it is empty;
* `startTag name`, then one `attr name value` per attribute, then `tagEnd
  selfClosing`;
* `endTag name`, `comment`, `doctype`.

Tag and attribute names are lowercased, as the tokenizer does.

## What the model covers

* text, with the character references `&amp;`, `&lt;`, `&gt;`, `&quot;`, `&apos;`,
  `&nbsp;`, `&#NNN;` and `&#xHHH;` (always with the semicolon);
* start tags with attributes: double-quoted, single-quoted and unquoted values,
  and attributes without a value; end tags without attributes;
* comments `<!-- ... -->`, and `<!DOCTYPE ...>`;
* the raw text elements `script`, `style`, `xmp`, `iframe`, `noembed`,
  `noframes`, and the escapable raw text elements `textarea`, `title`: their
  content is skipped up to the end tag, and is never a place for a value. In a
  `script`, `<!` is an error: `<!--` starts the script data escape states, in
  which `</script>` may not end the element.

## Fail closed

Errors, never guesses: `<` not followed by a letter, `/` or `!`; `&` not starting
one of the references above; NUL; carriage return (the input stream turns it
into a newline); attributes in end tags; unusual characters in names and
unquoted values; `<!-->`, `<!--->` and `--!>`; CDATA sections; the elements
`plaintext`, `noscript`, `svg` and `math` (foreign content), and a self-closing
raw text element.

## What is not covered

Tokens, not the tree: how the tree builder nests the tags (for example inside a
`table`) is a separate question. And semantics: whether an attribute's value is
code (`on*`, `style`), a URL that could be `javascript:`, or a document
(`srcdoc`) is decided by the places where a value may go
(`LangSec/Html/Lang.lean`), not by this lexer.
-/

namespace LangSec.Html

inductive Tok where
  | text (s : List Char)
  | startTag (name : List Char)
  | attr (name value : List Char)
  | tagEnd (selfClosing : Bool)
  | endTag (name : List Char)
  | comment
  | doctype
  deriving Repr, DecidableEq

inductive Err where
  | unsupported (what : String)
  | unexpectedChar (c : Char)
  | unterminated (what : String)
  deriving Repr

/-- Where a value can be: text, or a double- or single-quoted attribute value. -/
inductive Kind where
  | text
  | dq
  | sq
  deriving Repr, DecidableEq

/-- Inside text or an attribute value: the body, or a character reference. -/
inductive RSub where
  | body
  /-- After `&`: the name so far (reversed). -/
  | ref (name : List Char)
  /-- After `&#`. -/
  | numStart
  /-- After `&#` and digits (reversed). -/
  | num (ds : List Char)
  /-- After `&#x`. -/
  | hexStart
  /-- After `&#x` and hex digits (reversed). -/
  | hex (ds : List Char)
  deriving Repr, DecidableEq

/-- Comment states, after `<!--`. -/
inductive CSub where
  | start
  | startDash
  | body
  | dash
  | dashDash
  deriving Repr, DecidableEq

inductive Mode where
  /-- Text. -/
  | data (r : RSub) (acc : List Char)
  | tagOpen
  | endTagOpen
  | tagName (name : List Char)
  | endTagName (name : List Char)
  | beforeAttrName (tag : List Char)
  | attrName (tag name : List Char)
  | afterAttrName (tag name : List Char)
  | beforeAttrValue (tag name : List Char)
  /-- A quoted attribute value (`k` is `dq` or `sq`). -/
  | attrValue (k : Kind) (tag name : List Char) (r : RSub) (acc : List Char)
  | attrUnquoted (tag name acc : List Char)
  | afterAttrQuoted (tag : List Char)
  | selfClosing (tag : List Char)
  | markup
  | commentOpen
  | comment (s : CSub)
  | doctype
  /-- Inside a raw text element `tag`, with `k` characters of `</tag` matched. -/
  | rawText (tag : List Char) (k : Nat)
  /-- After `</tag` inside a raw text element. -/
  | rawEnd (tag : List Char)
  deriving Repr, DecidableEq

/-! ## Character classes -/

def isAsciiAlpha (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
def isAsciiDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
def isAsciiAlnum (c : Char) : Bool := isAsciiAlpha c || isAsciiDigit c
def isHexDigit (c : Char) : Bool :=
  isAsciiDigit c || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- Whitespace between attributes: tab, line feed, form feed, space. -/
def isSpace (c : Char) : Bool := c == '\t' || c == '\n' || c == '\x0c' || c == ' '

def lower (c : Char) : Char := if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

def isTagNameChar (c : Char) : Bool := isAsciiAlnum c || c == '-'
def isAttrNameChar (c : Char) : Bool := isAsciiAlnum c || c == '-' || c == '_' || c == ':' || c == '.'

/-- Characters allowed in an unquoted attribute value. -/
def isUnquotedChar (c : Char) : Bool :=
  !isSpace c && !"\"'<=`>&\x00\r".toList.contains c

def isDoctypeChar (c : Char) : Bool :=
  isAsciiAlnum c || " \"'-/.:".toList.contains c

/-- Elements whose content is not tokenized as HTML until their end tag. -/
def rawTextTags : List String :=
  ["script", "style", "xmp", "iframe", "noembed", "noframes", "textarea", "title"]

/-- Elements the model does not cover. -/
def unsupportedTags : List String := ["plaintext", "noscript", "svg", "math"]

/-! ## Character references -/

def namedRef : List Char → Option Char
  | ['a', 'm', 'p'] => some '&'
  | ['l', 't'] => some '<'
  | ['g', 't'] => some '>'
  | ['q', 'u', 'o', 't'] => some '"'
  | ['a', 'p', 'o', 's'] => some '\''
  | ['n', 'b', 's', 'p'] => some '\u00a0'
  | _ => none

def digitVal (c : Char) : Nat :=
  if isAsciiDigit c then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else c.toNat - 'A'.toNat + 10

/-- The number written by `ds` (in order) in base `b`. -/
def numVal (b : Nat) (ds : List Char) : Nat := ds.foldl (fun n c => n * b + digitVal c) 0

/-- The character a numeric reference stands for, if the model covers it: not NUL, not a
surrogate, not beyond Unicode, not CR, and not 0x80 to 0x9F (which the tokenizer maps
through a windows-1252 table). -/
def numRef (n : Nat) : Option Char :=
  if n == 0 || n == 0x0D || (0x80 ≤ n && n ≤ 0x9F) || (0xD800 ≤ n && n ≤ 0xDFFF) ||
    n > 0x10FFFF then none
  else some (Char.ofNat n)

/-! ## Inside text and quoted attribute values -/

/-- The character that ends the content of kind `k`. -/
def closer : Kind → Char
  | .text => '<'
  | .dq => '"'
  | .sq => '\''

/-- The lexer inside text or a quoted attribute value of kind `k`, without the
accumulator: the next sub-mode and the characters the content gets (reversed), or `none`
if `c` ends the content or is not covered. -/
def subR (k : Kind) (r : RSub) (c : Char) : Option (RSub × List Char) :=
  if c = '\x00' ∨ c = '\r' then none else
  match r with
  | .body =>
    if c = closer k then none
    else if c = '&' then some (.ref [], [])
    else some (.body, [c])
  | .ref name =>
    if c = ';' then
      match namedRef name.reverse with
      | some ch => some (.body, [ch])
      | none => none
    else if c = '#' ∧ name = [] then some (.numStart, [])
    else if isAsciiAlnum c ∧ name.length < 8 then some (.ref (c :: name), [])
    else none
  | .numStart =>
    if c = 'x' ∨ c = 'X' then some (.hexStart, [])
    else if isAsciiDigit c then some (.num [c], [])
    else none
  | .num ds =>
    if c = ';' then
      match numRef (numVal 10 ds.reverse) with
      | some ch => some (.body, [ch])
      | none => none
    else if isAsciiDigit c ∧ ds.length < 8 then some (.num (c :: ds), [])
    else none
  | .hexStart =>
    if isHexDigit c then some (.hex [c], []) else none
  | .hex ds =>
    if c = ';' then
      match numRef (numVal 16 ds.reverse) with
      | some ch => some (.body, [ch])
      | none => none
    else if isHexDigit c ∧ ds.length < 7 then some (.hex (c :: ds), [])
    else none

/-- The mode for content of kind `k`. -/
def ctxMode (k : Kind) (tag name : List Char) (r : RSub) (acc : List Char) : Mode :=
  match k with
  | .text => .data r acc
  | .dq => .attrValue .dq tag name r acc
  | .sq => .attrValue .sq tag name r acc

/-! ## The state machine -/

/-- The end of a start tag: emit `tagEnd`, then text or raw text. -/
def closeTag (tag : List Char) (selfClosing : Bool) (pending : List Tok) :
    Except Err (List Tok × Mode) :=
  let name := String.ofList tag
  if rawTextTags.contains name then
    if selfClosing then .error (.unsupported s!"self-closing <{name}/>")
    else .ok (.tagEnd false :: pending, .rawText tag 0)
  else .ok (.tagEnd selfClosing :: pending, .data .body [])

/-- The start tag's name ends. -/
def startTagNamed (name : List Char) : Except Err (List Tok) :=
  if unsupportedTags.contains (String.ofList name) then
    .error (.unsupported s!"the element <{String.ofList name}>")
  else .ok [.startTag name]

/-- Then: the result of a step after the tokens `ts`. -/
def withToks (ts : Except Err (List Tok)) (r : List Tok → Except Err (List Tok × Mode)) :
    Except Err (List Tok × Mode) :=
  match ts with
  | .ok ts => r ts
  | .error e => .error e

/-- A step inside text or a quoted attribute value. -/
def stepCtx (k : Kind) (tag name : List Char) (r : RSub) (acc : List Char) (c : Char) :
    Except Err (List Tok × Mode) :=
  match subR k r c with
  | some (r', δ) => .ok ([], ctxMode k tag name r' (δ ++ acc))
  | none =>
    match k, r with
    | .text, .body =>
      if c = '<' then .ok ([.text acc.reverse], .tagOpen)
      else .error (.unexpectedChar c)
    | .dq, .body =>
      if c = '"' then .ok ([.attr name acc.reverse], .afterAttrQuoted tag)
      else .error (.unexpectedChar c)
    | .sq, .body =>
      if c = '\'' then .ok ([.attr name acc.reverse], .afterAttrQuoted tag)
      else .error (.unexpectedChar c)
    | _, _ => .error (.unsupported "a character reference the model does not cover")

/-- One step of the lexer. -/
def step (m : Mode) (c : Char) : Except Err (List Tok × Mode) :=
  if c = '\x00' ∨ c = '\r' then .error (.unexpectedChar c) else
  match m with
  | .data r acc => stepCtx .text [] [] r acc c
  | .attrValue k tag name r acc => stepCtx k tag name r acc c
  | .tagOpen =>
    if isAsciiAlpha c then .ok ([], .tagName [lower c])
    else if c = '/' then .ok ([], .endTagOpen)
    else if c = '!' then .ok ([], .markup)
    else .error (.unsupported "'<' not followed by a letter, '/' or '!'")
  | .endTagOpen =>
    if isAsciiAlpha c then .ok ([], .endTagName [lower c])
    else .error (.unsupported "'</' not followed by a letter")
  | .tagName name =>
    if isTagNameChar c then .ok ([], .tagName (lower c :: name))
    else if isSpace c then withToks (startTagNamed name.reverse) fun ts => .ok (ts, .beforeAttrName name.reverse)
    else if c = '/' then withToks (startTagNamed name.reverse) fun ts => .ok (ts, .selfClosing name.reverse)
    else if c = '>' then withToks (startTagNamed name.reverse) fun ts => closeTag name.reverse false ts
    else .error (.unexpectedChar c)
  | .endTagName name =>
    if isTagNameChar c then .ok ([], .endTagName (lower c :: name))
    else if c = '>' then .ok ([.endTag name.reverse], .data .body [])
    else .error (.unsupported "an end tag with attributes or spaces")
  | .beforeAttrName tag =>
    if isSpace c then .ok ([], .beforeAttrName tag)
    else if c = '/' then .ok ([], .selfClosing tag)
    else if c = '>' then closeTag tag false []
    else if isAttrNameChar c then .ok ([], .attrName tag [lower c])
    else .error (.unexpectedChar c)
  | .attrName tag name =>
    if isAttrNameChar c then .ok ([], .attrName tag (lower c :: name))
    else if isSpace c then .ok ([], .afterAttrName tag name)
    else if c = '=' then .ok ([], .beforeAttrValue tag name)
    else if c = '>' then closeTag tag false [.attr name.reverse []]
    else if c = '/' then .ok ([.attr name.reverse []], .selfClosing tag)
    else .error (.unexpectedChar c)
  | .afterAttrName tag name =>
    if isSpace c then .ok ([], .afterAttrName tag name)
    else if c = '=' then .ok ([], .beforeAttrValue tag name)
    else if c = '>' then closeTag tag false [.attr name.reverse []]
    else if c = '/' then .ok ([.attr name.reverse []], .selfClosing tag)
    else if isAttrNameChar c then .ok ([.attr name.reverse []], .attrName tag [lower c])
    else .error (.unexpectedChar c)
  | .beforeAttrValue tag name =>
    if isSpace c then .ok ([], .beforeAttrValue tag name)
    else if c = '"' then .ok ([], .attrValue .dq tag name.reverse .body [])
    else if c = '\'' then .ok ([], .attrValue .sq tag name.reverse .body [])
    else if isUnquotedChar c then .ok ([], .attrUnquoted tag name [c])
    else .error (.unexpectedChar c)
  | .attrUnquoted tag name acc =>
    if isUnquotedChar c then .ok ([], .attrUnquoted tag name (c :: acc))
    else if isSpace c then .ok ([.attr name.reverse acc.reverse], .beforeAttrName tag)
    else if c = '>' then closeTag tag false [.attr name.reverse acc.reverse]
    else .error (.unexpectedChar c)
  | .afterAttrQuoted tag =>
    if isSpace c then .ok ([], .beforeAttrName tag)
    else if c = '/' then .ok ([], .selfClosing tag)
    else if c = '>' then closeTag tag false []
    else .error (.unsupported "no space between attributes")
  | .selfClosing tag =>
    if c = '>' then closeTag tag true []
    else .error (.unexpectedChar c)
  | .markup =>
    if c = '-' then .ok ([], .commentOpen)
    else if c = 'D' ∨ c = 'd' then .ok ([], .doctype)
    else .error (.unsupported "'<!' other than a comment or a doctype")
  | .commentOpen =>
    if c = '-' then .ok ([], .comment .start)
    else .error (.unsupported "'<!-' other than a comment")
  | .comment s =>
    match s with
    | .start =>
      if c = '>' then .error (.unsupported "<!-->")
      else if c = '-' then .ok ([], .comment .startDash)
      else .ok ([], .comment .body)
    | .startDash =>
      if c = '>' then .error (.unsupported "<!--->")
      else if c = '-' then .ok ([], .comment .dashDash)
      else .ok ([], .comment .body)
    | .body => if c = '-' then .ok ([], .comment .dash) else .ok ([], .comment .body)
    | .dash => if c = '-' then .ok ([], .comment .dashDash) else .ok ([], .comment .body)
    | .dashDash =>
      if c = '>' then .ok ([.comment], .data .body [])
      else if c = '!' then .error (.unsupported "--! in a comment")
      else if c = '-' then .ok ([], .comment .dashDash)
      else .ok ([], .comment .body)
  | .doctype =>
    if c = '>' then .ok ([.doctype], .data .body [])
    else if isDoctypeChar c then .ok ([], .doctype)
    else .error (.unexpectedChar c)
  | .rawText tag k =>
    let target := ['<', '/'] ++ tag
    if k ≥ target.length then .error (.unterminated "raw text")
    else if k = 1 ∧ c = '!' ∧ tag = "script".toList then
      .error (.unsupported "<! inside a script (script data escape states)")
    else if lower c = target[k]! then
      if k + 1 = target.length then .ok ([], .rawEnd tag) else .ok ([], .rawText tag (k + 1))
    else if c = '<' then .ok ([], .rawText tag 1)
    else .ok ([], .rawText tag 0)
  | .rawEnd tag =>
    if c = '>' then .ok ([.endTag tag], .data .body [])
    else if isSpace c ∨ c = '/' then .error (.unsupported "an end tag with attributes or spaces")
    else if c = '<' then .ok ([], .rawText tag 1)
    else .ok ([], .rawText tag 0)

/-- End of input: the pending tokens, latest first. -/
def finish : Mode → Except Err (List Tok)
  | .data .body acc => .ok [.text acc.reverse]
  | .data .. => .error (.unsupported "a character reference at the end of the input")
  | .comment _ => .error (.unterminated "comment")
  | .rawText .. | .rawEnd _ => .error (.unterminated "raw text element")
  | .attrValue .. => .error (.unterminated "attribute value")
  | _ => .error (.unterminated "tag")

end LangSec.Html
