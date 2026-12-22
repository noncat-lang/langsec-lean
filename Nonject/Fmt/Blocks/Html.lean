import Nonject.Fmt.Build
import Nonject.Fmt.Literal

/-!
# Building block: HTML (the WHATWG tokenizer)

What a browser's tokenizer (WHATWG HTML, section 13.2.5) makes of a document, where the
block covers a construct, failing closed everywhere else.

Tokens: `text` (character data, references decoded; one before every `<` and at the
end, even when empty), `startTag` (the lowercased name), then per attribute
`attrName` (lowercased) and `attrValue` (decoded; empty for an attribute without a
value), then `tagEnd` (`/` if self-closing); `endTag`, `comment`, `doctype`; `script`, the
content of a `<script>` element, before its `endTag`.

## What the block covers

Text, with the named character references of HTML 4.01 and `&apos;`, `&#NNN;` and
`&#xHHH;` (always with the semicolon); start tags with double-quoted, single-quoted and
unquoted attribute values and attributes without a value; end tags without
attributes; comments and `<!DOCTYPE ...>`; the raw text elements `script`, `style`,
`xmp`, `iframe`, `noembed`, `noframes`, `textarea`, `title`, whose content is skipped
(for `script`: is a token) up to the end tag (in a `script`, `<!` is an error: it may start the script data
escape states).

## Fail closed

`<` not followed by a letter, `/` or `!`; `&` not starting one of the references
above; NUL; carriage return; attributes in end tags; unusual characters in names and
unquoted values; `<!-->`, `<!--->`, `--!>`; CDATA; the elements `plaintext`,
`noscript`, `svg` and `math`; a self-closing raw text element.

## Places for values

Text and quoted attribute values, except where the value is code or picks what a URL
does: event handlers (`on*`, but see below), `style`, `srcdoc`, `srcset` (but see below),
`<meta content>`, and URL
attributes (`href`, `src`, ...) until the constant text of the value has a `:`, `/`,
`?` or `#` (else the value could start with `javascript:`). A value that is all of a
URL attribute's value is allowed as a nested site of the URL block
(`Part.nest Blocks.Url.ref.format [...] htmlEscape`, `Desc.nestOnly`): the URL block
then checks the URL. Likewise all of a `srcset` value, as a nested site of
`Blocks.Srcset.list`, whose URLs are nested sites of the URL block. All of an event
handler's value and all of a script's content are allowed as a nested site of the
JavaScript block (`Blocks.JavaScript.script`; a script of the type `application/json` as one
of `Blocks.Json.document`): the block does not look at the script's type. Not in unquoted
values, other raw text, comments, or inside a tag.

## Compared with

The version 1 HTML model (`NonjectTest/Reference/Html/`) on many texts, and through
it with html5lib; also directly with html5lib, the content of scripts included
(`scripts/test-html.sh`). One difference is on purpose: in a URL attribute, a character
reference before the hole does not fix the scheme for the block (version 1 looks at the
decoded character).
-/

namespace Nonject.Fmt.Blocks.Html

open Nonject.Fmt.Desc

/-- The named references the model covers: `&apos;` and the 252 of HTML 4.01 (which
Spring's `HtmlUtils.htmlEscape` writes), with their meaning in HTML today. That is
their HTML 4.01 meaning for all but `&lang;` and `&rang;`, which stand for U+27E8 and
U+27E9 now, not U+2329 and U+232A. Each is checked against html5lib by
`scripts/test-html.sh`. -/
def namedRefs : List (String × Char) :=
  [("apos", '\''),
   ("quot", '"'), ("amp", '&'), ("lt", '<'), ("gt", '>'),
   ("nbsp", '\u00a0'), ("iexcl", '\u00a1'), ("cent", '\u00a2'), ("pound", '\u00a3'),
   ("curren", '\u00a4'), ("yen", '\u00a5'), ("brvbar", '\u00a6'), ("sect", '\u00a7'),
   ("uml", '\u00a8'), ("copy", '\u00a9'), ("ordf", '\u00aa'), ("laquo", '\u00ab'),
   ("not", '\u00ac'), ("shy", '\u00ad'), ("reg", '\u00ae'), ("macr", '\u00af'),
   ("deg", '\u00b0'), ("plusmn", '\u00b1'), ("sup2", '\u00b2'), ("sup3", '\u00b3'),
   ("acute", '\u00b4'), ("micro", '\u00b5'), ("para", '\u00b6'), ("middot", '\u00b7'),
   ("cedil", '\u00b8'), ("sup1", '\u00b9'), ("ordm", '\u00ba'), ("raquo", '\u00bb'),
   ("frac14", '\u00bc'), ("frac12", '\u00bd'), ("frac34", '\u00be'), ("iquest", '\u00bf'),
   ("Agrave", '\u00c0'), ("Aacute", '\u00c1'), ("Acirc", '\u00c2'), ("Atilde", '\u00c3'),
   ("Auml", '\u00c4'), ("Aring", '\u00c5'), ("AElig", '\u00c6'), ("Ccedil", '\u00c7'),
   ("Egrave", '\u00c8'), ("Eacute", '\u00c9'), ("Ecirc", '\u00ca'), ("Euml", '\u00cb'),
   ("Igrave", '\u00cc'), ("Iacute", '\u00cd'), ("Icirc", '\u00ce'), ("Iuml", '\u00cf'),
   ("ETH", '\u00d0'), ("Ntilde", '\u00d1'), ("Ograve", '\u00d2'), ("Oacute", '\u00d3'),
   ("Ocirc", '\u00d4'), ("Otilde", '\u00d5'), ("Ouml", '\u00d6'), ("times", '\u00d7'),
   ("Oslash", '\u00d8'), ("Ugrave", '\u00d9'), ("Uacute", '\u00da'), ("Ucirc", '\u00db'),
   ("Uuml", '\u00dc'), ("Yacute", '\u00dd'), ("THORN", '\u00de'), ("szlig", '\u00df'),
   ("agrave", '\u00e0'), ("aacute", '\u00e1'), ("acirc", '\u00e2'), ("atilde", '\u00e3'),
   ("auml", '\u00e4'), ("aring", '\u00e5'), ("aelig", '\u00e6'), ("ccedil", '\u00e7'),
   ("egrave", '\u00e8'), ("eacute", '\u00e9'), ("ecirc", '\u00ea'), ("euml", '\u00eb'),
   ("igrave", '\u00ec'), ("iacute", '\u00ed'), ("icirc", '\u00ee'), ("iuml", '\u00ef'),
   ("eth", '\u00f0'), ("ntilde", '\u00f1'), ("ograve", '\u00f2'), ("oacute", '\u00f3'),
   ("ocirc", '\u00f4'), ("otilde", '\u00f5'), ("ouml", '\u00f6'), ("divide", '\u00f7'),
   ("oslash", '\u00f8'), ("ugrave", '\u00f9'), ("uacute", '\u00fa'), ("ucirc", '\u00fb'),
   ("uuml", '\u00fc'), ("yacute", '\u00fd'), ("thorn", '\u00fe'), ("yuml", '\u00ff'),
   ("OElig", '\u0152'), ("oelig", '\u0153'), ("Scaron", '\u0160'), ("scaron", '\u0161'),
   ("Yuml", '\u0178'), ("fnof", '\u0192'), ("circ", '\u02c6'), ("tilde", '\u02dc'),
   ("Alpha", '\u0391'), ("Beta", '\u0392'), ("Gamma", '\u0393'), ("Delta", '\u0394'),
   ("Epsilon", '\u0395'), ("Zeta", '\u0396'), ("Eta", '\u0397'), ("Theta", '\u0398'),
   ("Iota", '\u0399'), ("Kappa", '\u039a'), ("Lambda", '\u039b'), ("Mu", '\u039c'),
   ("Nu", '\u039d'), ("Xi", '\u039e'), ("Omicron", '\u039f'), ("Pi", '\u03a0'),
   ("Rho", '\u03a1'), ("Sigma", '\u03a3'), ("Tau", '\u03a4'), ("Upsilon", '\u03a5'),
   ("Phi", '\u03a6'), ("Chi", '\u03a7'), ("Psi", '\u03a8'), ("Omega", '\u03a9'),
   ("alpha", '\u03b1'), ("beta", '\u03b2'), ("gamma", '\u03b3'), ("delta", '\u03b4'),
   ("epsilon", '\u03b5'), ("zeta", '\u03b6'), ("eta", '\u03b7'), ("theta", '\u03b8'),
   ("iota", '\u03b9'), ("kappa", '\u03ba'), ("lambda", '\u03bb'), ("mu", '\u03bc'),
   ("nu", '\u03bd'), ("xi", '\u03be'), ("omicron", '\u03bf'), ("pi", '\u03c0'),
   ("rho", '\u03c1'), ("sigmaf", '\u03c2'), ("sigma", '\u03c3'), ("tau", '\u03c4'),
   ("upsilon", '\u03c5'), ("phi", '\u03c6'), ("chi", '\u03c7'), ("psi", '\u03c8'),
   ("omega", '\u03c9'), ("thetasym", '\u03d1'), ("upsih", '\u03d2'), ("piv", '\u03d6'),
   ("ensp", '\u2002'), ("emsp", '\u2003'), ("thinsp", '\u2009'), ("zwnj", '\u200c'),
   ("zwj", '\u200d'), ("lrm", '\u200e'), ("rlm", '\u200f'), ("ndash", '\u2013'),
   ("mdash", '\u2014'), ("lsquo", '\u2018'), ("rsquo", '\u2019'), ("sbquo", '\u201a'),
   ("ldquo", '\u201c'), ("rdquo", '\u201d'), ("bdquo", '\u201e'), ("dagger", '\u2020'),
   ("Dagger", '\u2021'), ("bull", '\u2022'), ("hellip", '\u2026'), ("permil", '\u2030'),
   ("prime", '\u2032'), ("Prime", '\u2033'), ("lsaquo", '\u2039'), ("rsaquo", '\u203a'),
   ("oline", '\u203e'), ("frasl", '\u2044'), ("euro", '\u20ac'), ("image", '\u2111'),
   ("weierp", '\u2118'), ("real", '\u211c'), ("trade", '\u2122'), ("alefsym", '\u2135'),
   ("larr", '\u2190'), ("uarr", '\u2191'), ("rarr", '\u2192'), ("darr", '\u2193'),
   ("harr", '\u2194'), ("crarr", '\u21b5'), ("lArr", '\u21d0'), ("uArr", '\u21d1'),
   ("rArr", '\u21d2'), ("dArr", '\u21d3'), ("hArr", '\u21d4'), ("forall", '\u2200'),
   ("part", '\u2202'), ("exist", '\u2203'), ("empty", '\u2205'), ("nabla", '\u2207'),
   ("isin", '\u2208'), ("notin", '\u2209'), ("ni", '\u220b'), ("prod", '\u220f'),
   ("sum", '\u2211'), ("minus", '\u2212'), ("lowast", '\u2217'), ("radic", '\u221a'),
   ("prop", '\u221d'), ("infin", '\u221e'), ("ang", '\u2220'), ("and", '\u2227'),
   ("or", '\u2228'), ("cap", '\u2229'), ("cup", '\u222a'), ("int", '\u222b'),
   ("there4", '\u2234'), ("sim", '\u223c'), ("cong", '\u2245'), ("asymp", '\u2248'),
   ("ne", '\u2260'), ("equiv", '\u2261'), ("le", '\u2264'), ("ge", '\u2265'),
   ("sub", '\u2282'), ("sup", '\u2283'), ("nsub", '\u2284'), ("sube", '\u2286'),
   ("supe", '\u2287'), ("oplus", '\u2295'), ("otimes", '\u2297'), ("perp", '\u22a5'),
   ("sdot", '\u22c5'), ("lceil", '\u2308'), ("rceil", '\u2309'), ("lfloor", '\u230a'),
   ("rfloor", '\u230b'), ("lang", '\u27e8'), ("rang", '\u27e9'), ("loz", '\u25ca'),
   ("spades", '\u2660'), ("clubs", '\u2663'), ("hearts", '\u2665'), ("diams", '\u2666')]


def namedRef (name : List Char) : Option Char :=
  (namedRefs.find? (·.1.toList == name)).map (·.2)

def isHexDigit (c : Char) : Bool :=
  c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

def digitVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else c.toNat - 'A'.toNat + 10

def numVal (b : Nat) (ds : List Char) : Nat := ds.foldl (fun n c => n * b + digitVal c) 0

/-- The character a numeric reference stands for, if the block covers it: not NUL, not a
surrogate, not beyond Unicode, not CR, and not 0x80 to 0x9F (which the tokenizer maps
through a windows-1252 table). -/
def numRef (n : Nat) : Option Char :=
  if n == 0 || n == 0x0D || (0x80 ≤ n && n ≤ 0x9F) || (0xD800 ≤ n && n ≤ 0xDFFF) ||
    n > 0x10FFFF then none
  else some (Char.ofNat n)

/-- The decoder of a character reference, given what is between `&` and `;`. -/
def decodeRef (b : List Char) : Option (List Char) :=
  match b with
  | '#' :: x :: ds =>
    if x = 'x' ∨ x = 'X' then
      if ds.length ≥ 1 && ds.length ≤ 7 && ds.all isHexDigit then (numRef (numVal 16 ds)).map ([·])
      else none
    else
      let ds := x :: ds
      if ds.length ≤ 8 && ds.all Char.isDigit then (numRef (numVal 10 ds)).map ([·]) else none
  | _ =>
    if b.length ≥ 1 && b.length ≤ 8 && b.all Char.isAlphanum then (namedRef b).map ([·])
    else none

/-! ## Names -/

def lower (c : Char) : Char := if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

def spaces : List Char := ['\t', '\n', '\x0c', ' ']
def bad : List Char := ['\x00', '\r']
def alnum : List Char := asciiLetters ++ digitChars
def tagNameChars : List Char := alnum ++ ['-']
def attrNameChars : List Char := alnum ++ ['-', '_', ':', '.']
/-- The ASCII characters not allowed in an unquoted attribute value (besides spaces). -/
def notUnquoted : List Char := ['"', '\'', '<', '=', '`', '>', '&']
def doctypeChars : List Char := alnum ++ " \"'-/.:".toList

def rawTextTags : List String :=
  ["script", "style", "xmp", "iframe", "noembed", "noframes", "textarea", "title"]
def unsupportedTags : List String := ["plaintext", "noscript", "svg", "math"]
def tagWords : List String := rawTextTags ++ unsupportedTags ++ ["meta"]

def urlAttrs : List String :=
  ["href", "src", "action", "formaction", "poster", "cite", "background", "data", "codebase",
   "longdesc", "usemap", "manifest", "ping", "lowsrc", "dynsrc", "profile", "icon", "archive",
   "classid", "xlink:href", "xmlns"]
def attrWords : List String := urlAttrs ++ ["style", "srcdoc", "srcset", "imagesrcset", "content"]

/-- A name so far: a prefix of one of the names that matter, or another name. -/
inductive Node where
  | pre (p : List Char)
  | other
  deriving DecidableEq, Repr, Hashable

def Node.step (ws : List (List Char)) : Node → Char → Node
  | .pre p, c => if ws.contains (p ++ [lower c]) then .pre (p ++ [lower c]) else .other
  | .other, _ => .other

def tagPrefixes : List (List Char) := (prefixes tagWords).filter (· ≠ [])
/-- Attribute names: prefixes of the names that matter, and `on` for event handlers. -/
def attrPrefixes : List (List Char) := ((prefixes attrWords) ++ ["o".toList, "on".toList]).eraseDups.filter (· ≠ [])

/-- What comes after a start tag. -/
inductive Tag where
  | normal
  | metaTag
  | raw (i : Nat)
  deriving DecidableEq, Repr, Hashable

def tags : List Tag := [.normal, .metaTag] ++ (List.range rawTextTags.length).map .raw

def tagOf : Node → Tag
  | .pre p =>
    match rawTextTags.idxOf? (String.ofList p) with
    | some i => .raw i
    | none => if p = "meta".toList then .metaTag else .normal
  | .other => .normal

def unsupported : Node → Bool
  | .pre p => unsupportedTags.contains (String.ofList p)
  | .other => false

/-- What an attribute's value is. -/
inductive Cls where
  | plain
  | url
  | js
  | css
  | doc
  | srcset
  | metaContent
  deriving DecidableEq, Repr, Hashable

def clss : List Cls := [.plain, .url, .js, .css, .doc, .srcset, .metaContent]

def clsOf (t : Tag) : Node → Cls
  | .pre p =>
    let n := String.ofList p
    if n.startsWith "on" then .js
    else if urlAttrs.contains n then .url
    else if n == "style" then .css
    else if n == "srcdoc" then .doc
    else if n == "srcset" || n == "imagesrcset" then .srcset
    else if n == "content" && t = .metaTag then .metaContent
    else .plain
  | .other => .plain

/-- An attribute name node after one more character: names starting with `on` stay there. -/
def attrStep (n : Node) (c : Char) : Node :=
  match n with
  | .pre p => if p = "on".toList then .pre p else n.step attrPrefixes c
  | .other => .other

def Cls.why : Cls → String
  | .plain => ""
  | .url => "a URL attribute before its scheme is fixed (the value could start with javascript:; put constant text with ':', '/', '?' or '#' before the hole, or model the whole URL with Part.nest Blocks.Url.ref.format)"
  | .js => "an event handler attribute (its value is JavaScript; model the whole value with Part.nest Blocks.JavaScript.script.format [...] and the HTML escaper as its guard)"
  | .css => "the style attribute (its value is CSS)"
  | .doc => "the srcdoc attribute (its value is an HTML document)"
  | .srcset => "a srcset attribute (a list of URLs; model the whole value with Part.nest Blocks.Srcset.list.format [...] htmlEscape, and each URL in it with Part.nest Blocks.Url.ref.format)"
  | .metaContent => "<meta content> (it can be a refresh URL)"

inductive Q where
  | dq
  | sq
  deriving DecidableEq, Repr, Hashable

def Q.char : Q → Char
  | .dq => '"'
  | .sq => '\''

/-- How much of a URL attribute's value the constant text has fixed: nothing yet, some
text but not the scheme, the scheme (a `:`, `/`, `?` or `#`). Other attributes are
always `fixed`. -/
inductive Ph where
  | empty
  | open
  | fixed
  deriving DecidableEq, Repr, Hashable

/-- Where a character reference returns to. -/
inductive Ctx where
  | text
  | val (t : Tag) (c : Cls) (q : Q) (ph : Ph)
  deriving DecidableEq, Repr, Hashable

inductive CSub where
  | start | startDash | body | dash | dashDash
  deriving DecidableEq, Repr, Hashable

inductive St where
  | data
  | ref (c : Ctx)
  | skip (next : St)
  | tagOpen
  | tagName (n : Node)
  | endTagOpen
  | endTagName
  | beforeAttrName (t : Tag)
  | attrName (t : Tag) (n : Node)
  | afterAttrName (t : Tag) (c : Cls)
  | beforeAttrValue (t : Tag) (c : Cls)
  | val (t : Tag) (c : Cls) (q : Q) (ph : Ph)
  | unq (t : Tag) (c : Cls)
  | afterAttrQuoted (t : Tag)
  | selfClosing (t : Tag)
  | markup
  | commentOpen
  | comment (s : CSub)
  | doctype
  | rawText (i k : Nat)
  | rawEnd (i : Nat)
  /-- At the `>` of `</script>`. -/
  | scriptEnd
  deriving DecidableEq, Repr, Hashable

instance : BEq St := ⟨fun a b => decide (a = b)⟩

def afterTag : Tag → St
  | .raw i => .rawText i 0
  | _ => .data

def nodes (ws : List (List Char)) : List Node := ws.map .pre ++ [.other]

def vals : List (Tag × Cls × Q × Ph) :=
  tags.flatMap fun t => clss.flatMap fun c => [Q.dq, Q.sq].flatMap fun q =>
    (if c = .url then [Ph.empty, .open, .fixed] else [.fixed]).map fun ph => (t, c, q, ph)

/-- The phase at the start of a quoted value. -/
def Cls.ph0 (c : Cls) : Ph := if c = .url then .empty else .fixed

def all : List St :=
  [.data, .ref .text, .skip .tagOpen, .skip .data, .tagOpen, .endTagOpen, .endTagName] ++
  (nodes tagPrefixes).map .tagName ++
  tags.flatMap (fun t =>
    [.beforeAttrName t, .afterAttrQuoted t, .selfClosing t, .skip (.afterAttrQuoted t)] ++
    (nodes attrPrefixes).map (.attrName t) ++
    clss.flatMap fun c => [.afterAttrName t c, .beforeAttrValue t c, .unq t c]) ++
  vals.flatMap (fun (t, c, q, ph) => [.val t c q ph, .ref (.val t c q ph)]) ++
  [.markup, .commentOpen] ++ [CSub.start, .startDash, .body, .dash, .dashDash].map .comment ++
  [.doctype, .scriptEnd] ++
  (List.range rawTextTags.length).flatMap fun i =>
    .rawEnd i :: (List.range ((rawTextTags.getD i "").length + 2)).map (.rawText i)

def tok (k : String) (s : String := "") : Tok := ⟨k, s.toList⟩

/-- Rules for name characters: lowercased, with the name node updated. -/
def nameRules (cs : List Char) (next : Char → St) : List (List Char × SAct St) :=
  cs.map fun c => ([c], .go [] (if lower c = c then .keep else .lit [lower c]) (next c))

def badRule : List (List Char × SAct St) := [(bad, .fail "NUL or carriage return")]

/-- Why a plain value may not stand in a script. -/
def scriptWhy : String :=
  "a value in a script is a value in JavaScript code; model the whole content of the element as a nested site (Part.nest Blocks.JavaScript.script.format [...] .raw; for a script of type application/json, Blocks.Json.document)"

def state : St → SState St
  | .data =>
    { name := "text", kind := some "text"
      rules := badRule ++ [(['<'], .close (.skip .tagOpen)), (['&'], .drop (.ref .text))]
      dflt := .keep .data }
  | .ref c =>
    let back : St := match c with
      | .text => .data
      | .val t cl q ph => .val t cl q (if ph = .empty then .open else ph)
    { name := "in a character reference", kind := some (if c = .text then "text" else "attrValue")
      rules := badRule ++ [(alnum ++ ['#'], .go [] (.buffer 9) (.ref c)), ([';'], .go [] (.flush 0) back)]
      dflt := .fail "a character reference the model does not cover"
      atEnd := .fail "a character reference at the end of the input", hole := false }
  | .skip next =>
    { name := "internal", dflt := .drop next, atEnd := .fail "internal", hole := false }
  | .tagOpen =>
    { name := "after <"
      rules := badRule ++ nameRules asciiLetters (fun c => .tagName (Node.step tagPrefixes (.pre []) c)) ++
        [(['/'], .drop .endTagOpen), (['!'], .drop .markup)]
      dflt := .fail "'<' not followed by a letter, '/' or '!'"
      atEnd := .fail "unterminated tag", hole := false }
  | .tagName n =>
    let ends : SAct St := if unsupported n then .fail "an element the model does not cover"
      else .close (.beforeAttrName (tagOf n))
    { name := "in a tag name", kind := some "startTag"
      rules := badRule ++ nameRules tagNameChars (fun c => .tagName (n.step tagPrefixes c)) ++
        [(spaces ++ ['/', '>'], ends)]
      dflt := .fail "unexpected character in a tag name"
      atEnd := .fail "unterminated tag", hole := false }
  | .endTagOpen =>
    { name := "after </"
      rules := badRule ++ nameRules asciiLetters (fun _ => .endTagName)
      dflt := .fail "'</' not followed by a letter"
      atEnd := .fail "unterminated tag", hole := false }
  | .endTagName =>
    { name := "in an end tag name", kind := some "endTag"
      rules := badRule ++ nameRules tagNameChars (fun _ => .endTagName) ++
        [(['>'], .close (.skip .data))]
      dflt := .fail "an end tag with attributes or spaces"
      atEnd := .fail "unterminated tag", hole := false }
  | .beforeAttrName t =>
    { name := "inside a tag"
      rules := badRule ++ [(spaces, .drop (.beforeAttrName t)), (['/'], .drop (.selfClosing t)),
          (['>'], .go [tok "tagEnd"] .drop (afterTag t))] ++
        nameRules attrNameChars (fun c => .attrName t (attrStep (.pre []) c))
      dflt := .fail "unexpected character inside a tag"
      atEnd := .fail "unterminated tag", hole := false }
  | .attrName t n =>
    { name := "in an attribute name", kind := some "attrName"
      rules := badRule ++ nameRules attrNameChars (fun c => .attrName t (attrStep n c)) ++
        [(spaces ++ ['=', '>', '/'], .close (.afterAttrName t (clsOf t n)))]
      dflt := .fail "unexpected character in an attribute name"
      atEnd := .fail "unterminated tag", hole := false }
  | .afterAttrName t c =>
    let empty := tok "attrValue"
    { name := "after an attribute name"
      rules := badRule ++ [(spaces, .drop (.afterAttrName t c)), (['='], .drop (.beforeAttrValue t c)),
          (['>'], .go [empty, tok "tagEnd"] .drop (afterTag t)),
          (['/'], .go [empty] .drop (.selfClosing t))] ++
        attrNameChars.map (fun ch => ([ch], .go [empty] (if lower ch = ch then .keep else .lit [lower ch])
          (.attrName t (attrStep (.pre []) ch))))
      dflt := .fail "unexpected character after an attribute name"
      atEnd := .fail "unterminated tag", hole := false }
  | .beforeAttrValue t c =>
    { name := "after ="
      rules := badRule ++ [(spaces, .drop (.beforeAttrValue t c)), (['"'], .drop (.val t c .dq c.ph0)),
          (['\''], .drop (.val t c .sq c.ph0)), (notUnquoted, .fail "unexpected character after =")]
      dflt := .keep (.unq t c)
      atEnd := .fail "unterminated tag", hole := false }
  | .val t c q ph =>
    let ok := c = .plain || c = .url || c = .srcset || c = .js
    let next := if c = .url && ph = .empty then Ph.open else ph
    { name := if c = .url && ph = .empty then "at the start of a URL attribute value"
        else if c = .plain || (c = .url && ph = .fixed) then "in a quoted attribute value"
        else s!"in a quoted attribute value of {c.why}"
      kind := some "attrValue"
      rules := badRule ++ [([q.char], .close (.skip (.afterAttrQuoted t))),
          (['&'], .drop (.ref (.val t c q ph)))] ++
        (if c = .url && ph != .fixed then [([':', '/', '?', '#'], .keep (.val t c q .fixed))] else [])
      dflt := .keep (.val t c q next)
      atEnd := .fail "unterminated attribute value"
      hole := ok
      -- A value may pass through the phases before the scheme is fixed (as the text of
      -- a nested site), but only a nested site may start in them.
      nestOnly := if c = .url && ph = .empty then some
          "a value that is all of a URL attribute could start with javascript:; model the URL as a nested site (Part.nest Blocks.Url.ref.format [...] guard), or put constant text with ':', '/', '?' or '#' before the hole"
        else if c = .url && ph = .open then some c.why
        else if c = .srcset || c = .js then some c.why
        else none }
  | .unq t c =>
    { name := "in an unquoted attribute value (put the value in quotes)", kind := some "attrValue"
      rules := badRule ++ [(spaces ++ ['>'], .close (.beforeAttrName t)),
          (notUnquoted, .fail "unexpected character in an unquoted attribute value")]
      dflt := .keep (.unq t c)
      atEnd := .fail "unterminated tag", hole := false }
  | .afterAttrQuoted t =>
    { name := "after a quoted attribute value"
      rules := badRule ++ [(spaces, .drop (.beforeAttrName t)), (['/'], .drop (.selfClosing t)),
          (['>'], .go [tok "tagEnd"] .drop (afterTag t))]
      dflt := .fail "no space between attributes"
      atEnd := .fail "unterminated tag", hole := false }
  | .selfClosing t =>
    { name := "after / in a tag"
      rules := badRule ++ [(['>'], match t with
          | .raw _ => .fail "a self-closing raw text element"
          | _ => .go [tok "tagEnd" "/"] .drop .data)]
      dflt := .fail "unexpected character after /"
      atEnd := .fail "unterminated tag", hole := false }
  | .markup =>
    { name := "after <!"
      rules := badRule ++ [(['-'], .drop .commentOpen), (['D', 'd'], .drop .doctype)]
      dflt := .fail "'<!' other than a comment or a doctype"
      atEnd := .fail "unterminated tag", hole := false }
  | .commentOpen =>
    { name := "after <!-"
      rules := badRule ++ [(['-'], .drop (.comment .start))]
      dflt := .fail "'<!-' other than a comment"
      atEnd := .fail "unterminated tag", hole := false }
  | .comment s =>
    let r : List (List Char × SAct St) := match s with
      | .start => [(['>'], .fail "<!-->"), (['-'], .drop (.comment .startDash))]
      | .startDash => [(['>'], .fail "<!--->"), (['-'], .drop (.comment .dashDash))]
      | .body => [(['-'], .drop (.comment .dash))]
      | .dash => [(['-'], .drop (.comment .dashDash))]
      | .dashDash => [(['>'], .go [tok "comment"] .drop .data), (['!'], .fail "--! in a comment"),
          (['-'], .drop (.comment .dashDash))]
    { name := "in a comment", rules := badRule ++ r, dflt := .drop (.comment .body)
      atEnd := .fail "unterminated comment", hole := false }
  | .doctype =>
    { name := "in a doctype"
      rules := badRule ++ [(['>'], .go [tok "doctype"] .drop .data), (doctypeChars, .drop .doctype)]
      dflt := .fail "unexpected character in a doctype"
      atEnd := .fail "unterminated doctype", hole := false }
  | .rawText i k =>
    let name := rawTextTags.getD i ""
    let target := ['<', '/'] ++ name.toList
    -- The content of a script is a token, for a nested site; that of the others is dropped.
    let next (s : St) : SAct St := if name = "script" then .keep s else .drop s
    let r : List (List Char × SAct St) :=
      if k ≥ target.length then []
      else
        let tc := target.getD k ' '
        (if k = 1 && name = "script" then [(['!'], .fail "<! inside a script (script data escape states)")]
          else []) ++
        [((if 'a' ≤ tc && tc ≤ 'z' then [tc, Char.ofNat (tc.toNat - 32)] else [tc]),
          next (if k + 1 = target.length then .rawEnd i else .rawText i (k + 1))),
         (['<'], next (.rawText i 1))]
    { name := s!"in <{name}>", kind := if name = "script" then some "script" else none
      rules := badRule ++ r
      dflt := if k ≥ target.length then .fail "internal" else next (.rawText i 0)
      atEnd := .fail "unterminated raw text element", hole := name = "script" && k = 0
      nestOnly := if name = "script" then some scriptWhy else none }
  | .rawEnd i =>
    let name := rawTextTags.getD i ""
    let script := name = "script"
    { name := s!"after </{name}", kind := if script then some "script" else none
      rules := badRule ++ [(['>'], if script then .close .scriptEnd else .go [tok "endTag" name] .drop .data),
          (spaces ++ ['/'], .fail "an end tag with attributes or spaces"),
          (['<'], if script then .keep (.rawText i 1) else .drop (.rawText i 1))]
      dflt := if script then .keep (.rawText i 0) else .drop (.rawText i 0)
      atEnd := .fail "unterminated raw text element", hole := false }
  | .scriptEnd =>
    { name := "at the end of </script>", rules := [(['>'], .go [tok "endTag" "script"] .drop .data)]
      dflt := .fail "internal", atEnd := .fail "internal", hole := false }

/-- Takes `</script` off a script's content. -/
def scriptContent (ts : List Tok) : List Tok :=
  ts.map fun t =>
    if t.kind = "script" then { t with text := t.text.take (t.text.length - "</script".length) }
    else t

/-- `document`, with the state table still to be built. -/
def documentBuilt : Desc :=
  { build "HTML" all .data state with
    normalize := scriptContent
    closing := [("script", "</script")]
    valid := fun c => c != '\x00' && c != '\r'
    attacks := ["<script>alert(1)</script>", "\"><script>", "' onmouseover='x",
      "\" onmouseover=\"x", "&", "</textarea>", "</script>", "<!--<script>"]
    sample := "a"
    markers := ["startTag", "endTag", "attrName", "comment"]
    decoders := [decodeRef] }

set_option maxRecDepth 100000 in
/-- An HTML document, as the browser tokenizes it; the state table as a literal. -/
@[implemented_by documentBuilt]
def document : Desc :=
  { documentBuilt with states := states_of% documentBuilt, init := init_of% documentBuilt }

end Nonject.Fmt.Blocks.Html
