import LangSec.Fmt.Build
import LangSec.Fmt.Literal
import LangSec.Fmt.Spec

/-!
# Building block: URLs

`Url.ref` is a URL reference (absolute, or relative to the page) as a browser resolves
it and a server reads it: the scheme, the host, the path segments, the query
parameters and the fragment. It is the language inside an HTML URL attribute (`href`,
`src`, ...): a site writes such a value as a nested site, `Part.nest Url.ref.format
[...] htmlEscape`.

Tokens: `scheme` (as written, before `:`), `host` (after `//`, with the port),
`segment` (a path segment, decoded), `dotSegment` (`.` or `..`, which the browser
removes with the segment before it), `name` and `value` (a query parameter as a server
decodes it: `+` is a space), `fragment` (decoded), `script` (the rest of a
`javascript:` or `vbscript:` URL, decoded: JavaScript) and `data` (the rest of a `data:`
URL). Percent escapes are decoded, a UTF-8 sequence of them to its character.

The tokens keep the structure that matters: a path that starts with `/` has an empty
first segment (`/a` is `segment("") segment("a")`), a host comes after `//` at the start
or after the scheme, and a scheme is the letters before the first `:` of the URL.

## What the block covers

Absolute URLs with a scheme; for `http`, `https`, `ws`, `wss`, `ftp` and `file` only
with `//` and a host after the scheme. Relative URLs: `//host...`, `/path`, `path`,
`?query`, `#fragment`. Hosts with a port and IPv6 brackets.

## Fail closed

Control characters, space and DEL anywhere (browsers remove tabs and newlines and strip
spaces); `\` (browsers read it as `/`); `%` not followed by a percent escape of one
UTF-8 character (lowercase hex digits are read too); `%2E` in a path (browsers read it
as a dot); `@` (user information) and `%` in a host; one `/` after a special scheme
(`http:/x` is `http://x` to a browser) or none (`http:x`); a third `/` before a host
(`///x` and `http:///x` have the host `x`), so also `file:///...`.

## Places for values

Path segments, query names and values, the fragment, the host. A value in a
`javascript:` or `data:` URL is code of another language (see `Desc.nested`).

## Not modelled

What a server does beyond the tokens: a server that decodes `%2F` before it splits the
path (the block reads `%2F` as a `/` inside the segment, as RFC 3986 says), or that
treats `;` as a separator of query parameters. International domain names (the block
keeps the host as written).

## Compared with

Python's `urllib.parse` (`urlsplit`, `unquote`, `unquote_plus`) and Node's WHATWG `URL`
(scheme, host and path segments), in CI (`scripts/test-blocks.sh`).
-/

namespace LangSec.Fmt.Blocks.Url

open LangSec.Core LangSec.Encoder LangSec.Fmt.Desc

def lower (c : Char) : Char := if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- The schemes whose names matter. -/
def scriptSchemes : List String := ["javascript", "vbscript"]
def specialSchemes : List String := ["http", "https", "ws", "wss", "ftp", "file"]
def schemeWords : List String := scriptSchemes ++ ["data"] ++ specialSchemes

/-- A scheme name so far: a prefix of one that matters, or another name. -/
inductive Node where
  | pre (p : List Char)
  | other
  deriving DecidableEq, Repr, Hashable

def schemePrefixes : List (List Char) := (prefixes schemeWords).filter (· ≠ [])

def Node.step : Node → Char → Node
  | .pre p, c => if schemePrefixes.contains (p ++ [lower c]) then .pre (p ++ [lower c]) else .other
  | .other, _ => .other

/-- What follows a scheme. -/
inductive Sch where
  | script | data | special | other
  deriving DecidableEq, Repr, Hashable

def schOf : Node → Sch
  | .pre p =>
    let n := String.ofList p
    if scriptSchemes.contains n then .script
    else if n == "data" then .data
    else if specialSchemes.contains n then .special
    else .other
  | .other => .other

/-- Where a percent escape returns to. -/
inductive Back where
  | seg | name | value | frag | script | data
  deriving DecidableEq, Repr, Hashable

def backs : List Back := [.seg, .name, .value, .frag, .script, .data]

def Back.kind : Back → String
  | .seg => "segment"
  | .name => "name"
  | .value => "value"
  | .frag => "fragment"
  | .script => "script"
  | .data => "data"

inductive St where
  /-- The start: a scheme, or the first segment of a relative path. -/
  | start
  /-- Letters at the start: a scheme if `:` follows, else the first segment. -/
  | cand (n : Node)
  /-- The `:` after a scheme. -/
  | colon (s : Sch)
  /-- After the scheme of another scheme than the ones that matter. -/
  | afterOther
  /-- After a special scheme, and `n` slashes. -/
  | special (n : Nat)
  /-- The `/` after a segment. -/
  | sep
  /-- The `/` at the start. -/
  | sep0
  /-- At the start of a path segment; `first`: `/` here starts a host. -/
  | segStart (first : Bool)
  | dot
  | dotdot
  | seg
  /-- After `//`: the host, nothing of it yet. -/
  | hostStart
  | host
  | qmark
  | name
  | eq
  | value
  | amp
  | hash
  | frag
  | script
  | data
  /-- After `%`. -/
  | p1 (b : Back)
  /-- After `%` and a digit of an ASCII character; `two`: the digit was `2`. -/
  | pa (b : Back) (two : Bool)
  /-- After the first digit of a lead byte, `k` continuation bytes to come. -/
  | pc (b : Back) (k : Nat)
  /-- Before the `%` of a continuation byte. -/
  | pp (b : Back) (k : Nat)
  /-- After the `%` of a continuation byte. -/
  | pq (b : Back) (k : Nat)
  /-- After the first digit of a continuation byte. -/
  | pr (b : Back) (k : Nat)
  deriving DecidableEq, Repr, Hashable

instance : BEq St := ⟨fun a b => decide (a = b)⟩

def nodes : List Node := schemePrefixes.map .pre ++ [.other]

def all : List St :=
  [.start] ++ nodes.map .cand ++ [Sch.script, .data, .special, .other].map .colon ++
  [.afterOther, .special 0, .special 1, .sep, .sep0, .segStart true, .segStart false, .dot, .dotdot,
   .seg, .hostStart, .host, .qmark, .name, .eq, .value, .amp, .hash, .frag, .script, .data] ++
  backs.flatMap fun b =>
    [.p1 b, .pa b false, .pa b true] ++
    [1, 2, 3].flatMap fun k => [.pc b k, .pp b k, .pq b k, .pr b k]

def Back.st : Back → St
  | .seg => .seg
  | .name => .name
  | .value => .value
  | .frag => .frag
  | .script => .script
  | .data => .data

def tok (k : String) (s : String := "") : Tok := ⟨k, s.toList⟩

/-- Control characters, space, DEL and `\`: rejected everywhere. -/
def bad : List Char := controls ++ [' ', '\\']

def badRule : List (List Char × SAct St) :=
  [(bad, .fail "a control character, space or backslash in a URL (browsers remove or change them)")]

def hexAll : List Char := "0123456789ABCDEFabcdef".toList

/-- `%` starts an escape that returns to `b`. -/
def pctRule (b : Back) : List (List Char × SAct St) := [(['%'], .drop (.p1 b))]

/-- The ends of a path segment. -/
def segEnds : List (List Char × SAct St) :=
  [(['/'], .close .sep), (['?'], .close .qmark), (['#'], .close .hash)]

def segState (name : String) (kind : String) (extra : List (List Char × SAct St)) : SState St :=
  { name := name, kind := some kind
    rules := badRule ++ extra ++ segEnds ++ pctRule .seg
    dflt := .keep .seg }

def state : St → SState St
  | .start =>
    { name := "at the start of a URL", kind := some "segment"
      rules := badRule ++ nameRules ++ [(['.'], .keep .dot), (['/'], .close .sep0),
        (['?'], .close .qmark), (['#'], .close .hash)] ++ pctRule .seg
      dflt := .keep .seg }
  | .cand n =>
    { name := "in a scheme or the first path segment", kind := some "segment"
      rules := badRule ++ (asciiLetters.map fun c => ([c], .keep (.cand (n.step c)))) ++
        [(digitChars ++ ['+', '-', '.'], .keep (.cand .other)),
         ([':'], .emit (some "scheme") [] (.colon (schOf n)))] ++ segEnds ++ pctRule .seg
      dflt := .keep .seg }
  | .colon s =>
    let next : SAct St := match s with
      | .script => .drop .script
      | .data => .drop .data
      | .special => .drop (.special 0)
      | .other => .drop .afterOther
    { name := "internal", rules := [([':'], next)], dflt := .fail "internal", atEnd := .fail "internal",
      hole := false }
  | .afterOther =>
    { name := "after a scheme"
      rules := badRule ++ [(['/'], .go [tok "segment"] .drop (.segStart true))]
      dflt := .close (.segStart false), atEnd := .drop [tok "segment"], hole := false }
  | .special n =>
    { name := "after a special scheme"
      rules := badRule ++ [(['/'], .drop (if n = 0 then .special 1 else .hostStart))]
      dflt := .fail "a special scheme (http, https, ws, wss, ftp, file) without // (browsers read http:x and http:/x as http://x)"
      atEnd := .fail "a special scheme without a host", hole := false }
  | .sep =>
    { name := "internal", rules := [(['/'], .drop (.segStart false))], dflt := .fail "internal",
      atEnd := .fail "internal", hole := false }
  | .sep0 =>
    { name := "internal", rules := [(['/'], .drop (.segStart true))], dflt := .fail "internal",
      atEnd := .fail "internal", hole := false }
  | .segStart first =>
    segState "at the start of a path segment" "segment"
      ((['.'], .keep .dot) :: if first then [(['/'], .drop .hostStart)] else [])
  | .dot => segState "in a path segment" "dotSegment" [(['.'], .keep .dotdot)]
  | .dotdot => segState "in a path segment" "dotSegment" []
  | .seg => segState "in a path segment" "segment" []
  | .hostStart => hostState true
  | .host => hostState false
  | .qmark =>
    { name := "internal", rules := [(['?'], .drop .name)], dflt := .fail "internal",
      atEnd := .fail "internal", hole := false }
  | .name =>
    { name := "in a query parameter name", kind := some "name"
      rules := badRule ++ [(['='], .close .eq), (['&'], .close .amp), (['#'], .close .hash),
          (['+'], .go [] (.lit [' ']) .name)] ++ pctRule .name
      dflt := .keep .name }
  | .eq =>
    { name := "internal", rules := [(['='], .drop .value)], dflt := .fail "internal",
      atEnd := .fail "internal", hole := false }
  | .value =>
    { name := "in a query parameter value", kind := some "value"
      rules := badRule ++ [(['&'], .close .amp), (['#'], .close .hash),
          (['+'], .go [] (.lit [' ']) .value)] ++ pctRule .value
      dflt := .keep .value }
  | .amp =>
    { name := "internal", rules := [(['&'], .drop .name)], dflt := .fail "internal",
      atEnd := .fail "internal", hole := false }
  | .hash =>
    { name := "internal", rules := [(['#'], .drop .frag)], dflt := .fail "internal",
      atEnd := .fail "internal", hole := false }
  | .frag =>
    { name := "in the fragment", kind := some "fragment"
      rules := badRule ++ pctRule .frag
      dflt := .keep .frag }
  | .script =>
    { name := "in a javascript: URL", kind := some "script"
      rules := badRule ++ pctRule .script
      dflt := .keep .script }
  | .data =>
    { name := "in a data: URL", kind := some "data"
      rules := badRule ++ pctRule .data
      dflt := .keep .data }
  | .p1 b =>
    { name := "in a percent escape", kind := some b.kind
      rules := [((if b = .seg then "0134567" else "01234567").toList, .go [] (.buffer 8) (.pa b false))] ++
          (if b = .seg then [(['2'], .go [] (.buffer 8) (.pa b true))] else []) ++
          [("CDcd".toList, .go [] (.buffer 8) (.pc b 1)), ("Ee".toList, .go [] (.buffer 8) (.pc b 2)),
           ("Ff".toList, .go [] (.buffer 8) (.pc b 3))]
      dflt := .fail "% not followed by a percent escape of a character"
      atEnd := .fail "an incomplete percent escape", hole := false }
  | .pa b two =>
    { name := "in a percent escape", kind := some b.kind
      rules := (if two then [("Ee".toList, .fail "an encoded dot (%2E) in a path segment (browsers read it as a dot)")]
          else []) ++ [(hexAll, .go [] .flushP b.st)]
      dflt := .fail "% not followed by two hex digits"
      atEnd := .fail "an incomplete percent escape", hole := false }
  | .pc b k =>
    { name := "in a percent escape", kind := some b.kind
      rules := [(hexAll, .go [] (.buffer 8) (.pp b k))]
      dflt := .fail "% not followed by two hex digits"
      atEnd := .fail "an incomplete percent escape", hole := false }
  | .pp b k =>
    { name := "in a UTF-8 sequence of percent escapes", kind := some b.kind
      rules := [(['%'], .drop (.pq b k))]
      dflt := .fail "an incomplete UTF-8 sequence of percent escapes"
      atEnd := .fail "an incomplete percent escape", hole := false }
  | .pq b k =>
    { name := "in a UTF-8 sequence of percent escapes", kind := some b.kind
      rules := [("89ABab".toList, .go [] (.buffer 8) (.pr b k))]
      dflt := .fail "an invalid UTF-8 sequence of percent escapes"
      atEnd := .fail "an incomplete percent escape", hole := false }
  | .pr b k =>
    { name := "in a UTF-8 sequence of percent escapes", kind := some b.kind
      rules := [(hexAll, if k ≤ 1 then .go [] .flushP b.st else .go [] (.buffer 8) (.pp b (k - 1)))]
      dflt := .fail "% not followed by two hex digits"
      atEnd := .fail "an incomplete percent escape", hole := false }
where
  hostState (first : Bool) : SState St :=
    { name := "in a host", kind := some "host"
      rules := badRule ++ [(['@'], .fail "user information in a URL (not covered)"),
          (['%', '<', '>', '^', '|'], .fail "a character not allowed in a host"),
          (['/'], if first then .fail "a third / before the host (browsers skip it: ///x is the host x)"
            else .close .sep), (['?'], .close .qmark), (['#'], .close .hash)]
      dflt := .keep .host }
  nameRules : List (List Char × SAct St) :=
    asciiLetters.map fun c => ([c], .keep (.cand ((Node.pre []).step c)))

/-- `ref`, with the state table still to be built. -/
def refBuilt : Desc :=
  { build "URL" all .start state with
    attacks := ["javascript:alert(1)", "//evil.example", "..", "x&admin=1", "x#y", "x?y=1", "a/b",
      "%2e%2e", "http:evil.example"]
    sample := "a"
    markers := ["scheme", "host", "dotSegment", "name", "script"]
    nested := [("script", "JavaScript", true), ("data", "the content of a data: URL", true)] }

set_option maxRecDepth 100000 in
/-- A URL reference, as browsers resolve it and servers read it; the state table as a
literal. -/
@[implemented_by refBuilt]
def ref : Desc := { refBuilt with states := states_of% refBuilt, init := init_of% refBuilt }

/-! ## Guards: URL encoders -/

/-- A percent-encoding table: the ASCII characters not in `safe` as `%XX` (uppercase),
except those `extra` writes otherwise. -/
def pctTable (safe : List Char) (extra : List (Char × List Char) := []) : Table :=
  ⟨extra ++ ((ascii.filter fun c => !safe.contains c && !(extra.any (·.1 == c))).map fun c =>
      (c, pctByte c.toNat)), []⟩

def alnum : List Char := asciiLetters ++ digitChars

/-- JavaScript's `encodeURIComponent`: everything but `A-Z a-z 0-9 - _ . ! ~ * ' ( )`
as UTF-8 percent escapes. -/
def encodeURIComponent : Guard := .branches [{ codec := .pescape (pctTable (alnum ++ "-_.!~*'()".toList)) }]

/-- JavaScript's `encodeURI`: like `encodeURIComponent`, but `; , / ? : @ & = + $ #`
stay as they are (it is meant for a whole URL). -/
def encodeURI : Guard :=
  .branches [{ codec := .pescape (pctTable (alnum ++ "-_.!~*'();,/?:@&=+$#".toList)) }]

/-- Python's `urllib.parse.quote(s)`: everything but `A-Z a-z 0-9 _ . - ~` and `/` (the
default `safe='/'`) as UTF-8 percent escapes. -/
def pyQuote : Guard := .branches [{ codec := .pescape (pctTable (alnum ++ "_.-~/".toList)) }]

/-- `urllib.parse.quote(s, safe='')`: `/` escaped too. -/
def pyQuoteNoSafe : Guard := .branches [{ codec := .pescape (pctTable (alnum ++ "_.-~".toList)) }]

/-- Python's `urllib.parse.quote_plus(s)`: like `quote(s, safe='')`, a space as `+`. -/
def pyQuotePlus : Guard :=
  .branches [{ codec := .pescape (pctTable (alnum ++ "_.-~".toList) [(' ', ['+'])]) }]

/-- Java's `URLEncoder.encode(s, UTF_8)`: everything but `A-Z a-z 0-9 . - * _` as UTF-8
percent escapes, a space as `+`. -/
def javaUrlEncode : Guard :=
  .branches [{ codec := .pescape (pctTable (alnum ++ ".-*_".toList) [(' ', ['+'])]) }]

end LangSec.Fmt.Blocks.Url
