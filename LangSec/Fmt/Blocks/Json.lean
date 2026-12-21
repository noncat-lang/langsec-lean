import LangSec.Fmt.Build
import LangSec.Fmt.Literal
import LangSec.Fmt.Blocks.Encoders

/-!
# Building blocks: JSON

`Json.document` is JSON as RFC 8259 defines it, read by Python's `json.loads` and
JavaScript's `JSON.parse`. It is a pushdown description: `[` and `{` push the state that
follows the value, `]` and `}` pop it, so the block checks the whole grammar and
rejects what the parsers reject, at any depth.

Tokens: `op` (`[ ] { } : ,`, one each), `str` (keys and string values, decoded), `num`
(the literal as written), `lit` (`true`, `false`, `null`). Whitespace is dropped.

Values go into strings (keys and values) and into value positions: a value written
there by `json.dumps` with its quotes, or a number checked by a validator.

## Fail closed

Errors, never guesses: Python's `NaN`, `Infinity` and `-Infinity` (which `json.loads`
accepts and `JSON.parse` does not); `\u` escapes of surrogates (a pair stands for one
character above U+FFFF; neither parser's encoder writes them for such characters,
`json.dumps(..., ensure_ascii=False)` and `JSON.stringify` write the character itself).

## Not modelled

The parsers' limits on nesting depth (Python's recursion limit): the block accepts any
depth, the parser may reject a very deep document. What the program does with
duplicate keys (both parsers keep the last).

## Compared with

Python's `json.loads` (the tokens of the parsed value) and Node's `JSON.parse`, in CI
(`scripts/test-blocks.sh`).
-/

namespace LangSec.Fmt.Blocks.Json

open LangSec.Core LangSec.Encoder LangSec.Fmt.Desc

/-- Where a value is: at the top, in an array, in an object. -/
inductive Ctx where
  | top | arr | obj
  deriving DecidableEq, Repr, Hashable

/-- The parts of a number: `-? (0 | [1-9][0-9]*) (. [0-9]+)? ([eE] [+-]? [0-9]+)?`. -/
inductive NumP where
  | minus | zero | int | fracStart | frac | expStart | expSign | exp
  deriving DecidableEq, Repr, Hashable

inductive St where
  /-- A value is expected. -/
  | val (c : Ctx)
  /-- After `[`: a value, or `]`. -/
  | arrFirst
  /-- After `{`: a key, or `}`. -/
  | objFirst
  /-- After `,` in an object: a key. -/
  | objKey
  /-- In a string; `none`: a key. -/
  | str (c : Option Ctx)
  /-- After the closing quote. -/
  | strEnd (c : Option Ctx)
  | esc (c : Option Ctx)
  /-- In a `\uXXXX` escape, `i` digits read. -/
  | hex (c : Option Ctx) (i : Nat)
  | num (c : Ctx) (p : NumP)
  /-- In `true`, `false` or `null`, `n` characters read. -/
  | kw (c : Ctx) (w : String) (n : Nat)
  | after (c : Ctx)
  | afterKey
  /-- Not JSON: rejected at the next special character or at the end. -/
  | bad
  deriving DecidableEq, Repr, Hashable

instance : BEq St := ⟨fun a b => decide (a = b)⟩

def ws : List Char := [' ', '\t', '\n', '\r']
def structural : List Char := ['[', ']', '{', '}', ',', ':']
def digits19 : List Char := "123456789".toList
def hexDigits : List Char := "0123456789abcdefABCDEF".toList
def keywords : List String := ["true", "false", "null"]

def op (c : Char) : Tok := ⟨"op", [c]⟩

def ctxs : List Ctx := [.top, .arr, .obj]
def strCtxs : List (Option Ctx) := none :: ctxs.map some
def numPs : List NumP := [.minus, .zero, .int, .fracStart, .frac, .expStart, .expSign, .exp]

def all : List St :=
  ctxs.map .val ++ [.arrFirst, .objFirst, .objKey] ++
  strCtxs.flatMap (fun c => [.str c, .strEnd c, .esc c] ++ (List.range 4).map (.hex c)) ++
  ctxs.flatMap (fun c => numPs.map (.num c) ++
    keywords.flatMap fun w => (List.range' 1 w.length).map (.kw c w)) ++
  ctxs.map .after ++ [.afterKey, .bad]

/-- The state after a complete value or key. -/
def afterOf : Option Ctx → St
  | some c => .after c
  | none => .afterKey

/-- The rules of a value position `self` in context `c`. -/
def valRules (c : Ctx) (self : St) : List (List Char × SAct St) :=
  [(ws, .drop self), (['"'], .drop (.str (some c))),
   (['-'], .keep (.num c .minus)), (['0'], .keep (.num c .zero)),
   (digits19, .keep (.num c .int)),
   (['t'], .keep (.kw c "true" 1)), (['f'], .keep (.kw c "false" 1)),
   (['n'], .keep (.kw c "null" 1)),
   (['['], .push [op '['] .drop (.after c) .arrFirst),
   (['{'], .push [op '{'] .drop (.after c) .objFirst),
   (structural ++ ['\\'], .fail "expected a value")]

/-- Where a number, literal or string may end: before whitespace, `,`, `]`, `}`. -/
def ends : List Char := ws ++ [',', ']', '}']

/-- At the end of the input after a complete value: only at the top. -/
def endAfterValue (c : Ctx) : EndAct := if c = .top then .close [] else .fail "unclosed"

def numState (c : Ctx) : NumP → SState St
  | .minus =>
    { name := "after - in a number", kind := some "num", hole := false,
      rules := [(['0'], .keep (.num c .zero)), (digits19, .keep (.num c .int))],
      dflt := .fail "expected a digit", atEnd := .fail "expected a digit" }
  | .zero =>
    { name := "after 0 in a number", kind := some "num", hole := false,
      rules := [(['.'], .keep (.num c .fracStart)), (['e', 'E'], .keep (.num c .expStart)),
        (digitChars, .fail "leading zero"), (ends, .close (.after c))],
      dflt := .fail "unexpected character after a number", atEnd := endAfterValue c }
  | .int =>
    { name := "in a number", kind := some "num", hole := false,
      rules := [(digitChars, .keep (.num c .int)), (['.'], .keep (.num c .fracStart)),
        (['e', 'E'], .keep (.num c .expStart)), (ends, .close (.after c))],
      dflt := .fail "unexpected character after a number", atEnd := endAfterValue c }
  | .fracStart =>
    { name := "after the point of a number", kind := some "num", hole := false,
      rules := [(digitChars, .keep (.num c .frac))],
      dflt := .fail "expected a digit", atEnd := .fail "expected a digit" }
  | .frac =>
    { name := "in the fraction of a number", kind := some "num", hole := false,
      rules := [(digitChars, .keep (.num c .frac)), (['e', 'E'], .keep (.num c .expStart)),
        (ends, .close (.after c))],
      dflt := .fail "unexpected character after a number", atEnd := endAfterValue c }
  | .expStart =>
    { name := "after the e of a number", kind := some "num", hole := false,
      rules := [(['+', '-'], .keep (.num c .expSign)), (digitChars, .keep (.num c .exp))],
      dflt := .fail "expected a digit", atEnd := .fail "expected a digit" }
  | .expSign =>
    { name := "after the sign of an exponent", kind := some "num", hole := false,
      rules := [(digitChars, .keep (.num c .exp))],
      dflt := .fail "expected a digit", atEnd := .fail "expected a digit" }
  | .exp =>
    { name := "in the exponent of a number", kind := some "num", hole := false,
      rules := [(digitChars, .keep (.num c .exp)), (ends, .close (.after c))],
      dflt := .fail "unexpected character after a number", atEnd := endAfterValue c }

def escapes : List (Char × Char) :=
  [('"', '"'), ('\\', '\\'), ('/', '/'), ('b', '\x08'), ('f', '\x0c'), ('n', '\n'),
   ('r', '\r'), ('t', '\t')]

def state : St → SState St
  | .val c =>
    { name := "value expected", kind := some "token", rules := valRules c (.val c),
      dflt := .keep .bad, atEnd := .fail "expected a value" }
  | .arrFirst =>
    { name := "after [", kind := some "token",
      rules := [([']'], .pop [op ']'] .drop (.fail "internal"))] ++ valRules .arr .arrFirst,
      dflt := .keep .bad, atEnd := .fail "unclosed array" }
  | .objFirst =>
    { name := "after {", hole := false,
      rules := [(ws, .drop .objFirst), (['"'], .drop (.str none)),
        (['}'], .pop [op '}'] .drop (.fail "internal"))],
      dflt := .fail "expected a key", atEnd := .fail "unclosed object" }
  | .objKey =>
    { name := "a key expected", hole := false,
      rules := [(ws, .drop .objKey), (['"'], .drop (.str none))],
      dflt := .fail "expected a key", atEnd := .fail "unclosed object" }
  | .str c =>
    { name := if c.isNone then "in a key" else "in a string", kind := some "str",
      rules := [(['"'], .drop (.strEnd c)), (['\\'], .drop (.esc c)),
        (controls.filter (·.toNat < 32), .fail "control character in a string")],
      dflt := .keep (.str c), atEnd := .fail "unterminated string" }
  | .strEnd c =>
    { name := "after a string", kind := some "str", hole := false,
      dflt := .close (afterOf c),
      atEnd := if c = some .top then .close [] else .fail "unclosed" }
  | .esc c =>
    { name := "after \\ in a string", kind := some "str", hole := false,
      rules := escapes.map (fun (e, d) => ([e], .go [] (.lit [d]) (.str c))) ++
        [(['u'], .drop (.hex c 0))],
      dflt := .fail "invalid escape", atEnd := .fail "unterminated string" }
  | .hex c i =>
    { name := s!"in a \\u escape, {i} digits read", kind := some "str", hole := false,
      rules := [(hexDigits,
        if i < 3 then .go [] (.buffer 4) (.hex c (i + 1)) else .go [] (.flushWith 0) (.str c))],
      dflt := .fail "invalid \\u escape", atEnd := .fail "unterminated string" }
  | .num c p => numState c p
  | .kw c w n =>
    if n < w.length then
      { name := s!"in {w}", kind := some "lit", hole := false,
        rules := [([w.toList.getD n ' '], .keep (.kw c w (n + 1)))],
        dflt := .fail "invalid literal", atEnd := .fail "invalid literal" }
    else
      { name := s!"after {w}", kind := some "lit", hole := false,
        rules := [(ends, .close (.after c))],
        dflt := .fail "invalid literal", atEnd := endAfterValue c }
  | .after .top =>
    { name := "after the value", hole := false, rules := [(ws, .drop (.after .top))],
      dflt := .fail "extra data", atEnd := .drop [] }
  | .after .arr =>
    { name := "after a value in an array", hole := false,
      rules := [(ws, .drop (.after .arr)), ([','], .go [op ','] .drop (.val .arr)),
        ([']'], .pop [op ']'] .drop (.fail "internal"))],
      dflt := .fail "expected , or ]", atEnd := .fail "unclosed array" }
  | .after .obj =>
    { name := "after a value in an object", hole := false,
      rules := [(ws, .drop (.after .obj)), ([','], .go [op ','] .drop .objKey),
        (['}'], .pop [op '}'] .drop (.fail "internal"))],
      dflt := .fail "expected , or }", atEnd := .fail "unclosed object" }
  | .afterKey =>
    { name := "after a key", hole := false,
      rules := [(ws, .drop .afterKey), ([':'], .go [op ':'] .drop (.val .obj))],
      dflt := .fail "expected :", atEnd := .fail "unclosed object" }
  | .bad =>
    { name := "not JSON", hole := false,
      rules := [(ws ++ structural ++ ['"', '\\'], .fail "not a JSON value")],
      dflt := .keep .bad, atEnd := .fail "not a JSON value" }

/-- The value of a hex digit. -/
def hexVal (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - 48
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 87
  else c.toNat - 55

/-- `\uXXXX`: the character, unless it is a surrogate. -/
def decodeU (cs : List Char) : Option (List Char) :=
  let n := cs.foldl (fun n c => 16 * n + hexVal c) 0
  if cs.length = 4 ∧ cs.all hexDigits.contains ∧ !(0xD800 ≤ n ∧ n ≤ 0xDFFF) then
    some [Char.ofNat n]
  else none

/-- `document`, with the state table still to be built. -/
def documentBuilt : Desc :=
  { build "JSON" all (.val .top) state with
    attacks := ["\",\"admin\":true,\"x\":\"", "\\", "\\\"", "1,\"admin\":true", "1}", "\n", "\\u0022", "01", "1 1"]
    sample := "a"
    -- Every document has `op` tokens; an injected literal (`"admin": true`) shows.
    markers := ["lit"]
    decoders := [decodeU] }

set_option maxRecDepth 100000 in
/-- A JSON document (RFC 8259), as `json.loads` and `JSON.parse` read it; the state
table as a literal (`Fmt.Literal`). -/
@[implemented_by documentBuilt]
def document : Desc :=
  { documentBuilt with states := states_of% documentBuilt, init := init_of% documentBuilt }

/-! ## Encoders -/

/-- The escapes of `json.dumps(s, ensure_ascii=False)` (Python) and `JSON.stringify(s)`
(JavaScript): `"` and `\` with a backslash, `\b \f \n \r \t`, other control characters
as `\u00xx`. -/
def escapeTable : Table where
  entries :=
    [('"', "\\\"".toList), ('\\', "\\\\".toList), ('\x08', "\\b".toList), ('\x0c', "\\f".toList),
     ('\n', "\\n".toList), ('\r', "\\r".toList), ('\t', "\\t".toList)] ++
    ((List.range 32).map Char.ofNat |>.filter (fun c => !"\x08\x0c\n\r\t".toList.contains c)
      |>.map fun c =>
        (c, "\\u00".toList ++ [hexDigits.getD (c.toNat / 16) '0', hexDigits.getD (c.toNat % 16) '0']))
  subst := []

/-- `json.dumps(s, ensure_ascii=False)` for a string `s`, quotes included: a value
position. (`json.dumps(s)` with the default `ensure_ascii=True` also escapes every
non-ASCII character, which a replacement table cannot list; it is not in the catalogue.) -/
def pyDumps : Guard := .branches [{ pre := ['"'], codec := .table escapeTable, post := ['"'] }]

/-- `JSON.stringify(s)` for a string `s`, quotes included. -/
def jsStringify : Guard := pyDumps

/-- Inside quotes that the constant text writes: the escaping without the quotes. -/
def escapeInString : Guard := .table escapeTable

/-- A JSON integer as a validator accepts it: `0`, or digits without a leading zero,
optionally negative (`-?(0|[1-9][0-9]*)`). -/
def integer : Guard :=
  let d : Regex := .cls (.oneOf digitChars)
  .regex (.seq (.opt (.chr '-')) (.alt (.chr '0') (.seq (.cls (.oneOf digits19)) (.star d))))

end LangSec.Fmt.Blocks.Json
