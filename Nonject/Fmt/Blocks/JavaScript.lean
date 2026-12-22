import Nonject.Fmt.Build
import Nonject.Fmt.Literal

/-!
# Building block: JavaScript, the part that inline scripts need

`JavaScript.script` reads the text of a `<script>` element or of an event handler
(`onclick`). In HTML it is used as a nested site:
`Part.nest Blocks.JavaScript.script.format [...]`.

Tokens: `id` (names and keywords), `num`, `str` (decoded), `op` (punctuators, one token per
character: `===` is three), `comment`. Blanks are dropped.

Values go into strings (`'...'`, `"..."`) and into places for a value, written with their
quotes (`json_encode`, `JSON.stringify`) or as a number. A name is code: no place for a value.

A `-` right before a digit belongs to the number where only an operand can follow (after `=`,
`(`, `[`, `,`, `:`, `?`, `+`, `*`, `<`, ...), as in the SQL blocks. After a name it is an
operator, also after a keyword: `return -5` is `return`, `-`, `5`.

## Fail closed

* `/` other than in a comment: a division or a regular expression, which only the parser can
  tell apart;
* template strings (a backquote), private names (`#x`), `\` outside strings, characters
  outside ASCII outside strings and comments;
* `<!` and `-->`, which can start a comment in a script that is not a module;
* numbers other than decimal ones with digits on both sides of the point (`0x1f`, `1n`,
  `1_000`, `.5`, `5.`, `017`);
* `.`, `(`, `[`, `?.` and `**` after a number: they bind tighter than its sign;
* in strings: a `\` before a digit or a line break, `\u{...}`, escapes of lone surrogates;
* U+2028 and U+2029 in comments.

## Not modelled

The grammar: the block gives tokens for `var var`, which the browser rejects.

## Compared with

`acorn` (`scripts/test-javascript.sh`), on generated texts, tokens and comments; where the text
is a program, also that a number with a sign is one operand.
-/

namespace Nonject.Fmt.Blocks.JavaScript

open Nonject.Fmt.Desc

/-- What precedes a gap between tokens. -/
inductive Gap where
  /-- A name, a string, a closing bracket, or the start: `-` is an operator. -/
  | operand
  /-- An operator or an opening bracket: `-` right before a digit is the number's sign. -/
  | unary
  /-- Directly after `+`: a second `+` makes `++`, after which `-` is an operator. -/
  | plus
  /-- Directly after `<`: `!` could start `<!--`. -/
  | lt
  /-- Directly after `--`: `>` could end `-->`. -/
  | minusMinus
  /-- After a number: what binds tighter than a sign is an error. -/
  | number
  /-- Directly after a number and `?`: `.` would make `?.`. -/
  | question
  deriving DecidableEq, Repr, Hashable

inductive NumP where
  | zero | int | fracStart | frac | expStart | expSign | exp
  deriving DecidableEq, Repr, Hashable

inductive Q where
  | dq | sq
  deriving DecidableEq, Repr, Hashable

def Q.char : Q → Char
  | .dq => '"'
  | .sq => '\''

inductive St where
  | start (g : Gap)
  | ident
  | num (p : NumP)
  /-- After `-` where only an operand can follow. -/
  | dash
  /-- After `-` elsewhere. -/
  | minus
  /-- At the second `-` of `--`. -/
  | minus2
  | dot
  /-- After a number and `*`. -/
  | star
  | slash (g : Gap)
  | lineComment (g : Gap)
  | block (g : Gap)
  | blockStar (g : Gap)
  | str (q : Q)
  | strEnd
  | esc (q : Q)
  /-- In `\xHH`, `i` digits read. -/
  | hex2 (q : Q) (i : Nat)
  /-- In `\uXXXX`, `i` digits read. -/
  | hex (q : Q) (i : Nat)
  /-- After `\ud`: a surrogate follows if the next digit is `8` to `f`. -/
  | hexD (q : Q)
  /-- In the high surrogate of a pair, `i` digits read. -/
  | hi (q : Q) (i : Nat)
  | hiEnd (q : Q)
  | hiU (q : Q)
  /-- In the low surrogate of a pair, `i` digits read. -/
  | lo (q : Q) (i : Nat)
  /-- A character outside ASCII: rejected at the next ASCII character or at the end. -/
  | bad
  deriving DecidableEq, Repr, Hashable

instance : BEq St := ⟨fun a b => decide (a = b)⟩

def gaps : List Gap := [.operand, .unary, .plus, .lt, .minusMinus, .number, .question]
def numPs : List NumP := [.zero, .int, .fracStart, .frac, .expStart, .expSign, .exp]
def qs : List Q := [.dq, .sq]

def all : List St :=
  gaps.map .start ++ [.ident] ++ numPs.map .num ++ [.dash, .minus, .minus2, .dot, .star] ++
  gaps.flatMap (fun g => [.slash g, .lineComment g, .block g, .blockStar g]) ++ [.strEnd] ++
  qs.flatMap (fun q => [.str q, .esc q, .hex2 q 0, .hex2 q 1] ++ (List.range 4).map (.hex q) ++
    [.hexD q, .hi q 2, .hi q 3, .hiEnd q, .hiU q] ++ (List.range 4).map (.lo q)) ++ [.bad]

def blanks : List Char := [' ', '\t', '\n', '\r', '\x0b', '\x0c']
def identStart : List Char := asciiLetters ++ ['_', '$']
def identChars : List Char := identStart ++ digitChars
def digits19 : List Char := "123456789".toList
def hexDigits : List Char := "0123456789abcdefABCDEF".toList
def lineSeps : List Char := ['\u2028', '\u2029']

def op (c : Char) : Tok := ⟨"op", [c]⟩

/-- The gap after a blank or a comment. -/
def Gap.blank : Gap → Gap
  | .operand | .minusMinus => .operand
  | .number => .number
  | _ => .unary

/-- Whether `-` before a digit is the number's sign. -/
def Gap.signed (g : Gap) : Bool := g.blank = .unary

/-- The gap after the operator character `c`. -/
def Gap.after (g : Gap) (c : Char) : Gap :=
  if c = '+' then (if g = .plus then .operand else .plus)
  else if c = '<' then .lt
  else if c = '?' then (if g = .number then .question else .unary)
  else if "=([,:*%&|^!~>".toList.contains c then .unary
  else .operand

def numEnds (p : NumP) : List (List Char × SAct St) :=
  [(identChars ++ ['\\'], .fail (if p = .zero then "a number with a leading 0, or not decimal"
      else "a number followed by an identifier character")),
   (['.'], .fail "a point after a number")]

def strError : EndAct := .fail "unterminated string"

/-- A decoder for `\xHH`. -/
def decodeX (cs : List Char) : Option (List Char) :=
  if cs.length = 2 then (hexNum? 0 cs).map fun n => [Char.ofNat n] else none

def state : St → SState St
  | .start g =>
    { name := "between tokens", kind := some "token"
      rules :=
        [(blanks, .drop (.start g.blank)), (['"'], .drop (.str .dq)), (['\''], .drop (.str .sq)),
         (identStart, .keep .ident), (['0'], .keep (.num .zero)), (digits19, .keep (.num .int)),
         (['/'], .drop (.slash g.blank))] ++
        (match g with
          | .number => [(['.', '(', '['], .fail "a number followed by '.', '(' or '['"),
              (['*'], .keep .star)]
          | .question => [(['.'], .fail "?. after a number")]
          | .lt => [(['!'], .fail "<!, which may start a comment")]
          | .minusMinus => [(['>'], .fail "-->, which may start a comment")]
          | _ => []) ++
        [(['-'], .keep (if g.signed then .dash else .minus)), (['.'], .keep .dot)] ++
        "(){}[];,:?=<>!~+*%&|^".toList.map (fun c => ([c], .go [op c] .drop (.start (g.after c)))) ++
        [(['`'], .fail "a template string"), (['#', '@', '\\'], .fail "unexpected character"),
         (ascii, .fail "unexpected character")]
      dflt := .keep .bad
      atEnd := .drop [] }
  | .ident =>
    { name := "in a name", kind := some "id"
      rules := [(identChars, .keep .ident), (['\\'], .fail "an escape in a name"),
        (ascii, .close (.start .operand))]
      dflt := .keep .bad }
  | .num .zero =>
    { name := "after 0 in a number", kind := some "num", hole := false
      rules := [(['.'], .keep (.num .fracStart)), (['e', 'E'], .keep (.num .expStart))] ++
        numEnds .zero
      dflt := .close (.start .number) }
  | .num .int =>
    { name := "in a number", kind := some "num", hole := false
      rules := [(digitChars, .keep (.num .int)), (['.'], .keep (.num .fracStart)),
        (['e', 'E'], .keep (.num .expStart))] ++ numEnds .int
      dflt := .close (.start .number) }
  | .num .fracStart =>
    { name := "after the point of a number", kind := some "num", hole := false
      rules := [(digitChars, .keep (.num .frac))]
      dflt := .fail "expected a digit", atEnd := .fail "expected a digit" }
  | .num .frac =>
    { name := "in the fraction of a number", kind := some "num", hole := false
      rules := [(digitChars, .keep (.num .frac)), (['e', 'E'], .keep (.num .expStart))] ++
        numEnds .frac
      dflt := .close (.start .number) }
  | .num .expStart =>
    { name := "after the e of a number", kind := some "num", hole := false
      rules := [(['+', '-'], .keep (.num .expSign)), (digitChars, .keep (.num .exp))]
      dflt := .fail "expected a digit", atEnd := .fail "expected a digit" }
  | .num .expSign =>
    { name := "after the sign of an exponent", kind := some "num", hole := false
      rules := [(digitChars, .keep (.num .exp))]
      dflt := .fail "expected a digit", atEnd := .fail "expected a digit" }
  | .num .exp =>
    { name := "in the exponent of a number", kind := some "num", hole := false
      rules := [(digitChars, .keep (.num .exp))] ++ numEnds .exp
      dflt := .close (.start .number) }
  | .dash =>
    { name := "after a sign", kind := some "op", hole := false
      rules := [(['0'], .keep (.num .zero)), (digits19, .keep (.num .int)),
        (['-'], .close .minus2)]
      dflt := .close (.start .unary) }
  | .minus =>
    { name := "after -", kind := some "op", hole := false
      rules := [(['-'], .close .minus2),
        (blanks, .close (.start .unary))]
      -- Directly after `-` a value with a sign would make `--`.
      dflt := .close (.start .operand) }
  | .minus2 =>
    { name := "at the second - of --", hole := false
      rules := [(['-'], .go [op '-'] .drop (.start .minusMinus))]
      dflt := .fail "internal", atEnd := .fail "internal" }
  | .dot =>
    { name := "after .", kind := some "op", hole := false
      rules := [(digitChars, .fail "a number that starts with a point")]
      dflt := .close (.start .operand) }
  | .star =>
    { name := "after a number and *", kind := some "op", hole := false
      rules := [(['*'], .fail "** after a number")]
      dflt := .close (.start .unary) }
  | .slash g =>
    { name := "after /", hole := false
      rules := [(['/'], .drop (.lineComment g)), (['*'], .drop (.block g))]
      dflt := .fail "a division or a regular expression"
      atEnd := .fail "a division or a regular expression" }
  | .lineComment g =>
    { name := "in a line comment", hole := false
      rules := [(['\n', '\r'], .go [tokComment] .drop (.start g)),
        (lineSeps, .fail "U+2028 or U+2029 in a comment")]
      dflt := .drop (.lineComment g), atEnd := .drop [tokComment] }
  | .block g =>
    { name := "in a block comment", hole := false
      rules := [(['*'], .drop (.blockStar g)), (lineSeps, .fail "U+2028 or U+2029 in a comment")]
      dflt := .drop (.block g), atEnd := .fail "unterminated comment" }
  | .blockStar g =>
    { name := "after * in a block comment", hole := false
      rules := [(['*'], .drop (.blockStar g)), (['/'], .go [tokComment] .drop (.start g)),
        (lineSeps, .fail "U+2028 or U+2029 in a comment")]
      dflt := .drop (.block g), atEnd := .fail "unterminated comment" }
  | .str q =>
    { name := s!"in a string {q.char}...{q.char}", kind := some "str"
      rules := [([q.char], .drop .strEnd), (['\\'], .drop (.esc q)),
        (['\n', '\r'], .fail "a line break in a string")]
      dflt := .keep (.str q), atEnd := strError }
  | .strEnd =>
    { name := "after a string", kind := some "str", hole := false
      dflt := .close (.start .operand) }
  | .esc q =>
    { name := "after \\ in a string", kind := some "str", hole := false
      rules := [('b', '\x08'), ('f', '\x0c'), ('n', '\n'), ('r', '\r'), ('t', '\t'), ('v', '\x0b')].map
          (fun (e, d) => ([e], .go [] (.lit [d]) (.str q))) ++
        [(['x'], .drop (.hex2 q 0)), (['u'], .drop (.hex q 0)),
         (digitChars, .fail "an escape \\0 to \\9"),
         (['\n', '\r'] ++ lineSeps, .fail "a line continuation")]
      -- Any other character stands for itself.
      dflt := .keep (.str q), atEnd := strError }
  | .hex2 q i =>
    { name := s!"in a \\x escape, {i} digits read", kind := some "str", hole := false
      rules := [(hexDigits, if i = 0 then .go [] (.buffer 8) (.hex2 q 1)
        else .go [] (.flushWith 0) (.str q))]
      dflt := .fail "invalid \\x escape", atEnd := strError }
  | .hex q i =>
    { name := s!"in a \\u escape, {i} digits read", kind := some "str", hole := false
      rules := (if i = 0 then [(['d', 'D'], .go [] (.buffer 8) (.hexD q))] else []) ++
        [(hexDigits,
          if i < 3 then .go [] (.buffer 8) (.hex q (i + 1)) else .go [] .flushU (.str q))]
      dflt := .fail "invalid \\u escape, or \\u{...}", atEnd := strError }
  | .hexD q =>
    { name := "in a \\u escape, after d", kind := some "str", hole := false
      rules := [("01234567".toList, .go [] (.buffer 8) (.hex q 2)),
        ("89abAB".toList, .go [] (.buffer 8) (.hi q 2)),
        ("cdefCDEF".toList, .fail "a low surrogate without a high one")]
      dflt := .fail "invalid \\u escape", atEnd := strError }
  | .hi q i =>
    { name := s!"in a high surrogate, {i} digits read", kind := some "str", hole := false
      rules := [(hexDigits, .go [] (.buffer 8) (if i < 3 then .hi q (i + 1) else .hiEnd q))]
      dflt := .fail "invalid \\u escape", atEnd := strError }
  | .hiEnd q =>
    { name := "after a high surrogate", kind := some "str", hole := false
      rules := [(['\\'], .drop (.hiU q))]
      dflt := .fail "a high surrogate without a low one", atEnd := strError }
  | .hiU q =>
    { name := "after a high surrogate and \\", kind := some "str", hole := false
      rules := [(['u'], .drop (.lo q 0))]
      dflt := .fail "a high surrogate without a low one", atEnd := strError }
  | .lo q i =>
    { name := s!"in a low surrogate, {i} digits read", kind := some "str", hole := false
      rules := [((match i with
          | 0 => ['d', 'D']
          | 1 => "cdefCDEF".toList
          | _ => hexDigits),
        if i < 3 then .go [] (.buffer 8) (.lo q (i + 1)) else .go [] .flushU2 (.str q))]
      dflt := .fail "a high surrogate without a low one", atEnd := strError }
  | .bad =>
    { name := "after a character outside ASCII", hole := false
      rules := [(ascii, .fail "a character outside ASCII, outside strings and comments")]
      dflt := .keep .bad
      atEnd := .fail "a character outside ASCII, outside strings and comments" }
where
  tokComment : Tok := ⟨"comment", []⟩

/-- `script`, with the state table still to be built. -/
def scriptBuilt : Desc :=
  { build "JavaScript" all (.start .operand) state with
    attacks := ["\";alert(1);//", "';alert(1);//", "\\\";alert(1);//", "\\';alert(1);//",
      "1;alert(1)", "alert(1)", "\\", "\n", "-5", "1e5", "a"]
    sample := "a"
    markers := ["op", "id", "comment"]
    code := ["id"]
    decoders := [decodeX] }

set_option maxRecDepth 100000 in
/-- The text of a `<script>` element or an event handler; the state table as a literal. -/
@[implemented_by scriptBuilt]
def script : Desc :=
  { scriptBuilt with states := states_of% scriptBuilt, init := init_of% scriptBuilt }

end Nonject.Fmt.Blocks.JavaScript
