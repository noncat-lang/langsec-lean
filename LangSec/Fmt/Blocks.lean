import LangSec.Fmt.Desc
import LangSec.Fmt.Spec

/-!
# Building blocks: consumers of ad hoc formats

Each block is the lexer of a real consumer, written as a `Desc`: what the consumer's
code hands on to the program that uses the result. The names say the runtime and the
function. Each block's behaviour is compared with the real function in CI
(`scripts/test-blocks.sh`), on the cases `lake exe block-cases` writes.

The token kinds are what the consumer distinguishes: `field`, `line`, `eor` (end of
a record), and so on. The content of a token is what the consumer returns for it,
decoded.

Encoders of the same runtimes are guards (`Fmt.Guard`), next to their consumers.
-/

namespace LangSec.Fmt.Blocks

open LangSec.Core LangSec.Encoder LangSec.Fmt.Desc

private def eor : Tok := ⟨"eor", []⟩

/-! ## Separators of several characters

`split(sep)` in Python and Java finds the separators from left to right, without
overlaps. The blocks follow how much of `sep` the end of the field so far matches (as
in Knuth–Morris–Pratt): the characters go into the field as they come, and a complete
separator ends it. A field's content is then the field, followed by `sep` without its
last character; `normalize` takes that off again, so it shows what `split` returns. -/

/-- The length of the longest proper prefix of `sep` that ends `t`. -/
def sepOverlap (sep t : List Char) : Nat :=
  ((List.range (t.length + 1)).reverse.find? fun k =>
    k < sep.length && t.drop (t.length - k) == sep.take k).getD 0

/-- After `j` characters of `sep`, the character `c`: `none` if it completes the
separator, else how many characters of `sep` the field then ends with. -/
def sepNext (sep : List Char) (j : Nat) (c : Char) : Option Nat :=
  if j + 1 = sep.length ∧ sep[j]? = some c then none
  else some (sepOverlap sep (sep.take j ++ [c]))

/-- `star`, without the trivial cases. -/
private def mkStar : Regex → Regex
  | .empty | .eps => .eps
  | r => .star r

/-- The texts that do not contain `sep` (non-empty): the separator automaton with the
complete separator as the only rejecting step, turned into an expression by
eliminating its states. A validator for fields that may hold parts of the separator,
but not all of it (`assert ", " not in name`). -/
def avoiding (sep : String) : Regex := Id.run do
  let s := sep.toList
  let n := s.length
  let others : Regex := .cls (.noneOf s.eraseDups)
  -- `R[i][j]`: the steps from state `i` to `j`; state `n` is the end.
  let mut R : Array (Array Regex) := Array.replicate (n + 1) (Array.replicate (n + 1) .empty)
  for i in [0:n] do
    for c in s.eraseDups do
      if let some j := sepNext s i c then
        R := R.modify i (·.modify j (Regex.mkAlt · (.chr c)))
    R := R.modify i (·.modify 0 (Regex.mkAlt · others))
    R := R.modify i (·.set! n .eps)
  -- Eliminate the states `n - 1` down to `1`.
  for k' in [0:n - 1] do
    let k := n - 1 - k'
    let loop := mkStar R[k]![k]!
    let keep := (List.range k) ++ [n]
    for i in keep do
      for j in keep do
        R := R.modify i (·.set! j
          (Regex.mkAlt R[i]![j]! (Regex.mkSeq R[i]![k]! (Regex.mkSeq loop R[k]![j]!))))
  return Regex.mkSeq (mkStar R[0]![0]!) R[0]![n]!

/-- The non-empty texts `r` matches. -/
def nonEmptyOf (r : Regex) : Regex :=
  let cs := r.mentioned.eraseDups
  let others := match Core.Context.fresh cs with
    | some y => Regex.mkSeq (.cls (.noneOf cs)) (r.deriv y)
    | none => .empty
  (cs.map fun c => Regex.mkSeq (.chr c) (r.deriv c)).foldr Regex.mkAlt others

/-- The value does not contain `sep`. -/
def without (sep : String) : Guard := .regex (avoiding sep)

/-- The value is not empty and does not contain `sep`. -/
def withoutNonEmpty (sep : String) : Guard := .regex (nonEmptyOf (avoiding sep))

/-- Takes the start of the separator (`k` characters) off every field but the last. -/
def stripSep (k : Nat) (ts : List Tok) : List Tok :=
  if k = 0 then ts else
  ts.zipIdx.map fun (t, i) =>
    if i + 1 < ts.length then { t with text := t.text.take (t.text.length - k) } else t

namespace Coreutils

/-- Newline-terminated lines, as `wc -l` counts them and `while IFS= read -r line`
reads them. Text after the last newline is not a line for `wc -l`: the input must end
with a newline, or the last line is dropped. -/
def lines : Desc where
  name := "coreutils lines (wc -l)"
  states := #[
    { name := "line start", kind := some "line", rules := [(['\n'], .close 2)],
      dflt := .go [] .keep 1, atEnd := .drop [] },
    { name := "line", kind := some "line", rules := [(['\n'], .close 2)],
      dflt := .go [] .keep 1, atEnd := .drop [] },
    { name := "newline", rules := [(['\n'], .go [] .drop 0)],
      dflt := .fail "internal", hole := false } ]
  attacks := ["a\nb", "\n"]
  markers := []

/-- NUL-terminated records: `find -print0`, `xargs -0`, `sort -z`. -/
def nulRecords : Desc where
  name := "coreutils NUL-terminated records"
  states := #[
    { name := "record start", kind := some "record", rules := [(['\x00'], .close 2)],
      dflt := .go [] .keep 1, atEnd := .drop [] },
    { name := "record", kind := some "record", rules := [(['\x00'], .close 2)],
      dflt := .go [] .keep 1, atEnd := .drop [] },
    { name := "NUL", rules := [(['\x00'], .go [] .drop 0)],
      dflt := .fail "internal", hole := false } ]

/-- Octal escape `\ooo` of a character below 256. -/
def octal (c : Char) : List Char :=
  let n := c.toNat
  ['\\', Char.ofNat (48 + n / 64), Char.ofNat (48 + n / 8 % 8), Char.ofNat (48 + n % 8)]

/-- `ls -b` (`--escape`, GNU coreutils): C-style escapes for control characters, the
backslash and the space. Printable characters are written as themselves. -/
def lsEscape : Table where
  entries :=
    [('\\', "\\\\".toList), (' ', "\\ ".toList), ('\n', "\\n".toList), ('\t', "\\t".toList),
     ('\r', "\\r".toList), ('\x0b', "\\v".toList), ('\x0c', "\\f".toList),
     ('\x07', "\\a".toList), ('\x08', "\\b".toList)] ++
    (((List.range 32).map Char.ofNat).filter
      (fun c => !['\n', '\t', '\r', '\x0b', '\x0c', '\x07', '\x08'].contains c)).map
      (fun c => (c, octal c)) ++ [('\x7f', octal '\x7f')]
  subst := []

/-- `ls -b` seen by a consumer that does not decode the escapes (`wc -l`): the content
is the escaped name. -/
def lsB : Guard := .branches [{ codec := .comp (.table lsEscape) ⟨[], []⟩ }]

end Coreutils

namespace Py

/-- The characters `str.isspace()` accepts (Python 3), which `str.split()` splits on. -/
def spaceChars : List Char :=
  ['\t', '\n', '\x0b', '\x0c', '\r', '\x1c', '\x1d', '\x1e', '\x1f', ' ', '\x85', '\xa0',
   '\u1680', '\u2000', '\u2001', '\u2002', '\u2003', '\u2004', '\u2005', '\u2006',
   '\u2007', '\u2008', '\u2009', '\u200a', '\u2028', '\u2029', '\u202f', '\u205f',
   '\u3000']

/-- The line boundaries of `str.splitlines()`. -/
def lineBreaks : List Char :=
  ['\n', '\x0b', '\x0c', '\r', '\x1c', '\x1d', '\x1e', '\x85', '\u2028', '\u2029']

/-- `text.split(sep)` with a one-character separator: every separator ends a field,
empty fields count, and `"".split(sep)` is `[""]`. -/
def split (sep : Char) : Desc where
  name := s!"python str.split({repr sep})"
  states := #[
    { name := "field", kind := some "field", rules := [([sep], .close 1)],
      dflt := .go [] .keep 0 },
    { name := "separator", rules := [([sep], .go [] .drop 0)],
      dflt := .fail "internal", hole := false } ]

/-- `text.split(sep)` with a separator of one or more characters (`", "`): like
`split`; a field's token holds the start of the separator after it, which
`normalize` takes off. -/
def splitOn (sep : String) : Desc :=
  let s := sep.toList
  let n := s.length
  { name := s!"python str.split({repr sep})"
    states := ((List.range n).map (fun j =>
      ({ name := if j = 0 then "field" else s!"field, ending with {j} characters of the separator",
         kind := some "field",
         rules := s.eraseDups.map fun c =>
           ([c], match sepNext s j c with
             | none => .close n
             | some j' => .go [] .keep j'),
         dflt := .go [] .keep 0 } : StateD)) ++
      [({ name := "separator", rules := [(s.getLast?.toList, .go [] .drop 0)],
          dflt := .fail "internal", hole := false } : StateD)]).toArray
    attacks := [sep, "a" ++ sep ++ "b"]
    normalize := stripSep (n - 1) }

/-- `text.split()`: runs of whitespace separate fields; leading and trailing
whitespace give no field. -/
def splitWs : Desc where
  name := "python str.split()"
  states := #[
    { name := "between", kind := some "field", rules := [(spaceChars, .go [] .drop 0)],
      dflt := .go [] .keep 1, atEnd := .drop [] },
    { name := "field", kind := some "field", rules := [(spaceChars, .close 0)],
      dflt := .go [] .keep 1 } ]

/-- `text.splitlines()`: a final line break gives no empty line; `\r\n` is one break. -/
def splitlines : Desc where
  name := "python str.splitlines()"
  states := #[
    { name := "line start", kind := some "line", rules := [(lineBreaks, .close 2)],
      dflt := .go [] .keep 1, atEnd := .drop [] },
    { name := "line", kind := some "line", rules := [(lineBreaks, .close 2)],
      dflt := .go [] .keep 1 },
    { name := "break", rules := [(['\r'], .go [] .drop 3), (lineBreaks, .go [] .drop 0)],
      dflt := .fail "internal", hole := false },
    { name := "line start after CR", kind := some "line",
      rules := [(['\n'], .go [] .drop 0), (lineBreaks, .close 2)],
      dflt := .go [] .keep 1, atEnd := .drop [] } ]

/-- `csv.reader(f)` with the default dialect (`excel`) on a file opened with
`newline=''`: fields separated by `,`, records ended by `\n`, `\r\n` or `\r`; a field
that starts with `"` is quoted, `""` inside it is `"`. An empty line is a record with
no fields. The end of the input inside quotes is rejected (Python accepts it unless
`strict`; rejecting is the safe side). Tokens: `field`, and `eor` after each record. -/
def csvReader : Desc where
  name := "python csv.reader (excel)"
  states := #[
    -- 0
    { name := "record start", kind := some "field",
      rules := [([','], .close 6), (['\n'], .go [eor] .drop 0), (['\r'], .go [eor] .drop 5),
        (['"'], .go [] .drop 3)],
      dflt := .go [] .keep 2, atEnd := .drop [] },
    -- 1
    { name := "field start", kind := some "field",
      rules := [([',', '\n', '\r'], .close 6), (['"'], .go [] .drop 3)],
      dflt := .go [] .keep 2, atEnd := .close [eor] },
    -- 2
    { name := "unquoted field", kind := some "field",
      rules := [([',', '\n', '\r'], .close 6)],
      dflt := .go [] .keep 2, atEnd := .close [eor] },
    -- 3
    { name := "quoted field", kind := some "field", rules := [(['"'], .go [] .drop 4)],
      dflt := .go [] .keep 3, atEnd := .fail "unexpected end of data" },
    -- 4
    { name := "quote in quoted field", kind := some "field",
      rules := [(['"'], .go [] .keep 3), ([',', '\n', '\r'], .close 6)],
      dflt := .go [] .keep 2, atEnd := .close [eor] },
    -- 5
    { name := "record start after CR", kind := some "field",
      rules := [(['\n'], .go [] .drop 0), ([','], .close 6), (['\r'], .go [eor] .drop 5),
        (['"'], .go [] .drop 3)],
      dflt := .go [] .keep 2, atEnd := .drop [] },
    -- 6
    { name := "after field",
      rules := [([','], .go [] .drop 1), (['\n'], .go [eor] .drop 0),
        (['\r'], .go [eor] .drop 5)],
      dflt := .fail "internal", atEnd := .close [eor], hole := false } ]
  valid c := c != '\x00'
  attacks := ["a,b", "\"", "a\"b", "\r\n"]

/-- `csv.writer(f).writerow(...)` (default dialect, `QUOTE_MINIMAL`), one field: quoted
if it contains `,`, `"`, `\r` or `\n`, with `"` doubled. Not modelled: a row of one
empty field, which the writer writes as `""`. -/
def csvField : Guard := .branches [
  { cond := .star (.cls (.noneOf [',', '"', '\r', '\n'])) },
  { pre := ['"'], codec := .table ⟨[('"', ['"', '"'])], []⟩, post := ['"'] } ]

/-- The only field of a row: `csv.writer` writes an empty one as `""`. -/
def csvOnlyField : Guard := .branches [
  { cond := .plus (.cls (.noneOf [',', '"', '\r', '\n'])) },
  { pre := ['"'], codec := .table ⟨[('"', ['"', '"'])], []⟩, post := ['"'] } ]

/-- `shlex.quote(s)`. -/
def shlexQuote : Guard :=
  let safe := "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789@%+=:,./-_".toList
  .branches [
    { cond := .plus (.cls (.oneOf safe)) },
    { cond := .eps, pre := "''".toList },
    { pre := ['\''], codec := .table ⟨[('\'', "'\"'\"'".toList)], []⟩, post := ['\''] } ]

end Py

namespace Java

/-- Java's `split` result from the tokens: trailing empty fields are dropped, unless
the input has no separator at all (then the result is the input). -/
def splitResult (ts : List Tok) : List Tok :=
  let rel := fun (t : Tok) => (⟨"field", t.text⟩ : Tok)
  if ts.length ≤ 1 then ts.map rel
  else ((ts.reverse.dropWhile (·.kind == "empty")).reverse).map rel

/-- `text.split(sep)` for a separator `sep` that is not a regular-expression
metacharacter (or `Pattern.quote(sep)`): like Python's, but trailing empty fields are
dropped. Empty fields are tokens of kind `empty`, so that whether a field is empty is
visible in the tokens. -/
def split (sep : Char) : Desc where
  name := s!"java String.split({repr sep})"
  states := #[
    { name := "field start", kind := some "empty", rules := [([sep], .close 2)],
      dflt := .go [] .keep 1 },
    { name := "field", kind := some "field", rules := [([sep], .close 2)],
      dflt := .go [] .keep 1 },
    { name := "separator", rules := [([sep], .go [] .drop 0)],
      dflt := .fail "internal", hole := false } ]
  normalize := splitResult

/-- `text.split(sep)` with a separator of two or more characters that holds no
regular-expression metacharacter (or `Pattern.quote(sep)`): like `split`. The state
says whether the field has content beyond the start of a separator, and how much of
the separator its end matches. A field that is empty when the separator completes is
a token of kind `empty`. -/
def splitOn (sep : String) : Desc :=
  let s := sep.toList
  let n := s.length
  let idx (started : Bool) (j : Nat) : Nat := (if started then n else 0) + j
  let st (started : Bool) (j : Nat) : StateD :=
    { name := (if started then "field" else "field start") ++
        (if j = 0 then "" else s!", ending with {j} characters of the separator"),
      -- Only the start of a separator so far: if the input ends, that is the field.
      kind := some (if started || j > 0 then "field" else "empty"),
      rules := s.eraseDups.map fun c =>
        ([c], match sepNext s j c with
          | none => if started then .close (2 * n) else .emit (some "empty") [] (2 * n)
          | some j' => .go [] .keep (idx (started || decide (j' < j + 1)) j')),
      dflt := .go [] .keep (idx true 0) }
  { name := s!"java String.split({repr sep})"
    states := ((List.range n).map (st false) ++ (List.range n).map (st true) ++
      [({ name := "separator", rules := [(s.getLast?.toList, .go [] .drop 0)],
          dflt := .fail "internal", hole := false } : StateD)]).toArray
    attacks := [sep, "a" ++ sep ++ "b", "a" ++ sep]
    normalize := fun ts => splitResult (stripSep (n - 1) ts) }

end Java

end LangSec.Fmt.Blocks
