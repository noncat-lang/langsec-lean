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

end Java

end LangSec.Fmt.Blocks
