import Nonject.Fmt.Blocks
import Nonject.Fmt.Blocks.Encoders
import Nonject.Fmt.Blocks.Json
import Nonject.Fmt.Blocks.Url

/-!
# Building blocks: the PHP standard library

PHP's escapers and checks as guards, and its readers of ad hoc formats as blocks. The
names are PHP's. Where the behaviour depends on flags (or, through the default flags, on
the PHP version), the guard is named after the behaviour.

Compared in CI with PHP 8.3 and the latest stable version (`scripts/test-php.sh`,
`scripts/BlockPhp.php`), `mysqli` and `PDO::quote` with a connection to the database.

## Not covered, on purpose

* `htmlspecialchars(..., double_encode: false)`: the value `&lt;` is written as it is and
  read as `<`. The consumer does not get the value back, so (R) is false for it.
* `fputcsv` and `fgetcsv` with the default escape character `\`: `fputcsv(["a\", "b"])`
  writes `"a\",b`, which `fgetcsv` reads as one field. Use `escape: ''`.
* `htmlentities` with `ENT_HTML5`: its table also replaces pairs of characters.
* `preg_split` with a general pattern; character classes are covered.
-/

namespace Nonject.Fmt.Blocks.Php

open Nonject.Core Nonject.Encoder Nonject.Fmt.Desc

/-! ## HTML -/

private def htmlBase : List (Char × String) := [('&', "&amp;"), ('<', "&lt;"), ('>', "&gt;")]

/-- `htmlspecialchars($s)` since PHP 8.1, `htmlspecialchars($s, ENT_QUOTES)` before. Also
Twig's `escape` for HTML and Laravel's `e()`. -/
def htmlspecialchars : Guard :=
  .table (.ofStrings (htmlBase ++ [('"', "&quot;"), ('\'', "&#039;")]))

/-- `htmlspecialchars($s, ENT_COMPAT)`, and `htmlspecialchars($s)` before PHP 8.1: `'`
stays. -/
def htmlspecialcharsCompat : Guard := .table (.ofStrings (htmlBase ++ [('"', "&quot;")]))

/-- `htmlspecialchars($s, ENT_NOQUOTES)`: both quotes stay. -/
def htmlspecialcharsNoquotes : Guard := .table (.ofStrings htmlBase)

/-- `htmlspecialchars($s, ENT_QUOTES | ENT_HTML5)` (also `ENT_XHTML`, `ENT_XML1`): `'` as
`&apos;`. -/
def htmlspecialcharsHtml5 : Guard :=
  .table (.ofStrings (htmlBase ++ [('"', "&quot;"), ('\'', "&apos;")]))

/-- `htmlentities($s)` since PHP 8.1, `htmlentities($s, ENT_QUOTES)` before: the named
references of HTML 4.01, the same as Spring's, but `'` as `&#039;`. `&lang;` and `&rang;`
read back as U+27E8 and U+27E9. -/
def htmlentities : Guard :=
  let t := Nonject.Html.springHtmlEscape
  .table { t with entries := t.entries.map fun (c, w) => (c, if c = '\'' then "&#039;".toList else w) }

/-- What `strip_tags($s)` can return: no NUL, and after `<` a blank. It is no escaper:
the hole's value is the text after `strip_tags`. Quotes and `&` stay. -/
def stripTagsOutput : Guard :=
  .regex (.star (.alt (.cls (.noneOf ['<', '\x00']))
    (.seq (.chr '<') (.cls (.oneOf [' ', '\t', '\n', '\x0b', '\x0c', '\r'])))))

/-! ## SQL -/

private def addslashesTable : Table :=
  .ofStrings [('\'', "\\'"), ('"', "\\\""), ('\\', "\\\\"), ('\x00', "\\0")]

/-- `addslashes($s)`. -/
def addslashes : Guard := .table addslashesTable

/-- `$mysqli->real_escape_string($s)`, `mysqli_real_escape_string($db, $s)`. -/
def mysqliRealEscapeString : Guard := .table mysqlRealEscapeString

/-- `$pdo->quote($s)` with the MySQL driver, quotes included. -/
def pdoQuoteMysql : Guard :=
  .branches [{ pre := ['\''], codec := .table mysqlRealEscapeString, post := ['\''] }]

private def noNul : Regex := .star (.cls (.noneOf ['\x00']))

/-- `$pdo->quote($s)` with the PostgreSQL or the SQLite driver, quotes included. Both cut
the value off at a NUL; such values are left out. -/
def pdoQuote : Guard :=
  .branches [{ cond := noNul, pre := ['\''], codec := .table quoteDoubling, post := ['\''] }]

/-- `SQLite3::escapeString($s)` and `pg_escape_string($db, $s)`, inside `'...'`; values
with a NUL, where they cut off, are left out. -/
def sqliteEscapeString : Guard := .branches [{ cond := noNul, codec := .table quoteDoubling }]

/-- `(int)$x`, `intval($x)`: the hole's value is the integer as text (never `-0`). -/
def int : Guard :=
  .regex (.alt (.chr '0') (.seq (.opt (.chr '-'))
    (.seq (.cls (.oneOf "123456789".toList)) (.star (.cls (.oneOf digitChars))))))

/-- `ctype_digit($s)` for a string. -/
def ctypeDigit : Guard := Sql.digits

/-! ## Shell -/

/-- `escapeshellarg($s)` (Unix); it throws for a value with a NUL.

Since PHP 8.3.38 (December 2026, CVE-2026-128988) it writes one thing more, which this
guard leaves out: `''` between a character outside ASCII and a digit, if a quote or the end
of the value follows the digit (`'é''5'` for `é5`). In the shell this means nothing
(`Sh.run_quotes`). An adapter takes it out again with
`preg_replace('/(?<=[\x80-\xff])\'\'(?=[0-9])/', '', escapeshellarg($s))`; without it this
guard and `difftest` disagree on such values.

In the locale `C` (after `setlocale(LC_CTYPE, 'C')`) it also drops all bytes outside
ASCII. -/
def escapeshellarg : Guard :=
  .branches [{ cond := noNul, pre := ['\''], codec := .table Nonject.Shell.sqEscape, post := ['\''] }]

/-- `escapeshellcmd($s)` for a value without quotes: a backslash before each special
character. It is meant for a whole command line and never keeps a value in one argument
(a blank stays). Since PHP 8.3.38 it also writes `''` between a character outside ASCII and
a digit or a special character; as for `escapeshellarg`, this guard leaves that out. Values
with quotes are left out: PHP leaves quotes alone in pairs. This guard is there to show the
finding. -/
def escapeshellcmdUnquoted : Guard :=
  .branches [
    { cond := .star (.cls (.noneOf ['"', '\'', '\x00'])),
      codec := .table (.ofStrings ("#&;`|*?~<>^()[]{}$\\\n".toList.map fun c =>
        (c, String.ofList ['\\', c]))) }]

/-! ## JSON -/

/-- The flags of `json_encode` that change how a string is written. -/
structure JsonFlags where
  unescapedUnicode : Bool := false
  unescapedSlashes : Bool := false
  hexTag : Bool := false
  hexAmp : Bool := false
  hexApos : Bool := false
  hexQuot : Bool := false

/-- The escapes of `json_encode` for the characters a table can list. -/
def JsonFlags.table (f : JsonFlags) : Table where
  entries :=
    (if f.hexQuot then [('"', "\\u0022".toList)] else []) ++
    (if f.unescapedSlashes then [] else [('/', "\\/".toList)]) ++
    (if f.hexTag then [('<', "\\u003C".toList), ('>', "\\u003E".toList)] else []) ++
    (if f.hexAmp then [('&', "\\u0026".toList)] else []) ++
    (if f.hexApos then [('\'', "\\u0027".toList)] else []) ++
    (if f.unescapedUnicode then
      [('\u2028', "\\u2028".toList), ('\u2029', "\\u2029".toList)] else []) ++
    Json.escapeTable.entries.filter fun (c, _) => !(f.hexQuot && c == '"')
  subst := []

/-- `json_encode($s, flags)` for a string `$s`, quotes included. -/
def jsonEncode (f : JsonFlags := {}) : Guard :=
  .branches [
    { pre := ['"']
      codec := if f.unescapedUnicode then .table f.table else .uescape f.table
      post := ['"'] }]

/-- `json_encode($n)` for an integer. -/
def jsonEncodeInt : Guard := int

/-! ## URL -/

/-- `urlencode($s)`: everything but `A-Z a-z 0-9 - _ .` as UTF-8 percent escapes, a space
as `+`. `http_build_query` writes each name and value this way. -/
def urlencode : Guard :=
  .branches [{ codec := .pescape (Url.pctTable (Url.alnum ++ "-_.".toList) [(' ', ['+'])]) }]

/-- `rawurlencode($s)`: everything but `A-Z a-z 0-9 - _ . ~` as UTF-8 percent escapes. -/
def rawurlencode : Guard :=
  .branches [{ codec := .pescape (Url.pctTable (Url.alnum ++ "-_.~".toList)) }]

/-! ## CSV -/

/-- The characters `isspace` accepts in the locale `C`; also PCRE's `\s` without `/u`. -/
def spaces : List Char := [' ', '\t', '\n', '\x0b', '\x0c', '\r']

/-- One field of `fputcsv($f, $row, sep, '"', '')` (`escape: ''`): quoted if it contains the
separator, `"`, a line break, a tab or a space. -/
def fputcsv (sep : Char := ',') : Guard := .branches [
  { cond := .star (.cls (.noneOf [sep, '"', '\n', '\r', '\t', ' '])) },
  { pre := ['"'], codec := .table ⟨[('"', ['"', '"'])], []⟩, post := ['"'] } ]

private def tok (kind : String) : Tok := ⟨kind, []⟩

/-- The states of a CSV reader; with `rows`, line breaks outside quotes end a record. -/
private def csvStates (sep : Char) (rows : Bool) : Array StateD :=
  let blanks := spaces.filter fun c => c != sep && c != '\n' && c != '\r'
  let brk (a : Act) : List (List Char × Act) :=
    if rows then [(['\n', '\r'], a)] else [(['\n', '\r'], .fail "a line break outside quotes")]
  let fin : EndAct := .close (if rows then [tok "eor"] else [])
  #[
    -- 0
    { name := if rows then "record start" else "start", kind := some "field",
      rules := [([sep], .close 5)] ++
        (if rows then [(['\n'], .go [tok "null", tok "eor"] .drop 0), (['\r'], .go [] .drop 7)]
          else brk (.close 5)) ++
        [(['"'], .go [] .drop 3), (blanks, .go [] .keep 8)],
      dflt := .go [] .keep 2, atEnd := .drop (if rows then [] else [tok "null"]) },
    -- 1
    { name := "field start", kind := some "field",
      rules := [([sep], .close 5)] ++ brk (.close 5) ++
        [(['"'], .go [] .drop 3), (blanks, .go [] .keep 8)],
      dflt := .go [] .keep 2, atEnd := fin },
    -- 2
    { name := "unquoted field", kind := some "field",
      rules := [([sep], .close 5)] ++ brk (.close 5),
      dflt := .go [] .keep 2, atEnd := fin },
    -- 3
    { name := "quoted field", kind := some "field", rules := [(['"'], .go [] .drop 4)],
      dflt := .go [] .keep 3, atEnd := .fail "end of the input inside quotes" },
    -- 4
    { name := "quote in quoted field", kind := some "field",
      rules := [(['"'], .go [] .keep 3), ([sep], .close 5)] ++ brk (.close 5),
      dflt := .fail "text after the closing quote", atEnd := fin, hole := false },
    -- 5
    { name := "after field",
      rules := [([sep], .go [] .drop 1), (['\n'], .go [tok "eor"] .drop 0),
        (['\r'], .go [] .drop 6)],
      dflt := .fail "internal", hole := false },
    -- 6
    { name := "after CR", rules := [(['\n'], .go [tok "eor"] .drop 0)],
      dflt := .fail "CR without LF", atEnd := .fail "CR without LF", hole := false },
    -- 7
    { name := "CR at the start of a record",
      rules := [(['\n'], .go [tok "null", tok "eor"] .drop 0)],
      dflt := .fail "CR without LF", atEnd := .fail "CR without LF", hole := false },
    -- 8
    { name := "blanks at the start of a field", kind := some "field",
      rules := [([sep], .close 5)] ++ brk (.close 5) ++
        [(['"'], .fail "a blank before a quoted field"), (blanks, .go [] .keep 8)],
      dflt := .go [] .keep 2, atEnd := fin } ]

/-- `fgetcsv($f, null, sep, '"', '')` (`escape: ''`), called until it returns `false`:
records ended by `\n` or `\r\n`, a field that starts with `"` is quoted, `""` inside it is
`"`. An empty line is the record `[null]` (token `null`), the same as a row with one empty
field. Tokens: `field`, `null`, and `eor` after each record.

Fails closed: the end of the input inside quotes (PHP returns the rest), text or a blank
after a closing quote and blanks before an opening one (PHP joins or skips them), and a
`\r` outside quotes that no `\n` follows. -/
def fgetcsv (sep : Char := ',') : Desc where
  name := s!"php fgetcsv({repr sep}, escape '')"
  states := csvStates sep true
  attacks := [s!"a{sep}b", "\"", "a\"b", "\n"]

/-- `str_getcsv($s, sep, '"', '')`: one record. The empty text is `[null]`. Fails closed as
`fgetcsv`, and on a line break outside quotes (PHP keeps it, but drops one at the end). -/
def strGetcsv (sep : Char := ',') : Desc where
  name := s!"php str_getcsv({repr sep}, escape '')"
  states := csvStates sep false
  attacks := [s!"a{sep}b", "\"", "a\"b"]

/-! ## Splitting -/

/-- `explode(sep, $s)`: as Python's `split(sep)`. -/
def explode (sep : String) : Desc :=
  let d : Desc := match sep.toList with
    | [c] => Py.split c
    | _ => Py.splitOn sep
  { d with name := s!"php explode({repr sep})" }

/-- `explode(sep, $s, n)` for `n ≥ 1`: at most `n` fields, the last one is the rest. -/
def explodeLimit (sep : String) (n : Nat) : Desc :=
  let s := sep.toList
  let k := s.length
  -- Part `i` has the states `i * (k + 1) + j` (`j` characters of the separator seen) and
  -- `i * (k + 1) + k` (the separator is complete).
  let field (i j : Nat) : StateD :=
    { name := s!"field {i + 1}, ending with {j} characters of the separator"
      kind := some "field"
      rules := s.eraseDups.map fun c =>
        ([c], match sepNext s j c with
          | none => .close (i * (k + 1) + k)
          | some j' => .go [] .keep (i * (k + 1) + j'))
      dflt := .go [] .keep (i * (k + 1)) }
  let separator (i : Nat) : StateD :=
    { name := "separator"
      rules := [(s.getLast?.toList, .go [] .drop ((i + 1) * (k + 1)))]
      dflt := .fail "internal"
      hole := false }
  let rest : StateD :=
    { name := "the rest", kind := some "field", dflt := .go [] .keep ((n - 1) * (k + 1)) }
  { name := s!"php explode({repr sep}, limit {n})"
    states := ((List.range (n - 1)).flatMap (fun i =>
      (List.range k).map (field i) ++ [separator i]) ++ [rest]).toArray
    attacks := [sep, "a" ++ sep ++ "b"]
    normalize := stripSep (k - 1) }

/-- `preg_split('/[...]/', $s)` for a class of characters; with `many`, `'/[...]+/'`, where a
run of them is one separator. `\s` without the modifier `u` is `spaces`. Empty fields
count, also before a separator at the start and after one at the end. -/
def pregSplitClass (cs : List Char) (many : Bool := false) : Desc where
  name := s!"php preg_split([{repr (String.ofList cs)}]{if many then "+" else ""})"
  states := #[
    { name := "field", kind := some "field", rules := [(cs, .close 1)], dflt := .go [] .keep 0 },
    { name := "separator", rules := [(cs, .go [] .drop (if many then 2 else 0))],
      dflt := .fail "internal", hole := false },
    { name := "after a separator", kind := some "field", rules := [(cs, .go [] .drop 2)],
      dflt := .go [] .keep 0 } ]

/-- `preg_split('/[...]/', $s, -1, PREG_SPLIT_NO_EMPTY)`, with or without `+`: runs of the
characters separate the fields, and there are no empty fields. -/
def pregSplitNoEmpty (cs : List Char) : Desc where
  name := s!"php preg_split([{repr (String.ofList cs)}], no empty)"
  states := #[
    { name := "between", kind := some "field", rules := [(cs, .go [] .drop 0)],
      dflt := .go [] .keep 1, atEnd := .drop [] },
    { name := "field", kind := some "field", rules := [(cs, .close 0)],
      dflt := .go [] .keep 1 } ]

/-- `json_decode($s)`: the JSON block. PHP also rejects what the block does not know: a
nesting deeper than 512, and in objects (not with `associative: true`) names that start
with a NUL. -/
def jsonDecode : Desc := { Json.document with name := "php json_decode" }

end Nonject.Fmt.Blocks.Php
