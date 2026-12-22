import Nonject.Fmt.Blocks

/-!
# Ad hoc formats: the acceptance examples of design version 2

* `ls | wc -l`: `ls` writes one name per line; a name with a newline counts twice.
  `ls -b` escapes the newline.
* `vls`, a small `ls` with groups (`dir:` headers, one name per line, a blank line
  between groups). Bug B1: `:` was not escaped, so a file `a:` printed like the
  header of a directory `a`. The fix escapes it as `\:`.
* CSV written with `",".join(...)` and read with `split(",")` in Python and Java, and
  with the `csv` module.
* Separators of several characters: `", ".join(...)` read with `split(", ")`, and
  `"--"`, a separator that overlaps itself: a value ending in `-` moves the split.
* `Content-Disposition: attachment; filename="..."`: an encoder that drops characters.
* `data` lines of server-sent events: an encoder that replaces `\r\n` as a unit.
-/

namespace Nonject.Examples.AdHoc

open Nonject.Core Nonject.Encoder Nonject.Fmt Nonject.Fmt.Blocks Nonject.Fmt.Desc

/-! ## `ls | wc -l` -/

/-- `ls DIR | wc -l`: one name per line, the names as they are. -/
def lsWcRaw : SiteSpec where
  name := "ls | wc -l"
  fmt := Coreutils.lines.format
  parts := [.terminated "\n" [.hole .raw]]

/-- `ls -b DIR | wc -l`. -/
def lsWcEscaped : SiteSpec where
  name := "ls -b | wc -l"
  fmt := Coreutils.lines.format
  parts := [.terminated "\n" [.hole Coreutils.lsB]]

/-- `find DIR -print0 | xargs -0 ...`. -/
def findPrint0 : SiteSpec where
  name := "find -print0 | xargs -0"
  fmt := Coreutils.nulRecords.format
  parts := [.terminated "\x00" [.hole (.regex (.plus (.cls (.noneOf ['\x00']))))]]

/-! ## `vls` -/

private def hexDigits : List Char := "0123456789abcdef".toList

/-- The strict reader of `vls` output: lines; a line ending in `:` is a header, an
empty line separates groups; `\\`, `\n`, `\t`, `\:` and `\xHH` are escapes. -/
def vlsReader : Desc where
  name := "vls document"
  states := List.toArray <| [
    -- 0
    { name := "line start", kind := some "name",
      rules := [(['\n'], .go [⟨"group", []⟩] .drop 0), (['\\'], .go [] .drop 2),
        ([':'], .go [] .drop 4)],
      dflt := .go [] .keep 1, atEnd := .drop [] },
    -- 1
    { name := "name", kind := some "name",
      rules := [(['\n'], .close 5), (['\\'], .go [] .drop 2), ([':'], .go [] .drop 4)],
      dflt := .go [] .keep 1, atEnd := .fail "no newline at the end" },
    -- 2
    { name := "escape", kind := some "name", hole := false,
      rules := [(['\\'], .go [] (.lit ['\\']) 1), (['n'], .go [] (.lit ['\n']) 1),
        (['t'], .go [] (.lit ['\t']) 1), ([':'], .go [] (.lit [':']) 1),
        (['x'], .go [] .drop 3)],
      dflt := .fail "unknown escape", atEnd := .fail "escape at the end" },
    -- 3
    { name := "hex escape", kind := some "name", hole := false,
      rules := hexDigits.zipIdx.map fun (d, i) => ([d], .go [] .drop (6 + i)),
      dflt := .fail "not a hex digit", atEnd := .fail "escape at the end" },
    -- 4
    { name := "header", kind := some "header", hole := false,
      rules := [(['\n'], .close 5)], dflt := .fail "':' must be escaped",
      atEnd := .fail "no newline at the end" },
    -- 5
    { name := "newline", rules := [(['\n'], .go [] .drop 0)], dflt := .fail "internal",
      hole := false } ] ++
    -- 6 .. 21: the second hex digit
    (hexDigits.zipIdx.map fun (_, i) =>
      { name := "hex escape 2", kind := some "name", hole := false,
        rules := hexDigits.zipIdx.map fun (e, j) =>
          ([e], .go [] (.lit [Char.ofNat (16 * i + j)]) 1),
        dflt := .fail "not a hex digit", atEnd := .fail "escape at the end" })
  valid c := c.toNat < 256
  markers := ["header"]

private def hex2 (c : Char) : List Char :=
  ['\\', 'x', hexDigits.getD (c.toNat / 16) '0', hexDigits.getD (c.toNat % 16) '0']

/-- The escape table of `vls`; `colon`: with the fix for B1. -/
def vlsTable (colon : Bool) : Table where
  entries :=
    [('\\', "\\\\".toList), ('\n', "\\n".toList), ('\t', "\\t".toList)] ++
    (if colon then [(':', "\\:".toList)] else []) ++
    (((List.range 256).map Char.ofNat).filter fun c =>
      (c.toNat < 32 || c.toNat ≥ 127) && !['\n', '\t'].contains c).map fun c => (c, hex2 c)
  subst := []

/-- A name as `vls` writes it: not empty, escaped. -/
def vlsName (colon : Bool) : Guard :=
  .branches [{ cond := .plus .any, codec := .table (vlsTable colon) }]

/-- `vls -R`: per directory a header, then one line per name; groups separated by an
empty line. -/
def vlsSite (colon : Bool) : SiteSpec where
  name := if colon then "vls (fixed)" else "vls (bug B1)"
  fmt := vlsReader.format
  parts := [.join "\n" [.hole (vlsName colon), ":\n", .terminated "\n" [.hole (vlsName colon)]]]

def vlsBuggy : SiteSpec := vlsSite false
def vlsFixed : SiteSpec := vlsSite true

/-! ## CSV -/

/-- `",".join(fields)`, read with `line.split(",")` (Python). -/
def pyJoinRaw : SiteSpec where
  name := "python: ','.join / split(',')"
  fmt := (Py.split ',').format
  parts := [.join "," [.hole .raw]]

private def noComma : Guard := .regex (.star (.cls (.noneOf [','])))
private def noCommaNonEmpty : Guard := .regex (.plus (.cls (.noneOf [','])))

/-- The same, with fields checked for `,`: but `[]` and `[""]` both give `""`. -/
def pyJoinChecked : SiteSpec where
  name := "python: ','.join / split(','), fields without ','"
  fmt := (Py.split ',').format
  parts := [.join "," [.hole noComma]]

/-- The same, for lists that are never empty. -/
def pyJoinCheckedNonEmpty : SiteSpec where
  name := "python: ','.join / split(','), fields without ',', non-empty list"
  fmt := (Py.split ',').format
  parts := [.join "," [.hole noComma] (nonEmpty := true)]

/-- `String.join(",", fields)`, read with `line.split(",")` (Java): an empty last field
is dropped by `split`. -/
def javaJoinChecked : SiteSpec where
  name := "java: String.join / split(','), fields without ','"
  fmt := (Java.split ',').format
  parts := [.join "," [.hole noComma] (nonEmpty := true)]

/-- The same, with non-empty fields. -/
def javaJoinNonEmpty : SiteSpec where
  name := "java: String.join / split(','), non-empty fields"
  fmt := (Java.split ',').format
  parts := [.join "," [.hole noCommaNonEmpty] (nonEmpty := true)]

/-! ## Separators of several characters -/

/-- `", ".join(names)`, read with `split(", ")` (Python). -/
def pyJoinCommaSpaceRaw : SiteSpec where
  name := "python: ', '.join / split(', ')"
  fmt := (Py.splitOn ", ").format
  parts := [.join ", " [.hole .raw] (nonEmpty := true)]

/-- The same, with names checked for `", "` (`,` and ` ` alone are allowed). -/
def pyJoinCommaSpace : SiteSpec where
  name := "python: ', '.join / split(', '), names without ', ', non-empty list"
  fmt := (Py.splitOn ", ").format
  parts := [.join ", " [.hole (without ", ")] (nonEmpty := true)]

/-- `String.join(", ", names)`, read with `split(", ")` (Java), non-empty names. -/
def javaJoinCommaSpace : SiteSpec where
  name := "java: String.join / split(', '), non-empty names without ', '"
  fmt := (Java.splitOn ", ").format
  parts := [.join ", " [.hole (withoutNonEmpty ", ")] (nonEmpty := true)]

/-- `"--".join(parts)`, read with `split("--")`, parts checked for `--`: the separator
overlaps itself, so a part ending in `-` moves the split (`"a-" + "--" + "b"` splits as
`a`, `-b`). -/
def pyJoinDashes : SiteSpec where
  name := "python: '--'.join / split('--'), parts without '--'"
  fmt := (Py.splitOn "--").format
  parts := [.join "--" [.hole (without "--")] (nonEmpty := true)]

/-- `csv.writer(f).writerow([name, email])`, read with `csv.reader`. -/
def pyCsvRow : SiteSpec where
  name := "python: csv.writer / csv.reader, two fields"
  fmt := Py.csvReader.format
  parts := [.hole Py.csvField, ",", .hole Py.csvField, "\r\n"]

/-- Rows of any length: `writer.writerows(...)` of rows with two or more fields. -/
def pyCsvRows : SiteSpec where
  name := "python: csv.writer rows / csv.reader"
  fmt := Py.csvReader.format
  parts := [.terminated "\r\n" [.hole Py.csvField, ",", .join "," [.hole Py.csvField]
    (nonEmpty := true)]]

/-- `csv.writer`, for fields without line breaks. -/
def csvFieldOneLine : Guard := .branches [
  { cond := .star (.cls (.noneOf [',', '"', '\r', '\n'])) },
  { cond := .star (.cls (.noneOf ['\r', '\n'])),
    pre := ['"'], codec := .table ⟨[('"', ['"', '"'])], []⟩, post := ['"'] } ]

/-- An audit log with one CSV record per line, read line by line and then with
`csv.reader`: `csv.writer(log, lineterminator="\n").writerow([user, comment, "login"])`,
after a check that `user` and `comment` hold no line break. Nothing escapes the record
for the line, so the line is safe only because no record holds a line break: the outer
layer sees what the CSV guards can write (`Guard.outRegex`). -/
def csvLog : SiteSpec where
  name := "python: a CSV record as a log line"
  fmt := Coreutils.lines.format
  parts := [.nest Py.csvReader.format
    [.hole csvFieldOneLine, ",", .hole csvFieldOneLine, ",login"] .raw, "\n"]

/-- The same without the check: a quoted field may hold a line break. -/
def csvLogUnchecked : SiteSpec where
  name := "python: a CSV record as a log line, line breaks allowed"
  fmt := Coreutils.lines.format
  parts := [.nest Py.csvReader.format
    [.hole Py.csvField, ",", .hole Py.csvField, ",login"] .raw, "\n"]

/-- A row of one field, with the writer's special case for the empty field. -/
def pyCsvOneField : SiteSpec where
  name := "python: csv.writer / csv.reader, one field"
  fmt := Py.csvReader.format
  parts := [.hole Py.csvOnlyField, "\r\n"]

/-- A row of one field, without the special case: an empty field reads as an empty row. -/
def pyCsvOneFieldBare : SiteSpec where
  name := "python: one field, quoted only when needed"
  fmt := Py.csvReader.format
  parts := [.hole Py.csvField, "\r\n"]

/-! ## Without a visible consumer -/

/-- A report file for a third party: `name + ";" + city`, no reader in the code. The
format is an assumption (fields separated by `;`), stated in the report; the lint hint
says that a value may hold the separator. -/
def reportLine : SiteSpec where
  name := "report line for a third party"
  fmt := (Py.split ';').format
  parts := [.hole .raw, ";", .hole .raw]
  contract := .assumed "fields separated by ';' (no reader in the code)"

/-- The same, without assuming a format: no contract. -/
def reportLineNoContract : SiteSpec where
  name := "report line, no contract"
  fmt := (Py.split ';').format
  parts := [.hole .raw, ";", .hole .raw]
  contract := .none "written for a third party; no reader in the code, no format agreed"

/-! ## `Content-Disposition` -/

private def controls : List Char := (List.range 32).map Char.ofNat ++ ['\x7f']

/-- A `Content-Disposition` header value: the type, then parameters `; name=value`. A value
is a token or a quoted string, where `\c` stands for `c` (RFC 9110, sections 5.6.2 to
5.6.6). Fails closed on control characters and on what the grammar does not allow. -/
def contentDisposition : Desc where
  name := "Content-Disposition"
  states := #[
    -- 0
    { name := "start", kind := some "type", hole := false,
      rules := [(token, .go [] .keep 1)], dflt := .fail "not a token", atEnd := .fail "no type" },
    -- 1
    { name := "type", kind := some "type", hole := false,
      rules := [(token, .go [] .keep 1), ([';'], .close 2)], dflt := .fail "not a token" },
    -- 2
    { name := "semicolon", hole := false,
      rules := [([';'], .go [] .drop 3)], dflt := .fail "internal", atEnd := .fail "internal" },
    -- 3
    { name := "before a name", kind := some "name", hole := false,
      rules := [([' '], .go [] .drop 3), (token, .go [] .keep 4)],
      dflt := .fail "not a token", atEnd := .fail "no parameter" },
    -- 4
    { name := "name", kind := some "name", hole := false,
      rules := [(token, .go [] .keep 4), (['='], .close 5)],
      dflt := .fail "not a token", atEnd := .fail "a parameter without a value" },
    -- 5
    { name := "equals sign", hole := false,
      rules := [(['='], .go [] .drop 6)], dflt := .fail "internal", atEnd := .fail "internal" },
    -- 6
    { name := "before a value", kind := some "value", hole := false,
      rules := [(['"'], .go [] .drop 8), (token, .go [] .keep 7)],
      dflt := .fail "not a token", atEnd := .fail "a parameter without a value" },
    -- 7
    { name := "token value", kind := some "value", hole := false,
      rules := [(token, .go [] .keep 7), ([';'], .close 2)], dflt := .fail "not a token" },
    -- 8
    { name := "quoted string", kind := some "value",
      rules := [(['"'], .close 10), (['\\'], .go [] .drop 9), (controls, .fail "a control character")],
      dflt := .go [] .keep 8, atEnd := .fail "no closing quote" },
    -- 9
    { name := "quoted pair", kind := some "value", hole := false,
      rules := [(controls, .fail "a control character")],
      dflt := .go [] .keep 8, atEnd := .fail "no closing quote" },
    -- 10
    { name := "closing quote", hole := false,
      rules := [(['"'], .go [] .drop 11)], dflt := .fail "internal", atEnd := .fail "internal" },
    -- 11
    { name := "after a quoted string", hole := false,
      rules := [([';'], .go [] .drop 3)], dflt := .fail "text after a quoted string",
      atEnd := .drop [] } ]
where
  token := "!#$%&'*+-.^_`|~0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ".toList

/-- `"attachment; filename=\"" + name + "\""`. -/
def downloadRaw : SiteSpec where
  name := "Content-Disposition, file name as it is"
  fmt := contentDisposition.format
  parts := ["attachment; filename=\"", .hole .raw, "\""]

/-- How Spring's `ContentDisposition` writes a file name: `"` and `\` escaped, control
characters dropped. -/
def dropControls : Table where
  entries := [('"', "\\\"".toList), ('\\', "\\\\".toList)] ++ controls.map (·, [])
  subst := controls.map (·, [])

/-- `ContentDisposition.attachment().filename(name).build().toString()` (Spring): the
file name is read back without its control characters. -/
def downloadDropControls : SiteSpec where
  name := "Content-Disposition, control characters dropped"
  fmt := contentDisposition.format
  parts := ["attachment; filename=\"", .hole (.table dropControls), "\""]

/-! ## Server-sent events -/

/-- A stream of server-sent events as browsers read it (HTML standard, 9.2.6): lines
`event: NAME` and `data: TEXT` (the space may be missing), an empty line ends an event.
The texts of several `data` lines are one text, with line breaks between them. Tokens:
`event` and `data`. Fails closed on `\r` (also a line break), on other fields, on `event`
after `data`, and on an event without `data` or without its empty line. -/
def serverSentEvents : Desc where
  name := "server-sent events"
  states := #[
    -- 0
    { name := "between events", hole := false,
      rules := [(['\n'], .go [] .drop 0), (['d'], .go [] .drop 1), (['e'], .go [] .drop 12)],
      dflt := .fail "not a field", atEnd := .drop [] },
    -- 1 .. 4: the first `data:`
    expect 'a' 2, expect 't' 3, expect 'a' 4,
    expect ':' 5,
    -- 5
    { name := "after data:", kind := some "data", hole := false,
      rules := [([' '], .go [] .drop 6), (['\n'], .go [] .drop 7), (['\r'], .fail "a carriage return")],
      dflt := .go [] .keep 6, atEnd := .fail "no empty line" },
    -- 6
    { name := "data", kind := some "data",
      rules := [(['\n'], .go [] .drop 7), (['\r'], .fail "a carriage return")],
      dflt := .go [] .keep 6, atEnd := .fail "no empty line" },
    -- 7
    { name := "line after data", kind := some "data", hole := false,
      rules := [(['\n'], .close 21), (['d'], .go [] .drop 8)],
      dflt := .fail "not data or an empty line", atEnd := .fail "no empty line" },
    -- 8 .. 11: another `data:` continues the text
    { expect 'a' 9 with kind := some "data" }, { expect 't' 10 with kind := some "data" },
    { expect 'a' 11 with kind := some "data" },
    { expect ':' 5 with kind := some "data", rules := [([':'], .go [] (.lit ['\n']) 5)] },
    -- 12 .. 16: `event:`
    expect 'v' 13, expect 'e' 14, expect 'n' 15, expect 't' 16, expect ':' 17,
    -- 17
    { name := "after event:", kind := some "event", hole := false,
      rules := [([' '], .go [] .drop 18), (['\n'], .close 19), (['\r'], .fail "a carriage return")],
      dflt := .go [] .keep 18, atEnd := .fail "no data" },
    -- 18
    { name := "event name", kind := some "event",
      rules := [(['\n'], .close 19), (['\r'], .fail "a carriage return")],
      dflt := .go [] .keep 18, atEnd := .fail "no data" },
    -- 19
    { name := "end of the event line", hole := false,
      rules := [(['\n'], .go [] .drop 20)], dflt := .fail "internal", atEnd := .fail "internal" },
    -- 20
    expect 'd' 1,
    -- 21
    { name := "empty line", hole := false,
      rules := [(['\n'], .go [] .drop 0)], dflt := .fail "internal", atEnd := .fail "internal" } ]
where
  expect (c : Char) (next : Nat) : StateD :=
    { name := s!"in a field name, before {c}", hole := false,
      rules := [([c], .go [] .drop next)], dflt := .fail "not a field", atEnd := .fail "no data" }

/-- How Spring's `SseUtils.appendFieldValue("data", s, out)` writes line breaks: each as
`\ndata: `. -/
def dataLines : Table where
  entries := [('\n', "\ndata: ".toList), ('\r', "\ndata: ".toList)]
  subst := [('\r', ['\n'])]

/-- `SseEmitter.event().name("message").data(s)` (Spring): `\r\n` is one line break. The
data is read back with `\n` for every line break. -/
def sseData : SiteSpec where
  name := "server-sent event, data lines"
  fmt := serverSentEvents.format
  parts := ["event:message\ndata: ", .hole (.replace [("\r\n", "\n")] (.table dataLines)), "\n\n"]

/-- Only `\n` handled: `\r` is a line break too, for the browser. -/
def sseDataNewlineOnly : SiteSpec where
  name := "server-sent event, only \\n split into data lines"
  fmt := serverSentEvents.format
  parts := ["event:message\ndata: ", .hole (.table (.ofStrings [('\n', "\ndata: ")])), "\n\n"]

end Nonject.Examples.AdHoc
