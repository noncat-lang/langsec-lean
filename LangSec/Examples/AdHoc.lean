import LangSec.Fmt.Blocks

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
-/

namespace LangSec.Examples.AdHoc

open LangSec.Core LangSec.Encoder LangSec.Fmt LangSec.Fmt.Blocks LangSec.Fmt.Desc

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

end LangSec.Examples.AdHoc
