import Nonject

/-!
# Sites for `scripts/test-difftest.sh`, and the inputs and texts of `lake exe difftest`

The adapters are in `tests/difftest/`.
-/

namespace NonjectTest.DiffTest

open Nonject Nonject.Core Nonject.Fmt Nonject.Encoder

/-- A wrong model of Spring's `SseUtils.appendFieldValue("data", v, out)`: the code
writes one break for `\r\n`, a table writes one for each character. Only values with
`\r\n` show the difference. -/
def sseData : SiteSpec where
  name := "data lines of a server-sent event, one break per character"
  fmt := Blocks.Coreutils.lines.format
  parts := ["data: ", .hole (.table { entries := [('\n', "\ndata: ".toList), ('\r', "\ndata: ".toList)] }), "\n"]

/-- A function name in SQL as Django checks it, `re.fullmatch(r"[\w\-_()]+", v)`, with
every character outside ASCII in place of the Unicode letters and digits of `\w`: the
model accepts more than the code. -/
def wordSuperset : Guard :=
  let word := "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_-()".toList
  .regex (.plus (.cls (.noneOf (asciiChars.filter fun c => !word.contains c))))

/-- `s.replace("\\", "\\\\").replace("'", "\\'")`. -/
def backslashes : Guard := .table (.ofStrings [('\\', "\\\\"), ('\'', "\\'")])

def extract : SiteSpec where
  name := "EXTRACT with a checked lookup"
  fmt := Blocks.Sql.mysql.format
  parts := ["SELECT EXTRACT(", .hole wordSuperset, " FROM `created`) FROM `events` WHERE `name` = '",
    .hole backslashes, "'"]

/-- The same with only a part of the query: each guard is right, the text is not. -/
def extractPart : SiteSpec where
  name := "EXTRACT, only the call"
  fmt := Blocks.Sql.mysql.format
  parts := ["EXTRACT(", .hole wordSuperset, " FROM `created`) = '", .hole backslashes, "'"]

/-- A URL nested in HTML, and a hole after it: the holes of the whole site are the query's
value and the link's text. -/
def searchLink : SiteSpec where
  name := "search link with a title"
  fmt := Blocks.Html.document.format
  parts := ["<a href=\"",
    .nest Blocks.Url.ref.format ["/search?lang=en&q=", .hole Blocks.Url.pyQuotePlus]
      Blocks.Html.pyHtmlEscape,
    "\">", .hole Blocks.Html.pyHtmlEscape, "</a>"]

/-- A guard no value passes: a comparison that never compares a text must fail. -/
def nothing : SiteSpec where
  name := "a guard that rejects every value"
  fmt := Blocks.Sql.mysql.format
  parts := ["SELECT ", .hole (.regex .empty), .hole .raw]

/-- A repetition: not supported for a whole site. -/
def lines : SiteSpec where
  name := "one name per line"
  fmt := Blocks.Coreutils.lines.format
  parts := [.terminated "\n" [.hole Blocks.Coreutils.lsB]]

/-! ## The inputs and the texts -/

open Nonject.DiffTest

def text (s : SiteSpec) (vs : List String) : Answer := siteAnswer s.parts (vs.map String.toList)

-- The order of the holes, constant text, encoders; a rejected value.
#guard text extract ["YEAR", "it's"] ==
  .output "SELECT EXTRACT(YEAR FROM `created`) FROM `events` WHERE `name` = 'it\\'s'".toList
#guard text extract ["YEAR FROM x", "a"] == .accept false
#guard text extract ["YEAR", "it's"] ==
  .output (extract.plainText (.str "YEAR".toList (.str "it's".toList .nil)))
-- A nested site: the inner text, then the outer encoder.
#guard text searchLink ["a&b c", "x<y"] ==
  .output "<a href=\"/search?lang=en&amp;q=a%26b+c\">x&lt;y</a>".toList

#guard ((siteHoles searchLink.fmt searchLink.parts).map List.length) == some 2
#guard ((siteHoles extract.fmt extract.parts).map List.length) == some 2
-- Repetitions are not supported, also inside a nested site.
#guard (siteHoles lines.fmt lines.parts).isNone
#guard (siteHoles sseData.fmt [.nest sseData.fmt [.join "," [.hole .raw]] .raw]).isNone

-- The harmless values pass the guards.
#guard ((siteHoles extract.fmt extract.parts).getD []).all fun h => (h.guard.branchFor h.sample).isSome

-- `\r\n` is always among the inputs of a hole, and pairs of the characters of its table.
#guard (guardInputs .raw 1 1).contains "a\r\nb".toList
#guard (guardInputs Blocks.Sql.quoteDoubling 1 1).contains "a''b".toList

-- Which differences `--superset` allows.
#guard Answer.onlyModel (.accept true) (.accept false)
#guard Answer.onlyModel (.output []) (.accept false)
#guard !Answer.onlyModel (.accept false) (.accept true)
#guard !Answer.onlyModel (.accept false) (.output [])
#guard !Answer.onlyModel (.output []) (.output ['a'])

end NonjectTest.DiffTest
