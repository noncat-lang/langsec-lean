import LangSec.Fmt.Blocks.Json
import LangSec.Fmt.Blocks.Sql
import LangSec.Fmt.Blocks.Encoders

/-!
# Tests: `\u` escapes of characters outside ASCII (`json.dumps` with `ensure_ascii=True`)
-/

namespace LangSecTest.Fmt.UEscape

open LangSec LangSec.Core LangSec.Fmt LangSec.Fmt.Blocks LangSec.Fmt.Desc

def toks (D : Desc) (s : String) : Option (List (String × String)) :=
  match D.lex s with
  | .ok ts => some (ts.map fun t => (t.kind, String.ofList t.text))
  | .error _ => none

/-! ## The JSON block reads escapes, surrogate pairs included -/

#guard toks Json.document "\"\\u00e9\\u20AC\"" == some [("str", "é€")]
#guard toks Json.document "\"\\ud83d\\ude00\"" == some [("str", "😀")]
#guard toks Json.document "\"\\uD83D\\uDE00x\"" == some [("str", "😀x")]
#guard toks Json.document "\"\\udbff\\udfff\"" == some [("str", String.ofList [Char.ofNat 0x10ffff])]
#guard toks Json.document "\"\\ud7ff\\ue000\"" == some [("str", "\ud7ff\ue000")]
-- Lone surrogates: rejected (fail closed).
#guard toks Json.document "\"\\ud800\"" == none
#guard toks Json.document "\"\\udc00\"" == none
#guard toks Json.document "\"\\ud800\\u0041\"" == none
#guard toks Json.document "\"\\ud800x\"" == none

/-! ## The escapes `json.dumps` writes -/

#guard uEscape 'é' == "\\u00e9".toList
#guard uEscape '€' == "\\u20ac".toList
#guard uEscape '😀' == "\\ud83d\\ude00".toList
#guard uEscape (Char.ofNat 0x10ffff) == "\\udbff\\udfff".toList
#guard Json.pyDumpsAscii.encode "a\"é😀\x7f\n".toList == "\"a\\\"\\u00e9\\ud83d\\ude00\\u007f\\n\"".toList
#guard Json.pyDumpsAscii.read "a\"é😀".toList == "a\"é😀".toList
-- The states of a string read every such escape back (`Desc.uescOk`).
#guard Json.document.format.C.uesc .u (Json.documentBuilt.init, []) == none

/-! ## Verdicts -/

def site (parts : List Part) : SiteSpec :=
  { name := "test", fmt := Json.document.format, parts := parts }

#guard (site ["{\"name\": ", .hole Json.pyDumpsAscii, "}"]).verdict.status == "proved"
#guard (site ["[\"", .hole Json.escapeInStringAscii, "\"]"]).verdict.status == "proved"
#guard (site ["{\"", .hole Json.escapeInStringAscii, "\": 1}"]).verdict.status == "proved"
-- Without the quotes, the value is not a string.
#guard (site ["[", .hole Json.escapeInStringAscii, "]"]).verdict.status != "proved"

-- A consumer that does not decode `\u` escapes (SQL) reads the escape as text: the
-- value is not read back as itself.
def sqlSite : SiteSpec :=
  { name := "test", fmt := Sql.postgres.format,
    parts := ["SELECT '", .hole (.branches [{ codec := .uescape Encoder.quoteDoubling }]), "'"] }

#guard sqlSite.verdict.status == "not-proved"

-- Values limited to printable ASCII never reach the escapes: proved there too.
def printable : List Char := (List.range 95).map fun i => Char.ofNat (32 + i)

def asciiBranch : Branch where
  cond := Regex.star (.cls (.oneOf printable))
  codec := .uescape Encoder.quoteDoubling

def sqlAscii : SiteSpec :=
  { name := "test", fmt := Sql.postgres.format,
    parts := ["SELECT '", .hole (.branches [asciiBranch]), "'"] }

#guard sqlAscii.verdict.status == "proved"

end LangSecTest.Fmt.UEscape
