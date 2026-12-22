import Nonject.Examples.Specs
import Nonject.Examples.ShellSpecs
import Nonject.Examples.HtmlSpecs
import Nonject.Examples.JsonSpecs
import Nonject.Examples.UrlSpecs
import Nonject.Examples.AdHoc

/-!
# Kernel-checked verdicts

`lake exe check` runs the compiled `SiteSpec.verdict`. The theorems here instead have
the Lean kernel evaluate `s.verdict.isProved = true` (`decide +kernel`), and turn it
into the statement (R) with `SiteSpec.sound_of_isProved`. Their proofs rest on the
kernel and Lean's standard axioms alone; `lake exe axiom-audit` checks that.

One proved site per building block, and two ad hoc formats. Each takes from a fraction
of a second to a few seconds.
-/

namespace Nonject.Examples.Kernel

open Nonject.Fmt

set_option maxRecDepth 100000

/-- SQL, PostgreSQL: `'` doubled in a string literal, and a number of digits. -/
theorem userLookupPostgres_sound : userLookupPostgres.Sound :=
  SiteSpec.sound_of_isProved _ (by decide +kernel)

/-- SQL, MySQL: `mysql_real_escape_string` in a string literal, and a number of digits. -/
theorem userLookupMysqlEscaped_sound : userLookupMysqlEscaped.Sound :=
  SiteSpec.sound_of_isProved _ (by decide +kernel)

/-- `sh -c`: `shlex.quote`. -/
theorem convertShlex_sound : convertShlex.Sound :=
  SiteSpec.sound_of_isProved _ (by decide +kernel)

/-- HTML: `html.escape` in text. -/
theorem greeting_sound : greeting.Sound :=
  SiteSpec.sound_of_isProved _ (by decide +kernel)

/-- HTML: `html.escape` in an attribute value and in text. -/
theorem profileLink_sound : profileLink.Sound :=
  SiteSpec.sound_of_isProved _ (by decide +kernel)

/-- JSON: a value written with `json.dumps`. -/
theorem profileDumps_sound : profileDumps.Sound :=
  SiteSpec.sound_of_isProved _ (by decide +kernel)

/-- JSON: `json.dumps` with the default `ensure_ascii=True` (`\u` escapes). -/
theorem profileDumpsAscii_sound : profileDumpsAscii.Sound :=
  SiteSpec.sound_of_isProved _ (by decide +kernel)

/-- URL: `quote(name, safe='')` in a query value of a request URL. -/
theorem apiRequest_sound : apiRequest.Sound :=
  SiteSpec.sound_of_isProved _ (by decide +kernel)

/-- HTML and URL: `quote_plus` in a query value, `html.escape` around the URL. -/
theorem searchLink_sound : searchLink.Sound :=
  SiteSpec.sound_of_isProved _ (by decide +kernel)

/-- Ad hoc: `ls -b | wc -l`. -/
theorem lsWcEscaped_sound : AdHoc.lsWcEscaped.Sound :=
  SiteSpec.sound_of_isProved _ (by decide +kernel)

/-- Ad hoc: `csv.writer` and `csv.reader`, two fields. -/
theorem pyCsvRow_sound : AdHoc.pyCsvRow.Sound :=
  SiteSpec.sound_of_isProved _ (by decide +kernel)

/-- Ad hoc: `", ".join` and `split(", ")`, names without `", "`. -/
theorem pyJoinCommaSpace_sound : AdHoc.pyJoinCommaSpace.Sound :=
  SiteSpec.sound_of_isProved _ (by decide +kernel)

end Nonject.Examples.Kernel
