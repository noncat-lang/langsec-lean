import Nonject.Examples.Specs
import Nonject.Examples.ShellSpecs
import Nonject.Examples.HtmlSpecs
import Nonject.Examples.JsonSpecs
import Nonject.Examples.UrlSpecs
import Nonject.Examples.AdHoc
import Nonject.Examples.PhpSpecs
import Nonject.Examples.JavaScriptSpecs

/-!
# Kernel-checked verdicts

`lake exe check` runs the compiled `SiteSpec.verdict`. The theorems here instead have
the Lean kernel evaluate `s.verdict.isProved = true` (`decide +kernel`), and turn it
into the statement (R) with `SiteSpec.sound_of_isProved`. Their proofs rest on the
kernel and Lean's standard axioms alone; `lake exe axiom-audit` checks that.

One proved site per building block, and two ad hoc formats. Each takes from a fraction
of a second to a few seconds.

Counterexamples as theorems, `¬ s.Sound`, with `SiteSpec.not_sound_of_refutes`: one per
building block, and for a URL nested in HTML the same for the inner site
(`SiteSpec.not_sound_at`). The kernel checks the two value sets of the counterexample,
not the search, which it could not evaluate for the larger blocks in reasonable memory.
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

/-- SQL, PostgreSQL: integers after `=` and in a list, negative ones included. -/
theorem orderByIdInt_sound : orderByIdInt.Sound :=
  SiteSpec.sound_of_isProved _ (by decide +kernel)

/-- SQL, MySQL: the same. -/
theorem orderByIdIntMysql_sound : orderByIdIntMysql.Sound :=
  SiteSpec.sound_of_isProved _ (by decide +kernel)

/-- SQL, SQLite: `'` doubled in a string literal, and an integer. -/
theorem userLookupSqlite_sound : userLookupSqlite.Sound :=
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

/-- URL for a servlet container: `encodeURIComponent` escapes `;`. -/
theorem servletImageComponent_sound : servletImageComponent.Sound :=
  SiteSpec.sound_of_isProved _ (by decide +kernel)

/-- Ad hoc: `ls -b | wc -l`. -/
theorem lsWcEscaped_sound : AdHoc.lsWcEscaped.Sound :=
  SiteSpec.sound_of_isProved _ (by decide +kernel)

/-- Ad hoc: `csv.writer` and `csv.reader`, two fields. -/
theorem pyCsvRow_sound : AdHoc.pyCsvRow.Sound :=
  SiteSpec.sound_of_isProved _ (by decide +kernel)

/-- Ad hoc: a file name in `Content-Disposition`, control characters dropped. -/
theorem downloadDropControls_sound : AdHoc.downloadDropControls.Sound :=
  SiteSpec.sound_of_isProved _ (by decide +kernel)

/-- Ad hoc: a CSV record without line breaks, written as it is into a log line. -/
theorem csvLog_sound : AdHoc.csvLog.Sound :=
  SiteSpec.sound_of_isProved _ (by decide +kernel)

/-- Ad hoc: the data of a server-sent event, `\r\n` as one line break. -/
theorem sseData_sound : AdHoc.sseData.Sound :=
  SiteSpec.sound_of_isProved _ (by decide +kernel)

/-- Ad hoc: `", ".join` and `split(", ")`, names without `", "`. -/
theorem pyJoinCommaSpace_sound : AdHoc.pyJoinCommaSpace.Sound :=
  SiteSpec.sound_of_isProved _ (by decide +kernel)

/-! ## Counterexamples

The values are the ones `lake exe check --kernel` prints: the harmless values and the
values with the attack. The kernel lexes both texts; it does not run the search. -/

/-- SQL, MySQL: quote doubling alone; a backslash escapes the quote. -/
theorem userLookupMysql_insecure : ¬ userLookupMysql.Sound :=
  SiteSpec.not_sound_of_refutes _
    (.str "a".toList (.str "1".toList .nil))
    (.str "x\\' OR 1=1 -- ".toList (.str "1".toList .nil))
    (by decide +kernel)

/-- SQL: a value after `ORDER BY` is code, `1 OR 1=1`. -/
theorem sortByColumn_insecure : ¬ sortByColumn.Sound :=
  SiteSpec.not_sound_of_refutes _
    (.str "a".toList .nil)
    (.str "1 OR 1=1".toList .nil)
    (by decide +kernel)

/-- SQL, SQLite: a backslash does not escape the quote. -/
theorem userLookupSqliteBackslash_insecure : ¬ userLookupSqliteBackslash.Sound :=
  SiteSpec.not_sound_of_refutes _
    (.str "a".toList .nil)
    (.str "x' OR 1=1 -- ".toList .nil)
    (by decide +kernel)

/-- SQL: a negative integer right after `-` starts a comment. -/
theorem priceMinusInt_insecure : ¬ priceMinusInt.Sound :=
  SiteSpec.not_sound_of_refutes _
    (.str "1".toList .nil)
    (.str "-5".toList .nil)
    (by decide +kernel)

/-- `sh -c`: an unquoted value. -/
theorem pingRaw_insecure : ¬ pingRaw.Sound :=
  SiteSpec.not_sound_of_refutes _
    (.str "a".toList .nil)
    (.str "x; id #".toList .nil)
    (by decide +kernel)

/-- HTML: a value without escaping. -/
theorem commentRaw_insecure : ¬ commentRaw.Sound :=
  SiteSpec.not_sound_of_refutes _
    (.str "a".toList .nil)
    (.str "<script>alert(1)</script>".toList .nil)
    (by decide +kernel)

/-- JSON: a number as it is. -/
theorem orderRaw_insecure : ¬ orderRaw.Sound :=
  SiteSpec.not_sound_of_refutes _
    (.str "1".toList .nil)
    (.str "1,\"admin\":true".toList .nil)
    (by decide +kernel)

/-- URL in HTML: `encodeURIComponent` leaves `..` (the inner site). -/
theorem userLinkComponent_insecure : ∃ t, userLinkComponent.innerPath? [0] = some t ∧ ¬ t.Sound :=
  SiteSpec.not_sound_at _ [0]
    (.str "a".toList .nil)
    (.str "..".toList .nil)
    (by decide +kernel)

/-- URL in HTML: the whole `href` from the value, `javascript:` (the inner site). -/
theorem homepageRaw_insecure : ∃ t, homepageRaw.innerPath? [0] = some t ∧ ¬ t.Sound :=
  SiteSpec.not_sound_at _ [0]
    (.str "a".toList .nil)
    (.str "javascript:alert(1)".toList .nil)
    (by decide +kernel)

/-- URL for a servlet container: `UriUtils.encodePathSegment` leaves `;`. -/
theorem servletImageSpring_insecure : ¬ servletImageSpring.Sound :=
  SiteSpec.not_sound_of_refutes _
    (.str "a".toList .nil)
    (.str "..;".toList .nil)
    (by decide +kernel)

/-- URL for a backend that decodes the path first: `quote(name, safe='')` writes `%2F`. -/
theorem backendFileQuote_insecure : ¬ backendFileQuote.Sound :=
  SiteSpec.not_sound_of_refutes _
    (.str "a".toList .nil)
    (.str "../x".toList .nil)
    (by decide +kernel)

/-- srcset in HTML, two URLs with `encodeURIComponent`: three layers. -/
theorem imageSrcset_sound : imageSrcset.Sound :=
  SiteSpec.sound_of_isProved _ (by decide +kernel)

/-- srcset in HTML: `encodeURI` leaves a comma at the end of the URL (the srcset site;
its value is a text of the URL's site). -/
theorem imageSrcsetEncodeUri_insecure :
    ∃ t, imageSrcsetEncodeUri.innerPath? [0] = some t ∧ ¬ t.Sound :=
  SiteSpec.not_sound_at _ [0]
    (.str "/img/a.png".toList .nil)
    (.str "/img/x%20,".toList .nil)
    (by decide +kernel)

/-- Ad hoc: `ls | wc -l` and a newline in a name. -/
theorem lsWcRaw_insecure : ¬ AdHoc.lsWcRaw.Sound :=
  SiteSpec.not_sound_of_refutes _
    (.rep (.icons (.str "a".toList .nil) .inil) .nil)
    (.rep (.icons (.str "a\nb".toList .nil) .inil) .nil)
    (by decide +kernel)

/-- Ad hoc: Java's `split(",")` drops an empty last field. -/
theorem javaJoinChecked_insecure : ¬ AdHoc.javaJoinChecked.Sound :=
  SiteSpec.not_sound_of_refutes _
    (.rep (.icons (.str "a".toList .nil) (.icons (.str "a".toList .nil) .inil)) .nil)
    (.rep (.icons (.str "".toList .nil) (.icons (.str "".toList .nil) .inil)) .nil)
    (by decide +kernel)

/-- PHP: `htmlspecialchars` in `'...'`. -/
theorem phpTitleAttribute_sound : Php.titleAttribute.Sound :=
  SiteSpec.sound_of_isProved _ (by decide +kernel)

/-- PHP: `htmlspecialchars` with `ENT_COMPAT` in `'...'`. -/
theorem phpTitleAttributeCompat_insecure : ¬ Php.titleAttributeCompat.Sound :=
  SiteSpec.not_sound_of_refutes _
    (.str "a".toList .nil)
    (.str "' onmouseover='x".toList .nil)
    (by decide +kernel)

/-- PHP: rows of two fields, `fputcsv` read by `fgetcsv`, both with `escape: ''`. -/
theorem phpCsvRow_sound : Php.csvRow.Sound :=
  SiteSpec.sound_of_isProved _ (by decide +kernel)

/-- PHP: a row of one empty field is an empty line, read as `[null]`. -/
theorem phpCsvOneField_insecure : ¬ Php.csvOneField.Sound :=
  SiteSpec.not_sound_of_refutes _
    (.rep (.icons (.str "a".toList .nil) .inil) .nil)
    (.rep (.icons (.str "".toList .nil) .inil) .nil)
    (by decide +kernel)

/-- PHP: `explode("=", $line, 2)`, a key without `=`. -/
theorem phpKeyValue_sound : Php.keyValue.Sound :=
  SiteSpec.sound_of_isProved _ (by decide +kernel)

/-- PHP: `preg_split('/[,;]/', $s)`. -/
theorem phpTagList_sound : Php.tagList.Sound :=
  SiteSpec.sound_of_isProved _ (by decide +kernel)

/-- JavaScript in `<script>`: integers as arguments. -/
theorem scriptId_sound : JavaScript.scriptId.Sound :=
  SiteSpec.sound_of_isProved _ (by decide +kernel)

/-- JavaScript in `onclick`: `json_encode`, then `htmlspecialchars`. -/
theorem onclickJsonEncode_sound : JavaScript.onclickJsonEncode.Sound :=
  SiteSpec.sound_of_isProved _ (by decide +kernel)

/-- JavaScript in `<script>`: `json_encode` leaves `<!--`. -/
theorem scriptJsonEncode_insecure : ¬ JavaScript.scriptJsonEncode.Sound :=
  SiteSpec.not_sound_of_refutes _
    (.str "var user = \"a\";".toList .nil)
    (.str "var user = \"<!--<script>\";".toList .nil)
    (by decide +kernel)

/-- JavaScript in `onclick`: `htmlspecialchars` alone (the inner site). -/
theorem onclickHtmlEscape_insecure :
    ∃ t, JavaScript.onclickHtmlEscape.innerPath? [0] = some t ∧ ¬ t.Sound :=
  SiteSpec.not_sound_at _ [0]
    (.str "a".toList .nil)
    (.str "');alert(1);//".toList .nil)
    (by decide +kernel)

end Nonject.Examples.Kernel
