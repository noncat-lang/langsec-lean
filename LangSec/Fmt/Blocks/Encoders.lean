import LangSec.Fmt.Spec
import LangSec.Encoder.Sql
import LangSec.Encoder.Shell
import LangSec.Encoder.Html

/-!
# Guards for the SQL, shell and HTML blocks

The real-world encoders and validators of `LangSec/Encoder/`, as guards (`Fmt.Guard`).
Whether one is safe at a place is not stated here: `SiteSpec.verdict` decides it for
each site.
-/

namespace LangSec.Fmt.Blocks

open LangSec.Core LangSec.Encoder

namespace Sql

def quoteDoubling : Guard := .table Encoder.quoteDoubling
def backslashEscape : Guard := .table Encoder.backslashEscape
def mysqlRealEscapeString : Guard := .table Encoder.mysqlRealEscapeString

/-- A validator: one or more ASCII digits (`str.isdigit()` restricted to ASCII,
`\d+` with ASCII semantics). -/
def digits : Guard := .regex (Regex.plus (.cls (.oneOf "0123456789".toList)))

end Sql

namespace Sh

/-- `'` as `'\''`, for a value inside `'...'`. -/
def sqEscape : Guard := .table LangSec.Shell.sqEscape
/-- Backslash before `\`, `"`, `$` and `` ` ``, for a value inside `"..."`. -/
def dqEscape : Guard := .table LangSec.Shell.dqEscape

/-- Python's `shlex.quote`: safe values stay bare, the empty value becomes `''`,
everything else goes in single quotes with `'` as `'"'"'`. -/
def shlexQuote : Guard := .branches [
  { cond := Regex.plus (.cls (.oneOf LangSec.Shell.shlexSafeChars)) },
  { cond := .eps, pre := "''".toList },
  { pre := ['\''], codec := .table LangSec.Shell.shlexInner, post := ['\''] } ]

end Sh

namespace Html

def pyHtmlEscape : Guard := .table LangSec.Html.pyHtmlEscape
def pyHtmlEscapeNoQuote : Guard := .table LangSec.Html.pyHtmlEscapeNoQuote
def htmlEscape : Guard := .table LangSec.Html.htmlEscape
def springHtmlEscape : Guard := .table LangSec.Html.springHtmlEscape
def owaspForHtml : Guard := .table LangSec.Html.owaspForHtml
def owaspForHtmlContent : Guard := .table LangSec.Html.owaspForHtmlContent
def owaspForHtmlAttribute : Guard := .table LangSec.Html.owaspForHtmlAttribute

end Html

end LangSec.Fmt.Blocks
