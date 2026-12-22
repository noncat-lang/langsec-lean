import Nonject.Fmt.Spec
import Nonject.Encoder.Sql
import Nonject.Encoder.Shell
import Nonject.Encoder.Html

/-!
# Guards for the SQL, shell and HTML blocks

The real-world encoders and validators of `Nonject/Encoder/`, as guards (`Fmt.Guard`).
Whether one is safe at a place is not stated here: `SiteSpec.verdict` decides it for
each site.
-/

namespace Nonject.Fmt.Blocks

open Nonject.Core Nonject.Encoder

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
def sqEscape : Guard := .table Nonject.Shell.sqEscape
/-- Backslash before `\`, `"`, `$` and `` ` ``, for a value inside `"..."`. -/
def dqEscape : Guard := .table Nonject.Shell.dqEscape

/-- Python's `shlex.quote`: safe values stay bare, the empty value becomes `''`,
everything else goes in single quotes with `'` as `'"'"'`. -/
def shlexQuote : Guard := .branches [
  { cond := Regex.plus (.cls (.oneOf Nonject.Shell.shlexSafeChars)) },
  { cond := .eps, pre := "''".toList },
  { pre := ['\''], codec := .table Nonject.Shell.shlexInner, post := ['\''] } ]

end Sh

namespace Html

def pyHtmlEscape : Guard := .table Nonject.Html.pyHtmlEscape
def pyHtmlEscapeNoQuote : Guard := .table Nonject.Html.pyHtmlEscapeNoQuote
def htmlEscape : Guard := .table Nonject.Html.htmlEscape
def springHtmlEscape : Guard := .table Nonject.Html.springHtmlEscape
def owaspForHtml : Guard := .table Nonject.Html.owaspForHtml
def owaspForHtmlContent : Guard := .table Nonject.Html.owaspForHtmlContent
def owaspForHtmlAttribute : Guard := .table Nonject.Html.owaspForHtmlAttribute

end Html

end Nonject.Fmt.Blocks
