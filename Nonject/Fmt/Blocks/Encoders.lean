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

/-- An integer as programs write one, optionally negative (`-?(0|[1-9][0-9]*)`): the text
of an integer variable in Java, Python or JavaScript, PHP's `(int)$x`. The value of the
hole is the text after the conversion. -/
def integer : Guard :=
  let digit : Regex := .cls (.oneOf "0123456789".toList)
  .regex (.seq (.opt (.chr '-'))
    (.alt (.chr '0') (.seq (.cls (.oneOf "123456789".toList)) (.star digit))))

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

namespace JavaScript

/-- Spring's `JavaScriptUtils.javaScriptEscape` (as in 7.1.1), for a value inside a string
literal. It writes `\r\n` as one `\n`, and `\r` as `\n`: line breaks are read back as
`\n`. -/
def springJavaScriptEscape : Guard :=
  .replace [("\r\n", "\n")] <| .table
    { Encoder.Table.ofStrings
        [('"', "\\\""), ('\'', "\\'"), ('\\', "\\\\"), ('/', "\\/"), ('\t', "\\t"), ('\n', "\\n"),
         ('\r', "\\n"), ('\x0c', "\\f"), ('\x08', "\\b"), ('\x0b', "\\v"), ('<', "\\u003C"),
         ('>', "\\u003E"), ('$', "\\u0024"), ('`', "\\u0060"), ('\u2028', "\\u2028"),
         ('\u2029', "\\u2029")] with
      subst := [('\r', ['\n'])] }

end JavaScript

end Nonject.Fmt.Blocks
