import LangSec.Html.Lang

/-!
# HTML encoders

Real-world escapers as tables. Each is checked by evaluation (`tableCheckAt`) for
the place a hole is in: text, a double-quoted or a single-quoted attribute value.

* `pyHtmlEscape`: Python's `html.escape(s)` (`quote=True`, the default);
* `pyHtmlEscapeNoQuote`: `html.escape(s, quote=False)`: safe in text, not in
  attribute values;
* `htmlEscape`: the common five-character escaper (`&<>"'`, with `&#39;`), as in
  Spring's `HtmlUtils.htmlEscape` and many hand-written TypeScript helpers;
* `owaspForHtml`: OWASP Java Encoder's `Encode.forHtml` (`&#34;` and `&#39;`).
-/

namespace LangSec.Html

open LangSec.Core LangSec.Encoder

def pyHtmlEscape : Table :=
  .ofStrings [('&', "&amp;"), ('<', "&lt;"), ('>', "&gt;"), ('"', "&quot;"), ('\'', "&#x27;")]

def pyHtmlEscapeNoQuote : Table := .ofStrings [('&', "&amp;"), ('<', "&lt;"), ('>', "&gt;")]

def htmlEscape : Table :=
  .ofStrings [('&', "&amp;"), ('<', "&lt;"), ('>', "&gt;"), ('"', "&quot;"), ('\'', "&#39;")]

def owaspForHtml : Table :=
  .ofStrings [('&', "&amp;"), ('<', "&lt;"), ('>', "&gt;"), ('"', "&#34;"), ('\'', "&#39;")]

theorem pyHtmlEscape_safe :
    context.tableCheckAt (.text, .body) pyHtmlEscape = true ∧
    context.tableCheckAt (.dq, .body) pyHtmlEscape = true ∧
    context.tableCheckAt (.sq, .body) pyHtmlEscape = true := by decide

theorem pyHtmlEscapeNoQuote_text : context.tableCheckAt (.text, .body) pyHtmlEscapeNoQuote = true := by
  decide

theorem pyHtmlEscapeNoQuote_dq : context.tableCheckAt (.dq, .body) pyHtmlEscapeNoQuote = false := by
  decide

theorem htmlEscape_safe :
    context.tableCheckAt (.text, .body) htmlEscape = true ∧
    context.tableCheckAt (.dq, .body) htmlEscape = true ∧
    context.tableCheckAt (.sq, .body) htmlEscape = true := by decide

theorem owaspForHtml_safe :
    context.tableCheckAt (.text, .body) owaspForHtml = true ∧
    context.tableCheckAt (.dq, .body) owaspForHtml = true ∧
    context.tableCheckAt (.sq, .body) owaspForHtml = true := by decide

end LangSec.Html
