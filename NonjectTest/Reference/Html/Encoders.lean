import NonjectTest.Reference.Html.Lang
import Nonject.Encoder.Html

/-!
# HTML encoders

Real-world escapers as tables. Each is checked by evaluation (`tableCheckAt`) for
the place a hole is in: text, a double-quoted or a single-quoted attribute value.

* `pyHtmlEscape`: Python's `html.escape(s)` (`quote=True`, the default);
* `pyHtmlEscapeNoQuote`: `html.escape(s, quote=False)`: safe in text, not in
  attribute values;
* `htmlEscape`: the common five-character escaper (`&<>"'`, with `&#39;`), as in
  Spring's `HtmlUtils.htmlEscape(s, "UTF-8")` and many hand-written helpers;
* `springHtmlEscape`: Spring's `HtmlUtils.htmlEscape(s)` (no encoding given: it
  assumes ISO-8859-1 and also writes the 248 other characters HTML 4.01 has named
  references for, such as `&auml;`). Checked against Spring 7 for every code point.
  It writes U+2329 and U+232A as `&lang;` and `&rang;`, which HTML reads as U+27E8
  and U+27E9 today: a replacement (`subst`), not an escape;
* `owaspForHtml`, `owaspForHtmlContent`, `owaspForHtmlAttribute`: OWASP Java
  Encoder's `Encode.forHtml` (`&<>"'`, with `&#34;` and `&#39;`), `forHtmlContent`
  (`&<>` only: for text, not attribute values) and `forHtmlAttribute` (`&<"'`, not
  `>`: for quoted attribute values). All three write a space for the characters
  `owaspInvalid` lists. Checked against encoder 1.6.0 for every code point.
-/

namespace Nonject.Html

open Nonject.Core Nonject.Encoder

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

theorem springHtmlEscape_safe :
    context.tableCheckAt (.text, .body) springHtmlEscape = true ∧
    context.tableCheckAt (.dq, .body) springHtmlEscape = true ∧
    context.tableCheckAt (.sq, .body) springHtmlEscape = true := by decide +kernel

theorem owaspForHtml_safe :
    context.tableCheckAt (.text, .body) owaspForHtml = true ∧
    context.tableCheckAt (.dq, .body) owaspForHtml = true ∧
    context.tableCheckAt (.sq, .body) owaspForHtml = true := by decide +kernel

theorem owaspForHtmlContent_text :
    context.tableCheckAt (.text, .body) owaspForHtmlContent = true := by decide +kernel

theorem owaspForHtmlContent_dq :
    context.tableCheckAt (.dq, .body) owaspForHtmlContent = false := by decide +kernel

theorem owaspForHtmlAttribute_safe :
    context.tableCheckAt (.text, .body) owaspForHtmlAttribute = true ∧
    context.tableCheckAt (.dq, .body) owaspForHtmlAttribute = true ∧
    context.tableCheckAt (.sq, .body) owaspForHtmlAttribute = true := by decide +kernel

end Nonject.Html
