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
* `owaspForHtml`, `owaspForHtmlContent`, `owaspForHtmlAttribute`: OWASP Java
  Encoder's `Encode.forHtml` (`&<>"'`, with `&#34;` and `&#39;`), `forHtmlContent`
  (`&<>` only: for text, not attribute values) and `forHtmlAttribute` (`&<"'`, not
  `>`: for quoted attribute values). All three write a space for the characters
  `owaspInvalid` lists. Checked against encoder 1.6.0 for every code point.
-/

namespace LangSec.Html

open LangSec.Core LangSec.Encoder

def pyHtmlEscape : Table :=
  .ofStrings [('&', "&amp;"), ('<', "&lt;"), ('>', "&gt;"), ('"', "&quot;"), ('\'', "&#x27;")]

def pyHtmlEscapeNoQuote : Table := .ofStrings [('&', "&amp;"), ('<', "&lt;"), ('>', "&gt;")]

def htmlEscape : Table :=
  .ofStrings [('&', "&amp;"), ('<', "&lt;"), ('>', "&gt;"), ('"', "&quot;"), ('\'', "&#39;")]

/-- The code points `lo, lo+1, ..., hi`, for code points outside the surrogates. -/
def charRange (lo hi : Nat) : List Char := (List.range (hi + 1 - lo)).map fun i => Char.ofNat (lo + i)

/-- What the OWASP Java Encoder's HTML encoders replace by a space: C0 controls but
tab, line feed and carriage return; DEL and the C1 controls but U+0085; and the
non-characters (U+FDD0..U+FDEF and the last two code points of every plane). -/
def owaspInvalid : List Char :=
  charRange 0x00 0x08 ++ charRange 0x0B 0x0C ++ charRange 0x0E 0x1F ++
  charRange 0x7F 0x84 ++ charRange 0x86 0x9F ++ charRange 0xFDD0 0xFDEF ++
  (List.range 17).flatMap fun p => charRange (p * 0x10000 + 0xFFFE) (p * 0x10000 + 0xFFFF)

/-- A table for the escapes `es`, plus a space for every character in `owaspInvalid`.
The space is a replacement, not an escape: those characters are read back as spaces
(`subst`). -/
def owaspTable (es : List (Char × String)) : Table :=
  { Table.ofStrings (es ++ owaspInvalid.map fun c => (c, " ")) with
    subst := owaspInvalid.map fun c => (c, ' ') }

def owaspForHtml : Table :=
  owaspTable [('&', "&amp;"), ('<', "&lt;"), ('>', "&gt;"), ('"', "&#34;"), ('\'', "&#39;")]

def owaspForHtmlContent : Table := owaspTable [('&', "&amp;"), ('<', "&lt;"), ('>', "&gt;")]

def owaspForHtmlAttribute : Table :=
  owaspTable [('&', "&amp;"), ('<', "&lt;"), ('"', "&#34;"), ('\'', "&#39;")]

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
    context.tableCheckAt (.sq, .body) owaspForHtml = true := by decide +kernel

theorem owaspForHtmlContent_text :
    context.tableCheckAt (.text, .body) owaspForHtmlContent = true := by decide +kernel

theorem owaspForHtmlContent_dq :
    context.tableCheckAt (.dq, .body) owaspForHtmlContent = false := by decide +kernel

theorem owaspForHtmlAttribute_safe :
    context.tableCheckAt (.text, .body) owaspForHtmlAttribute = true ∧
    context.tableCheckAt (.dq, .body) owaspForHtmlAttribute = true ∧
    context.tableCheckAt (.sq, .body) owaspForHtmlAttribute = true := by decide +kernel

end LangSec.Html
