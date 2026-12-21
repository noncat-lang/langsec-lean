import LangSec

/-!
# Model of `tests/consumer/java/ProfilePage.java`

HTML built with `+` in Java, one site per method:

* `greeting`, `profileLink`: proved (`escapeHtml` in text and in quoted attributes).
* `bio`: counterexample (no escaping).
* `status`: counterexample (`escapeText` leaves `"` alone, in an attribute value).
* `avatar`: counterexample (an unquoted attribute value: `escapeHtml` leaves white space
  alone, which ends the value and starts a new attribute).
* `homepage`: not proved (the value could choose the URL scheme).
-/

namespace Consumer.JavaHtml

open LangSec LangSec.Fmt LangSec.Encoder

/-- `ProfilePage.escapeHtml`: `&<>"'`, with `&#39;`. -/
def escapeHtml : Table :=
  .ofStrings [('&', "&amp;"), ('<', "&lt;"), ('>', "&gt;"), ('"', "&quot;"), ('\'', "&#39;")]

/-- `ProfilePage.escapeText`: only `&<>`. -/
def escapeText : Table := .ofStrings [('&', "&amp;"), ('<', "&lt;"), ('>', "&gt;")]

def greeting : Fmt.SiteSpec where
  name := "consumer: ProfilePage.greeting"
  fmt := Blocks.Html.document.format
  parts := ["<p class=\"greeting\">Hello, ", .hole (.table escapeHtml), "!</p>"]

def profileLink : Fmt.SiteSpec where
  name := "consumer: ProfilePage.profileLink"
  fmt := Blocks.Html.document.format
  parts := ["<a href=\"/users/", .hole (.table escapeHtml), "\">", .hole (.table escapeHtml), "</a>"]

def bio : Fmt.SiteSpec where
  name := "consumer: ProfilePage.bio"
  fmt := Blocks.Html.document.format
  parts := ["<div class=\"bio\">", .hole .raw, "</div>"]

def status : Fmt.SiteSpec where
  name := "consumer: ProfilePage.status"
  fmt := Blocks.Html.document.format
  parts := ["<span title=\"", .hole (.table escapeText), "\">status</span>"]

def avatar : Fmt.SiteSpec where
  name := "consumer: ProfilePage.avatar"
  fmt := Blocks.Html.document.format
  parts := ["<img src=\"/avatar.png\" alt=", .hole (.table escapeHtml), ">"]

def homepage : Fmt.SiteSpec where
  name := "consumer: ProfilePage.homepage"
  fmt := Blocks.Html.document.format
  parts := ["<a rel=\"nofollow\" href=\"", .hole (.table escapeHtml), "\">homepage</a>"]

end Consumer.JavaHtml
