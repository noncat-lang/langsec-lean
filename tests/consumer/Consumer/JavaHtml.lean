import LangSec

/-!
# Model of `tests/consumer/java/ProfilePage.java`

HTML built with `+` in Java, one site per method:

* `greeting`, `profileLink`: proved (`escapeHtml` in text and in quoted attributes).
* `bio`: counterexample (no escaping).
* `status`: counterexample (`escapeText` leaves `"` alone, in an attribute value).
* `avatar`: not proved (an unquoted attribute value: the hole is inside the tag).
* `homepage`: not proved (the value could choose the URL scheme).
-/

namespace Consumer.JavaHtml

open LangSec LangSec.Core LangSec.Encoder LangSec.Html

/-- `ProfilePage.escapeHtml`: `&<>"'`, with `&#39;`. -/
def escapeHtml : Table :=
  .ofStrings [('&', "&amp;"), ('<', "&lt;"), ('>', "&gt;"), ('"', "&quot;"), ('\'', "&#39;")]

/-- `ProfilePage.escapeText`: only `&<>`. -/
def escapeText : Table := .ofStrings [('&', "&amp;"), ('<', "&lt;"), ('>', "&gt;")]

def greeting : Html.SiteSpec where
  name := "consumer: ProfilePage.greeting"
  pre := "<p class=\"greeting\">Hello, "
  holes := [(.table escapeHtml, "!</p>")]

def profileLink : Html.SiteSpec where
  name := "consumer: ProfilePage.profileLink"
  pre := "<a href=\"/users/"
  holes := [(.table escapeHtml, "\">"), (.table escapeHtml, "</a>")]

def bio : Html.SiteSpec where
  name := "consumer: ProfilePage.bio"
  pre := "<div class=\"bio\">"
  holes := [(.raw, "</div>")]

def status : Html.SiteSpec where
  name := "consumer: ProfilePage.status"
  pre := "<span title=\""
  holes := [(.table escapeText, "\">status</span>")]

def avatar : Html.SiteSpec where
  name := "consumer: ProfilePage.avatar"
  pre := "<img src=\"/avatar.png\" alt="
  holes := [(.table escapeHtml, ">")]

def homepage : Html.SiteSpec where
  name := "consumer: ProfilePage.homepage"
  pre := "<a rel=\"nofollow\" href=\""
  holes := [(.table escapeHtml, "\">homepage</a>")]

end Consumer.JavaHtml
