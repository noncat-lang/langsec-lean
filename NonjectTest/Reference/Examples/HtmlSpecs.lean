import NonjectTest.Reference.Html.Encoders

/-!
# Example HTML sites, for `lake exe check`

* `greeting`: proved (`html.escape` in text).
* `profileLink`: proved (a URL attribute after `/users/`, and text).
* `imgAltNoQuote`: counterexample (`html.escape(s, quote=False)` in an attribute).
* `commentRaw`: counterexample (no escaping in text).
* `linkFullUrl`: not proved (the value could choose the URL scheme).
* `onclickHandler`: not proved (an event handler: the value is JavaScript).
* `scriptString`: not proved (inside a script).
-/

namespace Nonject.Reference.Examples

open Nonject.Core Nonject.Html

def greeting : Html.SiteSpec where
  name := "greeting (html, html.escape in text)"
  pre := "<p class=\"greeting\">Hello, "
  holes := [(.table pyHtmlEscape, "!</p>")]

def profileLink : Html.SiteSpec where
  name := "profileLink (html, escaped URL path and text)"
  pre := "<a href=\"/users/"
  holes := [(.table htmlEscape, "\">"), (.table htmlEscape, "</a>")]

def imgAltNoQuote : Html.SiteSpec where
  name := "img alt (html, html.escape with quote=False)"
  pre := "<img src=\"/logo.png\" alt=\""
  holes := [(.table pyHtmlEscapeNoQuote, "\">")]

def commentRaw : Html.SiteSpec where
  name := "comment (html, no escaping)"
  pre := "<div class=\"comment\">"
  holes := [(.raw, "</div>")]

def linkFullUrl : Html.SiteSpec where
  name := "link (html, the whole URL from the value)"
  pre := "<a href=\""
  holes := [(.table htmlEscape, "\">home</a>")]

def onclickHandler : Html.SiteSpec where
  name := "button (html, value in an event handler)"
  pre := "<button onclick=\"select('"
  holes := [(.table htmlEscape, "')\">Select</button>")]

def scriptString : Html.SiteSpec where
  name := "script (html, value in a script)"
  pre := "<script>var user = \""
  holes := [(.table htmlEscape, "\";</script>")]

end Nonject.Reference.Examples
