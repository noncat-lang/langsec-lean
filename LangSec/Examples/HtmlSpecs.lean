import LangSec.Fmt.Blocks.Html
import LangSec.Fmt.Blocks.Encoders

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

namespace LangSec.Examples

open LangSec.Fmt

def greeting : SiteSpec where
  name := "greeting (html, html.escape in text)"
  fmt := Blocks.Html.document.format
  parts := ["<p class=\"greeting\">Hello, ", .hole Blocks.Html.pyHtmlEscape, "!</p>"]

def profileLink : SiteSpec where
  name := "profileLink (html, escaped URL path and text)"
  fmt := Blocks.Html.document.format
  parts := ["<a href=\"/users/", .hole Blocks.Html.htmlEscape, "\">", .hole Blocks.Html.htmlEscape, "</a>"]

def imgAltNoQuote : SiteSpec where
  name := "img alt (html, html.escape with quote=False)"
  fmt := Blocks.Html.document.format
  parts := ["<img src=\"/logo.png\" alt=\"", .hole Blocks.Html.pyHtmlEscapeNoQuote, "\">"]

def commentRaw : SiteSpec where
  name := "comment (html, no escaping)"
  fmt := Blocks.Html.document.format
  parts := ["<div class=\"comment\">", .hole .raw, "</div>"]

def linkFullUrl : SiteSpec where
  name := "link (html, the whole URL from the value)"
  fmt := Blocks.Html.document.format
  parts := ["<a href=\"", .hole Blocks.Html.htmlEscape, "\">home</a>"]

def onclickHandler : SiteSpec where
  name := "button (html, value in an event handler)"
  fmt := Blocks.Html.document.format
  parts := ["<button onclick=\"select('", .hole Blocks.Html.htmlEscape, "')\">Select</button>"]

def scriptString : SiteSpec where
  name := "script (html, value in a script)"
  fmt := Blocks.Html.document.format
  parts := ["<script>var user = \"", .hole Blocks.Html.htmlEscape, "\";</script>"]

end LangSec.Examples
