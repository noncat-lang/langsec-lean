import LangSec.Fmt.Blocks.Url
import LangSec.Fmt.Blocks.Html
import LangSec.Fmt.Blocks.Encoders

/-!
# Example URL sites, for `lake exe check`

URLs built with string operations: in an HTML attribute (the URL as a nested site of
the HTML document), and as a request URL (the server reads it).

* `searchLink`: proved (`quote_plus` in a query value, `html.escape` around the URL).
* `userLinkHtmlOnly`: counterexample (`html.escape` alone in a path: `..` and `/` stay).
* `fileLinkQuote`: counterexample (`quote` leaves `/`; `..` is a dot segment).
* `userLinkComponent`: counterexample (`encodeURIComponent` leaves `.`: `..`).
* `userLinkId`: proved (an id of letters and digits).
* `imageLink`: proved (`encodeURIComponent` before `.png`: a segment never ends as `..`).
* `nextParamEncodeUri`: counterexample (`encodeURI` leaves `&`: `x&admin=1`).
* `homepageRaw`: counterexample (the whole URL from the value: `javascript:alert(1)`).
* `apiRequest`: proved (`requests.get` with `quote(name, safe='')` in a query value).
* `apiRequestJava`: proved (`URLEncoder.encode` in a query value).
* `scriptUrl`: no contract (inside a `javascript:` URL the value is JavaScript, which is
  not modelled).
-/

namespace LangSec.Examples

open LangSec.Core LangSec.Fmt LangSec.Fmt.Blocks

/-- An id: letters and digits. -/
def urlId : Guard := .regex (Regex.plus (.cls (.oneOf Url.alnum)))

def searchLink : SiteSpec where
  name := "search link (html, quote_plus in the query)"
  fmt := Blocks.Html.document.format
  parts := ["<a href=\"",
    .nest Url.ref.format ["/search?q=", .hole Url.pyQuotePlus] Blocks.Html.htmlEscape,
    "\">search</a>"]

def userLinkHtmlOnly : SiteSpec where
  name := "user link (html, html.escape alone in the path)"
  fmt := Blocks.Html.document.format
  parts := ["<a href=\"", .nest Url.ref.format ["/users/", .hole .raw] Blocks.Html.htmlEscape,
    "\">profile</a>"]

def fileLinkQuote : SiteSpec where
  name := "file link (html, quote in the path)"
  fmt := Blocks.Html.document.format
  parts := ["<a href=\"", .nest Url.ref.format ["/files/", .hole Url.pyQuote] Blocks.Html.htmlEscape,
    "\">download</a>"]

def userLinkComponent : SiteSpec where
  name := "user link (html, encodeURIComponent in the path)"
  fmt := Blocks.Html.document.format
  parts := ["<a href=\"",
    .nest Url.ref.format ["/users/", .hole Url.encodeURIComponent] Blocks.Html.htmlEscape,
    "\">profile</a>"]

def userLinkId : SiteSpec where
  name := "user link (html, an id of letters and digits)"
  fmt := Blocks.Html.document.format
  parts := ["<a href=\"", .nest Url.ref.format ["/users/", .hole urlId] Blocks.Html.htmlEscape,
    "\">profile</a>"]

def imageLink : SiteSpec where
  name := "image (html, encodeURIComponent before .png)"
  fmt := Blocks.Html.document.format
  parts := ["<img src=\"",
    .nest Url.ref.format ["https://cdn.example.com/img/", .hole Url.encodeURIComponent, ".png"]
      Blocks.Html.htmlEscape,
    "\">"]

def nextParamEncodeUri : SiteSpec where
  name := "login link (html, encodeURI in a query value)"
  fmt := Blocks.Html.document.format
  parts := ["<a href=\"",
    .nest Url.ref.format ["/login?next=", .hole Url.encodeURI] Blocks.Html.htmlEscape,
    "\">log in</a>"]

def homepageRaw : SiteSpec where
  name := "homepage (html, the whole URL from the value)"
  fmt := Blocks.Html.document.format
  parts := ["<a rel=\"nofollow\" href=\"", .nest Url.ref.format [.hole .raw] Blocks.Html.htmlEscape,
    "\">homepage</a>"]

def apiRequest : SiteSpec where
  name := "API request (requests.get, quote(name, safe='') in the query)"
  fmt := Url.ref.format
  parts := ["https://api.example.com/v1/items?name=", .hole Url.pyQuoteNoSafe, "&limit=10"]

def apiRequestJava : SiteSpec where
  name := "API request (Java, URLEncoder.encode in the query)"
  fmt := Url.ref.format
  parts := ["https://api.example.com/v1/items?name=", .hole Url.javaUrlEncode]

def scriptUrl : SiteSpec where
  name := "javascript: URL (encodeURIComponent inside the script)"
  fmt := Url.ref.format
  parts := ["javascript:show('", .hole Url.encodeURIComponent, "')"]

end LangSec.Examples
