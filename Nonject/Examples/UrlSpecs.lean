import Nonject.Fmt.Blocks.Url
import Nonject.Fmt.Blocks.Srcset
import Nonject.Fmt.Blocks.Html
import Nonject.Fmt.Blocks.Encoders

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

Servers that read the path otherwise (`Url.refDecodedPath`, `Url.refPathParams`):

* `backendFileQuote`: counterexample (`quote(name, safe='')` escapes `/` as `%2F`, which
  a backend that decodes the path before it splits it reads as `/`).
* `backendFileId`: proved (an id of letters and digits).
* `servletImageSpring`: counterexample (Spring's `UriUtils.encodePathSegment` leaves
  `;`, and Tomcat reads what follows it as parameters: `/img/x;y.png` is `/img/x`).
* `servletImageComponent`: proved (`encodeURIComponent` escapes `;`).

`srcset` (`Blocks.Srcset.list`), each URL a nested site written as it is:

* `imageSrcset`: proved (`encodeURIComponent` writes no white space or comma).
* `imageSrcsetEncodeUri`: counterexample (`encodeURI` leaves `,`: a comma at the end of
  the URL ends the candidate).
-/

namespace Nonject.Examples

open Nonject.Core Nonject.Fmt Nonject.Fmt.Blocks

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

def backendFileQuote : SiteSpec where
  name := "backend request (quote(name, safe='') in the path; the backend decodes the path first)"
  fmt := Url.refDecodedPath.format
  parts := ["/files/", .hole Url.pyQuoteNoSafe, ".txt"]

def backendFileId : SiteSpec where
  name := "backend request (an id in the path; the backend decodes the path first)"
  fmt := Url.refDecodedPath.format
  parts := ["/files/", .hole urlId, ".txt"]

def servletImageSpring : SiteSpec where
  name := "image path for a servlet container (UriUtils.encodePathSegment)"
  fmt := Url.refPathParams.format
  parts := ["/img/", .hole Url.springEncodePathSegment, ".png"]

def servletImageComponent : SiteSpec where
  name := "image path for a servlet container (encodeURIComponent)"
  fmt := Url.refPathParams.format
  parts := ["/img/", .hole Url.encodeURIComponent, ".png"]

def imageSrcset : SiteSpec where
  name := "srcset (html, encodeURIComponent in each URL)"
  fmt := Blocks.Html.document.format
  parts := ["<img srcset=\"",
    .nest Srcset.list.format
      [.nest Url.ref.format ["/img/", .hole Url.encodeURIComponent, ".png"] .raw, " 1x, ",
       .nest Url.ref.format ["/img/", .hole Url.encodeURIComponent, "@2x.png"] .raw, " 2x"]
      Blocks.Html.htmlEscape,
    "\">"]

def imageSrcsetEncodeUri : SiteSpec where
  name := "srcset (html, encodeURI at the end of the URL)"
  fmt := Blocks.Html.document.format
  parts := ["<img srcset=\"",
    .nest Srcset.list.format [.nest Url.ref.format ["/img/", .hole Url.encodeURI] .raw, " 2x"]
      Blocks.Html.htmlEscape,
    "\">"]

end Nonject.Examples
