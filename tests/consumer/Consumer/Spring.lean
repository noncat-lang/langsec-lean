import Nonject
import Nonject.Examples.AdHoc

/-!
# Model of `tests/consumer/spring/` (a Spring Boot app)

`ShopController` builds HTML with `+` and Spring's `HtmlUtils`, one site per handler:

* `greeting`: proved (`HtmlUtils.htmlEscape(s)`, which also writes named references
  such as `&auml;`: `Blocks.Html.springHtmlEscape`).
* `review`: proved (`HtmlUtils.htmlEscape(s, "UTF-8")`, only `&<>"'`: `Blocks.Html.htmlEscape`).
* `product`: proved (a URL path after `/img/`, and an attribute value).
* `comment`: counterexample (no escaping).
* `badge`: counterexample (an unquoted attribute value: white space ends it and starts a
  new attribute).
* `website`: not proved (the value could choose the URL scheme).

`imageUrl` builds a URL path with `UriUtils.encodePathSegment`, which the app's own
Tomcat then reads (`Blocks.Url.refPathParams`):

* `imageUrl`: counterexample (`;` stays, and Tomcat and Spring read what follows it as
  parameters of the segment: `/img/x;y.png` is the file `x`).

`attachment` builds a `Content-Disposition` header with Spring's `ContentDisposition`:

* `attachment`: proved. Control characters are dropped, so the file name is read back
  without them.

`script` writes a string in a `<script>` with `JavaScriptUtils.javaScriptEscape`, `event` a
server-sent event with `SseEmitter`. Both write `\r\n` as one line break:

* `script`, `event`: proved.
-/

namespace Consumer.Spring

open Nonject Nonject.Fmt

def greeting : Fmt.SiteSpec where
  name := "spring: ShopController.greeting"
  fmt := Blocks.Html.document.format
  parts := ["<p class=\"greeting\">Welcome back, ", .hole Blocks.Html.springHtmlEscape, "!</p>"]

def review : Fmt.SiteSpec where
  name := "spring: ShopController.review"
  fmt := Blocks.Html.document.format
  parts := ["<blockquote>", .hole Blocks.Html.htmlEscape, "</blockquote>"]

def product : Fmt.SiteSpec where
  name := "spring: ShopController.product"
  fmt := Blocks.Html.document.format
  parts := ["<img src=\"/img/", .hole Blocks.Html.springHtmlEscape, ".png\" alt=\"", .hole Blocks.Html.springHtmlEscape, "\">"]

def comment : Fmt.SiteSpec where
  name := "spring: ShopController.comment"
  fmt := Blocks.Html.document.format
  parts := ["<div class=\"comment\">", .hole .raw, "</div>"]

def badge : Fmt.SiteSpec where
  name := "spring: ShopController.badge"
  fmt := Blocks.Html.document.format
  parts := ["<span class=", .hole Blocks.Html.springHtmlEscape, ">new</span>"]

def website : Fmt.SiteSpec where
  name := "spring: ShopController.website"
  fmt := Blocks.Html.document.format
  parts := ["<a rel=\"nofollow\" href=\"", .hole Blocks.Html.springHtmlEscape, "\">website</a>"]

def imageUrl : Fmt.SiteSpec where
  name := "spring: ShopController.imageUrl"
  fmt := Blocks.Url.refPathParams.format
  parts := ["/img/", .hole Blocks.Url.springEncodePathSegment, ".png"]

def attachment : Fmt.SiteSpec where
  name := "spring: ShopController.attachment"
  fmt := Examples.AdHoc.contentDisposition.format
  parts := ["attachment; filename=\"", .hole (.table Examples.AdHoc.dropControls), "\""]

def script : Fmt.SiteSpec where
  name := "spring: ShopController.script"
  fmt := Blocks.Html.document.format
  parts := ["<script>", .nest Blocks.JavaScript.script.format
    ["var user = '", .hole Blocks.JavaScript.springJavaScriptEscape, "';"] .raw, "</script>"]

def event : Fmt.SiteSpec where
  name := "spring: ShopController.event"
  fmt := Examples.AdHoc.serverSentEvents.format
  parts := ["event:message\ndata: ",
    .hole (.replace [("\r\n", "\n")] (.table Examples.AdHoc.dataLines)), "\n\n"]

end Consumer.Spring
