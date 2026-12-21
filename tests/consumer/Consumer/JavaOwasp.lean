import LangSec

/-!
# Model of `tests/consumer/java/ProductPage.java`

HTML built with `+` in Java, with the OWASP Java Encoder (`org.owasp.encoder.Encode`)
instead of a hand-written escaper. LangSec has its encoders as tables
(`Blocks.Html.owaspForHtml`, `Blocks.Html.owaspForHtmlContent`, `Blocks.Html.owaspForHtmlAttribute`); they
write a space for control characters, which the tables say with `subst`.

* `title`, `review`, `image`, `searchLink`: proved.
* `tooltip`: counterexample (`forHtmlContent` leaves `"` alone, in an attribute value).
* `selectButton`: not proved (an event handler: the value is JavaScript there).
-/

namespace Consumer.JavaOwasp

open LangSec LangSec.Fmt

def title : Fmt.SiteSpec where
  name := "consumer: ProductPage.title"
  fmt := Blocks.Html.document.format
  parts := ["<h1>", .hole Blocks.Html.owaspForHtml, "</h1>"]

def review : Fmt.SiteSpec where
  name := "consumer: ProductPage.review"
  fmt := Blocks.Html.document.format
  parts := ["<p class=\"review\">", .hole Blocks.Html.owaspForHtmlContent, "</p>"]

def image : Fmt.SiteSpec where
  name := "consumer: ProductPage.image"
  fmt := Blocks.Html.document.format
  parts := ["<img src=\"/product.png\" alt='", .hole Blocks.Html.owaspForHtmlAttribute, "'>"]

def searchLink : Fmt.SiteSpec where
  name := "consumer: ProductPage.searchLink"
  fmt := Blocks.Html.document.format
  parts := ["<a href=\"/search?q=", .hole Blocks.Html.owaspForHtml, "\">more like this</a>"]

def tooltip : Fmt.SiteSpec where
  name := "consumer: ProductPage.tooltip"
  fmt := Blocks.Html.document.format
  parts := ["<span title=\"", .hole Blocks.Html.owaspForHtmlContent, "\">?</span>"]

def selectButton : Fmt.SiteSpec where
  name := "consumer: ProductPage.selectButton"
  fmt := Blocks.Html.document.format
  parts := ["<button onclick=\"select('", .hole Blocks.Html.owaspForHtml, "')\">Select</button>"]

end Consumer.JavaOwasp
