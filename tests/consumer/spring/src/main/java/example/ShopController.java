package example;

import java.nio.charset.StandardCharsets;
import org.springframework.web.bind.annotation.GetMapping;
import org.springframework.web.bind.annotation.PathVariable;
import org.springframework.web.bind.annotation.RequestParam;
import org.springframework.web.bind.annotation.RestController;
import org.springframework.web.util.HtmlUtils;
import org.springframework.web.util.UriUtils;

/**
 * Builds HTML with + and Spring's HtmlUtils, the way many controllers do; and a URL path
 * with UriUtils.encodePathSegment, which the app then serves itself.
 */
@RestController
public class ShopController {

  @GetMapping(value = "/greeting", produces = "text/html")
  public String greeting(@RequestParam String name) {
    return "<p class=\"greeting\">Welcome back, " + HtmlUtils.htmlEscape(name) + "!</p>";
  }

  @GetMapping(value = "/review", produces = "text/html")
  public String review(@RequestParam String text) {
    return "<blockquote>" + HtmlUtils.htmlEscape(text, "UTF-8") + "</blockquote>";
  }

  @GetMapping(value = "/product", produces = "text/html")
  public String product(@RequestParam String sku, @RequestParam String name) {
    return "<img src=\"/img/" + HtmlUtils.htmlEscape(sku) + ".png\" alt=\""
        + HtmlUtils.htmlEscape(name) + "\">";
  }

  @GetMapping(value = "/comment", produces = "text/html")
  public String comment(@RequestParam String text) {
    return "<div class=\"comment\">" + text + "</div>";
  }

  @GetMapping(value = "/badge", produces = "text/html")
  public String badge(@RequestParam String label) {
    return "<span class=" + HtmlUtils.htmlEscape(label) + ">new</span>";
  }

  @GetMapping(value = "/website", produces = "text/html")
  public String website(@RequestParam String url) {
    return "<a rel=\"nofollow\" href=\"" + HtmlUtils.htmlEscape(url) + "\">website</a>";
  }

  /** The link to an image: /img/NAME.png. */
  @GetMapping(value = "/imgurl", produces = "text/plain")
  public String imageUrl(@RequestParam String name) {
    return "/img/" + UriUtils.encodePathSegment(name, StandardCharsets.UTF_8) + ".png";
  }

  /** The image file the app would serve for /img/FILE: the file name as Spring reads it. */
  @GetMapping(value = "/img/{file}", produces = "text/plain")
  public String image(@PathVariable String file) {
    return file;
  }
}
