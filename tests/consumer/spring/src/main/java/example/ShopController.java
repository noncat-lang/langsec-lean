package example;

import java.nio.charset.StandardCharsets;
import org.springframework.http.ContentDisposition;
import org.springframework.http.HttpHeaders;
import org.springframework.http.ResponseEntity;
import org.springframework.web.bind.annotation.GetMapping;
import org.springframework.web.bind.annotation.PathVariable;
import org.springframework.web.bind.annotation.RequestParam;
import org.springframework.web.bind.annotation.RestController;
import org.springframework.web.servlet.mvc.method.annotation.ResponseBodyEmitter;
import org.springframework.web.servlet.mvc.method.annotation.SseEmitter;
import org.springframework.web.util.HtmlUtils;
import org.springframework.web.util.JavaScriptUtils;
import org.springframework.web.util.UriUtils;

/**
 * Builds HTML with + and Spring's HtmlUtils, the way many controllers do; and a URL path
 * with UriUtils.encodePathSegment, which the app then serves itself; and a header with
 * ContentDisposition, a string in a script with JavaScriptUtils, and a server-sent event.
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

  @GetMapping(value = "/invoice", produces = "text/plain")
  public ResponseEntity<String> invoice(@RequestParam String name) {
    return ResponseEntity.ok()
        .header(HttpHeaders.CONTENT_DISPOSITION, attachment(name))
        .body("invoice");
  }

  /** The header for a download with the file name NAME. */
  static String attachment(String name) {
    return ContentDisposition.attachment().filename(name).build().toString();
  }

  @GetMapping(value = "/script", produces = "text/html")
  public String script(@RequestParam String name) {
    return "<script>var user = '" + JavaScriptUtils.javaScriptEscape(name) + "';</script>";
  }

  /** The text of the event that SseEmitter sends for DATA. */
  static String event(String data) {
    StringBuilder out = new StringBuilder();
    for (ResponseBodyEmitter.DataWithMediaType part :
        SseEmitter.event().name("message").data(data).build()) {
      out.append(part.getData());
    }
    return out.toString();
  }

  /** The image file the app would serve for /img/FILE: the file name as Spring reads it. */
  @GetMapping(value = "/img/{file}", produces = "text/plain")
  public String image(@PathVariable String file) {
    return file;
  }
}
