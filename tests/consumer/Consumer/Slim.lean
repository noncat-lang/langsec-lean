import Nonject

/-!
# Model of `tests/consumer/slim/` (a Slim app with Twig)

Pages, one Twig template each (`templates/*.html.twig`); Twig escapes `{{ }}` for HTML by
default:

* `search`: proved (an attribute value and an element's text).
* `profile`: proved (`json_encode` with `JSON_HEX_TAG` in a script).
* `widget`: counterexample (`json_encode` without it: `<!--<script>` moves the script's end).
* `comment`: counterexample (`|raw`).
* `badge`: counterexample (an unquoted attribute value).
* `website`: not proved (the value could choose the URL scheme).

Queries for SQLite (`src/Orders.php`):

* `customer`: proved (`PDO::quote`, after the app has rejected a NUL).
* `find`: counterexample (`addslashes` in `'...'`: a backslash is nothing special there).
-/

namespace Consumer.Slim

open Nonject Nonject.Fmt Nonject.Fmt.Blocks

def search : Fmt.SiteSpec where
  name := "slim: search.html.twig"
  fmt := Html.document.format
  parts := ["<form action=\"/search\"><input name=\"q\" value=\"", .hole Php.htmlspecialchars,
    "\"></form>\n<p>Results for <b>", .hole Php.htmlspecialchars, "</b></p>\n"]

def profile : Fmt.SiteSpec where
  name := "slim: profile.html.twig"
  fmt := Html.document.format
  parts := ["<p>Profile</p><script>", .nest JavaScript.script.format
    ["var user = ", .hole (Php.jsonEncode { hexTag := true }), ";"] .raw, "</script>\n"]

def widget : Fmt.SiteSpec where
  name := "slim: widget.html.twig"
  fmt := Html.document.format
  parts := ["<p>Widget</p><script>", .nest JavaScript.script.format
    ["var user = ", .hole Php.jsonEncode, ";"] .raw, "</script>\n"]

def comment : Fmt.SiteSpec where
  name := "slim: comment.html.twig"
  fmt := Html.document.format
  parts := ["<div class=\"comment\">", .hole .raw, "</div>\n"]

def badge : Fmt.SiteSpec where
  name := "slim: badge.html.twig"
  fmt := Html.document.format
  parts := ["<span class=", .hole Php.htmlspecialchars, ">new</span>\n"]

def website : Fmt.SiteSpec where
  name := "slim: website.html.twig"
  fmt := Html.document.format
  parts := ["<a rel=\"nofollow\" href=\"", .hole Php.htmlspecialchars, "\">website</a>\n"]

def customer : Fmt.SiteSpec where
  name := "slim: Orders::customer"
  fmt := Sql.sqlite.format
  parts := ["SELECT customer, item FROM orders WHERE customer = ", .hole Php.pdoQuote, " ORDER BY id"]

def find : Fmt.SiteSpec where
  name := "slim: Orders::find"
  fmt := Sql.sqlite.format
  parts := ["SELECT customer, item FROM orders WHERE item = '", .hole Php.addslashes, "' ORDER BY id"]

end Consumer.Slim
