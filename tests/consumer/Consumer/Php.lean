import Nonject

/-!
# Model of `tests/consumer/php/shop.php`

One site per function, and the reader `import_orders`:

* `productPage` (a template with `<?= ... ?>`), `settings` (JSON in a `data-` attribute),
  `exportOrders` (`fputcsv` with `escape: ''`), `checksumCommand` (`escapeshellarg`),
  `ordersByStatus` (`addslashes` and `(int)`, MySQL): proved.
* `badge`: counterexample (`htmlspecialchars` with `ENT_COMPAT` leaves `'`, in `'...'`).
* `openCommand`: counterexample (`escapeshellcmd` for one argument).
* `homepage`: not proved (the value could choose the URL scheme).
-/

namespace Consumer.Php

open Nonject Nonject.Fmt Nonject.Fmt.Blocks

def productPage : Fmt.SiteSpec where
  name := "consumer: product_page"
  fmt := Html.document.format
  parts := ["<h1>", .hole Php.htmlspecialchars, "</h1>\n",
    "<img src=\"/img/product.png\" alt=\"", .hole Php.htmlspecialchars, "\">\n",
    "<a href=\"", .nest Url.ref.format ["/search?tag=", .hole Php.urlencode] Php.htmlspecialchars,
    "\">more</a>\n"]

def badge : Fmt.SiteSpec where
  name := "consumer: badge"
  fmt := Html.document.format
  parts := ["<span class='badge' title='", .hole Php.htmlspecialcharsCompat, "'>new</span>"]

def homepage : Fmt.SiteSpec where
  name := "consumer: homepage"
  fmt := Html.document.format
  parts := ["<a href=\"", .hole Php.htmlspecialchars, "\">homepage</a>"]

def settings : Fmt.SiteSpec where
  name := "consumer: settings"
  fmt := Html.document.format
  parts := ["<div id=\"settings\" data-settings=\"",
    .nest Php.jsonDecode.format
      ["{\"user\":", .hole Php.jsonEncode, ",\"page\":", .hole Php.jsonEncodeInt, "}"]
      Php.htmlspecialchars, "\"></div>"]

/-- `import_orders`: `fgetcsv` with `;` and `escape: ''`. -/
def importOrders : Desc.Desc := Php.fgetcsv ';'

def exportOrders : Fmt.SiteSpec where
  name := "consumer: export_orders, read by import_orders"
  fmt := importOrders.format
  parts := [.terminated "\n" [.hole (Php.fputcsv ';'), ";", .hole (Php.fputcsv ';')]]

def checksumCommand : Fmt.SiteSpec where
  name := "consumer: checksum_command"
  fmt := Sh.command.format
  parts := ["sha256sum -- ", .hole Php.escapeshellarg, " >> sums.txt"]

def openCommand : Fmt.SiteSpec where
  name := "consumer: open_command"
  fmt := Sh.command.format
  parts := ["file -- ", .hole Php.escapeshellcmdUnquoted]

def ordersByStatus : Fmt.SiteSpec where
  name := "consumer: orders_by_status"
  fmt := Sql.mysql.format
  parts := ["SELECT * FROM orders WHERE status = '", .hole Php.addslashes,
    "' AND customer IN (", .hole Php.int, ", 0)"]

end Consumer.Php
