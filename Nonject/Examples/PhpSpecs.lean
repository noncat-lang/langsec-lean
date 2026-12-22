import Nonject.Fmt.Blocks.Php
import Nonject.Fmt.Blocks.Html
import Nonject.Fmt.Blocks.Shell
import Nonject.Fmt.Blocks.Sql

/-!
# Example sites in PHP

Input for `lake exe check Nonject.Examples.PhpSpecs`: the escapers and readers of the PHP
standard library (`Blocks.Php`) with the consumers they are used for.

* `titleAttribute`: proved; `titleAttributeCompat` (the default before PHP 8.1, in
  `'...'`): counterexample `' onmouseover='x`;
* `titleStripTags`: counterexample (`strip_tags` leaves quotes);
* `orderById`: proved (`(int)`); `orderByIdAfterNumber`: counterexample;
* `nameAddslashesMysql`: proved; `nameAddslashesPostgres`: counterexample;
* `nameQuotePostgres`, `nameQuoteSqlite`: proved (`PDO::quote`);
* `grepArg`: proved (`escapeshellarg`); `grepCmd`: counterexample (`escapeshellcmd`);
* `csvRow`: proved (`fputcsv` and `fgetcsv` with `escape: ''`); `csvOneField`:
  counterexample (a row of one empty field is an empty line, read as `[null]`);
* `keyValue`: proved (`explode("=", $line, 2)`, a key without `=`);
* `tagList`: proved (`implode` and `preg_split('/[,;]/')`);
* `dataAttribute`: proved (JSON in a `data-` attribute);
* `searchLink`: proved (`urlencode` in a link).
-/

namespace Nonject.Examples.Php

open Nonject.Core Nonject.Fmt Nonject.Fmt.Blocks

def titleAttribute : SiteSpec where
  name := "php: htmlspecialchars in '...'"
  fmt := Html.document.format
  parts := ["<a title='", .hole Php.htmlspecialchars, "'>", .hole Php.htmlspecialchars, "</a>"]

def titleAttributeCompat : SiteSpec where
  name := "php: htmlspecialchars with ENT_COMPAT in '...'"
  fmt := Html.document.format
  parts := ["<a title='", .hole Php.htmlspecialcharsCompat, "'>x</a>"]

def titleStripTags : SiteSpec where
  name := "php: strip_tags in \"...\""
  fmt := Html.document.format
  parts := ["<a title=\"", .hole Php.stripTagsOutput, "\">x</a>"]

def orderById : SiteSpec where
  name := "php: (int) after ="
  fmt := Sql.mysql.format
  parts := ["SELECT * FROM orders WHERE id = ", .hole Php.int]

def orderByIdAfterNumber : SiteSpec where
  name := "php: (int) after a number"
  fmt := Sql.mysql.format
  parts := ["SELECT * FROM orders WHERE id = 5 ", .hole Php.int]

def nameAddslashesMysql : SiteSpec where
  name := "php: addslashes (MySQL)"
  fmt := Sql.mysql.format
  parts := ["SELECT * FROM users WHERE name = '", .hole Php.addslashes, "'"]

def nameAddslashesPostgres : SiteSpec where
  name := "php: addslashes (PostgreSQL)"
  fmt := Sql.postgres.format
  parts := ["SELECT * FROM users WHERE name = '", .hole Php.addslashes, "'"]

def nameQuotePostgres : SiteSpec where
  name := "php: PDO::quote (PostgreSQL)"
  fmt := Sql.postgres.format
  parts := ["SELECT * FROM users WHERE name = ", .hole Php.pdoQuote]

def nameQuoteSqlite : SiteSpec where
  name := "php: PDO::quote (SQLite)"
  fmt := Sql.sqlite.format
  parts := ["SELECT * FROM users WHERE name = ", .hole Php.pdoQuote]

def grepArg : SiteSpec where
  name := "php: escapeshellarg"
  fmt := Sh.command.format
  parts := ["grep -F -- ", .hole Php.escapeshellarg, " access.log"]

def grepCmd : SiteSpec where
  name := "php: escapeshellcmd for one argument"
  fmt := Sh.command.format
  parts := ["grep -F -- ", .hole Php.escapeshellcmdUnquoted, " access.log"]

def csvRow : SiteSpec where
  name := "php: fputcsv and fgetcsv, escape ''"
  fmt := (Php.fgetcsv ';').format
  parts := [.terminated "\n" [.hole (Php.fputcsv ';'), ";", .hole (Php.fputcsv ';')]]

def csvOneField : SiteSpec where
  name := "php: fputcsv and fgetcsv, rows of one field"
  fmt := Php.fgetcsv.format
  parts := [.terminated "\n" [.hole Php.fputcsv]]

def keyValue : SiteSpec where
  name := "php: explode with a limit"
  fmt := (Php.explodeLimit "=" 2).format
  parts := [.hole (without "="), "=", .hole .raw]

def tagList : SiteSpec where
  name := "php: implode and preg_split"
  fmt := (Php.pregSplitClass [',', ';']).format
  parts := [.join "," [.hole (.regex (.star (.cls (.noneOf [',', ';']))))] (nonEmpty := true)]

def dataAttribute : SiteSpec where
  name := "php: json_encode and htmlspecialchars in data-user"
  fmt := Html.document.format
  parts := ["<div data-user=\"",
    .nest Php.jsonDecode.format ["{\"name\":", .hole Php.jsonEncode, ",\"id\":", .hole Php.jsonEncodeInt, "}"]
      Php.htmlspecialchars, "\"></div>"]

def searchLink : SiteSpec where
  name := "php: urlencode and htmlspecialchars in href"
  fmt := Html.document.format
  parts := ["<a href=\"", .nest Url.ref.format ["/search?q=", .hole Php.urlencode]
    Php.htmlspecialchars, "\">search</a>"]

end Nonject.Examples.Php
