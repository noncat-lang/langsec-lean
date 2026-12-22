import Nonject.Fmt.Blocks.Sql
import Nonject.Fmt.Blocks.Encoders

/-!
# Example SQL sites

Input for `lake exe check Nonject.Examples.Specs`. One site for each verdict:

* `userLookupPostgres`: proved;
* `userLookupMysql`: counterexample (quote doubling is not safe in MySQL);
* `userLookupMysqlEscaped`: proved (`mysql_real_escape_string`);
* `orderByIdRaw`: counterexample (a number context without a validator);
* `nameSearchRaw`: counterexample (a string concatenated without encoding);
* `likeSearch`: proved (the hole sits inside a `LIKE` pattern, between `%` signs);
* `sortByColumn`: not proved (a hole after `ORDER BY` is an identifier: SQL code);
* `orderByIdInt`, `orderByIdIntMysql`: proved (an integer after `=`, negative ones included);
* `priceMinusInt`: counterexample (`total - 5` and `total --5`: a comment);
* `limitInt`: counterexample (a word before `-5`: not told apart from `price -5`);
* `castInt`: counterexample (`-5::int` is `-(5::int)`);
* `userLookupSqlite`: proved (quote doubling, an integer);
* `userLookupSqliteBackslash`: counterexample (a backslash is no escape in SQLite);
* `tableNameBracket`: counterexample (`[...]` ends at the first `]`).
-/

namespace Nonject.Examples

open Nonject.Fmt

def userLookupPostgres : SiteSpec where
  name := "userLookup (PostgreSQL, quote doubling + digits)"
  fmt := Blocks.Sql.postgres.format
  parts := ["SELECT * FROM users WHERE name = '", .hole Blocks.Sql.quoteDoubling, "' AND id = ",
    .hole Blocks.Sql.digits, ";"]

def userLookupMysql : SiteSpec where
  name := "userLookup (MySQL, quote doubling + digits)"
  fmt := Blocks.Sql.mysql.format
  parts := ["SELECT * FROM users WHERE name = '", .hole Blocks.Sql.quoteDoubling, "' AND id = ",
    .hole Blocks.Sql.digits, ";"]

def userLookupMysqlEscaped : SiteSpec where
  name := "userLookup (MySQL, mysql_real_escape_string + digits)"
  fmt := Blocks.Sql.mysql.format
  parts := ["SELECT * FROM users WHERE name = '", .hole Blocks.Sql.mysqlRealEscapeString,
    "' AND id = ", .hole Blocks.Sql.digits, ";"]

def orderByIdRaw : SiteSpec where
  name := "orderById (PostgreSQL, unvalidated number)"
  fmt := Blocks.Sql.postgres.format
  parts := ["SELECT * FROM orders WHERE id = ", .hole .raw]

def nameSearchRaw : SiteSpec where
  name := "nameSearch (MySQL, unencoded string)"
  fmt := Blocks.Sql.mysql.format
  parts := ["SELECT * FROM users WHERE name = '", .hole .raw, "'"]

def likeSearch : SiteSpec where
  name := "likeSearch (PostgreSQL, hole inside a LIKE pattern)"
  fmt := Blocks.Sql.postgres.format
  parts := ["SELECT * FROM users WHERE name LIKE '%", .hole Blocks.Sql.quoteDoubling, "%'"]

def sortByColumn : SiteSpec where
  name := "sortByColumn (PostgreSQL, hole after ORDER BY)"
  fmt := Blocks.Sql.postgres.format
  parts := ["SELECT * FROM users ORDER BY ", .hole Blocks.Sql.quoteDoubling]

def orderByIdInt : SiteSpec where
  name := "orderById (PostgreSQL, an integer)"
  fmt := Blocks.Sql.postgres.format
  parts := ["SELECT * FROM orders WHERE id = ", .hole Blocks.Sql.integer, " AND qty IN (",
    .join ", " [.hole Blocks.Sql.integer] (nonEmpty := true), ")"]

def orderByIdIntMysql : SiteSpec where
  name := "orderById (MySQL, an integer)"
  fmt := Blocks.Sql.mysql.format
  parts := ["SELECT * FROM orders WHERE id = ", .hole Blocks.Sql.integer, " AND qty IN (",
    .join ", " [.hole Blocks.Sql.integer] (nonEmpty := true), ")"]

def priceMinusInt : SiteSpec where
  name := "price minus an integer (PostgreSQL)"
  fmt := Blocks.Sql.postgres.format
  parts := ["SELECT total -", .hole Blocks.Sql.integer, " FROM orders"]

def limitInt : SiteSpec where
  name := "limit (PostgreSQL, an integer)"
  fmt := Blocks.Sql.postgres.format
  parts := ["SELECT * FROM orders LIMIT ", .hole Blocks.Sql.integer]

def castInt : SiteSpec where
  name := "an integer with a cast (PostgreSQL)"
  fmt := Blocks.Sql.postgres.format
  parts := ["SELECT * FROM orders WHERE id = ", .hole Blocks.Sql.integer, "::int"]

def userLookupSqlite : SiteSpec where
  name := "userLookup (SQLite, quote doubling + integer)"
  fmt := Blocks.Sql.sqlite.format
  parts := ["SELECT * FROM users WHERE name = '", .hole Blocks.Sql.quoteDoubling, "' AND id = ",
    .hole Blocks.Sql.integer]

def userLookupSqliteBackslash : SiteSpec where
  name := "userLookup (SQLite, backslash escaping)"
  fmt := Blocks.Sql.sqlite.format
  parts := ["SELECT * FROM users WHERE name = '", .hole Blocks.Sql.backslashEscape, "'"]

def tableNameBracket : SiteSpec where
  name := "a table name in [...] (SQLite)"
  fmt := Blocks.Sql.sqlite.format
  parts := ["SELECT * FROM [", .hole Blocks.Sql.quoteDoubling, "]"]

end Nonject.Examples
