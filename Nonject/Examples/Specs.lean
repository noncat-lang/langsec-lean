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
* `sortByColumn`: not proved (a hole after `ORDER BY` is an identifier: SQL code).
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

end Nonject.Examples
