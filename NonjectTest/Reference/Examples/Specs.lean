import NonjectTest.Reference.Sql.Spec
import NonjectTest.Reference.Examples.Encoders

/-!
# Example site specifications

Input for `lake exe check Nonject.Examples.Specs`. One site for each verdict:

* `userLookupPostgres`: proved;
* `userLookupMysql`: counterexample (quote doubling is not safe in MySQL);
* `orderByIdRaw`: counterexample (a number context without a validator);
* `nameSearchRaw`: counterexample (a string concatenated without encoding);
* `likeSearch`: proved (the hole sits inside a `LIKE` pattern, between `%` signs).
* `sortByColumn`: not proved (a string hole in identifier position is SQL code).
-/

namespace Nonject.Reference.Examples

open Nonject.Sql Nonject.Encoder

def userLookupPostgres : SiteSpec where
  name := "userLookup (PostgreSQL, quote doubling + digits)"
  dialect := .postgres
  pre := "SELECT * FROM users WHERE name = '"
  holes := [(.table '\'' quoteDoubling, "' AND id = "), (.digits, ";")]

def userLookupMysql : SiteSpec where
  name := "userLookup (MySQL, quote doubling + digits)"
  dialect := .mysql
  pre := "SELECT * FROM users WHERE name = '"
  holes := [(.table '\'' quoteDoubling, "' AND id = "), (.digits, ";")]

def userLookupMysqlEscaped : SiteSpec where
  name := "userLookup (MySQL, mysql_real_escape_string + digits)"
  dialect := .mysql
  pre := "SELECT * FROM users WHERE name = '"
  holes := [(.table '\'' mysqlRealEscapeString, "' AND id = "), (.digits, ";")]

def orderByIdRaw : SiteSpec where
  name := "orderById (PostgreSQL, unvalidated number)"
  dialect := .postgres
  pre := "SELECT * FROM orders WHERE id = "
  holes := [(.rawNum, "")]

def nameSearchRaw : SiteSpec where
  name := "nameSearch (MySQL, unencoded string)"
  dialect := .mysql
  pre := "SELECT * FROM users WHERE name = '"
  holes := [(.rawStr '\'', "'")]

def likeSearch : SiteSpec where
  name := "likeSearch (PostgreSQL, hole inside a LIKE pattern)"
  dialect := .postgres
  pre := "SELECT * FROM users WHERE name LIKE '%"
  holes := [(.table '\'' quoteDoubling, "%'")]

def sortByColumn : SiteSpec where
  name := "sortByColumn (PostgreSQL, hole after ORDER BY)"
  dialect := .postgres
  pre := "SELECT * FROM users ORDER BY "
  holes := [(.table '\'' quoteDoubling, "")]

end Nonject.Reference.Examples
