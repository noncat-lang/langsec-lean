import LangSec.Spec
import LangSec.Examples.Encoders

/-!
# Example site specifications

Input for `lake exe check LangSec.Examples.Specs`. One site for each verdict:

* `userLookupPostgres`: proved;
* `userLookupMysql`: counterexample (quote doubling is not safe in MySQL);
* `orderByIdRaw`: counterexample (a number context without a validator);
* `nameSearchRaw`: counterexample (a string concatenated without encoding);
* `likeSearch`: not proved (a hole in the middle of a literal is outside v1).
-/

namespace LangSec.Examples

open LangSec.Sql LangSec.Encoder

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

end LangSec.Examples
