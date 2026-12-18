import LangSec

/-!
# Model of `examples/java/App.java`

One `SiteSpec` per query-building method. The guards describe what the code
does, as confirmed by `lake exe difftest` with `examples/java/Adapter.java`.
-/

namespace Demo.Java

open LangSec LangSec.Sql LangSec.Encoder

/-- `escapeSqlString`: `s.replace("'", "''")`. -/
def escapeSqlString : Table := .ofStrings [('\'', "''")]

/-- `findUserByName`: PostgreSQL, the name escaped by `escapeSqlString`. -/
def findUserByName : SiteSpec where
  name := "java: App.findUserByName (PostgreSQL)"
  dialect := .postgres
  pre := "SELECT id, name FROM users WHERE name = '"
  holes := [(.table '\'' escapeSqlString, "'")]

/-- `findUserByNameMysql`: the same query and escaper, in MySQL. -/
def findUserByNameMysql : SiteSpec where
  name := "java: App.findUserByNameMysql (MySQL)"
  dialect := .mysql
  pre := "SELECT id, name FROM users WHERE name = '"
  holes := [(.table '\'' escapeSqlString, "'")]

/-- `findOrder`: PostgreSQL, the id inserted without a check. -/
def findOrder : SiteSpec where
  name := "java: App.findOrder (PostgreSQL)"
  dialect := .postgres
  pre := "SELECT * FROM orders WHERE id = "
  holes := [(.rawNum, "")]

/-- `findOrderChecked`: PostgreSQL, the id checked by `isValidId` (`s.matches("[0-9]+")`),
which is exactly `digits`. -/
def findOrderChecked : SiteSpec where
  name := "java: App.findOrderChecked (PostgreSQL)"
  dialect := .postgres
  pre := "SELECT * FROM orders WHERE id = "
  holes := [(.digits, "")]

end Demo.Java
