import LangSec

/-!
# Model of `examples/java/App.java`

One `SiteSpec` per query-building method. The guards describe what the code
does, as confirmed by `lake exe difftest` with `examples/java/Adapter.java`.
-/

namespace Demo.Java

open LangSec LangSec.Fmt LangSec.Encoder

/-- `escapeSqlString`: `s.replace("'", "''")`. -/
def escapeSqlString : Table := .ofStrings [('\'', "''")]

/-- `findUserByName`: PostgreSQL, the name escaped by `escapeSqlString`. -/
def findUserByName : Fmt.SiteSpec where
  name := "java: App.findUserByName (PostgreSQL)"
  fmt := Blocks.Sql.postgres.format
  parts := ["SELECT id, name FROM users WHERE name = '", .hole (.table escapeSqlString), "'"]

/-- `findUserByNameMysql`: the same query and escaper, in MySQL. -/
def findUserByNameMysql : Fmt.SiteSpec where
  name := "java: App.findUserByNameMysql (MySQL)"
  fmt := Blocks.Sql.mysql.format
  parts := ["SELECT id, name FROM users WHERE name = '", .hole (.table escapeSqlString), "'"]

/-- `findOrder`: PostgreSQL, the id inserted without a check. -/
def findOrder : Fmt.SiteSpec where
  name := "java: App.findOrder (PostgreSQL)"
  fmt := Blocks.Sql.postgres.format
  parts := ["SELECT * FROM orders WHERE id = ", .hole .raw]

/-- `findOrderChecked`: PostgreSQL, the id checked by `isValidId` (`s.matches("[0-9]+")`),
which is exactly `digits`. -/
def findOrderChecked : Fmt.SiteSpec where
  name := "java: App.findOrderChecked (PostgreSQL)"
  fmt := Blocks.Sql.postgres.format
  parts := ["SELECT * FROM orders WHERE id = ", .hole Blocks.Sql.digits]

end Demo.Java
