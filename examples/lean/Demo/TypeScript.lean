import Nonject

/-!
# Model of `examples/typescript/app.ts`

One `SiteSpec` per query-building function. The guards describe what the code
does, as confirmed by `lake exe difftest` with `examples/typescript/adapter.ts`.
-/

namespace Demo.TypeScript

open Nonject Nonject.Fmt Nonject.Encoder

/-- `escapeSqlString`: `s.replaceAll("'", "''")`. -/
def escapeSqlString : Table := .ofStrings [('\'', "''")]

/-- `escapeMysqlString`: `s.replace(/[\\']/g, "\\$&")`. -/
def escapeMysqlString : Table := .ofStrings [('\\', "\\\\"), ('\'', "\\'")]

/-- `findUserByName`: PostgreSQL, the name escaped by `escapeSqlString`. -/
def findUserByName : Fmt.SiteSpec where
  name := "typescript: findUserByName (PostgreSQL)"
  fmt := Blocks.Sql.postgres.format
  parts := ["SELECT id, name FROM users WHERE name = '", .hole (.table escapeSqlString), "'"]

/-- `findUserByNameMysql`: the same query and escaper, in MySQL. -/
def findUserByNameMysql : Fmt.SiteSpec where
  name := "typescript: findUserByNameMysql (MySQL)"
  fmt := Blocks.Sql.mysql.format
  parts := ["SELECT id, name FROM users WHERE name = '", .hole (.table escapeSqlString), "'"]

/-- `findUserByEmailMysql`: MySQL, the email escaped by `escapeMysqlString`. -/
def findUserByEmailMysql : Fmt.SiteSpec where
  name := "typescript: findUserByEmailMysql (MySQL)"
  fmt := Blocks.Sql.mysql.format
  parts := ["SELECT id, name FROM users WHERE email = '", .hole (.table escapeMysqlString), "'"]

/-- `findOrder`: PostgreSQL, the id inserted without a check. -/
def findOrder : Fmt.SiteSpec where
  name := "typescript: findOrder (PostgreSQL)"
  fmt := Blocks.Sql.postgres.format
  parts := ["SELECT * FROM orders WHERE id = ", .hole .raw]

/-- `findOrderChecked`: PostgreSQL, the id checked by `isValidId` (`/^[0-9]+$/`), which is
exactly `digits`. -/
def findOrderChecked : Fmt.SiteSpec where
  name := "typescript: findOrderChecked (PostgreSQL)"
  fmt := Blocks.Sql.postgres.format
  parts := ["SELECT * FROM orders WHERE id = ", .hole Blocks.Sql.digits]

end Demo.TypeScript
