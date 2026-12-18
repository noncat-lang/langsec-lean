import LangSec

/-!
# Model of `examples/typescript/app.ts`

One `SiteSpec` per query-building function. The guards describe what the code
does, as confirmed by `lake exe difftest` with `examples/typescript/adapter.ts`.
-/

namespace Demo.TypeScript

open LangSec LangSec.Sql LangSec.Encoder

/-- `escapeSqlString`: `s.replaceAll("'", "''")`. -/
def escapeSqlString : Table := .ofStrings [('\'', "''")]

/-- `escapeMysqlString`: `s.replace(/[\\']/g, "\\$&")`. -/
def escapeMysqlString : Table := .ofStrings [('\\', "\\\\"), ('\'', "\\'")]

/-- `findUserByName`: PostgreSQL, the name escaped by `escapeSqlString`. -/
def findUserByName : SiteSpec where
  name := "typescript: findUserByName (PostgreSQL)"
  dialect := .postgres
  pre := "SELECT id, name FROM users WHERE name = '"
  holes := [(.table '\'' escapeSqlString, "'")]

/-- `findUserByNameMysql`: the same query and escaper, in MySQL. -/
def findUserByNameMysql : SiteSpec where
  name := "typescript: findUserByNameMysql (MySQL)"
  dialect := .mysql
  pre := "SELECT id, name FROM users WHERE name = '"
  holes := [(.table '\'' escapeSqlString, "'")]

/-- `findUserByEmailMysql`: MySQL, the email escaped by `escapeMysqlString`. -/
def findUserByEmailMysql : SiteSpec where
  name := "typescript: findUserByEmailMysql (MySQL)"
  dialect := .mysql
  pre := "SELECT id, name FROM users WHERE email = '"
  holes := [(.table '\'' escapeMysqlString, "'")]

/-- `findOrder`: PostgreSQL, the id inserted without a check. -/
def findOrder : SiteSpec where
  name := "typescript: findOrder (PostgreSQL)"
  dialect := .postgres
  pre := "SELECT * FROM orders WHERE id = "
  holes := [(.rawNum, "")]

/-- `findOrderChecked`: PostgreSQL, the id checked by `isValidId` (`/^[0-9]+$/`), which is
exactly `digits`. -/
def findOrderChecked : SiteSpec where
  name := "typescript: findOrderChecked (PostgreSQL)"
  dialect := .postgres
  pre := "SELECT * FROM orders WHERE id = "
  holes := [(.digits, "")]

end Demo.TypeScript
