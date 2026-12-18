import LangSec

/-!
# Model of `examples/python/app.py`

One `SiteSpec` per query-building function. The guards describe what the code
does, as confirmed by `lake exe difftest` with `examples/python/adapter.py`.
-/

namespace Demo.Python

open LangSec LangSec.Sql LangSec.Encoder

/-- `escape_sql_string`: `s.replace("'", "''")`. -/
def escapeSqlString : Table := .ofStrings [('\'', "''")]

/-- `find_user_by_name`: PostgreSQL, the name escaped by `escape_sql_string`. -/
def findUserByName : SiteSpec where
  name := "python: find_user_by_name (PostgreSQL)"
  dialect := .postgres
  pre := "SELECT id, name FROM users WHERE name = '"
  holes := [(.table '\'' escapeSqlString, "'")]

/-- `find_user_by_name_mysql`: the same query and escaper, in MySQL. -/
def findUserByNameMysql : SiteSpec where
  name := "python: find_user_by_name_mysql (MySQL)"
  dialect := .mysql
  pre := "SELECT id, name FROM users WHERE name = '"
  holes := [(.table '\'' escapeSqlString, "'")]

/-- `find_order`: PostgreSQL, the id inserted without a check. -/
def findOrder : SiteSpec where
  name := "python: find_order (PostgreSQL)"
  dialect := .postgres
  pre := "SELECT * FROM orders WHERE id = "
  holes := [(.rawNum, "")]

/-- `find_order_checked`: PostgreSQL, the id checked by `is_valid_id`, modelled as
`digits`. The differential test shows that this model is wrong: `is_valid_id` also
accepts non-ASCII digits and a trailing newline. -/
def findOrderChecked : SiteSpec where
  name := "python: find_order_checked (PostgreSQL)"
  dialect := .postgres
  pre := "SELECT * FROM orders WHERE id = "
  holes := [(.digits, "")]

end Demo.Python
