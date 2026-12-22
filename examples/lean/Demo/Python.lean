import Nonject

/-!
# Model of `examples/python/app.py`

One `SiteSpec` per query-building function. The guards describe what the code
does, as confirmed by `lake exe difftest` with `examples/python/adapter.py`.
-/

namespace Demo.Python

open Nonject Nonject.Fmt Nonject.Encoder

/-- `escape_sql_string`: `s.replace("'", "''")`. -/
def escapeSqlString : Table := .ofStrings [('\'', "''")]

/-- `find_user_by_name`: PostgreSQL, the name escaped by `escape_sql_string`. -/
def findUserByName : Fmt.SiteSpec where
  name := "python: find_user_by_name (PostgreSQL)"
  fmt := Blocks.Sql.postgres.format
  parts := ["SELECT id, name FROM users WHERE name = '", .hole (.table escapeSqlString), "'"]

/-- `find_user_by_name_mysql`: the same query and escaper, in MySQL. -/
def findUserByNameMysql : Fmt.SiteSpec where
  name := "python: find_user_by_name_mysql (MySQL)"
  fmt := Blocks.Sql.mysql.format
  parts := ["SELECT id, name FROM users WHERE name = '", .hole (.table escapeSqlString), "'"]

/-- `find_order`: PostgreSQL, the id inserted without a check. -/
def findOrder : Fmt.SiteSpec where
  name := "python: find_order (PostgreSQL)"
  fmt := Blocks.Sql.postgres.format
  parts := ["SELECT * FROM orders WHERE id = ", .hole .raw]

/-- `find_order_checked`: PostgreSQL, the id checked by `is_valid_id`, modelled as
`digits`. The differential test shows that this model is wrong: `is_valid_id` also
accepts non-ASCII digits and a trailing newline. -/
def findOrderChecked : Fmt.SiteSpec where
  name := "python: find_order_checked (PostgreSQL)"
  fmt := Blocks.Sql.postgres.format
  parts := ["SELECT * FROM orders WHERE id = ", .hole Blocks.Sql.digits]

end Demo.Python
