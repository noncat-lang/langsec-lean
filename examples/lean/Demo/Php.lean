import Nonject

/-!
# Model of `examples/php/app.php`

One `SiteSpec` per query-building function. The guards describe what the code does, as
confirmed by `lake exe difftest` with `examples/php/adapter.php`.
-/

namespace Demo.Php

open Nonject Nonject.Fmt Nonject.Encoder

/-- `escape_sql_string`: `str_replace("'", "''", $s)`. -/
def escapeSqlString : Table := .ofStrings [('\'', "''")]

/-- `find_user_by_name`: PostgreSQL, the name escaped by `escape_sql_string`. -/
def findUserByName : Fmt.SiteSpec where
  name := "php: find_user_by_name (PostgreSQL)"
  fmt := Blocks.Sql.postgres.format
  parts := ["SELECT id, name FROM users WHERE name = '", .hole (.table escapeSqlString), "'"]

/-- `find_user_by_name_mysql`: the same query and escaper, in MySQL. -/
def findUserByNameMysql : Fmt.SiteSpec where
  name := "php: find_user_by_name_mysql (MySQL)"
  fmt := Blocks.Sql.mysql.format
  parts := ["SELECT id, name FROM users WHERE name = '", .hole (.table escapeSqlString), "'"]

/-- `find_order`: PostgreSQL, the id inserted without a check. -/
def findOrder : Fmt.SiteSpec where
  name := "php: find_order (PostgreSQL)"
  fmt := Blocks.Sql.postgres.format
  parts := ["SELECT * FROM orders WHERE id = ", .hole .raw]

/-- `find_order_checked`: PostgreSQL, the id checked by `is_valid_id`, modelled as
`digits`. The differential test shows that this model is wrong: `$` in
`preg_match('/^\d+$/', $s)` also matches before a newline at the end. -/
def findOrderChecked : Fmt.SiteSpec where
  name := "php: find_order_checked (PostgreSQL)"
  fmt := Blocks.Sql.postgres.format
  parts := ["SELECT * FROM orders WHERE id = ", .hole Blocks.Sql.digits]

/-- `find_order_cast`: PostgreSQL, `(int) $id`. -/
def findOrderCast : Fmt.SiteSpec where
  name := "php: find_order_cast (PostgreSQL)"
  fmt := Blocks.Sql.postgres.format
  parts := ["SELECT * FROM orders WHERE id = ", .hole Blocks.Php.int]

end Demo.Php
