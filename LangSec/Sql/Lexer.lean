/-!
# SQL lexer model

Token-level model of SQL, parameterised by dialect (see `docs/design.md`, §3).
Planned dialects for v1:

* standard SQL / PostgreSQL: `'...'`, a quote is escaped by doubling it;
* MySQL with default settings: backslash escapes in addition.

Not implemented yet.
-/

namespace LangSec.Sql

/-- The SQL dialects covered by v1. -/
inductive Dialect where
  | postgres
  | mysql
  deriving Repr, DecidableEq

end LangSec.Sql
