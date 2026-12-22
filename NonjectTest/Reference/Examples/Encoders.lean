import NonjectTest.Reference.Sql.Table
import Nonject.Encoder.Sql

/-!
# Example tables

Real-world escapers as tables. For each one, the safe cases are proved here with
`Table.stringSafe` and `decide`; no table needs a proof of its own. The unsafe
cases, with their counterexamples, are in `NonjectTest/Encoder/Table.lean`.
-/

namespace Nonject.Examples

open Nonject.Sql Nonject.Encoder

/-- Quote doubling is safe for `'...'` in PostgreSQL. -/
theorem quoteDoubling_postgres : StringSafe .postgres '\'' quoteDoubling.encode :=
  Table.stringSafe (by decide)

/-- Backslash escaping is safe for `'...'` in MySQL. -/
theorem backslashEscape_mysql : StringSafe .mysql '\'' backslashEscape.encode :=
  Table.stringSafe (by decide)

/-- `mysql_real_escape_string` is safe for `'...'` in MySQL. -/
theorem mysqlRealEscapeString_mysql_single : StringSafe .mysql '\'' mysqlRealEscapeString.encode :=
  Table.stringSafe (by decide)

/-- `mysql_real_escape_string` is safe for `"..."` in MySQL. -/
theorem mysqlRealEscapeString_mysql_double : StringSafe .mysql '"' mysqlRealEscapeString.encode :=
  Table.stringSafe (by decide)

/-- The round trip, stated on the whole query: in PostgreSQL, `'` ++ quote doubling of
`v` ++ `'` lexes to exactly one string token with content `v`. -/
theorem quoteDoubling_postgres_lex (v : List Char) (hv : Dialect.postgres.validValue v) :
    lexList .postgres (['\''] ++ quoteDoubling.encode v ++ ['\'']) = .ok [.str v] :=
  Table.lex_quoted (by decide) (by decide) v hv

end Nonject.Examples
