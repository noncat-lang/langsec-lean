import LangSec.Core.Table

/-!
# SQL encoders

Real-world SQL escapers as tables. Their guards for the SQL blocks are in
`LangSec/Fmt/Blocks/Encoders.lean`.
-/

namespace LangSec.Encoder

/-- Double every single quote. The usual escaper for standard SQL. -/
def quoteDoubling : Table := .ofStrings [('\'', "''")]

/-- Escape backslash and single quote with a backslash. -/
def backslashEscape : Table := .ofStrings [('\\', "\\\\"), ('\'', "\\'")]

/-- The characters MySQL's `mysql_real_escape_string` escapes, and how
(MySQL C API documentation, `mysql_real_escape_string()`). -/
def mysqlRealEscapeString : Table := .ofStrings
  [('\x00', "\\0"), ('\n', "\\n"), ('\r', "\\r"), ('\\', "\\\\"), ('\'', "\\'"),
   ('"', "\\\""), ('\x1a', "\\Z")]

end LangSec.Encoder
