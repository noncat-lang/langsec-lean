import LangSecTest.Reference.Sql.Number

/-!
# Tests for number validators

The safety theorems are in `LangSec/Validator/Number.lean`. Here: which values
the validators accept, and what an unvalidated number context lets through.
-/

namespace LangSecTest.Validator

open LangSec.Sql LangSec.Validator

def acc (f : List Char → Bool) (s : String) : Bool := f s.toList

/-! ## `digits` -/

#guard acc digits "0"
#guard acc digits "42"
#guard acc digits "007"
#guard !acc digits ""
#guard !acc digits "-5"
#guard !acc digits "1.5"
#guard !acc digits "1e5"
#guard !acc digits " 1"
#guard !acc digits "1 OR 1=1"
#guard !acc digits "1;DROP TABLE users"
-- Non-ASCII digits are not ASCII digits.
#guard !acc digits "١٢"

/-! ## `digitsUpTo` -/

#guard acc (digitsUpTo 3) "123"
#guard !acc (digitsUpTo 3) "1234"
#guard !acc (digitsUpTo 3) ""

/-! ## Without a validator -/

-- `id = <hole>` with the value `1 OR 1=1`: the value becomes four tokens.
#guard [Dialect.postgres, .mysql].all fun d =>
  match lex d "SELECT * FROM t WHERE id = 1 OR 1=1" with
  | .ok toks => toks == [.word "SELECT".toList, .op '*', .word "FROM".toList, .word ['t'],
      .word "WHERE".toList, .word "id".toList, .op '=', .num ['1'], .word "OR".toList,
      .num ['1'], .op '=', .num ['1']]
  | .error _ => false

end LangSecTest.Validator
