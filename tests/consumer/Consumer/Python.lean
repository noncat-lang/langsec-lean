import LangSec

/-!
# Model of `tests/consumer/python/app.py`

Built only from LangSec's building blocks (`Fmt.Blocks.Sql`), with the guards the
code uses written as a table and a regular validator, and user-side theorems about
one site (one of them checked by the kernel), to check that the public API works from
another project.
-/

namespace Consumer.Python

open LangSec LangSec.Core LangSec.Fmt LangSec.Encoder

/-- `escape_literal`: `s.replace("'", "''")`. -/
def escapeLiteral : Table := .ofStrings [('\'', "''")]

/-- One to `n` ASCII digits. -/
def digitsUpTo (n : Nat) : Regex :=
  let d : Regex := .cls (.oneOf "0123456789".toList)
  (List.replicate (n - 1) (Regex.opt d)).foldl .seq d

/-- `is_page_number`: `re.fullmatch(r"[0-9]{1,4}", s)`. -/
def isPageNumber : Guard := .regex (digitsUpTo 4)

/-- `find_customer`. -/
def findCustomer : Fmt.SiteSpec where
  name := "consumer: find_customer"
  fmt := Blocks.Sql.postgres.format
  parts := ["SELECT * FROM customers WHERE name = '", .hole (.table escapeLiteral), "'"]

/-- `list_orders`. -/
def listOrders : Fmt.SiteSpec where
  name := "consumer: list_orders"
  fmt := Blocks.Sql.postgres.format
  parts := ["SELECT * FROM orders ORDER BY id LIMIT 20 OFFSET ", .hole isPageNumber]

/-- `find_order_by_ref`: the reference is inserted without a check. -/
def findOrderByRef : Fmt.SiteSpec where
  name := "consumer: find_order_by_ref"
  fmt := Blocks.Sql.postgres.format
  parts := ["SELECT * FROM orders WHERE ref = ", .hole .raw]

/-- A user-side theorem, using only LangSec's public API: once `lake exe check` has
computed the verdict `proved`, every value `escape_literal` lets through gives a query
that lexes to the skeleton with the value in its place. -/
theorem findCustomer_safe {A : Analysis findCustomer.fmt Hole}
    (h : findCustomer.verdict = .proved A) {v : Val} (hv : findCustomer.Accepted v) :
    findCustomer.lexOf v = .ok (A.expected (guardSem findCustomer.fmt).read v) :=
  findCustomer.verdict_sound h hv

set_option maxRecDepth 100000 in
/-- The same statement with the verdict checked by the Lean kernel, not by the compiled
`lake exe check`. -/
theorem findCustomer_sound : findCustomer.Sound :=
  Fmt.SiteSpec.sound_of_isProved _ (by decide +kernel)

/-- The counterexample as a theorem, with the values `lake exe check --kernel` prints:
no skeleton fits both, so (R) fails. -/
theorem findOrderByRef_insecure : ¬ findOrderByRef.Sound :=
  Fmt.SiteSpec.not_sound_of_refutes _
    (.str "a".toList .nil)
    (.str "1 OR 1=1".toList .nil)
    (by decide +kernel)

end Consumer.Python
