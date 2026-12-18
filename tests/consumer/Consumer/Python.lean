import LangSec

/-!
# Model of `tests/consumer/python/app.py`

Uses the guards that need a proof from the user (`.encoder`, `.validator`), to
check that such proofs work from another project.
-/

namespace Consumer.Python

open LangSec LangSec.Sql LangSec.Encoder LangSec.Validator

/-- `escape_literal`: `s.replace("'", "''")`. -/
def escapeLiteral : Table := .ofStrings [('\'', "''")]

/-- `is_page_number`: `re.fullmatch(r"[0-9]{1,4}", s)`. -/
def isPageNumber (v : List Char) : Bool := digitsUpTo 4 v

/-- `find_customer`, with the encoder given as a function plus its proof. -/
def findCustomer : SiteSpec where
  name := "consumer: find_customer"
  dialect := .postgres
  pre := "SELECT * FROM customers WHERE name = '"
  holes := [(.encoder '\'' escapeLiteral.encode (Table.stringSafe (by decide)), "'")]

/-- `list_orders`, with a custom validator plus its proof. -/
def listOrders : SiteSpec where
  name := "consumer: list_orders"
  dialect := .postgres
  pre := "SELECT * FROM orders ORDER BY id LIMIT 20 OFFSET "
  holes := [(.validator isPageNumber (digitsUpTo_numSafe .postgres 4), "")]

/-- `find_order_by_ref`: the reference is inserted without a check. -/
def findOrderByRef : SiteSpec where
  name := "consumer: find_order_by_ref"
  dialect := .postgres
  pre := "SELECT * FROM orders WHERE ref = "
  holes := [(.rawNum, "")]

/-- A user-side theorem about one site, using only LangSec's public API. -/
theorem findCustomer_safe (name : List Char) (hv : Dialect.postgres.validValue name) :
    lexList .postgres (findCustomer.toSite.render [name]) =
      .ok (fill ((findCustomer.toSite.skeleton .postgres).getD []) [name]) :=
  Site.sound (by decide) ⟨⟨Table.stringSafe (by decide), hv⟩, trivial⟩

end Consumer.Python
