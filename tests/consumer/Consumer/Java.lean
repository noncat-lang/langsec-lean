import LangSec

/-!
# Model of `tests/consumer/java/OrderRepository.java`

MySQL queries. Uses a table guard, a custom validator with its proof, and a raw
string hole inside double quotes (MySQL strings).
-/

namespace Consumer.Java

open LangSec LangSec.Sql LangSec.Encoder LangSec.Validator

/-- `escapeMysql`: the replacements of its `switch`. -/
def escapeMysql : Table := .ofStrings
  [('\x00', "\\0"), ('\n', "\\n"), ('\r', "\\r"), ('\\', "\\\\"), ('\'', "\\'"),
   ('"', "\\\""), ('\x1a', "\\Z")]

/-- `isOrderId`: one to nine ASCII digits. -/
def isOrderId (v : List Char) : Bool := digitsUpTo 9 v

/-- `findByCustomer`: MySQL, the customer escaped by `escapeMysql`. -/
def findByCustomer : SiteSpec where
  name := "consumer java: OrderRepository.findByCustomer"
  dialect := .mysql
  pre := "SELECT * FROM orders WHERE customer = '"
  holes := [(.table '\'' escapeMysql, "'")]

/-- `findById`: MySQL, the id checked by `isOrderId`. -/
def findById : SiteSpec where
  name := "consumer java: OrderRepository.findById"
  dialect := .mysql
  pre := "SELECT * FROM orders WHERE id = "
  holes := [(.validator isOrderId (digitsUpTo_numSafe .mysql 9), "")]

/-- `findByStatus`: MySQL, the status put in double quotes without escaping. -/
def findByStatus : SiteSpec where
  name := "consumer java: OrderRepository.findByStatus"
  dialect := .mysql
  pre := "SELECT * FROM orders WHERE status = \""
  holes := [(.rawStr '"', "\"")]

end Consumer.Java
