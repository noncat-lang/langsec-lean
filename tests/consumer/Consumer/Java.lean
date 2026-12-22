import Nonject

/-!
# Model of `tests/consumer/java/OrderRepository.java`

MySQL queries. Uses a table guard, a regular validator, and a raw string hole
inside double quotes (MySQL strings).
-/

namespace Consumer.Java

open Nonject Nonject.Core Nonject.Fmt Nonject.Encoder

/-- `escapeMysql`: the replacements of its `switch`. -/
def escapeMysql : Table := .ofStrings
  [('\x00', "\\0"), ('\n', "\\n"), ('\r', "\\r"), ('\\', "\\\\"), ('\'', "\\'"),
   ('"', "\\\""), ('\x1a', "\\Z")]

/-- `isOrderId`: one to nine ASCII digits. -/
def isOrderId : Guard :=
  let d : Regex := .cls (.oneOf "0123456789".toList)
  .regex ((List.replicate 8 (Regex.opt d)).foldl .seq d)

/-- `findByCustomer`: MySQL, the customer escaped by `escapeMysql`. -/
def findByCustomer : Fmt.SiteSpec where
  name := "consumer java: OrderRepository.findByCustomer"
  fmt := Blocks.Sql.mysql.format
  parts := ["SELECT * FROM orders WHERE customer = '", .hole (.table escapeMysql), "'"]

/-- `findById`: MySQL, the id checked by `isOrderId`. -/
def findById : Fmt.SiteSpec where
  name := "consumer java: OrderRepository.findById"
  fmt := Blocks.Sql.mysql.format
  parts := ["SELECT * FROM orders WHERE id = ", .hole isOrderId]

/-- `findByStatus`: MySQL, the status put in double quotes without escaping. -/
def findByStatus : Fmt.SiteSpec where
  name := "consumer java: OrderRepository.findByStatus"
  fmt := Blocks.Sql.mysql.format
  parts := ["SELECT * FROM orders WHERE status = \"", .hole .raw, "\""]

end Consumer.Java
