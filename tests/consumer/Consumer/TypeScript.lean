import LangSec

/-!
# Model of `tests/consumer/typescript/catalog.ts`

MySQL queries. Uses a table guard, a regular validator, a hole inside a `LIKE`
pattern, and a hole in identifier position.
-/

namespace Consumer.TypeScript

open LangSec LangSec.Core LangSec.Fmt LangSec.Encoder

/-- `escapeString`: backslash, then single quote, escaped with a backslash. -/
def escapeString : Table := .ofStrings [('\\', "\\\\"), ('\'', "\\'")]

/-- `isPageSize`: `/^[1-9][0-9]{0,2}$/`. -/
def isPageSize : Guard :=
  let d : Regex := .cls (.oneOf "0123456789".toList)
  .regex (.seq (.cls (.oneOf "123456789".toList)) (.seq (.opt d) (.opt d)))

/-- `findByAuthor`: MySQL, the author escaped by `escapeString`. -/
def findByAuthor : Fmt.SiteSpec where
  name := "consumer typescript: findByAuthor"
  fmt := Blocks.Sql.mysql.format
  parts := ["SELECT * FROM books WHERE author = '", .hole (.table escapeString), "'"]

/-- `listBooks`: MySQL, the page size checked by `isPageSize`. -/
def listBooks : Fmt.SiteSpec where
  name := "consumer typescript: listBooks"
  fmt := Blocks.Sql.mysql.format
  parts := ["SELECT * FROM books ORDER BY title LIMIT ", .hole isPageSize]

/-- `searchByTitle`: the term sits inside a `LIKE` pattern, with `%` around it. -/
def searchByTitle : Fmt.SiteSpec where
  name := "consumer typescript: searchByTitle"
  fmt := Blocks.Sql.mysql.format
  parts := ["SELECT * FROM books WHERE title LIKE '%", .hole (.table escapeString), "%'"]

/-- `sortBooks`: the column name is pasted after `ORDER BY`, outside any literal. The
escaper does not stop a value from writing more SQL there (`1 OR 1=1`), so this is a
counterexample. -/
def sortBooks : Fmt.SiteSpec where
  name := "consumer typescript: sortBooks"
  fmt := Blocks.Sql.mysql.format
  parts := ["SELECT * FROM books ORDER BY ", .hole (.table escapeString)]

end Consumer.TypeScript
