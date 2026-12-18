import LangSec

/-!
# Model of `tests/consumer/typescript/catalog.ts`

MySQL queries. Uses a table guard, a custom validator whose proof the user
writes (via `NumSafe.mono`), and a hole inside a `LIKE` pattern, which v1
reports as not proved.
-/

namespace Consumer.TypeScript

open LangSec LangSec.Sql LangSec.Encoder LangSec.Validator

/-- `escapeString`: backslash, then single quote, escaped with a backslash. -/
def escapeString : Table := .ofStrings [('\\', "\\\\"), ('\'', "\\'")]

/-- `isPageSize`: `/^[1-9][0-9]{0,2}$/`. -/
def isPageSize (v : List Char) : Bool :=
  match v with
  | c :: _ => c != '0' && digitsUpTo 3 v
  | [] => false

/-- `isPageSize` accepts only what `digitsUpTo 3` accepts, so it is safe. -/
theorem isPageSize_numSafe : NumSafe .mysql isPageSize :=
  NumSafe.mono (fun v h => by
    cases v with
    | nil => simp [isPageSize] at h
    | cons c cs => simp only [isPageSize, Bool.and_eq_true] at h; exact h.2)
    (digitsUpTo_numSafe .mysql 3)

/-- `findByAuthor`: MySQL, the author escaped by `escapeString`. -/
def findByAuthor : SiteSpec where
  name := "consumer typescript: findByAuthor"
  dialect := .mysql
  pre := "SELECT * FROM books WHERE author = '"
  holes := [(.table '\'' escapeString, "'")]

/-- `listBooks`: MySQL, the page size checked by `isPageSize`. -/
def listBooks : SiteSpec where
  name := "consumer typescript: listBooks"
  dialect := .mysql
  pre := "SELECT * FROM books ORDER BY title LIMIT "
  holes := [(.validator isPageSize isPageSize_numSafe, "")]

/-- `searchByTitle`: the term sits inside a `LIKE` pattern, outside the v1 model. -/
def searchByTitle : SiteSpec where
  name := "consumer typescript: searchByTitle"
  dialect := .mysql
  pre := "SELECT * FROM books WHERE title LIKE '%"
  holes := [(.table '\'' escapeString, "%'")]

end Consumer.TypeScript
