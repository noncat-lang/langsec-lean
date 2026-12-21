import LangSecTest.Reference.Examples.Sites

/-!
# Tests for query sites

The safe example is a theorem in `LangSec/Examples/Sites.lean`. Here: sites the
analysis must reject, with the reason, and a site whose position is fine but
whose guard is not safe.
-/

namespace LangSecTest.Site

open LangSec LangSec.Sql LangSec.Encoder LangSec.Validator LangSec.Examples

/-- A site with one hole. -/
def site1 (pre : String) (g : Guard) (post : String) : Site :=
  ⟨pre.toList, [(g, post.toList)]⟩

def strG : Guard := .str '\'' quoteDoubling.encode
def numG : Guard := .num digits

/-- The analysis rejects the site because of the position of hole `i`. -/
def rejectsHole (d : Dialect) (s : Site) (i : Nat) : Bool :=
  match analyze d s with
  | .error (.holeContext j _) => j == i
  | _ => false

/-- The analysis rejects the site because of the text after hole `i`. -/
def rejectsAfter (d : Dialect) (s : Site) (i : Nat) : Bool :=
  match analyze d s with
  | .error (.afterHole j _) => j == i
  | _ => false

/-! ## Accepted -/

#guard userLookup.check .postgres
#guard userLookup.check .mysql
#guard (site1 "SELECT * FROM t WHERE id = " numG "").check .postgres
#guard (site1 "SELECT * FROM t WHERE id IN (" numG ")").check .postgres
#guard (site1 "SELECT * FROM t WHERE name = '" strG "'").check .postgres
#guard (site1 "UPDATE t SET a = '" strG "' WHERE id = 1").check .postgres
-- A string hole in the middle of a literal, with constant text around it.
#guard (site1 "SELECT * FROM t WHERE name LIKE '%" strG "%'").check .postgres
#guard (site1 "SELECT * FROM t WHERE name LIKE 'a''b%" strG "%c''d'").check .postgres
#guard (site1 "SELECT 'x" strG "'").check .postgres
#guard (site1 "SELECT '" strG "y' AS z").check .mysql
-- The skeleton keeps the constant text of the literal.
#guard ((site1 "SELECT 'a''" strG "%'").skeleton .postgres).map (·.drop 1) ==
  some [.strHole "a'".toList "%".toList]

/-! ## Rejected: the hole is in the wrong position -/

-- A string hole without quotes: the value would be SQL code.
#guard rejectsHole .postgres (site1 "SELECT * FROM t WHERE name = " strG "") 0
-- A number hole inside quotes.
#guard rejectsHole .postgres (site1 "SELECT * FROM t WHERE id = '" numG "'") 0
-- A string hole inside a double-quoted identifier in PostgreSQL.
#guard rejectsHole .postgres (site1 "SELECT * FROM \"" (.str '"' quoteDoubling.encode) "\"") 0
-- A number hole directly after a minus sign.
#guard rejectsHole .postgres (site1 "SELECT * FROM t WHERE id = -" numG "") 0
-- A hole inside a comment.
#guard rejectsHole .postgres (site1 "SELECT 1 -- " numG "\n") 0
-- The second hole is wrong, the first is fine.
#guard rejectsHole .postgres
  ⟨"SELECT * FROM t WHERE a = ".toList, [(numG, " AND b = ".toList), (numG, "x".toList)]⟩ 0 == false
#guard rejectsHole .postgres
  ⟨"SELECT * FROM t WHERE a = ".toList, [(numG, " AND b = '".toList), (numG, "'".toList)]⟩ 1

/-! ## Rejected: the text after the hole could merge with the value -/

-- `e5` after a number hole would extend the number.
#guard rejectsAfter .postgres (site1 "SELECT * FROM t WHERE id = " numG "e5") 0
-- A letter after a number hole.
#guard rejectsAfter .postgres (site1 "SELECT * FROM t WHERE id = " numG "abc") 0
-- A doubled quote right after the closing quote.
#guard rejectsAfter .postgres (site1 "SELECT '" strG "''") 0
-- No closing quote.
#guard rejectsAfter .postgres (site1 "SELECT '" strG " FROM t") 0
-- Two holes in one literal.
#guard rejectsAfter .postgres
  ⟨"SELECT '".toList, [(strG, "-".toList), (strG, "'".toList)]⟩ 0
-- An open escape at the end of the text inside a MySQL literal.
#guard rejectsAfter .mysql (site1 "SELECT '" (.str '\'' mysqlRealEscapeString.encode) "\\") 0

/-! ## Position fine, guard not safe -/

-- In MySQL the site is analysed without complaint, but quote doubling is not a safe
-- encoder there: the guard fails `Table.check`, with the counterexample `\`.
#guard userLookup.check .mysql
#guard Table.violation .mysql '\'' quoteDoubling == some '\\'
-- The attack on the full site.
#guard match lexList .mysql (userLookup.render ["\\' OR 1=1 -- ".toList, "1".toList]) with
  | .ok toks => toks.contains (.word "OR".toList)
  | .error _ => false

end LangSecTest.Site
