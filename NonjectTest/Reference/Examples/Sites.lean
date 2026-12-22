import NonjectTest.Reference.Sql.Site
import NonjectTest.Reference.Examples.Encoders
import NonjectTest.Reference.Sql.Number

/-!
# Example query sites

A query site with a string hole and a number hole, proved safe for all values.
The rejected sites are in `NonjectTest/Site.lean`.
-/

namespace Nonject.Examples

open Nonject.Sql Nonject.Encoder Nonject.Validator

/-- The PostgreSQL query
`SELECT * FROM users WHERE name = '<name>' AND id = <id>;`
with the name written by quote doubling and the id checked by `digits`. -/
def userLookup : Site where
  pre := "SELECT * FROM users WHERE name = '".toList
  holes :=
    [ (.str '\'' quoteDoubling.encode, "' AND id = ".toList)
    , (.num digits, ";".toList) ]

/-- The tokens of `userLookup` for the values `name` and `id`. -/
def userLookupTokens (name id : List Char) : List Token :=
  [.word "SELECT".toList, .op '*', .word "FROM".toList, .word "users".toList,
   .word "WHERE".toList, .word "name".toList, .op '=', .str name,
   .word "AND".toList, .word "id".toList, .op '=', .num id, .op ';']

/-- **`userLookup` is injection-free.** For every name (without NUL, which PostgreSQL
text cannot contain) and every id the validator accepts, the query has exactly the
intended tokens, and the values appear only as the string and the number token. -/
theorem userLookup_safe (name id : List Char) (hname : Dialect.postgres.validValue name)
    (hid : digits id = true) :
    lexList .postgres (userLookup.render [name, id]) = .ok (userLookupTokens name id) := by
  have h := Site.sound (d := .postgres) (s := userLookup) (by decide) (vals := [name, id])
    ⟨⟨Table.stringSafe (by decide), hname⟩, ⟨digits_numSafe .postgres, hid⟩, trivial⟩
  have hs : (Site.skeleton .postgres userLookup).getD [] =
      [.tok (.word "SELECT".toList), .tok (.op '*'), .tok (.word "FROM".toList),
       .tok (.word "users".toList), .tok (.word "WHERE".toList), .tok (.word "name".toList),
       .tok (.op '='), .strHole [] [], .tok (.word "AND".toList), .tok (.word "id".toList),
       .tok (.op '='), .numHole, .tok (.op ';')] := by decide
  rw [h, hs]
  simp [fill, userLookupTokens]

end Nonject.Examples
