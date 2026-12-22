import NonjectTest.Reference.Compare
import Nonject.Fmt.Blocks.Sql
import NonjectTest.Reference.Sql.Lexer

/-!
# The SQL blocks against the version 1 SQL model

PostgreSQL block comments nest to any depth in both. The differences:

* the block reads the sign of a number where only an operand can follow (`= -5`) as part
  of the number, version 1 always as an operator: the block's number is split before the
  comparison (`splitSign`);
* PostgreSQL: a cast after such a number (`= -5::int`), or after any number and a comment
  (`5/**/::int`), is an error in the block.
-/

namespace NonjectTest.Reference.SqlBlock

open Nonject Nonject.Fmt.Desc Nonject.Fmt.Blocks

def mapTok : Nonject.Sql.Token → Tok
  | .word s => ⟨"word", s⟩
  | .quotedIdent s => ⟨"ident", s⟩
  | .str s => ⟨"str", s⟩
  | .num s => ⟨"num", s⟩
  | .param s => ⟨"param", s⟩
  | .op c => ⟨"op", [c]⟩
  | .comment => ⟨"comment", []⟩

def oracle (d : Nonject.Sql.Dialect) (t : List Char) : Result :=
  match Nonject.Sql.lexList d t with
  | .ok ts => .ok (ts.map mapTok)
  | .error e => .error (reprStr e)

/-- The tokens with the sign of a number as an operator of its own. -/
def splitSign (ts : List Tok) : List Tok :=
  ts.flatMap fun t =>
    match t with
    | ⟨"num", '-' :: n⟩ => [⟨"op", ['-']⟩, ⟨"num", n⟩]
    | t => [t]

/-- A `:` after a number that has a sign, or that a comment follows. -/
def hasCast : List Tok → Bool
  | ⟨"op", ['-']⟩ :: ⟨"num", _⟩ :: ⟨"op", [':']⟩ :: _ => true
  | ⟨"num", _⟩ :: ⟨"comment", c⟩ :: rest =>
    (rest.dropWhile (·.kind == "comment")).head? == some ⟨"op", [':']⟩ ||
      hasCast (⟨"comment", c⟩ :: rest)
  | _ :: rest => hasCast rest
  | [] => false

def allowed (_ : List Char) : Result → Result → Bool
  | .ok b, .ok o => splitSign b == o
  | .error e, .ok o => (e.splitOn "a cast after a number").length > 1 && hasCast o
  | _, _ => false

def alpha : List Char :=
  ['\'', '"', '`', '\\', '-', '/', '*', '#', '$', '?', '.', 'e', '1', '\n', '\r', ' ', '\x00',
   ';', 'é', 'x', '!', '+', '\t', '=', '(', ')', ':', '|']

def pgCases (n count : Nat) : List (List Char) :=
  texts Sql.postgres alpha n count ++
    (["/*/*/*/*/*/*/*/* */*/*/*/*/*/*/*/", "/*/*/*/*/*/*/*/*/* */*/*/*/*/*/*/*/*/",
      "SELECT /* a /* b */ c */ 1", "/* /* */", "/* */ */", "/**/*/"].map String.toList) ++
    -- Deep nesting, balanced and not.
    [30, 100].flatMap fun k =>
      let o := List.replicate k "/*" |> String.join
      let c := List.replicate k "*/" |> String.join
      [s!"SELECT {o} x {c} 1", s!"{o} x {String.join (List.replicate (k - 1) "*/")}",
       s!"{o}{c}*/"].map String.toList
def myCases (n count : Nat) : List (List Char) := texts Sql.mysql alpha n count (seed := 2)

def diffs (n count : Nat) : List Diff :=
  compare Sql.postgres (oracle .postgres) allowed (pgCases n count) ++
  compare Sql.mysql (oracle .mysql) allowed (myCases n count)

/-- Where a sign belongs to the number, and where it does not. -/
def signs (D : Desc) (t : String) : List String :=
  match Core.Lexer.lexList D.lexer t.toList with
  | .ok ts => (ts.filter (·.kind == "num")).map fun t => String.ofList t.text
  | .error _ => ["error"]

#guard [Sql.postgres, Sql.mysql].all fun D =>
  ["a = -5", "a =-5", "a>-5", "a <= -5", "a IN (-5)", "a IN (b,-5)", "a * -5", "a - -5",
   "a + -5", "a / -5", "a != -5", "a | -5", "a =/* c */-5", "a = -- c\n-5", "a != \n -5"].all
    (signs D · == ["-5"])
#guard [Sql.postgres, Sql.mysql].all fun D =>
  ["a -5", "a - 5", "a-5", "LIMIT -5", "-5", "(a) -5", "a = - 5", "a !=-5", "a |-5", "a @-5",
   "a %=-5", "'x' -5", "; -5"].all (signs D · == ["5"])
#guard [Sql.postgres, Sql.mysql].all fun D =>
  signs D "a = 5 -5" == ["5", "5"] && signs D "a = -5 -5" == ["-5", "5"] &&
  signs D "a = -1.5e-3" == ["-1.5e-3"] && signs D "a = -- 5" == []
#guard ["a = -5::int", "a = -5 ::int", "a = -5/* c */::int", "a = -5 -- c\n :: int"].all
  (signs Sql.postgres · == ["error"])
#guard signs Sql.postgres "a = 5/* c */::int" == ["error"]
#guard signs Sql.mysql "a = @ -5" == ["5"] && signs Sql.postgres "a = @ -5" == ["-5"]
#guard signs Sql.postgres "a = 5 ::int"  == ["5"]
#guard signs Sql.postgres "a = 5::int" == ["5"] && signs Sql.postgres "a = (-5)::int" == ["-5"]

-- A small run here; `lake exe reference-compare` runs a large one.
#guard accepted Sql.postgres (oracle .postgres) (pgCases 2 300) > 200
#guard accepted Sql.mysql (oracle .mysql) (myCases 2 300) > 200
#guard diffs 2 300 |>.isEmpty

end NonjectTest.Reference.SqlBlock
