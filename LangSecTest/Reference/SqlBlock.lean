import LangSecTest.Reference.Compare
import LangSec.Fmt.Blocks.Sql
import LangSecTest.Reference.Sql.Lexer

/-!
# The SQL blocks against the version 1 SQL model

No allowed differences: PostgreSQL block comments nest to any depth in both.
-/

namespace LangSecTest.Reference.SqlBlock

open LangSec LangSec.Fmt.Desc LangSec.Fmt.Blocks

def mapTok : LangSec.Sql.Token → Tok
  | .word s => ⟨"word", s⟩
  | .quotedIdent s => ⟨"ident", s⟩
  | .str s => ⟨"str", s⟩
  | .num s => ⟨"num", s⟩
  | .param s => ⟨"param", s⟩
  | .op c => ⟨"op", [c]⟩
  | .comment => ⟨"comment", []⟩

def oracle (d : LangSec.Sql.Dialect) (t : List Char) : Result :=
  match LangSec.Sql.lexList d t with
  | .ok ts => .ok (ts.map mapTok)
  | .error e => .error (reprStr e)

def allowed (_ : List Char) : Result → Result → Bool := fun _ _ => false

def alpha : List Char :=
  ['\'', '"', '`', '\\', '-', '/', '*', '#', '$', '?', '.', 'e', '1', '\n', '\r', ' ', '\x00',
   ';', 'é', 'x', '!', '+', '\t']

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

-- A small run here; `lake exe reference-compare` runs a large one.
#guard accepted Sql.postgres (oracle .postgres) (pgCases 2 300) > 200
#guard accepted Sql.mysql (oracle .mysql) (myCases 2 300) > 200
#guard diffs 2 300 |>.isEmpty

end LangSecTest.Reference.SqlBlock
