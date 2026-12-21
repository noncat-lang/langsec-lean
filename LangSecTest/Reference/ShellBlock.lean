import LangSecTest.Reference.Compare
import LangSec.Fmt.Blocks.Shell
import LangSecTest.Reference.Shell.Lang
import LangSecTest.Fmt.Shell

/-!
# The shell block against the version 1 shell model

Allowed differences (see `LangSec/Fmt/Blocks/Shell.lean`): version 1 also rejects quoted
keywords as the command name, and also reads quoted digits as an IO number.
-/

namespace LangSecTest.Reference.ShellBlock

open LangSec LangSec.Fmt.Desc LangSec.Fmt.Blocks

def mapTok : LangSec.Shell.Tok → Tok
  | .word s => ⟨"word", s⟩
  | .op c => ⟨"op", [c]⟩
  | .ioNum s => ⟨"io", s⟩

def oracle (t : List Char) : Result :=
  match Core.Lexer.lexList LangSec.Shell.lexer t with
  | .ok ts => .ok (ts.map mapTok)
  | .error e => .error (LangSec.Shell.errText e)

def quoted (t : List Char) : Bool := t.any fun c => c == '\'' || c == '"' || c == '\\'

def allowed (t : List Char) : Result → Result → Bool
  | .ok _, .error e => quoted t && (e.splitOn "shell keyword as the command name").length > 1
  | .ok b, .ok o =>
    quoted t && b == o.map fun x => if x.kind == "io" then { x with kind := "word" } else x
  | _, _ => false

def cases (n count : Nat) : List (List Char) :=
  texts Sh.command ['\'', '"', '\\', ';', '<', '>', '#', '=', '\n', '2', 'i', 'f', '$', '*', '|', '(', '\t', '\x00', '`', 'é'] n count

def acceptedCount (n count : Nat) : Nat := accepted Sh.command oracle (cases n count)

def diffs (n count : Nat) : List Diff := compare Sh.command oracle allowed (cases n count)

-- A small run here; `lake exe reference-compare` runs a large one.
#guard accepted Sh.command oracle (cases 2 300) > 300
#guard diffs 2 300 |>.isEmpty

/-! ## The same verdicts on the sites of `LangSecTest.Fmt.Shell` -/

def sites : List Fmt.SiteSpec :=
  open LangSecTest.Fmt in
  [convert, pingRaw, headN, rmMany, echoJoined, echoDigitsMaybeEmpty,
   echoDigitsMaybeEmptyNonEmpty, echoJoinedNonEmpty, rawInList, noContract]

def onBlock (s : Fmt.SiteSpec) : Fmt.SiteSpec := { s with fmt := Sh.command.format }

#guard sites.all fun s => s.verdict.status == (onBlock s).verdict.status

end LangSecTest.Reference.ShellBlock
