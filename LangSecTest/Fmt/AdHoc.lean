import LangSec.Examples.AdHoc

/-!
# Tests: building blocks and the ad hoc acceptance examples
-/

namespace LangSecTest.Fmt.AdHoc

open LangSec LangSec.Fmt LangSec.Fmt.Blocks LangSec.Fmt.Desc LangSec.Examples.AdHoc

def toks (D : Desc) (s : String) : Option (List (String × String)) :=
  match D.lex s with
  | .ok ts => some (ts.map fun t => (t.kind, String.ofList t.text))
  | .error _ => none

def fields (D : Desc) (s : String) : Option (List String) :=
  (toks D s).map (·.map (·.2))

-- The blocks on a few inputs (the CI comparison runs many more).
#guard fields Coreutils.lines "a\nb\n\n" == some ["a", "b", ""]
#guard fields Coreutils.lines "a\nb" == some ["a"]
#guard fields (Py.split ',') "a,,b," == some ["a", "", "b", ""]
#guard fields (Py.split ',') "" == some [""]
#guard fields Py.splitWs "  a b\t c\u3000" == some ["a", "b", "c"]
#guard fields Py.splitWs "  " == some []
#guard fields Py.splitlines "a\r\nb\r\rc\n" == some ["a", "b", "", "c"]
#guard fields Py.splitlines "" == some []
#guard toks Py.csvReader "a,\"b,\"\"c\"\r\n\n,x" ==
  some [("field", "a"), ("field", "b,\"c"), ("eor", ""), ("eor", ""), ("field", ""),
    ("field", "x"), ("eor", "")]
#guard toks Py.csvReader "\"a" == none
#guard ((Java.split ',').lex "a,,b,,").toOption.map (fun ts => (Java.splitResult ts).map (String.ofList ·.text))
  == some ["a", "", "b"]
#guard ((Java.split ',').lex ",").toOption.map (fun ts => (Java.splitResult ts).length) == some 0
#guard ((Java.split ',').lex "").toOption.map (fun ts => (Java.splitResult ts).length) == some 1
#guard toks vlsReader "d\\:x:\na\\x0ab\n\n" ==
  some [("header", "d:x"), ("name", "a\nb"), ("group", "")]

def status (s : SiteSpec) : String := s.verdict.status

def cxValue (s : SiteSpec) : Option String :=
  match s.verdict with
  | .counterexample cx => some (String.ofList cx.value)
  | _ => none

def cxMarked (s : SiteSpec) : Bool :=
  match s.verdict with
  | .counterexample cx => match cx.outcome with
    | .ok ts => ts.any s.fmt.marker
    | .error _ => false
  | _ => false

-- `ls | wc -l`
#guard status lsWcRaw == "counterexample"
#guard (cxValue lsWcRaw).any (·.contains '\n')
#guard status lsWcEscaped == "proved"
#guard status findPrint0 == "proved"

-- vls, bug B1: a name with `:` prints like a header.
#guard status vlsBuggy == "counterexample"
#guard cxMarked vlsBuggy
#guard status vlsFixed == "proved"

-- CSV in Python and Java.
#guard status pyJoinRaw == "counterexample"
#guard cxValue pyJoinRaw == some ","
#guard status pyJoinChecked == "not-proved"
#guard status pyJoinCheckedNonEmpty == "proved"
#guard status javaJoinChecked == "counterexample"
#guard cxValue javaJoinChecked == some ""
#guard status javaJoinNonEmpty == "proved"
-- Separators of several characters: the blocks, after `normalize`.
def fieldsOf (D : Desc) (t : String) : Option (List String) :=
  match Core.Lexer.lexList D.lexer t.toList with
  | .ok ts => some ((D.normalize ts).map fun tk => String.ofList tk.text)
  | .error _ => none

#guard fieldsOf (Py.splitOn ", ") "a, b,, c, " == some ["a", "b,", "c", ""]
#guard fieldsOf (Py.splitOn "aab") "xaaabyaab" == some ["xa", "y", ""]
#guard fieldsOf (Py.splitOn "--") "a---b" == some ["a", "-b"]
#guard fieldsOf (Java.splitOn ", ") "a, b, , " == some ["a", "b"]
#guard fieldsOf (Java.splitOn ", ") "a, ," == some ["a", ","]
#guard (avoiding ", ").accepts "a,b c,".toList && !(avoiding ", ").accepts "a, b".toList
#guard !(nonEmptyOf (avoiding ", ")).accepts [] && (nonEmptyOf (avoiding ", ")).accepts [',']
-- The verdicts.
#guard status pyJoinCommaSpaceRaw == "counterexample"
#guard status pyJoinCommaSpace == "proved"
#guard status javaJoinCommaSpace == "proved"
#guard status pyJoinDashes == "counterexample"
#guard (cxValue pyJoinDashes).any (·.toList.getLast? == some '-')
#guard status pyCsvRow == "proved"
#guard status pyCsvRows == "proved"
#guard status pyCsvOneField == "proved"
#guard status pyCsvOneFieldBare == "counterexample"
#guard cxValue pyCsvOneFieldBare == some ""

-- No visible consumer.
#guard status reportLine == "counterexample"
#guard reportLine.hints.length == 2
#guard status reportLineNoContract == "no-contract"
#guard pyJoinRaw.hints.isEmpty

end LangSecTest.Fmt.AdHoc
