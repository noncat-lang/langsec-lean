import Nonject.Examples.AdHoc

/-!
# Tests: building blocks and the ad hoc acceptance examples
-/

namespace NonjectTest.Fmt.AdHoc

open Nonject Nonject.Fmt Nonject.Fmt.Blocks Nonject.Fmt.Desc Nonject.Examples.AdHoc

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

-- Lossy tables: `Content-Disposition`, control characters dropped.
#guard toks contentDisposition "attachment; filename=\"a\\\"\\b\";x=1" ==
  some [("type", "attachment"), ("name", "filename"), ("value", "a\"b"), ("name", "x"), ("value", "1")]
#guard toks contentDisposition "attachment; filename=\"a\"b\"" == none
#guard toks contentDisposition "attachment; filename=\"a\nb\"" == none
#guard dropControls.normalize "a\nb\"\x7f".toList == "ab\"".toList
#guard status downloadRaw == "counterexample"
#guard status downloadDropControls == "proved"

def download (t : Encoder.Table) : SiteSpec :=
  { downloadRaw with parts := ["attachment; filename=\"", .hole (.table t), "\""] }

-- `subst` must say what is read back: without it the value would have to come back.
#guard status (download { dropControls with subst := [] }) != "proved"
-- Dropping one of the two characters of an escape: `"` or `\` written as `\` alone.
#guard cxValue (download { entries := ('"', ['\\']) :: dropControls.entries, subst := ('"', []) :: dropControls.subst }) == some "\""
#guard cxValue (download { entries := ('\\', ['\\']) :: dropControls.entries, subst := ('\\', []) :: dropControls.subst }) == some "\\"
-- Several characters for one: `ü` as `ue`, read back as `ue`, not as something else.
def transliterate (d : String) : Encoder.Table :=
  { entries := ('ü', "ue".toList) :: dropControls.entries, subst := ('ü', d.toList) :: dropControls.subst }
#guard status (download (transliterate "ue")) == "proved"
#guard status (download (transliterate "eu")) != "proved"
#guard status (download (transliterate "u")) != "proved"
#guard (transliterate "ue").normalize "Tür\x00".toList == "Tuer".toList
-- A non-empty value may be written as nothing, and Java's `split` drops an empty last field.
def javaDrop (drop : List Char) : SiteSpec :=
  let t : Encoder.Table := ⟨drop.map (·, []), drop.map (·, [])⟩
  let field : Guard := .branches [{ cond := .plus (.cls (.noneOf [','])), codec := .table t }]
  { javaJoinNonEmpty with parts := [.join "," [.hole field] (nonEmpty := true)] }
#guard status (javaDrop []) == "proved"
#guard cxValue (javaDrop ['\x01']) == some "\x01"

-- Rewriting: the first rule that fits, from left to right, once.
def replaced (rules : List (String × String)) (s : String) : String :=
  String.ofList ((Guard.replace rules .raw).encode s.toList)
#guard replaced [("\r\n", "\n")] "a\r\nb\rc\nd\r\r\n\n" == "a\nb\rc\nd\r\n\n"
#guard replaced [("\r\n", "\n"), ("\r", "\n")] "\r\r\n\n\r" == "\n\n\n\n"
#guard replaced [("ab", "b"), ("a", "x")] "aabab" == "xbb"
#guard replaced [("aa", "a")] "aaaaa" == "aaa"
#guard replaced [("", "x")] "ab" == "ab"
#guard String.ofList ((Guard.replace [("b", "c")] (.replace [("c", "d")] .raw)).encode "abc".toList) == "add"

-- Server-sent events: `\r\n` as a unit.
#guard toks serverSentEvents "event:m\ndata: a\ndata:b\ndata\n\n" == none
#guard toks serverSentEvents "event:m\ndata: a\ndata:b\n\ndata:\n\n" ==
  some [("event", "m"), ("data", "a\nb"), ("data", "")]
#guard toks serverSentEvents "data: a\n" == none
#guard status sseData == "proved"
#guard String.ofList (sseData.plainText (.str "a\r\nb\rc".toList .nil)) ==
  "event:message\ndata: a\ndata: b\ndata: c\n\n"
#guard sseData.guards.map (fun g => String.ofList (g.read "a\r\nb\rc".toList)) == ["a\nb\nc"]
#guard cxValue sseDataNewlineOnly == some "\r"
-- The check covers every value of the inner guard: a rule does not replace a table entry.
-- There is no attack here, so the answer is "not proved", not a counterexample.
def sse (g : Guard) : SiteSpec := { sseData with parts := ["data: ", .hole g, "\n\n"] }
#guard status (sse (.replace [("\n", "\ndata: "), ("\r", "\ndata: ")] .raw)) == "not-proved"
#guard status (sse (.replace [("\r\n", "\n")] (.table { dataLines with subst := [] }))) != "proved"
-- What a rule writes must be a value the consumer can get at all.
#guard status { vlsFixed with parts := [.hole (.replace [("a", "b")] (vlsName true)), "\n"] } == "proved"
#guard status { vlsFixed with parts := [.hole (.replace [("a", "Ω")] (vlsName true)), "\n"] } != "proved"
-- A nested site: rewriting its whole text may fit across its holes, so it is not proved;
-- rewriting the value of an inner hole is fine.
def nested (outer inner : Guard) : SiteSpec :=
  { sseData with parts := ["data: ", .nest (Py.split ',').format ["x,", .hole inner] outer, "\n\n"] }
def noComma : Guard := .regex (.star (.cls (.noneOf [','])))
#guard status (nested (.table dataLines) noComma) == "proved"
#guard status (nested (.replace [("\r\n", "\n")] (.table dataLines)) noComma) == "not-proved"
#guard status (nested (.table dataLines) (.replace [("\r\n", "\n")] noComma)) == "proved"

-- A CSV record as a log line: the outer layer sees what the CSV guards can write.
#guard status csvLog == "proved"
#guard status csvLogUnchecked == "counterexample"
#guard csvFieldOneLine.outRegex.accepts "a b".toList
#guard csvFieldOneLine.outRegex.accepts "\"a,\"\"b\"".toList
#guard !csvFieldOneLine.outRegex.accepts "\"a\"b\"".toList
#guard !csvFieldOneLine.outRegex.accepts "\"a\nb\"".toList

-- The image of a condition, by codec.
section
open Nonject.Core
def img (k : Codec) (re : String) (w : String) : Bool :=
  match Regex.parse re with
  | .ok r => (k.outRegex r).accepts w.toList
  | .error _ => false
def tab : Codec := .table (.ofStrings [('"', "\"\""), ('a', "xy")])
#guard img tab "[^b]*" "\"\"xyc" && !img tab "[^b]*" "a" && !img tab "[^b]*" "b" && !img tab "[^b]*" "\""
#guard img tab "[ab]c" "xyc" && img tab "[ab]c" "bc" && !img tab "[ab]c" "ac" && !img tab "[ab]c" "c"
#guard img tab "a{2}|b" "xyxy" && img tab "a{2}|b" "b" && !img tab "a{2}|b" "xy"
-- Two tables, one after the other: `a` as `xy`, then `x` as `&x;`.
def twice : Codec := .comp tab (.ofStrings [('x', "&x;")])
#guard img twice "[^b]" "&x;y" && img twice "[^b]" "&x;" && !img twice "[^b]" "xy" && !img twice "[^b]" "x"
-- Escapes: whole ones, one or more for one character, also in a repetition.
def js : Codec := .uescape (.ofStrings [('"', "\\\""), ('\\', "\\\\")])
#guard img js "[^b]" "\\u00e9" && img js "[^b]" "\\ud83d\\ude00" && !img js "[^b]" "" && !img js "[^b]" "é"
#guard img js "[^b]*" "a\\u00e9\\\"" && !img js "[^b]*" "\"" && !img js "[^b]*" "b" && !img js "[^b]*" "\\u00"
-- Seen through a layer that reads every character back as itself.
#guard img (.after tab .id) "[^b]*" "\"\"xy" && !img (.after tab .id) "[^b]*" "a"
end

-- No visible consumer.
#guard status reportLine == "counterexample"
#guard reportLine.hints.length == 2
#guard status reportLineNoContract == "no-contract"
#guard pyJoinRaw.hints.isEmpty

end NonjectTest.Fmt.AdHoc
