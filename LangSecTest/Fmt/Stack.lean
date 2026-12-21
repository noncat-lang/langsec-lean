import LangSec.Examples.JsonSpecs
import LangSec.Fmt.Blocks.Sql

/-!
# Tests: descriptions with a stack (JSON, nested PostgreSQL comments)
-/

namespace LangSecTest.Fmt.Stack

open LangSec LangSec.Core LangSec.Fmt LangSec.Fmt.Blocks LangSec.Fmt.Desc

def toks (D : Desc) (s : String) : Option (List (String × String)) :=
  match D.lex s with
  | .ok ts => some (ts.map fun t => (t.kind, String.ofList t.text))
  | .error _ => none

def accepts (D : Desc) (s : String) : Bool := (toks D s).isSome

def nest (k : Nat) (o c inner : String) : String :=
  String.join (List.replicate k o) ++ inner ++ String.join (List.replicate k c)

/-! ## JSON: the grammar, at any depth -/

#guard toks Json.document "{\"a\": [1, \"x\\u00e9\"], \"b\": null}" ==
  some [("op", "{"), ("str", "a"), ("op", ":"), ("op", "["), ("num", "1"), ("op", ","),
    ("str", "xé"), ("op", "]"), ("op", ","), ("str", "b"), ("op", ":"), ("lit", "null"),
    ("op", "}")]
#guard accepts Json.document (nest 300 "[" "]" "1")
#guard accepts Json.document (nest 300 "{\"k\":" "}" "[]")
-- Unbalanced or mismatched: rejected, at any depth.
#guard !accepts Json.document (nest 300 "[" "]" "1" ++ "]")
#guard !accepts Json.document ("[" ++ nest 300 "[" "]" "1")
#guard !accepts Json.document "[1}"
#guard !accepts Json.document "{\"a\":1]"
#guard !accepts Json.document "[1,]"
#guard !accepts Json.document "{\"a\":1,}"
#guard !accepts Json.document "[] []"
-- Fail closed: escapes of lone surrogates, NaN. (A pair is one character: `Fmt/UEscape`.)
#guard !accepts Json.document "\"\\ud83d\""
#guard !accepts Json.document "NaN"

/-! ## A value cannot change the stack -/

def site (parts : List Part) : SiteSpec :=
  { name := "test", fmt := Json.document.format, parts := parts }

def status (s : SiteSpec) : String := s.verdict.status

-- A hole deep inside: proved; its frame is the stack there.
#guard status (site [nest 20 "[" "]" "", .hole Json.pyDumps]) == "not-proved"
#guard status (site [String.join (List.replicate 20 "["), .hole Json.pyDumps,
  String.join (List.replicate 20 "]")]) == "proved"
#guard status (site [String.join (List.replicate 20 "["), .hole .raw,
  String.join (List.replicate 20 "]")]) == "counterexample"
-- A repetition must leave the stack as it found it.
#guard status (site ["[", .join "," ["[", .hole Json.pyDumps, "]"], "]"]) == "proved"
#guard status (site ["[", .join "," ["[", .hole Json.pyDumps], "]"]) == "not-proved"
-- The template must close what it opens.
#guard status (site ["[", .hole Json.pyDumps]) == "not-proved"

/-! ## PostgreSQL: block comments nest to any depth -/

#guard toks Sql.postgres ("SELECT " ++ nest 50 "/*" "*/" " x " ++ " 1") ==
  some [("word", "SELECT"), ("comment", ""), ("num", "1")]
-- One `*/` too many: after the comment, `*` and `/` are operators.
#guard toks Sql.postgres ("SELECT " ++ nest 50 "/*" "*/" " x " ++ "*/ 1") ==
  some [("word", "SELECT"), ("comment", ""), ("op", "*"), ("op", "/"), ("num", "1")]
#guard !accepts Sql.postgres ("SELECT /*" ++ nest 50 "/*" "*/" " x ")
-- MySQL does not nest: the first `*/` ends the comment.
#guard toks Sql.mysql "SELECT /* /* */ 1" == some [("word", "SELECT"), ("comment", ""), ("num", "1")]

def pgSite (parts : List Part) : SiteSpec :=
  { name := "test", fmt := Sql.postgres.format, parts := parts }

#guard (pgSite ["SELECT /* a /* b */ c */ * FROM t WHERE name = '", .hole Blocks.Sql.quoteDoubling,
  "'"]).verdict.status == "proved"

end LangSecTest.Fmt.Stack
