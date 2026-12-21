import LangSecTest.Reference.Sql.Site
import LangSecTest.Reference.Sql.Table
import LangSecTest.Reference.Sql.Number

/-!
# Site specifications and verdicts

A `SiteSpec` is how a user (or an agent) describes one query-building site of a
program for `lake exe check`: a name, the dialect, the constant text, and for
each hole how the program guards it.

`SiteSpec.verdict` is a pure function. It returns

* `proved`: the analysis succeeds and every guard is proved safe. `verdict_sound`
  proves that this verdict means syntactic confinement for every accepted value.
* `counterexample`: the analysis succeeds, a guard is not safe, and a concrete
  value was found whose query does not lex to the skeleton. The query and its
  tokens are part of the verdict, so the counterexample can be replayed.
* `notProved`: anything else, with the reason (for example, a hole in a position
  the model does not cover).
-/

namespace LangSec

open LangSec.Sql LangSec.Encoder

/-- How the program guards a hole. -/
inductive HoleGuard (d : Dialect) where
  /-- A replacement-table encoder, inside a string literal delimited by `q`. Proved safe
  by `Table.check`, no proof needed from the user. -/
  | table (q : Char) (t : Table)
  /-- Any encoder, inside a string literal delimited by `q`, with a proof that it is safe. -/
  | encoder (q : Char) (enc : List Char → List Char) (safe : StringSafe d q enc)
  /-- The `digits` validator, in a number context. -/
  | digits
  /-- Any validator, in a number context, with a proof that it is safe. -/
  | validator (accept : List Char → Bool) (safe : NumSafe d accept)
  /-- The value is put inside a string literal delimited by `q` without encoding. -/
  | rawStr (q : Char)
  /-- The value is put in a number context without validation. -/
  | rawNum

namespace HoleGuard

variable {d : Dialect}

/-- The guard as used by the analysis. -/
def toGuard : HoleGuard d → Guard
  | .table q t => .str q t.encode
  | .encoder q enc _ => .str q enc
  | .digits => .num Validator.digits
  | .validator accept _ => .num accept
  | .rawStr q => .str q id
  | .rawNum => .num Validator.acceptAll

/-- The values the program lets through this guard. -/
def Accepts : HoleGuard d → List Char → Prop
  | .table .., v | .encoder .., v | .rawStr _, v => d.validValue v
  | .digits, v => Validator.digits v = true
  | .validator accept _, v => accept v = true
  | .rawNum, _ => True

/-- Whether the guard is proved safe. -/
def isSafe : HoleGuard d → Bool
  | .table q t => t.check d q
  | .encoder .. | .digits | .validator .. => true
  | .rawStr _ | .rawNum => false

/-- A harmless value for this guard, used for the other holes in a counterexample. -/
def sample : HoleGuard d → List Char
  | .table .. | .encoder .. | .rawStr _ => ['a']
  | .digits | .validator .. | .rawNum => ['1']

/-- Values to try as an attack on this guard. -/
def attacks : HoleGuard d → List (List Char)
  | .table q t =>
    let c := (t.violation d q).getD q
    [['x', c, q] ++ " OR 1=1 -- ".toList, ['x', c] ++ " OR 1=1 -- ".toList,
     ['x', q] ++ " OR 1=1 -- ".toList, [c]]
  | .rawStr q => [['x', q] ++ " OR 1=1 -- ".toList]
  | .rawNum => ["1 OR 1=1".toList]
  | _ => []

theorem guardOk_of_isSafe {g : HoleGuard d} (hs : g.isSafe = true) {v : List Char}
    (hv : g.Accepts v) : g.toGuard.Ok d v := by
  cases g with
  | table q t => exact ⟨Table.stringSafe hs, hv⟩
  | encoder q enc safe => exact ⟨safe, hv⟩
  | digits => exact ⟨Validator.digits_numSafe d, hv⟩
  | validator accept safe => exact ⟨safe, hv⟩
  | rawStr q => simp [isSafe] at hs
  | rawNum => simp [isSafe] at hs

end HoleGuard

/-- One query-building site of a program. -/
structure SiteSpec where
  /-- A name for the report, for example the function and file it models. -/
  name : String
  dialect : Dialect
  /-- The constant text before the first hole. -/
  pre : String
  /-- The holes, each with its guard and the constant text after it. -/
  holes : List (HoleGuard dialect × String)

namespace SiteSpec

/-- The site as used by the analysis. -/
def toSite (s : SiteSpec) : Site :=
  ⟨s.pre.toList, s.holes.map fun (g, part) => (g.toGuard, part.toList)⟩

/-- Every value is let through by its guard, one value per hole. -/
def AllAccepted {d : Dialect} : List (HoleGuard d × String) → List (List Char) → Prop
  | [], [] => True
  | (g, _) :: hs, v :: vs => g.Accepts v ∧ AllAccepted hs vs
  | _, _ => False

theorem guardsOk_of_safe {d : Dialect} :
    ∀ (hs : List (HoleGuard d × String)) (vs : List (List Char)),
    hs.all (fun h => h.1.isSafe) = true → AllAccepted hs vs →
    GuardsOk d (hs.map fun (g, part) => (g.toGuard, part.toList)) vs
  | [], [], _, _ => trivial
  | (g, _) :: hs, v :: vs, hsafe, ⟨hv, hrest⟩ => by
    simp only [List.all_cons, Bool.and_eq_true] at hsafe
    exact ⟨HoleGuard.guardOk_of_isSafe hsafe.1 hv, guardsOk_of_safe hs vs hsafe.2 hrest⟩

/-- A concrete counterexample: the value for hole `hole`, the full query, what it lexes
to, and what it should have lexed to. -/
structure Counterexample where
  hole : Nat
  value : List Char
  query : List Char
  outcome : Except LexError (List Token)
  expected : List Token

/-- The verdict on a site. -/
inductive Verdict where
  | proved (skeleton : List SkelTok)
  | counterexample (cx : Counterexample)
  | notProved (reason : String)

def describeLexError : LexError → String
  | .unterminatedString => "unterminated string literal"
  | .unterminatedQuotedIdent => "unterminated quoted identifier"
  | .unterminatedComment => "unterminated comment"
  | .unsupported what => s!"not covered by the SQL model: {what}"
  | .unexpectedChar c => s!"unexpected character {repr c}"

def describeSiteError : SiteError → String
  | .lex e => s!"the constant text cannot be lexed: {describeLexError e}"
  | .holeContext i msg => s!"hole {i}: {msg}"
  | .afterHole i msg => s!"after hole {i}: {msg}"

/-- Whether lexing gave exactly `expected`. -/
def lexedTo (r : Except LexError (List Token)) (expected : List Token) : Bool :=
  match r with
  | .ok toks => toks == expected
  | .error _ => false

/-- Whether lexing succeeded and injected the keyword `OR`, which no hole value should
produce as a token of its own. -/
def injectsOr (r : Except LexError (List Token)) : Bool :=
  match r with
  | .ok toks => toks.contains (.word "OR".toList)
  | .error _ => false

/-- Try the attacks on hole `i`, with harmless values in the other holes. Returns a value
whose query does not lex to the skeleton, preferring one that injects `OR`. -/
def findCounterexample (s : SiteSpec) (skel : List SkelTok) (i : Nat) : Option Counterexample :=
  let samples := s.holes.map fun h => h.1.sample
  let attacks := (s.holes[i]?.map fun h => h.1.attacks).getD []
  let found := attacks.filterMap fun a =>
    let vals := samples.set i a
    let query := s.toSite.render vals
    let outcome := lexList s.dialect query
    let expected := fill skel vals
    if lexedTo outcome expected then none
    else some (⟨i, a, query, outcome, expected⟩ : Counterexample)
  match found.find? (fun cx => injectsOr cx.outcome && !cx.expected.contains (.word "OR".toList)) with
  | some cx => some cx
  | none => found.head?

/-- The verdict on a site. -/
def verdict (s : SiteSpec) : Verdict :=
  match analyze s.dialect s.toSite with
  | .error e => .notProved (describeSiteError e)
  | .ok skel =>
    if s.holes.all (fun h => h.1.isSafe) then .proved skel
    else
      match s.holes.findIdx? (fun h => !h.1.isSafe) with
      | none => .notProved "a guard is not proved safe"
      | some i =>
        match findCounterexample s skel i with
        | some cx => .counterexample cx
        | none => .notProved s!"hole {i}: the guard is not proved safe, and no counterexample was found"

/-- **A `proved` verdict means syntactic confinement**: for all values the guards let
through, the query lexes to exactly the skeleton with each hole filled by its value. -/
theorem verdict_sound {s : SiteSpec} {skel : List SkelTok} (h : s.verdict = .proved skel)
    {vals : List (List Char)} (hv : AllAccepted s.holes vals) :
    lexList s.dialect (s.toSite.render vals) = .ok (fill skel vals) := by
  unfold verdict at h
  split at h
  · contradiction
  · rename_i skel' hskel
    split at h
    · rename_i hsafe
      simp only [Verdict.proved.injEq] at h
      subst h
      exact analyze_sound hskel (guardsOk_of_safe s.holes vals hsafe hv)
    · split at h
      · contradiction
      · split at h <;> contradiction

end SiteSpec

end LangSec
