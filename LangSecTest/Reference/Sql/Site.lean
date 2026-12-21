import LangSecTest.Reference.Sql.StringLit
import LangSecTest.Reference.Sql.NumberLit

/-!
# Query sites

A query site is how a program builds one SQL query: a constant prefix, then
holes, each followed by a constant part. Every hole has a guard:

* `Guard.str q enc`: the value is written with the encoder `enc` and must sit
  inside a string literal delimited by `q`;
* `Guard.num accept`: the value is written as is, after the validator `accept`
  accepted it, and must form a number literal.

Parameterised queries (`$1`, `?`) need no hole: they are constant text of the
template, and the database driver keeps the value out of the query text. Their
safety is an assumption (`docs/design.md`, §6).

## What Lean computes

`analyze d site` lexes the constant parts and works out the context of each
hole itself; the guard does not say where the hole is. It accepts a hole only in
these positions, and otherwise names the hole and the reason:

* a string hole inside a string literal delimited by `q`. Constant text may
  come before and after the value in the same literal (`LIKE '%<hole>%'`), but
  the literal must end before the next hole: one hole per literal;
* a number hole between two tokens, followed by a character that ends a number
  literal (`numBoundary`), or at the very end.

On success it returns the token skeleton of the query: the constant tokens and
one placeholder per hole.

## What is proved

`analyze_sound`: if the analysis succeeds and every guard is safe for its
context (`StringSafe` / `NumSafe`) and accepts its value, then the query lexes
to exactly the skeleton with each placeholder filled by its value. No value can
add, remove or change any other token: that is syntactic confinement.
-/

namespace LangSec

open LangSec.Sql

/-- How a hole is guarded. -/
inductive Guard where
  /-- Written with `enc`, inside a string literal delimited by `q`. -/
  | str (q : Char) (enc : List Char → List Char)
  /-- Written as is, after `accept` accepted it, as a number literal. -/
  | num (accept : List Char → Bool)

/-- How the value is written into the query. -/
def Guard.encode : Guard → List Char → List Char
  | .str _ enc, v => enc v
  | .num _, v => v

/-- The guard is safe for its context and accepts the value. -/
def Guard.Ok (d : Dialect) : Guard → List Char → Prop
  | .str q enc, v => StringSafe d q enc ∧ d.validValue v
  | .num accept, v => NumSafe d accept ∧ accept v = true

/-- A query site: a constant prefix, then holes, each followed by a constant part. -/
structure Site where
  pre : List Char
  holes : List (Guard × List Char)

/-- The query text for the given values, one per hole. -/
def renderRest : List (Guard × List Char) → List (List Char) → List Char
  | (g, part) :: hs, v :: vs => g.encode v ++ part ++ renderRest hs vs
  | _, _ => []

/-- The query text for the given values, one per hole. -/
def Site.render (s : Site) (vals : List (List Char)) : List Char :=
  s.pre ++ renderRest s.holes vals

/-- Every guard is safe for its context and accepts its value, and there is one value per
hole. -/
def GuardsOk (d : Dialect) : List (Guard × List Char) → List (List Char) → Prop
  | [], [] => True
  | (g, _) :: hs, v :: vs => g.Ok d v ∧ GuardsOk d hs vs
  | _, _ => False

/-- A token of the skeleton: a constant token, or the place of a hole's value. A string
hole's literal may hold constant text before and after the value. -/
inductive SkelTok where
  | tok (t : Token)
  | strHole (pre post : List Char)
  | numHole
  deriving Repr, DecidableEq

/-- Fill the holes of a skeleton with values, in order. -/
def fill : List SkelTok → List (List Char) → List Token
  | [], _ => []
  | .tok t :: s, vs => t :: fill s vs
  | .strHole pre post :: s, v :: vs => .str (pre ++ v ++ post) :: fill s vs
  | .numHole :: s, v :: vs => .num v :: fill s vs
  | _ :: s, [] => fill s []

theorem fill_tokens (l : List Token) (S : List SkelTok) (vs : List (List Char)) :
    fill (l.map .tok ++ S) vs = l ++ fill S vs := by
  induction l with
  | nil => rfl
  | cons t l ih => simp [fill, ih]

/-- Why the analysis rejects a site. Holes are numbered from 0. -/
inductive SiteError where
  /-- The constant text cannot be lexed. -/
  | lex (e : LexError)
  /-- Hole `i` is not in a position its guard allows. -/
  | holeContext (i : Nat) (msg : String)
  /-- The text after hole `i` could merge with the value. -/
  | afterHole (i : Nat) (msg : String)
  deriving Repr

/-- Characters that end a number literal in every complete phase without an error. -/
def numBoundary (c : Char) : Bool :=
  !isDigit c && c != '.' && c != 'e' && c != 'E' && !isIdentCont c

/-- How the constant text after a string hole continues the literal. -/
inductive LitResult where
  /-- The literal is still open at the end of the text. -/
  | inLit (out : List Char)
  /-- The literal closes with the last character of the text. -/
  | closedAtEnd (out : List Char)
  /-- The literal closes, and `c :: cs` follows it. -/
  | closed (out : List Char) (c : Char) (cs : List Char)
  /-- The text cannot be lexed inside the literal. -/
  | fail

/-- Follow constant text inside a string literal delimited by `q`, from mode `m`, with the
decoded characters so far in `out` (reversed). -/
def litWalk (d : Dialect) (q : Char) : SMode → List Char → List Char → LitResult
  | .body, [], out => .inLit out
  | .quote, [], out => .closedAtEnd out
  | .esc, [], _ => .fail
  | m, c :: cs, out =>
    if m = .quote ∧ c ≠ q then .closed out c cs
    else
      match strStep d q m c with
      | none => .fail
      | some (m', δ) => litWalk d q m' cs (δ ++ out)

/-- Continue the skeleton with a hole, the constant tokens `s.toks` after it, and `r`. -/
def continueWith (h : SkelTok) (s : State) (r : Except SiteError (List SkelTok)) :
    Except SiteError (List SkelTok) :=
  match r with
  | .ok S => .ok (h :: s.toks.reverse.map .tok ++ S)
  | .error e => .error e

/-- Analyse the holes from hole number `i` on, with the lexer in mode `m`. Returns the
rest of the skeleton. -/
def analyzeRest (d : Dialect) (i : Nat) (m : Mode) :
    List (Guard × List Char) → Except SiteError (List SkelTok)
  | [] =>
    match finishMode d m with
    | .ok e => .ok (e.reverse.map .tok)
    | .error x => .error (.lex x)
  | (.str q _, part) :: rest =>
    match m with
    | .str q' A =>
      if q' = q then
        match litWalk d q .body part [] with
        | .closedAtEnd out =>
          if rest = [] then .ok [.strHole A.reverse out.reverse]
          else .error (.afterHole i "the next hole follows the closing quote directly")
        | .closed out c cs =>
          match run d ⟨[], .start⟩ (c :: cs) with
          | .error x => .error (.lex x)
          | .ok s =>
            continueWith (.strHole A.reverse out.reverse) s (analyzeRest d (i + 1) s.mode rest)
        | .inLit _ =>
          .error (.afterHole i "the literal is not closed before the next hole (one hole per literal)")
        | .fail => .error (.afterHole i "the text after the hole cannot be lexed inside the literal")
      else .error (.holeContext i "the hole is inside a literal with a different quote")
    | _ => .error (.holeContext i "a string hole must be inside a string literal")
  | (.num _, part) :: rest =>
    if m = .start then
      match part with
      | [] =>
        if rest = [] then .ok [.numHole]
        else .error (.afterHole i "the next hole follows directly")
      | c :: part' =>
        if numBoundary c = true then
          match run d ⟨[], .start⟩ (c :: part') with
          | .error x => .error (.lex x)
          | .ok s => continueWith .numHole s (analyzeRest d (i + 1) s.mode rest)
        else .error (.afterHole i "the character after the hole could extend the number")
    else .error (.holeContext i "a number hole must come between two tokens")

/-- Analyse a site: lex its constant text and check every hole's position. -/
def analyze (d : Dialect) (s : Site) : Except SiteError (List SkelTok) :=
  match run d ⟨[], .start⟩ s.pre with
  | .error x => .error (.lex x)
  | .ok st =>
    match analyzeRest d 0 st.mode s.holes with
    | .ok S => .ok (st.toks.reverse.map .tok ++ S)
    | .error e => .error e

/-! ## Lexer facts used by the proof -/

theorem step_str_quote {d : Dialect} {q : Char} (hq : q ∈ d.stringQuotes) (acc : List Char) :
    step d (.str q acc) q = .ok ([], .strQuote q acc) := by
  cases d <;> simp [Dialect.stringQuotes] at hq <;> rcases hq with rfl | rfl <;> rfl

/-- After a closing quote, any other character ends the literal and is lexed as from the
start. -/
theorem run_strQuote_other {d : Dialect} {q c : Char} (hc : c ≠ q) (T : List Token)
    (acc : List Char) (cs : List Char) :
    run d ⟨T, .strQuote q acc⟩ (c :: cs) = run d ⟨.str acc.reverse :: T, .start⟩ (c :: cs) := by
  have hcq : (c == q) = false := by simpa using hc
  have hstep : step d (.strQuote q acc) c = emitThen [.str acc.reverse] (step d .start c) := by
    unfold step
    by_cases hn : (d == .postgres && c == '\x00') = true
    · simp [hn, emitThen]
    · simp only [hn, Bool.false_eq_true, ite_false, hcq]
  simp only [run, hstep]
  cases step d .start c with
  | error e => rfl
  | ok r =>
    obtain ⟨e, m⟩ := r
    simp [emitThen]

theorem run_litWalk_closedAtEnd {d : Dialect} {q : Char} :
    ∀ {P : List Char} {m : SMode} {acc out : List Char},
    litWalk d q m P acc = .closedAtEnd out → ∀ (T : List Token) (A : List Char),
    run d ⟨T, m.toMode q (acc ++ A)⟩ P = .ok ⟨T, .strQuote q (out ++ A)⟩ := by
  intro P
  induction P with
  | nil =>
    intro m acc out h T A
    cases m <;> simp [litWalk] at h
    subst h
    rfl
  | cons c cs ih =>
    intro m acc out h T A
    simp only [litWalk] at h
    split at h
    · contradiction
    · split at h
      · contradiction
      · rename_i m' δ hs
        simp only [run, step_of_strStep hs (acc ++ A), List.nil_append]
        rw [← List.append_assoc]
        exact ih h T A

theorem run_litWalk_closed {d : Dialect} {q : Char} :
    ∀ {P : List Char} {m : SMode} {acc out : List Char} {c : Char} {cs : List Char},
    litWalk d q m P acc = .closed out c cs → ∀ (T : List Token) (A : List Char),
    run d ⟨T, m.toMode q (acc ++ A)⟩ P = run d ⟨.str (out ++ A).reverse :: T, .start⟩ (c :: cs) := by
  intro P
  induction P with
  | nil =>
    intro m acc out c cs h T A
    cases m <;> simp [litWalk] at h
  | cons c' cs' ih =>
    intro m acc out c cs h T A
    simp only [litWalk] at h
    split at h
    · rename_i hcond
      simp only [LitResult.closed.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨rfl, hne⟩ := hcond
      exact run_strQuote_other hne T (acc ++ A) cs'
    · split at h
      · contradiction
      · rename_i m' δ hs
        simp only [run, step_of_strStep hs (acc ++ A), List.nil_append]
        rw [← List.append_assoc]
        exact ih h T A

/-- After a complete number, a boundary character ends it and is lexed as from the
start. -/
theorem run_num_boundary {d : Dialect} {p : NumPhase} (hp : p.complete = true) {c : Char}
    (hc : numBoundary c = true) (T : List Token) (acc : List Char) (cs : List Char) :
    run d ⟨T, .num p acc⟩ (c :: cs) = run d ⟨.num acc.reverse :: T, .start⟩ (c :: cs) := by
  simp only [numBoundary, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨⟨hd, hdot⟩, he⟩, hE⟩, hi⟩ := hc
  have hstep : step d (.num p acc) c = emitThen [.num acc.reverse] (step d .start c) := by
    unfold step
    by_cases hn : (d == .postgres && c == '\x00') = true
    · simp [hn, emitThen]
    · simp only [hn, Bool.false_eq_true, ite_false]
      cases p <;> simp [NumPhase.complete] at hp <;>
        simp [stepNum, hd, hdot, he, hE, hi]
  simp only [run, hstep]
  cases step d .start c with
  | error e => rfl
  | ok r =>
    obtain ⟨e, m⟩ := r
    simp [emitThen]

/-! ## Soundness -/

theorem analyzeRest_sound {d : Dialect} :
    ∀ (hs : List (Guard × List Char)) (i : Nat) (m : Mode) (S : List SkelTok)
      (vs : List (List Char)),
    analyzeRest d i m hs = .ok S → GuardsOk d hs vs → ∀ T : List Token,
    (match run d ⟨T, m⟩ (renderRest hs vs) with
      | .ok s => finish d s
      | .error e => .error e) = .ok (T.reverse ++ fill S vs)
  | [], i, m, S, vs, h, hg, T => by
    match vs, hg with
    | [], _ =>
      simp only [analyzeRest] at h
      split at h
      · rename_i e he
        simp only [Except.ok.injEq] at h
        subst h
        simp only [renderRest, run, finish, he, List.reverse_append]
        have := fill_tokens e.reverse [] []
        simp only [List.append_nil] at this
        rw [this]
        simp [fill]
      · contradiction
  | (.str q enc, part) :: hs, i, m, S, vs, h, hg, T => by
    match vs, hg with
    | v :: vs, ⟨⟨hsafe, hv⟩, hg'⟩ =>
      simp only [analyzeRest] at h
      split at h
      · rename_i q' A
        split at h
        · rename_i hqq
          subst hqq
          -- The value stays inside the literal.
          have hval : run d ⟨T, .str q' A⟩ (enc v) = .ok ⟨T, .str q' (v.reverse ++ A)⟩ :=
            hsafe v hv T A
          have hbody : Mode.str q' (v.reverse ++ A) =
              SMode.toMode q' ([] ++ (v.reverse ++ A)) .body := rfl
          simp only [renderRest, Guard.encode]
          rw [List.append_assoc, run_append, hval]
          simp only
          split at h
          · -- The literal closes at the very end of the query.
            rename_i out hw
            split at h
            · rename_i hrest
              subst hrest
              simp only [Except.ok.injEq] at h
              subst h
              match vs, hg' with
              | [], _ =>
                simp only [renderRest, List.append_nil]
                rw [hbody, run_litWalk_closedAtEnd hw T]
                simp [finish, finishMode, fill]
            · contradiction
          · -- The literal closes, and constant text follows.
            rename_i out c cs hw
            split at h
            · contradiction
            · rename_i s hs₀
              rw [run_append, hbody, run_litWalk_closed hw T, ← run_append, run_append,
                run_toks hs₀]
              simp only
              unfold continueWith at h
              split at h
              · rename_i S' hS'
                simp only [Except.ok.injEq] at h
                subst h
                rw [analyzeRest_sound hs (i + 1) s.mode S' vs hS' hg']
                simp [fill]
                rw [← List.map_reverse, fill_tokens]
              · contradiction
          · contradiction
          · contradiction
        · contradiction
      · contradiction
  | (.num accept, part) :: hs, i, m, S, vs, h, hg, T => by
    match vs, hg with
    | v :: vs, ⟨⟨hsafe, hv⟩, hg'⟩ =>
      simp only [analyzeRest] at h
      split at h
      · rename_i hm
        subst hm
        obtain ⟨p, hp, hval⟩ := hsafe v hv T
        simp only [renderRest, Guard.encode]
        rw [List.append_assoc, run_append, hval]
        simp only
        split at h
        · -- The number ends the query.
          split at h
          · rename_i hrest
            subst hrest
            simp only [Except.ok.injEq] at h
            subst h
            match vs, hg' with
            | [], _ =>
              cases p <;> simp [NumPhase.complete] at hp <;>
                simp [renderRest, run, finish, finishMode, fill]
          · contradiction
        · rename_i c part'
          split at h
          · rename_i hb
            rw [List.cons_append, run_num_boundary hp hb, ← List.cons_append, run_append]
            split at h
            · contradiction
            · rename_i s hs₀
              rw [run_toks hs₀]
              simp only
              unfold continueWith at h
              split at h
              · rename_i S' hS'
                simp only [Except.ok.injEq] at h
                subst h
                rw [analyzeRest_sound hs (i + 1) s.mode S' vs hS' hg']
                simp [fill]
                rw [← List.map_reverse, fill_tokens]
              · contradiction
          · contradiction
      · contradiction

/-- **Syntactic confinement for a query site.** If the analysis succeeds and every guard
is safe and accepts its value, the query lexes to exactly the skeleton, with each hole
filled by its value. -/
theorem analyze_sound {d : Dialect} {s : Site} {skel : List SkelTok}
    (h : analyze d s = .ok skel) {vals : List (List Char)} (hg : GuardsOk d s.holes vals) :
    lexList d (s.render vals) = .ok (fill skel vals) := by
  unfold analyze at h
  unfold lexList Site.render
  rw [run_append]
  split at h
  · contradiction
  · rename_i st hst
    have hinit : State.init = ⟨[], .start⟩ := rfl
    rw [hinit, hst]
    simp only
    split at h
    · rename_i S hS
      simp only [Except.ok.injEq] at h
      subst h
      have := analyzeRest_sound s.holes 0 st.mode S vals hS hg st.toks
      rw [fill_tokens, ← this]
      rfl
    · contradiction

/-- The skeleton of a site, if the analysis succeeds. -/
def Site.skeleton (d : Dialect) (s : Site) : Option (List SkelTok) :=
  match analyze d s with
  | .ok skel => some skel
  | .error _ => none

/-- Whether the analysis of a site succeeds. Decidable by evaluation. -/
def Site.check (d : Dialect) (s : Site) : Bool := (s.skeleton d).isSome

/-- `analyze_sound` in the form used for a concrete site: prove `check` with `decide`,
then every safe guard and accepted value gives the skeleton filled with the values. -/
theorem Site.sound {d : Dialect} {s : Site} (h : s.check d = true) {vals : List (List Char)}
    (hg : GuardsOk d s.holes vals) :
    lexList d (s.render vals) = .ok (fill ((s.skeleton d).getD []) vals) := by
  unfold check skeleton at h
  unfold skeleton
  split at h
  · rename_i skel hskel
    simp only [Option.getD_some]
    exact analyze_sound hskel hg
  · contradiction

end LangSec
