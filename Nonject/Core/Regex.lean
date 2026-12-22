import Nonject.Core.Lookup

/-!
# Regular expressions over characters

Validators and the conditions of guarded alternatives (`Nonject/Core/Branch.lean`)
describe sets of values by regular expressions. A `Regex` is matched by
Brzozowski derivatives: `accepts r (c :: cs) = accepts (deriv r c) cs`. The
matcher *is* the model of the program's validator; whether it agrees with the real
one is a question for the differential test, so no separate semantics is needed.

`deriv_uniform` is what makes the guard checks finite: all characters that the
expression does not mention behave alike, so one representative stands for them.
`deriv_congr` keeps them small: characters in the same classes behave alike.

`Regex.parse` reads the usual notation (`[^,\n]*`, `[0-9]{1,9}`, `a|b`, `(..)`,
`?`, `+`, `.`, escapes); its result is the model, and `parse` itself is not
trusted beyond that.
-/

namespace Nonject.Core

/-- A character class: one of the listed characters, or any character except them. -/
inductive CClass where
  | oneOf (cs : List Char)
  | noneOf (cs : List Char)
  deriving Repr, DecidableEq, Inhabited

namespace CClass

def test : CClass → Char → Bool
  | .oneOf cs, c => hasChar cs c
  | .noneOf cs, c => !hasChar cs c

/-- The characters the class mentions. -/
def chars : CClass → List Char
  | .oneOf cs | .noneOf cs => cs

theorem test_uniform (k : CClass) {c c' : Char} (hc : c ∉ k.chars) (hc' : c' ∉ k.chars) :
    k.test c = k.test c' := by
  cases k with
  | oneOf cs =>
    simp only [chars] at hc hc'
    simp [test, hc, hc']
  | noneOf cs =>
    simp only [chars] at hc hc'
    simp [test, hc, hc']

end CClass

/-- A regular expression. -/
inductive Regex where
  | empty
  | eps
  | cls (k : CClass)
  | seq (a b : Regex)
  | alt (a b : Regex)
  | star (a : Regex)
  deriving Repr, DecidableEq, Inhabited

namespace Regex

/-- Any single character. -/
def any : Regex := .cls (.noneOf [])

/-- Any text: `.*`. -/
def all : Regex := .star any

def chr (c : Char) : Regex := .cls (.oneOf [c])

/-- One or more. -/
def plus (a : Regex) : Regex := .seq a (.star a)

/-- Zero or one. -/
def opt (a : Regex) : Regex := .alt .eps a

/-- A fixed text. -/
def lit : List Char → Regex
  | [] => .eps
  | [c] => chr c
  | c :: cs => .seq (chr c) (lit cs)

def nullable : Regex → Bool
  | .empty => false
  | .eps => true
  | .cls _ => false
  | .seq a b => nullable a && nullable b
  | .alt a b => nullable a || nullable b
  | .star _ => true

/-- `seq` that drops the neutral and absorbing elements. -/
def mkSeq : Regex → Regex → Regex
  | .empty, _ => .empty
  | _, .empty => .empty
  | .eps, b => b
  | a, .eps => a
  | a, b => .seq a b

/-- `alt` that drops `empty` and duplicates. -/
def mkAlt (a b : Regex) : Regex :=
  match a, b with
  | .empty, b => b
  | a, .empty => a
  | a, b => if a = b then a else .alt a b

/-- The Brzozowski derivative. -/
def deriv : Regex → Char → Regex
  | .empty, _ => .empty
  | .eps, _ => .empty
  | .cls k, c => if k.test c then .eps else .empty
  | .seq a b, c =>
    if nullable a then mkAlt (mkSeq (deriv a c) b) (deriv b c) else mkSeq (deriv a c) b
  | .alt a b, c => mkAlt (deriv a c) (deriv b c)
  | .star a, c => mkSeq (deriv a c) (.star a)

/-- Whether the expression matches the whole text. -/
def accepts (r : Regex) : List Char → Bool
  | [] => nullable r
  | c :: cs => accepts (deriv r c) cs

/-- The characters the expression mentions in its classes. -/
def mentioned : Regex → List Char
  | .empty | .eps => []
  | .cls k => k.chars
  | .seq a b | .alt a b => mentioned a ++ mentioned b
  | .star a => mentioned a

theorem accepts_empty : ∀ cs, accepts .empty cs = false
  | [] => rfl
  | _ :: cs => accepts_empty cs

/-! ## Characters that behave alike -/

/-- The classes that the first character of a match can belong to: all that the
derivative looks at. For `/img/[a-z]*` that is `/` alone. -/
def firsts : Regex → List CClass
  | .empty | .eps => []
  | .cls k => [k]
  | .seq a b => if nullable a then firsts a ++ firsts b else firsts a
  | .alt a b => firsts a ++ firsts b
  | .star a => firsts a

/-- **Characters that are in the same of these classes have the same derivative.** -/
theorem deriv_congr : ∀ {r : Regex} {c c' : Char}, (∀ k ∈ r.firsts, k.test c = k.test c') →
    deriv r c = deriv r c'
  | .empty, _, _, _ | .eps, _, _, _ => rfl
  | .cls k, _, _, h => by simp only [deriv, h k (List.mem_singleton.mpr rfl)]
  | .seq a b, _, _, h => by
    simp only [firsts] at h
    simp only [deriv]
    split
    · rename_i ha
      rw [ite_eq_left ha] at h
      rw [deriv_congr (r := a) fun k hk => h k (List.mem_append_left _ hk),
        deriv_congr (r := b) fun k hk => h k (List.mem_append_right _ hk)]
    · rename_i ha
      rw [ite_eq_right ha] at h
      rw [deriv_congr (r := a) h]
  | .alt a b, _, _, h => by
    simp only [deriv, deriv_congr (r := a) fun k hk => h k (List.mem_append_left _ hk),
      deriv_congr (r := b) fun k hk => h k (List.mem_append_right _ hk)]
  | .star a, _, _, h => by simp only [deriv, deriv_congr (r := a) h]

/-- **All characters that these classes do not mention have the same derivative.** -/
theorem deriv_uniform {r : Regex} {c c' : Char} (hc : ∀ k ∈ r.firsts, c ∉ k.chars)
    (hc' : ∀ k ∈ r.firsts, c' ∉ k.chars) : deriv r c = deriv r c' :=
  deriv_congr fun k hk => k.test_uniform (hc k hk) (hc' k hk)

/-- Put `c` into the group with the key `key`. -/
def addTo (key : List Bool) (c : Char) :
    List (List Bool × List Char) → List (List Bool × List Char)
  | [] => [(key, [c])]
  | g :: gs => if g.1 = key then (key, c :: g.2) :: gs else g :: addTo key c gs

/-- The characters in groups: two are together if they are in the same classes. -/
def groups (ks : List CClass) : List Char → List (List Bool × List Char)
  | [] => []
  | c :: cs => addTo (ks.map (·.test c)) c (groups ks cs)

theorem addTo_mem {key : List Bool} {c x : Char} : ∀ {gs : List (List Bool × List Char)},
    (x = c ∨ ∃ g ∈ gs, x ∈ g.2) → ∃ g ∈ addTo key c gs, x ∈ g.2
  | [], h => by
    rcases h with rfl | ⟨g, hg, _⟩
    · exact ⟨_, List.mem_singleton.mpr rfl, List.mem_singleton.mpr rfl⟩
    · simp at hg
  | g :: gs, h => by
    simp only [addTo]
    split
    · rcases h with rfl | ⟨g', hg', hx⟩
      · exact ⟨_, List.mem_cons_self .., List.mem_cons_self ..⟩
      · rcases List.mem_cons.mp hg' with rfl | hg'
        · exact ⟨_, List.mem_cons_self .., List.mem_cons_of_mem _ hx⟩
        · exact ⟨g', List.mem_cons_of_mem _ hg', hx⟩
    · rcases h with rfl | ⟨g', hg', hx⟩
      · obtain ⟨g'', h1, h2⟩ := addTo_mem (gs := gs) (key := key) (c := x) (.inl rfl)
        exact ⟨g'', List.mem_cons_of_mem _ h1, h2⟩
      · rcases List.mem_cons.mp hg' with rfl | hg'
        · exact ⟨_, List.mem_cons_self .., hx⟩
        · obtain ⟨g'', h1, h2⟩ := addTo_mem (gs := gs) (key := key) (c := c) (.inr ⟨g', hg', hx⟩)
          exact ⟨g'', List.mem_cons_of_mem _ h1, h2⟩

theorem addTo_key {ks : List CClass} {c : Char} : ∀ {gs : List (List Bool × List Char)},
    (∀ g ∈ gs, ∀ x ∈ g.2, ks.map (·.test x) = g.1) →
    ∀ g ∈ addTo (ks.map (·.test c)) c gs, ∀ x ∈ g.2, ks.map (·.test x) = g.1
  | [], _, g, hg, x, hx => by
    simp only [addTo, List.mem_singleton] at hg
    subst hg
    rw [List.mem_singleton.mp hx]
  | g0 :: gs, h, g, hg, x, hx => by
    simp only [addTo] at hg
    split at hg
    · rename_i hk
      rcases List.mem_cons.mp hg with rfl | hg
      · rcases List.mem_cons.mp hx with rfl | hx
        · rfl
        · rw [h g0 (List.mem_cons_self ..) x hx, hk]
      · exact h g (List.mem_cons_of_mem _ hg) x hx
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact h g (List.mem_cons_self ..) x hx
      · exact addTo_key (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')) g hg x hx

theorem groups_mem {ks : List CClass} : ∀ {cs : List Char} {c : Char}, c ∈ cs →
    ∃ g ∈ groups ks cs, c ∈ g.2
  | _ :: _, _, h => addTo_mem ((List.mem_cons.mp h).imp id groups_mem)

theorem groups_key {ks : List CClass} : ∀ {cs : List Char}, ∀ g ∈ groups ks cs, ∀ x ∈ g.2,
    ks.map (·.test x) = g.1
  | [], g, hg, _, _ => by simp [groups] at hg
  | _ :: _, g, hg, x, hx => addTo_key groups_key g hg x hx

/-- Characters of one group have the same derivative. -/
theorem deriv_group {r : Regex} {cs : List Char} {g : List Bool × List Char}
    (hg : g ∈ groups r.firsts.eraseDups cs) {x y : Char} (hx : x ∈ g.2) (hy : y ∈ g.2) :
    r.deriv x = r.deriv y := by
  have h := (groups_key g hg x hx).trans (groups_key g hg y hy).symm
  exact deriv_congr fun k hk => List.map_inj_left.mp h k (List.mem_eraseDups.mpr hk)

/-! ## Notation -/

/-- `a` repeated `n` times. -/
def pow (a : Regex) : Nat → Regex
  | 0 => .eps
  | n + 1 => .seq a (pow a n)

/-- `a{m,n}`, or `a{m,}` for `n = none`. -/
def bounded (a : Regex) (m : Nat) : Option Nat → Regex
  | none => .seq (pow a m) (.star a)
  | some n => .seq (pow a m) (pow (opt a) (n - m))

private def escChar (c : Char) : Char :=
  match c with
  | 'n' => '\n' | 't' => '\t' | 'r' => '\r' | '0' => '\x00' | 'f' => '\x0c' | 'v' => '\x0b'
  | c => c

/-- The characters from `lo` to `hi`, at most 4096 of them. -/
def charRange (lo hi : Char) : Except String (List Char) :=
  if hi.toNat < lo.toNat then .error s!"empty range {lo}-{hi}"
  else if hi.toNat - lo.toNat > 4096 then .error s!"the range {lo}-{hi} is too large"
  else .ok ((List.range (hi.toNat - lo.toNat + 1)).filterMap fun i =>
    let n := lo.toNat + i
    if n.isValidChar then some (Char.ofNat n) else none)

def digitChars : List Char := "0123456789".toList
def wordChars : List Char :=
  "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_".toList
def spaceChars : List Char := [' ', '\t', '\n', '\r', '\x0c', '\x0b']

/-- The class of `\d`, `\w`, `\s` (ASCII) and their negations, or `none`. -/
def shorthand : Char → Option CClass
  | 'd' => some (.oneOf digitChars) | 'D' => some (.noneOf digitChars)
  | 'w' => some (.oneOf wordChars) | 'W' => some (.noneOf wordChars)
  | 's' => some (.oneOf spaceChars) | 'S' => some (.noneOf spaceChars)
  | _ => none

/-- The members of a bracket class up to `]`. -/
def classBody : Nat → List Char → List Char → Except String (List Char × List Char)
  | 0, _, _ => .error "the expression is too long"
  | _ + 1, [], _ => .error "missing ]"
  | _ + 1, ']' :: rest, acc => .ok (acc, rest)
  | fuel + 1, '\\' :: c :: rest, acc =>
    match shorthand c with
    | some (.oneOf cs) => classBody fuel rest (acc ++ cs)
    | some (.noneOf _) => .error s!"\\{c} is not supported inside [...]"
    | none => classBody fuel rest (acc ++ [escChar c])
  | fuel + 1, lo :: '-' :: hi :: rest, acc =>
    if hi = ']' then classBody fuel (']' :: rest) (acc ++ [lo, '-'])
    else match charRange lo hi with
      | .ok cs => classBody fuel rest (acc ++ cs)
      | .error e => .error e
  | fuel + 1, c :: rest, acc => classBody fuel rest (acc ++ [c])

/-- A number, for `{m,n}`. -/
def number : List Char → Nat → Option (Nat × List Char)
  | c :: rest, n => if c.isDigit then number rest (10 * n + (c.toNat - '0'.toNat))
                    else some (n, c :: rest)
  | [], n => some (n, [])

def isNumberStart : List Char → Bool
  | c :: _ => c.isDigit
  | [] => false

/-- A quantifier after an atom. -/
def quantify (a : Regex) : List Char → Except String (Regex × List Char)
  | '*' :: rest => .ok (.star a, rest)
  | '+' :: rest => .ok (plus a, rest)
  | '?' :: rest => .ok (opt a, rest)
  | '{' :: rest =>
    if !isNumberStart rest then .error "expected a number after {"
    else match number rest 0 with
    | some (m, '}' :: rest') => if m > 64 then .error "repetition count too large"
                                else .ok (bounded a m (some m), rest')
    | some (m, ',' :: '}' :: rest') => if m > 64 then .error "repetition count too large"
                                       else .ok (bounded a m none, rest')
    | some (m, ',' :: rest') =>
      if !isNumberStart rest' then .error "expected a number after ,"
      else match number rest' 0 with
      | some (n, '}' :: rest'') =>
        if n > 64 || n < m then .error "bad repetition count" else .ok (bounded a m (some n), rest'')
      | _ => .error "expected }"
    | _ => .error "expected } or ,"
  | rest => .ok (a, rest)

mutual
/-- `alternative ('|' alternative)*` -/
def parseAlt : Nat → List Char → Except String (Regex × List Char)
  | 0, _ => .error "the expression is too long"
  | fuel + 1, s =>
    match parseSeq fuel s .eps with
    | .error e => .error e
    | .ok (a, '|' :: rest) =>
      match parseAlt fuel rest with
      | .ok (b, rest') => .ok (.alt a b, rest')
      | .error e => .error e
    | .ok r => .ok r

/-- A sequence of quantified atoms, up to `|`, `)` or the end. -/
def parseSeq : Nat → List Char → Regex → Except String (Regex × List Char)
  | 0, _, _ => .error "the expression is too long"
  | _ + 1, [], acc => .ok (acc, [])
  | _ + 1, '|' :: rest, acc => .ok (acc, '|' :: rest)
  | _ + 1, ')' :: rest, acc => .ok (acc, ')' :: rest)
  | fuel + 1, s, acc =>
    match parseAtom fuel s with
    | .error e => .error e
    | .ok (a, rest) =>
      match quantify a rest with
      | .error e => .error e
      | .ok (q, rest') => parseSeq fuel rest' (if acc = .eps then q else .seq acc q)

/-- One atom. -/
def parseAtom : Nat → List Char → Except String (Regex × List Char)
  | 0, _ => .error "the expression is too long"
  | fuel + 1, '(' :: rest =>
    match parseAlt fuel rest with
    | .ok (a, ')' :: rest') => .ok (a, rest')
    | .ok _ => .error "missing )"
    | .error e => .error e
  | _ + 1, '[' :: '^' :: rest =>
    match classBody (rest.length + 1) rest [] with
    | .ok (cs, rest') => .ok (.cls (.noneOf cs), rest')
    | .error e => .error e
  | _ + 1, '[' :: rest =>
    match classBody (rest.length + 1) rest [] with
    | .ok (cs, rest') => .ok (.cls (.oneOf cs), rest')
    | .error e => .error e
  | _ + 1, '.' :: rest => .ok (any, rest)
  | _ + 1, '\\' :: c :: rest =>
    match shorthand c with
    | some k => .ok (.cls k, rest)
    | none => .ok (chr (escChar c), rest)
  | _ + 1, c :: rest =>
    if c ∈ ['*', '+', '?', '{'] then .error s!"nothing to repeat before {c}"
    else if c ∈ ['^', '$'] then .error s!"anchors are implicit: the expression matches the whole value; remove {c}"
    else .ok (chr c, rest)
  | _ + 1, [] => .error "unexpected end of the expression"
end

/-- Parse the usual notation. The expression always matches the whole value. Supported:
literals, `.`, `[...]` and `[^...]` with ranges, `\d \w \s \D \W \S` (ASCII), escapes
`\n \t \r \0 \f \v`, grouping, `|`, `*`, `+`, `?`, `{m}`, `{m,}`, `{m,n}`. -/
def parse (s : String) : Except String Regex :=
  let cs := s.toList
  match parseAlt (4 * cs.length + 4) cs with
  | .ok (r, []) => .ok r
  | .ok (_, rest) => .error s!"unexpected {repr (String.ofList rest)}"
  | .error e => .error e

end Regex

end Nonject.Core
