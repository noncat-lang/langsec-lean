/-!
# Regular expressions over characters

Validators and the conditions of guarded alternatives (`Nonject/Core/Branch.lean`)
describe sets of values by regular expressions. A `Regex` is matched by
Brzozowski derivatives: `accepts r (c :: cs) = accepts (deriv r c) cs`. The
matcher *is* the model of the program's validator; whether it agrees with the real
one is a question for the differential test, so no separate semantics is needed.

`deriv_uniform` is what makes the guard checks finite: all characters that the
expression does not mention behave alike, so one representative stands for them.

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
  | .oneOf cs, c => cs.contains c
  | .noneOf cs, c => !cs.contains c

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

/-- **All characters the expression does not mention have the same derivative.** -/
theorem deriv_uniform : ∀ (r : Regex) {c c' : Char}, c ∉ r.mentioned → c' ∉ r.mentioned →
    deriv r c = deriv r c'
  | .empty, _, _, _, _ => rfl
  | .eps, _, _, _, _ => rfl
  | .cls k, c, c', hc, hc' => by
    simp only [deriv, CClass.test_uniform k hc hc']
  | .seq a b, c, c', hc, hc' => by
    simp only [mentioned, List.mem_append, not_or] at hc hc'
    simp only [deriv, deriv_uniform a hc.1 hc'.1, deriv_uniform b hc.2 hc'.2]
  | .alt a b, c, c', hc, hc' => by
    simp only [mentioned, List.mem_append, not_or] at hc hc'
    simp only [deriv, deriv_uniform a hc.1 hc'.1, deriv_uniform b hc.2 hc'.2]
  | .star a, c, c', hc, hc' => by
    simp only [mentioned] at hc hc'
    simp only [deriv, deriv_uniform a hc hc']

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
