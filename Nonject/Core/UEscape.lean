/-!
# Escapes of characters outside ASCII

`uEscape c` is how Python's `json.dumps` (with the default `ensure_ascii=True`) writes a
character outside ASCII: `\u` and four lowercase hex digits for a character of the basic
multilingual plane, and a surrogate pair (`\ud83d\ude00`) for a character above
U+FFFF. Other languages write the same (Java's `\uXXXX` string escapes, JavaScript's).
`pctEscape c` is how URL encoders write it: the UTF-8 bytes, each as `%XX`.

`runSub` runs a one-character step function over a text; `Core.Context.subRun` is
`runSub` of the context's `sub`. It is defined here so that a context can state facts
about escapes in its own fields.
-/

namespace Nonject.Core

def hexLower : List Char := "0123456789abcdef".toList

/-- The lowercase hex digit for `d` (`0` for `d ≥ 16`). -/
def hexDigitLower (d : Nat) : Char := hexLower.getD d '0'

/-- `n` as four lowercase hex digits (`n < 0x10000`). -/
def hex4 (n : Nat) : List Char :=
  [hexDigitLower (n / 4096 % 16), hexDigitLower (n / 256 % 16), hexDigitLower (n / 16 % 16),
   hexDigitLower (n % 16)]

/-- `\u` and the hex digits of `n`. -/
def uEsc4 (n : Nat) : List Char := '\\' :: 'u' :: hex4 n

/-- How `json.dumps` writes the character `c` outside ASCII: `\uXXXX`, or a surrogate
pair above U+FFFF. -/
def uEscape (c : Char) : List Char :=
  let n := c.toNat
  if n < 0x10000 then uEsc4 n
  else uEsc4 (0xD800 + (n - 0x10000) / 1024) ++ uEsc4 (0xDC00 + (n - 0x10000) % 1024)

/-! ## Percent escapes -/

def hexUpper : List Char := "0123456789ABCDEF".toList

/-- The uppercase hex digit for `d` (`0` for `d ≥ 16`). -/
def hexDigitUpper (d : Nat) : Char := hexUpper.getD d '0'

/-- The UTF-8 bytes of the code point `n`. -/
def utf8Bytes (n : Nat) : List Nat :=
  if n < 0x80 then [n]
  else if n < 0x800 then [0xC0 + n / 64, 0x80 + n % 64]
  else if n < 0x10000 then [0xE0 + n / 4096, 0x80 + n / 64 % 64, 0x80 + n % 64]
  else [0xF0 + n / 262144, 0x80 + n / 4096 % 64, 0x80 + n / 64 % 64, 0x80 + n % 64]

/-- A byte as `%` and two uppercase hex digits. -/
def pctByte (b : Nat) : List Char := ['%', hexDigitUpper (b / 16 % 16), hexDigitUpper (b % 16)]

/-- How URL encoders (`encodeURIComponent`, `urllib.parse.quote`, `URLEncoder.encode`)
write a character outside ASCII: its UTF-8 bytes, each as `%XX`. -/
def pctEscape (c : Char) : List Char := (utf8Bytes c.toNat).flatMap pctByte

/-- The escapes for characters outside ASCII that the guards know. -/
inductive Esc where
  /-- `\uXXXX`, surrogate pairs above U+FFFF (`uEscape`). -/
  | u
  /-- UTF-8 bytes as `%XX` (`pctEscape`). -/
  | pct
  deriving Repr, DecidableEq

/-- The escape of `c`. -/
def Esc.text : Esc → Char → List Char
  | .u, c => uEscape c
  | .pct, c => pctEscape c

/-- The characters an escape is written with. -/
def Esc.alphabet : Esc → List Char
  | .u => '\\' :: 'u' :: hexLower
  | .pct => '%' :: hexUpper

theorem getD_mem {l : List Char} {d : Char} (hd : d ∈ l) (i : Nat) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => exact hd
  | some x => exact List.mem_of_getElem? h

theorem hexDigitLower_mem' (d : Nat) : hexDigitLower d ∈ hexLower := getD_mem (by decide) d
theorem hexDigitUpper_mem' (d : Nat) : hexDigitUpper d ∈ hexUpper := getD_mem (by decide) d

theorem uEsc4_mem {n : Nat} {x : Char} (h : x ∈ uEsc4 n) : x ∈ Esc.alphabet .u := by
  simp only [uEsc4, hex4, List.mem_cons, List.not_mem_nil, or_false] at h
  simp only [Esc.alphabet, List.mem_cons]
  rcases h with h | h | h | h | h | h <;> subst h <;> simp [hexDigitLower_mem']

/-- An escape is written with the characters of its alphabet. -/
theorem Esc.text_mem (e : Esc) (c : Char) : ∀ x ∈ e.text c, x ∈ e.alphabet := by
  intro x hx
  cases e with
  | u =>
    simp only [Esc.text, uEscape] at hx
    split at hx
    · exact uEsc4_mem hx
    · rcases List.mem_append.mp hx with h | h <;> exact uEsc4_mem h
  | pct =>
    simp only [Esc.text, pctEscape, List.mem_flatMap] at hx
    obtain ⟨b, -, hb⟩ := hx
    simp only [pctByte, List.mem_cons, List.not_mem_nil, or_false] at hb
    simp only [Esc.alphabet, List.mem_cons]
    rcases hb with h | h | h <;> subst h <;> simp [hexDigitUpper_mem']

/-- Run a step function over a text: the final state and the output (reversed), or
`none` if a step fails. -/
def runSub {S : Type} (sub : S → Char → Option (S × List Char)) : S → List Char → Option (S × List Char)
  | s, [] => some (s, [])
  | s, c :: cs =>
    match sub s c with
    | none => none
    | some (s', δ) =>
      match runSub sub s' cs with
      | none => none
      | some (s'', out) => some (s'', out ++ δ)

theorem runSub_cons_of {S : Type} {sub : S → Char → Option (S × List Char)} {s s' : S} {c : Char}
    {δ : List Char} (cs : List Char) (h : sub s c = some (s', δ)) :
    runSub sub s (c :: cs) = (runSub sub s' cs).map fun p => (p.1, p.2 ++ δ) := by
  simp only [runSub, h]
  cases runSub sub s' cs <;> rfl

end Nonject.Core
