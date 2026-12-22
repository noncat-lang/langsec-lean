/-!
# `\u` escapes

`uEscape c` is how Python's `json.dumps` (with the default `ensure_ascii=True`) writes a
character outside ASCII: `\u` and four lowercase hex digits for a character of the basic
multilingual plane, and a surrogate pair (`\ud83d\ude00`) for a character above
U+FFFF. Other languages write the same (Java's `\uXXXX` string escapes, JavaScript's).

`runSub` runs a one-character step function over a text; `Core.Context.subRun` is
`runSub` of the context's `sub`. It is defined here so that a context can state facts
about escapes in its own fields.
-/

namespace LangSec.Core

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

end LangSec.Core
