import Nonject.Fmt.Template
import Nonject.Core.Lookup
import Std.Data.HashSet
import Std.Data.HashMap

/-!
# Format descriptions

A consumer's lexer, written as a table of states. Each state says, per character,
what the lexer does; the module builds the `Lexer`, the `Context` and the `Format`
from it and proves their obligations once, for every description.

* A state may have a **token open** (`kind = some k`): its content is collected, and the
  token `⟨k, content⟩` is emitted when the state closes. A state without a kind is
  between tokens.
* `Act.go toks out next`: emit the fixed tokens `toks`, add `out` to the content (the
  character itself, nothing, or decoded text such as `\n` for the escape `\n`), and go
  to `next`. The content goes along to `next`.
* `Act.close next`: emit the open token (none if the state has no kind), and handle the
  character again in `next` with empty content. Handling it again must not close once
  more.
* `Act.push toks out ret next`: like `go`, and push the state `ret` on the stack.
* `Act.pop toks out onEmpty`: like `go`, to the state popped from the stack; with an
  empty stack, `onEmpty` instead.
* `Act.fail msg`: the consumer rejects the input.
* At the end of the input, a state closes its token and emits fixed tokens
  (`EndAct.close`), drops its content and emits fixed tokens (`EndAct.drop`), or
  fails.

A value may start in a state that has a kind, is marked `hole` (the default), and whose default
action (for the characters no rule names) is `go [] .keep s'` with the same default
in `s'`: those characters are plain content there. The token kinds are the states'
kinds: states with the same kind emit the same token for the same content.

The stack makes a description a deterministic pushdown transducer: nested comments,
brackets, JSON. It holds return states. It is the context's *frame*: a value cannot
change it (inside a token only `go` without tokens runs), so the proofs about holes
hold for any stack. The input may end only with an empty stack.

The token sequence is what the consumer's parser gets; the parser itself is not
modelled (it is a function of the tokens, so equal tokens give equal parse trees). With
the stack, a description can also check the parser's grammar, so that it rejects what
the consumer rejects.
-/

namespace Nonject.Fmt.Desc

open Nonject.Core Lexer

/-! ## `\u` escapes -/

/-- The value of a hex digit, either case. -/
def hexVal? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else none

/-- The number the hex digits `cs` stand for, after the digits of `n`. -/
def hexNum? : Nat → List Char → Option Nat
  | n, [] => some n
  | n, c :: cs =>
    match hexVal? c with
    | some v => hexNum? (16 * n + v) cs
    | none => none

/-- `\uXXXX`, the four hex digits: the character, unless it is a surrogate. -/
def decodeU4 (cs : List Char) : Option (List Char) :=
  if cs.length = 4 then
    match hexNum? 0 cs with
    | some n => if n < 0xD800 ∨ 0xDFFF < n then some [Char.ofNat n] else none
    | none => none
  else none

/-- A surrogate pair `\uD8xx\uDCxx`, its eight hex digits: the character above U+FFFF. -/
def decodeU8 (cs : List Char) : Option (List Char) :=
  if cs.length = 8 then
    match hexNum? 0 (cs.take 4), hexNum? 0 (cs.drop 4) with
    | some h, some l =>
      if 0xD800 ≤ h ∧ h ≤ 0xDBFF ∧ 0xDC00 ≤ l ∧ l ≤ 0xDFFF then
        some [Char.ofNat (0x10000 + (h - 0xD800) * 1024 + (l - 0xDC00))]
      else none
    | _, _ => none
  else none

theorem hexVal?_lower : ∀ d < 16, hexVal? (hexDigitLower d) = some d := by decide

theorem hexNum?_hex4 (m n : Nat) (hn : n < 0x10000) : hexNum? m (hex4 n) = some (65536 * m + n) := by
  have h1 := hexVal?_lower (n / 4096 % 16) (Nat.mod_lt _ (by omega))
  have h2 := hexVal?_lower (n / 256 % 16) (Nat.mod_lt _ (by omega))
  have h3 := hexVal?_lower (n / 16 % 16) (Nat.mod_lt _ (by omega))
  have h4 := hexVal?_lower (n % 16) (Nat.mod_lt _ (by omega))
  simp only [hex4, hexNum?, h1, h2, h3, h4, Option.some.injEq]
  omega

theorem length_hex4 (n : Nat) : (hex4 n).length = 4 := rfl

theorem decodeU4_hex4 {n : Nat} (hn : n < 0x10000) (hs : n < 0xD800 ∨ 0xDFFF < n) :
    decodeU4 (hex4 n) = some [Char.ofNat n] := by
  simp only [decodeU4, length_hex4, ↓reduceIte, hexNum?_hex4 0 n hn, Nat.mul_zero, Nat.zero_add]
  simp [hs]

theorem decodeU8_pair {m : Nat} (hm : m < 0x100000) :
    decodeU8 (hex4 (0xD800 + m / 1024) ++ hex4 (0xDC00 + m % 1024)) =
      some [Char.ofNat (0x10000 + m)] := by
  have hh : 0xD800 + m / 1024 < 0x10000 := by omega
  have hl : 0xDC00 + m % 1024 < 0x10000 := by omega
  have ht : (hex4 (0xD800 + m / 1024) ++ hex4 (0xDC00 + m % 1024)).take 4 = hex4 (0xD800 + m / 1024) := by
    simp [hex4]
  have hd : (hex4 (0xD800 + m / 1024) ++ hex4 (0xDC00 + m % 1024)).drop 4 = hex4 (0xDC00 + m % 1024) := by
    simp [hex4]
  simp only [decodeU8, List.length_append, length_hex4, ht, hd, hexNum?_hex4 0 _ hh,
    hexNum?_hex4 0 _ hl, Nat.mul_zero, Nat.zero_add]
  have : 0xD800 ≤ 0xD800 + m / 1024 ∧ 0xD800 + m / 1024 ≤ 0xDBFF ∧ 0xDC00 ≤ 0xDC00 + m % 1024 ∧
      0xDC00 + m % 1024 ≤ 0xDFFF := by omega
  have e : 0x10000 + (0xD800 + m / 1024 - 0xD800) * 1024 + (0xDC00 + m % 1024 - 0xDC00) =
      0x10000 + m := by omega
  simp only [this, and_self, ↓reduceIte, e]

/-! ## Percent escapes -/

/-- Hex digits in pairs, to bytes. -/
def hexBytes? : List Char → Option (List Nat)
  | [] => some []
  | [_] => none
  | a :: b :: rest =>
    match hexVal? a, hexVal? b, hexBytes? rest with
    | some x, some y, some r => some ((16 * x + y) :: r)
    | _, _, _ => none

/-- A continuation byte of UTF-8. -/
def cont (b : Nat) : Prop := 0x80 ≤ b ∧ b < 0xC0

instance (b : Nat) : Decidable (cont b) := inferInstanceAs (Decidable (_ ∧ _))

/-- The code point that the UTF-8 bytes stand for, if they are one well-formed sequence
(no overlong form, no surrogate, nothing beyond U+10FFFF). -/
def utf8Decode? : List Nat → Option Nat
  | [b] => if b < 0x80 then some b else none
  | [b1, b2] =>
    if 0xC2 ≤ b1 ∧ b1 < 0xE0 ∧ cont b2 then some ((b1 - 0xC0) * 64 + (b2 - 0x80)) else none
  | [b1, b2, b3] =>
    let n := (b1 - 0xE0) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)
    if 0xE0 ≤ b1 ∧ b1 < 0xF0 ∧ cont b2 ∧ cont b3 ∧ 0x800 ≤ n ∧ (n < 0xD800 ∨ 0xDFFF < n) then
      some n else none
  | [b1, b2, b3, b4] =>
    let n := (b1 - 0xF0) * 262144 + (b2 - 0x80) * 4096 + (b3 - 0x80) * 64 + (b4 - 0x80)
    if 0xF0 ≤ b1 ∧ b1 < 0xF5 ∧ cont b2 ∧ cont b3 ∧ cont b4 ∧ 0x10000 ≤ n ∧ n < 0x110000 then
      some n else none
  | _ => none

/-- `%XX...`, the hex digits of one UTF-8 sequence (either case): the character. -/
def decodePct (cs : List Char) : Option (List Char) :=
  match hexBytes? cs with
  | some bs => (utf8Decode? bs).map fun n => [Char.ofNat n]
  | none => none

theorem hexVal?_upper : ∀ d < 16, hexVal? (hexDigitUpper d) = some d := by decide

theorem hexBytes?_cons {b : Nat} (hb : b < 256) (rest : List Char) :
    hexBytes? (hexDigitUpper (b / 16 % 16) :: hexDigitUpper (b % 16) :: rest) =
      (hexBytes? rest).map (b :: ·) := by
  have h1 := hexVal?_upper (b / 16 % 16) (Nat.mod_lt _ (by omega))
  have h2 := hexVal?_upper (b % 16) (Nat.mod_lt _ (by omega))
  have e : 16 * (b / 16 % 16) + b % 16 = b := by omega
  simp only [hexBytes?, h1, h2]
  cases hexBytes? rest <;> simp [e]

structure Tok where
  kind : String
  text : List Char
  deriving Repr, DecidableEq

inductive Out where
  | keep
  | drop
  | lit (cs : List Char)
  /-- The text `cs`, then the character itself (`\\c` kept as `\\c`). -/
  | prefixed (cs : List Char)
  /-- Nothing yet: the character goes into the escape buffer, which may hold at most
  `max` characters (more is an error). -/
  | buffer (max : Nat)
  /-- The escape ends with this character (which is dropped): the description's
  decoder number `dec` turns the buffer into text, or rejects it. The buffer is emptied. -/
  | flush (dec : Nat)
  /-- Like `flush`, but the character is the last one of the escape (`\u0041`). -/
  | flushWith (dec : Nat)
  /-- The escape `\uXXXX` ends with this hex digit, the buffer holds the other three:
  the character, unless it is a surrogate (`decodeU4`). -/
  | flushU
  /-- A surrogate pair `\uD8xx\uDCxx` ends with this hex digit, the buffer holds the
  other seven: the character above U+FFFF (`decodeU8`). -/
  | flushU2
  /-- A percent escape `%XX`, or a UTF-8 sequence of them, ends with this hex digit; the
  buffer holds the other hex digits: the character (`decodePct`). -/
  | flushP
  deriving Repr, DecidableEq

inductive Act where
  | go (toks : List Tok) (out : Out) (next : Nat)
  | close (next : Nat)
  /-- Like `close`, but the content becomes a token of kind `kind` (none: dropped), and
  the fixed tokens `toks` follow it. A value cannot leave its token this way. -/
  | emit (kind : Option String) (toks : List Tok) (next : Nat)
  /-- Like `go`, and push `ret`. -/
  | push (toks : List Tok) (out : Out) (ret next : Nat)
  /-- Like `go`, to the state popped from the stack; `onEmpty` if the stack is empty. -/
  | pop (toks : List Tok) (out : Out) (onEmpty : Act)
  | fail (msg : String)
  deriving Repr, DecidableEq

inductive EndAct where
  | close (toks : List Tok)
  | drop (toks : List Tok)
  | fail (msg : String)
  deriving Repr, DecidableEq

structure StateD where
  name : String
  kind : Option String := none
  rules : List (List Char × Act) := []
  dflt : Act
  atEnd : EndAct := .close []
  hole : Bool := true
  /-- A value that starts here must be the text of a nested site (`Part.nest`): why
(the value would be all of a URL in an HTML attribute). -/
  nestOnly : Option String := none
  deriving Repr

/-- A format description. -/
structure Desc where
  name : String
  states : Array StateD
  init : Nat := 0
  /-- The characters a value can contain at all. -/
  valid : Char → Bool := fun _ => true
  /-- Values to try in counterexample search, besides those built from the specials. -/
  attacks : List String := []
  sample : String := "a"
  /-- Token kinds that show an injection; counterexamples with one are preferred. -/
  markers : List String := []
  /-- What the consumer's parser makes of the tokens (see `Format.normalize`). -/
  normalize : List Tok → List Tok := id
  /-- Token kinds whose content is read as another language: the kind, the language,
  and whether it is code (see `Format.nested`). -/
  nested : List (String × String × Bool) := []
  /-- Token kinds whose content ends with a constant text of the delimiter: the kind and
  the text (see `Format.closing`). `normalize` takes it off. -/
  closing : List (String × String) := []
  /-- Token kinds that are code of the language itself (see `Format.code`). -/
  code : List String := []
  /-- Decoders of escape sequences, for `Out.flush`: the buffered characters in order,
  to the text they stand for (`"amp"` to `"&"`), or `none` if the consumer rejects them. -/
  decoders : List (List Char → Option (List Char)) := []

namespace Desc

variable (D : Desc)

def dead : StateD :=
  { name := "dead", dflt := .fail "no such state", atEnd := .fail "no such state", hole := false }

/-- State `q`, or `dead` (`st_eq`), read so that the kernel is fast (`Core.lookupD`). -/
def st (q : Nat) : StateD := lookupD D.states q dead

theorem st_eq (q : Nat) : D.st q = D.states.getD q dead := lookupD_eq ..

def act (q : Nat) (c : Char) : Act :=
  match (D.st q).rules.find? (fun r => hasChar r.1 c) with
  | some r => r.2
  | none => (D.st q).dflt

structure Mode where
  q : Nat
  acc : List Char
  /-- The escape sequence being read, reversed. -/
  buf : List Char := []
  /-- The stack of return states, top first. -/
  stk : List Nat := []
  deriving Repr, DecidableEq

inductive Err where
  | unexpected (c : Char) (state msg : String)
  | atEnd (state msg : String)
  | twoCloses (state : String)
  | unclosed (state : String)
  deriving Repr, DecidableEq

def tokOf (q : Nat) (acc : List Char) : List Tok :=
  match (D.st q).kind with
  | some k => [⟨k, acc.reverse⟩]
  | none => []

/-- What a character adds to the content (reversed), and the new escape buffer; `none`
if the escape is rejected. -/
def outStep : Out → Char → List Char → Option (List Char × List Char)
  | .keep, c, b => some ([c], b)
  | .drop, _, b => some ([], b)
  | .lit cs, _, b => some (cs.reverse, b)
  | .prefixed cs, c, b => some (c :: cs.reverse, b)
  | .buffer max, c, b => if b.length < max then some ([], c :: b) else none
  | .flush dec, _, b => ((D.decoders.getD dec fun _ => none) b.reverse).map fun t => (t.reverse, [])
  | .flushWith dec, c, b =>
    ((D.decoders.getD dec fun _ => none) (c :: b).reverse).map fun t => (t.reverse, [])
  | .flushU, c, b => (decodeU4 (c :: b).reverse).map fun t => (t.reverse, [])
  | .flushU2, c, b => (decodeU8 (c :: b).reverse).map fun t => (t.reverse, [])
  | .flushP, c, b => (decodePct (c :: b).reverse).map fun t => (t.reverse, [])

/-- Go on with `out` to `next` and stack `stk`, emitting `toks`. -/
def goTo (m : Mode) (c : Char) (toks : List Tok) (out : Out) (next : Nat) (stk : List Nat) :
    Except Err (List Tok × Mode) :=
  match D.outStep out c m.buf with
  | some (δ, b) => .ok (toks.reverse, ⟨next, δ ++ m.acc, b, stk⟩)
  | none => .error (.unexpected c (D.st m.q).name "an escape sequence the model does not cover")

/-- One action that does not close the open token. -/
def exec (m : Mode) (c : Char) : Act → Except Err (List Tok × Mode)
  | .go toks out next => D.goTo m c toks out next m.stk
  | .push toks out ret next => D.goTo m c toks out next (ret :: m.stk)
  | .pop toks out onEmpty =>
    match m.stk with
    | q :: rest => D.goTo m c toks out q rest
    | [] => exec m c onEmpty
  | .close _ | .emit .. => .error (.twoCloses (D.st m.q).name)
  | .fail msg => .error (.unexpected c (D.st m.q).name msg)

def step1 (m : Mode) (c : Char) : Except Err (List Tok × Mode) := D.exec m c (D.act m.q c)

def step (m : Mode) (c : Char) : Except Err (List Tok × Mode) :=
  match D.act m.q c with
  | .close next => emitThen (D.tokOf m.q m.acc) (D.step1 ⟨next, [], [], m.stk⟩ c)
  | .emit k toks next =>
    emitThen (toks.reverse ++ (k.map fun k => [⟨k, m.acc.reverse⟩]).getD [])
      (D.step1 ⟨next, [], [], m.stk⟩ c)
  | _ => D.step1 m c

def finish (m : Mode) : Except Err (List Tok) :=
  if !m.stk.isEmpty then .error (.unclosed (D.st m.q).name) else
  match (D.st m.q).atEnd with
  | .close toks => .ok (toks.reverse ++ D.tokOf m.q m.acc)
  | .drop toks => .ok toks.reverse
  | .fail msg => .error (.atEnd (D.st m.q).name msg)

def lexer : Lexer where
  Tok := Tok
  Mode := Mode
  Err := Err
  tokEq := inferInstance
  init := ⟨D.init, [], [], []⟩
  step := D.step
  finish := D.finish

/-! ## The context -/

/-- A sub-mode: the state and the escape buffer. -/
abbrev S := Nat × List Char

def sub (s : S) (c : Char) : Option (S × List Char) :=
  match D.act s.1 c with
  | .go [] out next => (D.outStep out c s.2).map fun (δ, b) => ((next, b), δ)
  | _ => none

def leave (s : S) (c : Char) : Option (Leave D.lexer (List Nat)) :=
  match D.act s.1 c with
  | .close next =>
    match D.act next c with
    | .close _ | .emit .. => none
    | _ =>
      if (D.st s.1).kind.isSome then some (.reprocess fun f => (⟨next, [], [], f⟩ : Mode))
      else none
  | _ => none

def specials (s : Nat) : List Char := (D.st s).rules.flatMap (·.1)

def after (s : Nat) : Nat :=
  match (D.st s).dflt with
  | .go [] .keep s' => if (D.st s').dflt = .go [] .keep s' then s' else s
  | _ => s

def holeCtx (s : Nat) : Bool :=
  (D.st s).kind.isSome && (D.st s).hole && decide ((D.st s).dflt = .go [] .keep (D.after s))

def final (s : Nat) : Bool := (D.st s).kind.isSome && decide ((D.st s).atEnd = .close [])

def tok (s : Nat) (acc : List Char) : Tok := ⟨(D.st s).kind.getD "", acc⟩

theorem act_of_not_special {s : Nat} {c : Char} (h : c ∉ D.specials s) :
    D.act s c = (D.st s).dflt := by
  unfold act
  have : (D.st s).rules.find? (fun r => hasChar r.1 c) = none := by
    rw [List.find?_eq_none]
    intro r hr hc
    apply h
    simp only [specials, List.mem_flatMap]
    exact ⟨r, hr, by simpa using hc⟩
  rw [this]

theorem after_cases (s : Nat) :
    (∃ t, D.after s = t ∧ (D.st t).dflt = .go [] .keep t) ∨ D.after s = s := by
  unfold after
  split
  · split
    · exact .inl ⟨_, rfl, by assumption⟩
    · exact .inr rfl
  · exact .inr rfl

theorem after_after (s : Nat) : D.after (D.after s) = D.after s := by
  rcases D.after_cases s with ⟨t, ht, hd⟩ | h
  · rw [ht]
    unfold after
    rw [hd]
    simp [hd]
  · rw [h, h]

theorem tokOf_some {s : Nat} (h : (D.st s).kind.isSome = true) (acc : List Char) :
    D.tokOf s acc = [D.tok s acc.reverse] := by
  unfold tokOf tok
  cases hk : (D.st s).kind with
  | none => simp [hk] at h
  | some k => rfl

/-! ## `\u` escapes of characters outside ASCII -/

/-- `c` is dropped in state `q`: the next state. -/
def dropStep (q : Nat) (c : Char) : Option Nat :=
  match D.act q c with
  | .go [] .drop q' => some q'
  | _ => none

/-- Every character of `cl` goes into the escape buffer in state `q`, where it holds `n`
characters, and leads to the same next state. -/
def bufStep (q n : Nat) : List Char → Option Nat
  | [] => none
  | cl@(c0 :: _) =>
    match D.act q c0 with
    | .go [] (.buffer m) q' =>
      if n < m ∧ cl.all (fun c => decide (D.act q c = .go [] (.buffer m) q')) then some q' else none
    | _ => none

/-- Every character of `cl` ends the escape in state `q` with `fin`, to `target`. -/
def flushOk (q : Nat) (cl : List Char) (fin : Out) (target : Nat) : Bool :=
  cl.all fun c => decide (D.act q c = .go [] fin target)

theorem sub_of_dropStep {q q' : Nat} {c : Char} (h : D.dropStep q c = some q') (b : List Char) :
    D.sub (q, b) c = some ((q', b), []) := by
  unfold dropStep at h
  split at h
  · rename_i q'' ha
    simp only [Option.some.injEq] at h
    subst h
    simp [sub, ha, outStep]
  · contradiction

theorem sub_of_bufStep {q n q' : Nat} {cl : List Char} {c : Char} (h : D.bufStep q n cl = some q')
    (hc : c ∈ cl) {b : List Char} (hb : b.length = n) :
    D.sub (q, b) c = some ((q', c :: b), []) := by
  unfold bufStep at h
  split at h
  · contradiction
  · split at h
    · rename_i m q'' _
      split at h
      · rename_i hh
        simp only [Option.some.injEq] at h
        subst h
        have hac := List.all_eq_true.mp hh.2 c hc
        simp only [decide_eq_true_eq] at hac
        have hlt : b.length < m := hb ▸ hh.1
        simp [sub, hac, outStep, hlt]
      · contradiction
    · contradiction

theorem sub_of_flushOk {q t : Nat} {cl : List Char} {fin : Out} {c : Char}
    (h : D.flushOk q cl fin t = true) (hc : c ∈ cl) (b : List Char) :
    D.sub (q, b) c = (D.outStep fin c b).map fun p => ((t, p.2), p.1) := by
  have hac := List.all_eq_true.mp h c hc
  simp only [decide_eq_true_eq] at hac
  simp only [sub, hac]

/-- From `q`, the escape `\u` with the hex digits from `c1`, `c2` and two more ends in `q`. -/
def bmpOk (q : Nat) (c1 c2 : List Char) : Bool :=
  match D.dropStep q '\\' with
  | none => false
  | some q1 =>
  match D.dropStep q1 'u' with
  | none => false
  | some q2 =>
  match D.bufStep q2 0 c1 with
  | none => false
  | some q3 =>
  match D.bufStep q3 1 c2 with
  | none => false
  | some q4 =>
  match D.bufStep q4 2 hexLower with
  | none => false
  | some q5 => D.flushOk q5 hexLower .flushU q

/-- From `q`, a surrogate pair `\ud[89ab]XX\ud[cdef]XX` ends in `q`. -/
def pairOk (q : Nat) : Bool :=
  match D.dropStep q '\\' with
  | none => false
  | some q1 =>
  match D.dropStep q1 'u' with
  | none => false
  | some q2 =>
  match D.bufStep q2 0 ['d'] with
  | none => false
  | some q3 =>
  match D.bufStep q3 1 "89ab".toList with
  | none => false
  | some q4 =>
  match D.bufStep q4 2 hexLower with
  | none => false
  | some q5 =>
  match D.bufStep q5 3 hexLower with
  | none => false
  | some q6 =>
  match D.dropStep q6 '\\' with
  | none => false
  | some q7 =>
  match D.dropStep q7 'u' with
  | none => false
  | some q8 =>
  match D.bufStep q8 4 ['d'] with
  | none => false
  | some q9 =>
  match D.bufStep q9 5 "cdef".toList with
  | none => false
  | some q10 =>
  match D.bufStep q10 6 hexLower with
  | none => false
  | some q11 => D.flushOk q11 hexLower .flushU2 q

def nonD : List Char := "0123456789abcef".toList
def low8 : List Char := "01234567".toList

/-- In state `q` (with an empty escape buffer), the escapes `json.dumps` writes for
characters outside ASCII (`uEscape`) are read back as the characters. -/
def uescOk (q : Nat) : Bool := D.bmpOk q nonD hexLower && D.bmpOk q ['d'] low8 && D.pairOk q

theorem bmpOk_sound {q : Nat} {c1 c2 : List Char} (h : D.bmpOk q c1 c2 = true) {h1 h2 h3 h4 : Char}
    (e1 : h1 ∈ c1) (e2 : h2 ∈ c2) (e3 : h3 ∈ hexLower) (e4 : h4 ∈ hexLower) :
    runSub D.sub (q, []) ['\\', 'u', h1, h2, h3, h4] =
      (decodeU4 [h1, h2, h3, h4]).map fun t => ((q, []), t.reverse) := by
  unfold bmpOk at h
  split at h; · contradiction
  rename_i q1 s1
  split at h; · contradiction
  rename_i q2 s2
  split at h; · contradiction
  rename_i q3 s3
  split at h; · contradiction
  rename_i q4 s4
  split at h; · contradiction
  rename_i q5 s5
  rw [runSub_cons_of _ (D.sub_of_dropStep s1 []), runSub_cons_of _ (D.sub_of_dropStep s2 []),
    runSub_cons_of _ (D.sub_of_bufStep s3 e1 rfl), runSub_cons_of _ (D.sub_of_bufStep s4 e2 rfl),
    runSub_cons_of _ (D.sub_of_bufStep s5 e3 rfl)]
  simp only [runSub, D.sub_of_flushOk h e4, outStep, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append]
  cases decodeU4 [h1, h2, h3, h4] <;> simp

theorem pairOk_sound {q : Nat} (h : D.pairOk q = true) {h2 h3 h4 l2 l3 l4 : Char}
    (e2 : h2 ∈ "89ab".toList) (e3 : h3 ∈ hexLower) (e4 : h4 ∈ hexLower)
    (f2 : l2 ∈ "cdef".toList) (f3 : l3 ∈ hexLower) (f4 : l4 ∈ hexLower) :
    runSub D.sub (q, []) ['\\', 'u', 'd', h2, h3, h4, '\\', 'u', 'd', l2, l3, l4] =
      (decodeU8 ['d', h2, h3, h4, 'd', l2, l3, l4]).map fun t => ((q, []), t.reverse) := by
  unfold pairOk at h
  split at h; · contradiction
  rename_i q1 s1
  split at h; · contradiction
  rename_i q2 s2
  split at h; · contradiction
  rename_i q3 s3
  split at h; · contradiction
  rename_i q4 s4
  split at h; · contradiction
  rename_i q5 s5
  split at h; · contradiction
  rename_i q6 s6
  split at h; · contradiction
  rename_i q7 s7
  split at h; · contradiction
  rename_i q8 s8
  split at h; · contradiction
  rename_i q9 s9
  split at h; · contradiction
  rename_i q10 s10
  split at h; · contradiction
  rename_i q11 s11
  rw [runSub_cons_of _ (D.sub_of_dropStep s1 []), runSub_cons_of _ (D.sub_of_dropStep s2 []),
    runSub_cons_of _ (D.sub_of_bufStep s3 (List.mem_singleton_self _) rfl),
    runSub_cons_of _ (D.sub_of_bufStep s4 e2 rfl), runSub_cons_of _ (D.sub_of_bufStep s5 e3 rfl),
    runSub_cons_of _ (D.sub_of_bufStep s6 e4 rfl), runSub_cons_of _ (D.sub_of_dropStep s7 _),
    runSub_cons_of _ (D.sub_of_dropStep s8 _),
    runSub_cons_of _ (D.sub_of_bufStep s9 (List.mem_singleton_self _) rfl),
    runSub_cons_of _ (D.sub_of_bufStep s10 f2 rfl), runSub_cons_of _ (D.sub_of_bufStep s11 f3 rfl)]
  simp only [runSub, D.sub_of_flushOk h f4, outStep, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append]
  cases decodeU8 ['d', h2, h3, h4, 'd', l2, l3, l4] <;> simp

theorem hexDigitLower_mem : ∀ d < 16, hexDigitLower d ∈ hexLower := by decide
theorem hexDigitLower_nonD : ∀ d < 16, d ≠ 13 → hexDigitLower d ∈ nonD := by decide
theorem hexDigitLower_low8 : ∀ d < 8, hexDigitLower d ∈ low8 := by decide
theorem hexDigitLower_89ab : ∀ d < 12, 8 ≤ d → hexDigitLower d ∈ "89ab".toList := by decide
theorem hexDigitLower_cdef : ∀ d < 16, 12 ≤ d → hexDigitLower d ∈ "cdef".toList := by decide

/-- **`uescOk` is sound**: in such a state, the escape of every character outside ASCII
is read back as the character, and the lexer is back in the state. -/
theorem uescOk_sound {q : Nat} (h : D.uescOk q = true) (c : Char) (hc : 0x80 ≤ c.toNat) :
    runSub D.sub (q, []) (uEscape c) = some ((q, []), [c]) := by
  simp only [uescOk, Bool.and_eq_true] at h
  obtain ⟨⟨hA, hB⟩, hP⟩ := h
  have hv : c.toNat < 0xd800 ∨ (0xdfff < c.toNat ∧ c.toNat < 0x110000) := c.valid
  have hhex := fun d (hd : d < 16) => hexDigitLower_mem d hd
  by_cases hn : c.toNat < 0x10000
  · simp only [uEscape, hn, ↓reduceIte, uEsc4, hex4]
    have hs : c.toNat < 0xD800 ∨ 0xDFFF < c.toNat := by omega
    have hdec : decodeU4 [hexDigitLower (c.toNat / 4096 % 16), hexDigitLower (c.toNat / 256 % 16),
        hexDigitLower (c.toNat / 16 % 16), hexDigitLower (c.toNat % 16)] = some [c] := by
      have := decodeU4_hex4 hn hs
      simp only [hex4, Char.ofNat_toNat] at this
      exact this
    by_cases hd : c.toNat / 4096 % 16 = 13
    · have hlow : c.toNat / 256 % 16 < 8 := by omega
      have e1 : hexDigitLower (c.toNat / 4096 % 16) ∈ ['d'] := by rw [hd]; decide
      rw [D.bmpOk_sound hB e1 (hexDigitLower_low8 _ hlow) (hhex _ (Nat.mod_lt _ (by omega)))
        (hhex _ (Nat.mod_lt _ (by omega))), hdec]
      rfl
    · rw [D.bmpOk_sound hA (hexDigitLower_nonD _ (Nat.mod_lt _ (by omega)) hd)
        (hhex _ (Nat.mod_lt _ (by omega))) (hhex _ (Nat.mod_lt _ (by omega)))
        (hhex _ (Nat.mod_lt _ (by omega))), hdec]
      rfl
  · simp only [uEscape, hn, ↓reduceIte]
    have hm : c.toNat - 0x10000 < 0x100000 := by omega
    have hdec := decodeU8_pair hm
    have hcn : 0x10000 + (c.toNat - 0x10000) = c.toNat := by omega
    rw [hcn, Char.ofNat_toNat] at hdec
    have d1 : (0xD800 + (c.toNat - 0x10000) / 1024) / 4096 % 16 = 13 := by omega
    have d1' : (0xDC00 + (c.toNat - 0x10000) % 1024) / 4096 % 16 = 13 := by omega
    have hdd : hexDigitLower 13 = 'd' := by decide
    simp only [uEsc4, hex4, d1, d1', hdd, List.cons_append, List.nil_append] at hdec ⊢
    rw [D.pairOk_sound hP (hexDigitLower_89ab _ (by omega) (by omega))
      (hhex _ (Nat.mod_lt _ (by omega))) (hhex _ (Nat.mod_lt _ (by omega)))
      (hexDigitLower_cdef _ (Nat.mod_lt _ (by omega)) (by omega))
      (hhex _ (Nat.mod_lt _ (by omega))) (hhex _ (Nat.mod_lt _ (by omega))), hdec]
    rfl

/-! ## Percent escapes of characters outside ASCII -/

/-- One step of an escape: a fixed character (dropped) or a digit from a class
(buffered). -/
inductive Pat where
  | lit (c : Char)
  | cls (cl : List Char)

/-- The characters match the steps. -/
def Pat.Matches : List Pat → List Char → Prop
  | [], [] => True
  | .lit c :: ps, x :: xs => x = c ∧ Matches ps xs
  | .cls cl :: ps, x :: xs => x ∈ cl ∧ Matches ps xs
  | _, _ => False

/-- The buffered characters of a matching text, in order. -/
def Pat.buffered : List Pat → List Char → List Char
  | .cls _ :: ps, x :: xs => x :: buffered ps xs
  | .lit _ :: ps, _ :: xs => buffered ps xs
  | _, _ => []

/-- The state after the steps, from state `q` with `n` characters in the buffer. -/
def walk (q n : Nat) : List Pat → Option Nat
  | [] => some q
  | .lit c :: ps => (D.dropStep q c).bind fun q' => walk q' n ps
  | .cls cl :: ps => (D.bufStep q n cl).bind fun q' => walk q' (n + 1) ps

theorem walk_sound : ∀ (ps : List Pat) {q n q' : Nat} {xs b : List Char},
    D.walk q n ps = some q' → Pat.Matches ps xs → b.length = n →
    runSub D.sub (q, b) xs = some ((q', (Pat.buffered ps xs).reverse ++ b), [])
  | [], q, n, q', xs, b, h, hm, _ => by
    cases xs with
    | nil =>
      simp only [walk, Option.some.injEq] at h
      subst h
      rfl
    | cons => simp [Pat.Matches] at hm
  | .lit c :: ps, q, n, q', xs, b, h, hm, hb => by
    cases xs with
    | nil => simp [Pat.Matches] at hm
    | cons x xs =>
      simp only [Pat.Matches] at hm
      obtain ⟨rfl, hm⟩ := hm
      simp only [walk] at h
      cases hd : D.dropStep q x with
      | none => simp [hd] at h
      | some q1 =>
        simp only [hd, Option.bind_some] at h
        rw [runSub_cons_of _ (D.sub_of_dropStep hd b), walk_sound ps h hm hb]
        simp [Pat.buffered]
  | .cls cl :: ps, q, n, q', xs, b, h, hm, hb => by
    cases xs with
    | nil => simp [Pat.Matches] at hm
    | cons x xs =>
      simp only [Pat.Matches] at hm
      obtain ⟨hx, hm⟩ := hm
      simp only [walk] at h
      cases hd : D.bufStep q n cl with
      | none => simp [hd] at h
      | some q1 =>
        simp only [hd, Option.bind_some] at h
        have hb' : (x :: b).length = n + 1 := by simp [hb]
        rw [runSub_cons_of _ (D.sub_of_bufStep hd hx hb), walk_sound ps h hm hb']
        simp [Pat.buffered]

theorem runSub_append_of {S : Type} {sub : S → Char → Option (S × List Char)} :
    ∀ {s s' : S} {xs : List Char}, runSub sub s xs = some (s', []) →
    ∀ ys, runSub sub s (xs ++ ys) = runSub sub s' ys
  | s, s', [], h, ys => by
    simp only [runSub, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl
  | s, s', x :: xs, h, ys => by
    simp only [runSub] at h
    split at h
    · contradiction
    · rename_i s1 δ hs
      split at h
      · contradiction
      · rename_i s2 out hr
        simp only [Option.some.injEq, Prod.mk.injEq, List.append_eq_nil_iff] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [List.cons_append, runSub_cons_of _ hs, runSub_append_of hr ys]
        cases runSub sub s2 ys <;> simp

def hexCD : List Char := "CD".toList
def hex89AB : List Char := "89AB".toList

/-- The steps of the UTF-8 percent escapes of characters outside ASCII, without the
last hex digit: two, three and four bytes. -/
def pctPats : List (List Pat) :=
  [[.lit '%', .cls hexCD, .cls hexUpper, .lit '%', .cls hex89AB],
   [.lit '%', .cls ['E'], .cls hexUpper, .lit '%', .cls hex89AB, .cls hexUpper,
    .lit '%', .cls hex89AB],
   [.lit '%', .cls ['F'], .cls hexUpper, .lit '%', .cls hex89AB, .cls hexUpper,
    .lit '%', .cls hex89AB, .cls hexUpper, .lit '%', .cls hex89AB]]

/-- In state `q` (with an empty escape buffer), the percent escapes URL encoders write
for characters outside ASCII (`pctEscape`) are read back as the characters, and the
lexer goes on in state `t`. -/
def pctOk (q t : Nat) : Bool :=
  pctPats.all fun ps =>
    match D.walk q 0 ps with
    | some q' => D.flushOk q' hexUpper .flushP t
    | none => false

/-- The state after a percent escape from `q`, as the first escape's last digit says
(not trusted: `pctOk` checks it). -/
def pctTarget (q : Nat) : Option Nat :=
  match pctPats.head?.bind (D.walk q 0) with
  | some q' =>
    match D.act q' '0' with
    | .go [] .flushP t => some t
    | _ => none
  | none => none

theorem pctOk_run {q t : Nat} {ps : List Pat} (h : D.pctOk q t = true) (hp : ps ∈ pctPats)
    {xs : List Char} (hm : Pat.Matches ps xs) {d : Char} (hd : d ∈ hexUpper) :
    runSub D.sub (q, []) (xs ++ [d]) =
      (decodePct (Pat.buffered ps xs ++ [d])).map fun r => ((t, []), r.reverse) := by
  have hps := List.all_eq_true.mp h ps hp
  split at hps
  · rename_i q' hw
    rw [runSub_append_of (D.walk_sound ps hw hm rfl)]
    simp only [runSub, D.sub_of_flushOk hps hd, outStep, List.append_nil, List.reverse_cons,
      List.reverse_reverse]
    cases decodePct (Pat.buffered ps xs ++ [d]) <;> simp
  · contradiction

theorem hexDigitUpper_mem : ∀ d < 16, hexDigitUpper d ∈ hexUpper := by decide
theorem hexDigitUpper_CD : ∀ d < 14, 12 ≤ d → hexDigitUpper d ∈ hexCD := by decide
theorem hexDigitUpper_89AB : ∀ d < 12, 8 ≤ d → hexDigitUpper d ∈ hex89AB := by decide

/-- **`pctOk` is sound**: in such a state, the percent escape of every character outside
ASCII is read back as the character, and the lexer is back in the state. -/
theorem pctOk_sound {q t : Nat} (h : D.pctOk q t = true) (c : Char) (hc : 0x80 ≤ c.toNat) :
    runSub D.sub (q, []) (pctEscape c) = some ((t, []), [c]) := by
  have hv : c.toNat < 0xd800 ∨ (0xdfff < c.toNat ∧ c.toNat < 0x110000) := c.valid
  have hhex := fun d (hd : d < 16) => hexDigitUpper_mem d hd
  have hcont := fun d (h1 : d < 12) (h2 : 8 ≤ d) => hexDigitUpper_89AB d h1 h2
  have hE : hexDigitUpper 14 = 'E' := by decide
  have hF : hexDigitUpper 15 = 'F' := by decide
  have hof : Char.ofNat c.toNat = c := Char.ofNat_toNat c
  generalize hn : c.toNat = n at hv hc hof
  have hnc : ¬ n < 0x80 := by omega
  by_cases h2 : n < 0x800
  · have e : pctEscape c = ['%', hexDigitUpper ((0xC0 + n / 64) / 16 % 16),
        hexDigitUpper ((0xC0 + n / 64) % 16), '%', hexDigitUpper ((0x80 + n % 64) / 16 % 16)] ++
        [hexDigitUpper ((0x80 + n % 64) % 16)] := by
      simp [pctEscape, utf8Bytes, hn, hnc, h2, pctByte]
    have hm : Pat.Matches [.lit '%', .cls hexCD, .cls hexUpper, .lit '%', .cls hex89AB]
        ['%', hexDigitUpper ((0xC0 + n / 64) / 16 % 16), hexDigitUpper ((0xC0 + n / 64) % 16), '%',
          hexDigitUpper ((0x80 + n % 64) / 16 % 16)] := by
      simp only [Pat.Matches, true_and, and_true]
      exact ⟨hexDigitUpper_CD _ (by omega) (by omega), hhex _ (by omega), hcont _ (by omega) (by omega)⟩
    rw [e, D.pctOk_run h (by simp [pctPats]) hm (hhex _ (by omega))]
    simp only [Pat.buffered, List.cons_append, List.nil_append, decodePct,
      hexBytes?_cons (b := 0xC0 + n / 64) (by omega), hexBytes?_cons (b := 0x80 + n % 64) (by omega)]
    simp only [hexBytes?, Option.map_some, utf8Decode?, cont]
    have : 0xC2 ≤ 0xC0 + n / 64 ∧ 0xC0 + n / 64 < 0xE0 ∧ 0x80 ≤ 0x80 + n % 64 ∧ 0x80 + n % 64 < 0xC0 := by
      omega
    simp [this]
    rw [show n / 64 * 64 + n % 64 = n by omega, hof]
  by_cases h3 : n < 0x10000
  · have e : pctEscape c = ['%', hexDigitUpper ((0xE0 + n / 4096) / 16 % 16),
        hexDigitUpper ((0xE0 + n / 4096) % 16), '%', hexDigitUpper ((0x80 + n / 64 % 64) / 16 % 16),
        hexDigitUpper ((0x80 + n / 64 % 64) % 16), '%', hexDigitUpper ((0x80 + n % 64) / 16 % 16)] ++
        [hexDigitUpper ((0x80 + n % 64) % 16)] := by
      simp [pctEscape, utf8Bytes, hn, hnc, h2, h3, pctByte]
    have d1 : (0xE0 + n / 4096) / 16 % 16 = 14 := by omega
    have hm : Pat.Matches [.lit '%', .cls ['E'], .cls hexUpper, .lit '%', .cls hex89AB, .cls hexUpper,
          .lit '%', .cls hex89AB]
        ['%', hexDigitUpper ((0xE0 + n / 4096) / 16 % 16), hexDigitUpper ((0xE0 + n / 4096) % 16), '%',
          hexDigitUpper ((0x80 + n / 64 % 64) / 16 % 16), hexDigitUpper ((0x80 + n / 64 % 64) % 16), '%',
          hexDigitUpper ((0x80 + n % 64) / 16 % 16)] := by
      simp only [Pat.Matches, true_and, and_true, d1, hE, List.mem_singleton]
      exact ⟨hhex _ (by omega), hcont _ (by omega) (by omega), hhex _ (by omega),
        hcont _ (by omega) (by omega)⟩
    rw [e, D.pctOk_run h (by simp [pctPats]) hm (hhex _ (by omega))]
    simp only [Pat.buffered, List.cons_append, List.nil_append, decodePct,
      hexBytes?_cons (b := 0xE0 + n / 4096) (by omega),
      hexBytes?_cons (b := 0x80 + n / 64 % 64) (by omega), hexBytes?_cons (b := 0x80 + n % 64) (by omega)]
    simp only [hexBytes?, Option.map_some, utf8Decode?, cont]
    have e2 : (0xE0 + n / 4096 - 0xE0) * 4096 + (0x80 + n / 64 % 64 - 0x80) * 64 +
        (0x80 + n % 64 - 0x80) = n := by omega
    have : 0xE0 ≤ 0xE0 + n / 4096 ∧ 0xE0 + n / 4096 < 0xF0 ∧
        (0x80 ≤ 0x80 + n / 64 % 64 ∧ 0x80 + n / 64 % 64 < 0xC0) ∧
        (0x80 ≤ 0x80 + n % 64 ∧ 0x80 + n % 64 < 0xC0) ∧ 0x800 ≤ n ∧ (n < 0xD800 ∨ 0xDFFF < n) := by
      omega
    simp only [e2]
    simp [this, hof]
  · have e : pctEscape c = ['%', hexDigitUpper ((0xF0 + n / 262144) / 16 % 16),
        hexDigitUpper ((0xF0 + n / 262144) % 16), '%', hexDigitUpper ((0x80 + n / 4096 % 64) / 16 % 16),
        hexDigitUpper ((0x80 + n / 4096 % 64) % 16), '%', hexDigitUpper ((0x80 + n / 64 % 64) / 16 % 16),
        hexDigitUpper ((0x80 + n / 64 % 64) % 16), '%', hexDigitUpper ((0x80 + n % 64) / 16 % 16)] ++
        [hexDigitUpper ((0x80 + n % 64) % 16)] := by
      simp [pctEscape, utf8Bytes, hn, hnc, h2, h3, pctByte]
    have d1 : (0xF0 + n / 262144) / 16 % 16 = 15 := by omega
    have hm : Pat.Matches [.lit '%', .cls ['F'], .cls hexUpper, .lit '%', .cls hex89AB, .cls hexUpper,
          .lit '%', .cls hex89AB, .cls hexUpper, .lit '%', .cls hex89AB]
        ['%', hexDigitUpper ((0xF0 + n / 262144) / 16 % 16), hexDigitUpper ((0xF0 + n / 262144) % 16),
          '%', hexDigitUpper ((0x80 + n / 4096 % 64) / 16 % 16), hexDigitUpper ((0x80 + n / 4096 % 64) % 16),
          '%', hexDigitUpper ((0x80 + n / 64 % 64) / 16 % 16), hexDigitUpper ((0x80 + n / 64 % 64) % 16),
          '%', hexDigitUpper ((0x80 + n % 64) / 16 % 16)] := by
      simp only [Pat.Matches, true_and, and_true, d1, hF, List.mem_singleton]
      exact ⟨hhex _ (by omega), hcont _ (by omega) (by omega), hhex _ (by omega),
        hcont _ (by omega) (by omega), hhex _ (by omega), hcont _ (by omega) (by omega)⟩
    rw [e, D.pctOk_run h (by simp [pctPats]) hm (hhex _ (by omega))]
    simp only [Pat.buffered, List.cons_append, List.nil_append, decodePct,
      hexBytes?_cons (b := 0xF0 + n / 262144) (by omega),
      hexBytes?_cons (b := 0x80 + n / 4096 % 64) (by omega),
      hexBytes?_cons (b := 0x80 + n / 64 % 64) (by omega), hexBytes?_cons (b := 0x80 + n % 64) (by omega)]
    simp only [hexBytes?, Option.map_some, utf8Decode?, cont]
    have e2 : (0xF0 + n / 262144 - 0xF0) * 262144 + (0x80 + n / 4096 % 64 - 0x80) * 4096 +
        (0x80 + n / 64 % 64 - 0x80) * 64 + (0x80 + n % 64 - 0x80) = n := by omega
    have : 0xF0 ≤ 0xF0 + n / 262144 ∧ 0xF0 + n / 262144 < 0xF5 ∧
        (0x80 ≤ 0x80 + n / 4096 % 64 ∧ 0x80 + n / 4096 % 64 < 0xC0) ∧
        (0x80 ≤ 0x80 + n / 64 % 64 ∧ 0x80 + n / 64 % 64 < 0xC0) ∧
        (0x80 ≤ 0x80 + n % 64 ∧ 0x80 + n % 64 < 0xC0) ∧ 0x10000 ≤ n ∧ n < 0x110000 := by
      omega
    simp only [e2]
    simp [this, hof]

/-- Sub-modes in which escapes of characters outside ASCII are read back. -/
def uesc : Esc → S → Option S
  | .u, s => if s.2 = [] ∧ D.uescOk s.1 = true then some s else none
  | .pct, s =>
    match D.pctTarget s.1 with
    | some t => if s.2 = [] ∧ D.pctOk s.1 t = true then some (t, []) else none
    | none => none

theorem uesc_ok {e : Esc} {s s' : S} (h : D.uesc e s = some s') (c : Char) (hc : 0x80 ≤ c.toNat) :
    runSub D.sub s (e.text c) = some (s', [c]) := by
  obtain ⟨q, b⟩ := s
  cases e with
  | u =>
    simp only [uesc] at h
    split at h
    · rename_i hh
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨rfl, hq⟩ := hh
      exact D.uescOk_sound hq c hc
    · contradiction
  | pct =>
    simp only [uesc] at h
    split at h
    · split at h
      · rename_i hh
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨rfl, hq⟩ := hh
        exact D.pctOk_sound hq c hc
      · contradiction
    · contradiction

def context : Context D.lexer where
  S := S
  sEq := inferInstance
  F := List Nat
  toMode s f acc := (⟨s.1, acc, s.2, f⟩ : Mode)
  tok s _ acc := D.tok s.1 acc
  sub := D.sub
  sub_ok {s c s' δ} h _ acc := by
    show D.step ⟨s.1, acc, s.2, _⟩ c = _
    unfold sub at h
    unfold step step1 exec goTo
    split at h
    · rename_i out next ha
      cases ho : D.outStep out c s.2 with
      | none => simp [ho] at h
      | some r =>
        obtain ⟨δ', b⟩ := r
        simp only [ho, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [ha, ho]
        rfl
    · contradiction
  leave := D.leave
  leave_consume {s c k} h := by
    unfold leave at h
    split at h
    · split at h
      · contradiction
      · contradiction
      · split at h <;> simp at h
    · contradiction
  leave_reprocess {s c k} h f acc := by
    unfold leave at h
    split at h
    · rename_i next ha
      split at h
      · contradiction
      · contradiction
      · rename_i hn hn'
        split at h
        · rename_i hk
          simp only [Option.some.injEq] at h
          cases h
          show D.step ⟨s.1, acc, s.2, f⟩ c = emitThen [D.tok s.1 acc.reverse] (D.step ⟨next, [], [], f⟩ c)
          have h2 : D.step ⟨next, [], [], f⟩ c = D.step1 ⟨next, [], [], f⟩ c := by
            unfold step
            split
            · rename_i n' hc
              exact absurd hc (hn n')
            · rename_i k' t' n' hc
              exact absurd hc (hn' k' t' n')
            · rfl
          rw [h2, ← D.tokOf_some hk]
          unfold step
          simp only [ha]
        · contradiction
    · contradiction
  -- The input may end only with an empty stack, which a context cannot promise for every
  -- frame; the format's `finalF` says it per frame.
  final _ := false
  final_ok h := by simp at h
  recognize m := if D.holeCtx m.q then .ok ((m.q, m.buf), m.stk, m.acc)
    else .error s!"state {(D.st m.q).name} is not a place for a value"
  recognize_ok {m s f A} h := by
    change (if D.holeCtx m.q then Except.ok ((m.q, m.buf), m.stk, m.acc) else _) = _ at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
    · contradiction
  valid := D.valid
  holeCtx s := D.holeCtx s.1
  after s := (D.after s.1, s.2)
  after_after s := by simp only [D.after_after]
  specials s := D.specials s.1
  plain {s c} hs _ hc := by
    unfold holeCtx at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    unfold sub
    rw [D.act_of_not_special hc, hs.2]
    rfl
  uesc := D.uesc
  uesc_ok h c _ hc := D.uesc_ok h c hc

instance : DecidableEq D.lexer.Mode := inferInstanceAs (DecidableEq Mode)
instance : DecidableEq D.context.F := inferInstanceAs (DecidableEq (List Nat))

def tokText (t : Tok) : String := s!"{t.kind}({repr (String.ofList t.text)})"

def errText : Err → String
  | .unexpected c st msg => s!"unexpected {repr c} in {st}: {msg}"
  | .atEnd st msg => s!"end of input in {st}: {msg}"
  | .twoCloses st => s!"the description closes twice in {st}"
  | .unclosed st => s!"end of input in {st}: unclosed nesting"

/-- The characters some state treats specially, and the decoded text of the rules. -/
def specialChars : List Char :=
  (D.states.toList.flatMap fun s => s.rules.flatMap (·.1)).eraseDups

/-- The format. -/
def format : Format where
  L := D.lexer
  C := D.context
  modeEq := inferInstance
  fEq := inferInstance
  K := Option String
  kEq := inferInstance
  key s := (D.st s.1).kind
  tok_key {s s'} h _ c := by
    show D.tok s.1 c = D.tok s'.1 c
    simp only [tok, h]
  finalF s f := D.final s.1 && f.isEmpty
  finalF_ok {s f} h acc := by
    show D.finish ⟨s.1, acc, s.2, f⟩ = _
    simp only [final, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hk, he⟩, hf⟩ := h
    have hf : f = [] := List.isEmpty_iff.mp hf
    subst hf
    unfold finish
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, he,
      List.reverse_nil, List.nil_append]
    rw [D.tokOf_some hk acc]
    rfl
  name := D.name
  tokText := tokText
  errText := errText
  sample := D.sample
  marker t := D.markers.contains (t : Tok).kind
  attackChars := D.specialChars
  attacks := D.attacks
  normalize := D.normalize
  shape t := (t : Tok).kind
  nested k := k.bind fun kind => (D.nested.find? (·.1 == kind)).map (·.2)
  code k := k.any D.code.contains
  nestOnly s := (D.st s.1).nestOnly
  closing k := ((k.bind fun kind => D.closing.find? (·.1 == kind)).map (·.2.toList)).getD []

/-! ## Texts that cover the description (for tests; not trusted) -/

/-- The list without repetitions, in order of first occurrence. -/
def _root_.Nonject.Fmt.Desc.dedup (xs : List (List Char)) : List (List Char) :=
  (xs.foldl (fun (seen, out) x => if seen.contains x then (seen, out) else (seen.insert x, x :: out))
    ((∅ : Std.HashSet (List Char)), [])).2.reverse

/-- The characters to try in state `q`: one for each different action its rules name,
and one the rules do not name. -/
def tryChars (q : Nat) : List Char :=
  let rules := (D.st q).rules
  let named := rules.flatMap (·.1)
  let reps := (rules.foldl (fun (acc : List (Act × Char)) r =>
    match r.1.find? fun c => (D.act q c) == r.2 with
    | some c => if acc.any (·.1 == r.2) then acc else acc ++ [(r.2, c)]
    | none => acc) []).map (·.2)
  let other := ['a', 'b', 'Z', '0', '~', '#', 'é'].find? (fun c => !named.contains c)
  reps ++ other.toList

/-- A configuration for the probe texts: a state and the stack. -/
abbrev Conf := Nat × List Nat

/-- The configuration after an action that does not close. -/
def execNext (stk : List Nat) : Act → Option Conf
  | .go _ _ n => some (n, stk)
  | .push _ _ r n => some (n, r :: stk)
  | .pop _ _ e =>
    match stk with
    | q :: rest => some (q, rest)
    | [] => execNext [] e
  | _ => none

/-- The configuration after character `c`, if the lexer goes on. -/
def next? (k : Conf) (c : Char) : Option Conf :=
  match D.act k.1 c with
  | .close n | .emit _ _ n => execNext k.2 (D.act n c)
  | a => execNext k.2 a

/-- How deep the probe texts nest. -/
def probeDepth : Nat := 3

/-- Breadth-first from the start: the reachable configurations (up to `probeDepth` on
the stack), each with a shortest text to it, and the transitions between them. -/
def explore : Array (Conf × List Char) × List (Nat × Char × Nat) := Id.run do
  let start : Conf := (D.init, [])
  let mut seen : Std.HashMap Conf Nat := ({} : Std.HashMap Conf Nat).insert start 0
  let mut confs : Array (Conf × List Char) := #[(start, [])]
  let mut edges : List (Nat × Char × Nat) := []
  let mut i := 0
  let limit := 4 * D.states.size + 64
  while i < confs.size do
    let (k, p) := confs[i]!
    if k.1 < D.states.size then
      for c in D.tryChars k.1 do
        match D.next? k c with
        | some k' =>
          if k'.2.length ≤ probeDepth && k'.1 < D.states.size then
            match seen[k']? with
            | some j => edges := (i, c, j) :: edges
            | none =>
              if confs.size < limit then
                seen := seen.insert k' confs.size
                edges := (i, c, confs.size) :: edges
                confs := confs.push (k', p ++ [c])
        | none => pure ()
    i := i + 1
  return (confs, edges.reverse)

/-- Whether the input may end in a configuration. -/
def endsOk (k : Conf) : Bool :=
  k.2.isEmpty &&
  match (D.st k.1).atEnd with
  | .fail _ => false
  | _ => true

/-- A short text from each explored configuration to one where the input may end. -/
def completions (confs : Array (Conf × List Char)) (edges : List (Nat × Char × Nat)) :
    Array (Option (List Char)) := Id.run do
  let mut best : Array (Option (List Char)) := confs.map fun (k, _) =>
    if D.endsOk k then some [] else none
  for _ in [0:confs.size + 1] do
    let mut changed := false
    for (i, c, j) in edges do
      if (best[i]?).join.isNone then
        match (best[j]?).join with
        | some t => best := best.set! i (some (c :: t)); changed := true
        | none => pure ()
    if !changed then break
  return best

/-- Texts that take every transition the description has from a reachable
configuration, each completed to an end where possible, and the same texts cut short. -/
def probeTexts : List (List Char) :=
  let (confs, edges) := D.explore
  let cs := D.completions confs edges
  let full := confs.toList.flatMap fun (k, p) =>
    if k.1 ≥ D.states.size then [] else
    (D.tryChars k.1).map fun c =>
      let t := p ++ [c]
      match D.next? k c with
      | some k' =>
        match confs.findIdx? (·.1 == k') with
        | some j => t ++ ((cs[j]?).join.getD [])
        | none => t
      | none => t
  dedup (full ++ full.map fun t => t.take (t.length - 1))

def lex (s : String) : Except Err (List Tok) := Core.Lexer.lex D.lexer s

end Desc

end Nonject.Fmt.Desc
