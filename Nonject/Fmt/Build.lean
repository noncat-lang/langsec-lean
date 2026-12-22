import Nonject.Fmt.Desc
import Std.Data.HashMap

/-!
# Building descriptions from structured states

Real consumers have many states that differ in a few flags: "in a word, in command
position, after an `=`", "in a block comment, nested 3 deep". Writing those as numbered
states by hand is error-prone. Here the states are values of a type `σ` with a list
of all of them, and the description is generated: each state's transitions name
states of `σ`, and `build` numbers them.

`build` is part of how a description is written, not of what is proved: the proofs
are about the generated `Desc`, whatever generated it.

The definition numbers the states by their position in `all` (`List.idxOf`), which the
kernel can evaluate, so that `decide` can check a verdict about a built description.
Compiled code numbers them with a hash map (`buildFast`, by `implemented_by`): the same
numbers, the first position of each state, `all.length` for a state not in `all`.
-/

namespace Nonject.Fmt.Desc

variable {σ : Type} [BEq σ] [Hashable σ]

inductive SAct (σ : Type) where
  | go (toks : List Tok) (out : Out) (next : σ)
  | close (next : σ)
  | emit (kind : Option String) (toks : List Tok) (next : σ)
  | push (toks : List Tok) (out : Out) (ret next : σ)
  | pop (toks : List Tok) (out : Out) (onEmpty : SAct σ)
  | fail (msg : String)

structure SState (σ : Type) where
  name : String
  kind : Option String := none
  rules : List (List Char × SAct σ) := []
  dflt : SAct σ
  atEnd : EndAct := .close []
  hole : Bool := true
  nestOnly : Option String := none

/-- Shorthands for rules. -/
def SAct.keep (next : σ) : SAct σ := .go [] .keep next
def SAct.drop (next : σ) : SAct σ := .go [] .drop next

/-- State numbers: `all[i]` is state `i`; a state not in `all` is a dead state. -/
def numbering (all : List σ) : Std.HashMap σ Nat :=
  (all.zipIdx).foldl (fun m (s, i) => if m.contains s then m else m.insert s i) {}

def SAct.toAct (ix : σ → Nat) : SAct σ → Act
  | .go toks out next => .go toks out (ix next)
  | .close next => .close (ix next)
  | .emit k toks next => .emit k toks (ix next)
  | .push toks out ret next => .push toks out (ix ret) (ix next)
  | .pop toks out e => .pop toks out (e.toAct ix)
  | .fail msg => .fail msg

def SState.toState (ix : σ → Nat) (s : SState σ) : StateD where
  name := s.name
  kind := s.kind
  rules := s.rules.map fun (cs, a) => (cs, a.toAct ix)
  dflt := s.dflt.toAct ix
  atEnd := s.atEnd
  hole := s.hole
  nestOnly := s.nestOnly

/-- `build`, with the hash map. -/
def buildFast {σ : Type} [BEq σ] [Hashable σ] (name : String) (all : List σ) (init : σ) (f : σ → SState σ) : Desc :=
  let ix := numbering all
  let n := all.length
  { name := name
    states := (all.map fun s => (f s).toState (ix.getD · n)).toArray
    init := ix.getD init n }

/-- The description with states `all` (state `i` is `all[i]`), starting in `init`. -/
@[implemented_by buildFast]
def build {σ : Type} [BEq σ] [Hashable σ] (name : String) (all : List σ) (init : σ) (f : σ → SState σ) : Desc :=
  { name := name
    states := (all.map fun s => (f s).toState (all.idxOf ·)).toArray
    init := all.idxOf init }

/-- The index of a state in a built description (for tests). -/
def idx (all : List σ) (s : σ) : Nat := all.idxOf s

/-- All prefixes of the words, the empty one included, without duplicates. -/
def prefixes (ws : List String) : List (List Char) :=
  (ws.flatMap fun w => (List.range (w.length + 1)).map fun n => w.toList.take n).eraseDups

/-- The ASCII characters (0 to 127). -/
def ascii : List Char := (List.range 128).map Char.ofNat

/-- The control characters: 0 to 31 and 127. -/
def controls : List Char := ((List.range 32).map Char.ofNat) ++ [Char.ofNat 127]

def asciiLetters : List Char :=
  ((List.range 26).map fun n => Char.ofNat (65 + n)) ++ ((List.range 26).map fun n => Char.ofNat (97 + n))

def digitChars : List Char := "0123456789".toList

end Nonject.Fmt.Desc
