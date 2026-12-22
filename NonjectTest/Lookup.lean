import Nonject.Core.Lookup
import Nonject.Core.Table
import Nonject.Core.Regex

/-!
# Tests: the functions written for the kernel

Each fact twice: `#guard` runs the compiled function, `decide +kernel` the definition.
-/

namespace NonjectTest.Lookup

open Nonject.Core Nonject.Encoder

def long : Array Nat := (List.range 200).toArray

#guard [0, 63, 64, 127, 128, 199, 200, 5000].map (lookupD long · 7) == [0, 63, 64, 127, 128, 199, 7, 7]
example : [0, 63, 64, 127, 128, 199, 200, 5000].map (lookupD long · 7) =
    [0, 63, 64, 127, 128, 199, 7, 7] := by decide +kernel
example : lookupD #[] 0 7 = 7 := by decide +kernel

def some3 : List Char := ['a', '\x00', '\u2028', '😀', 'a']

#guard "a\x00\u2028😀b`é".toList.map (hasChar some3) == [true, true, true, true, false, false, false]
example : "a\x00\u2028😀b`é".toList.map (hasChar some3) =
    [true, true, true, true, false, false, false] := by decide +kernel
example : hasChar [] '\x00' = false := by decide +kernel

-- The first entry of a character counts.
def twice : List (Char × List Char) := [('a', ['1']), ('b', []), ('a', ['2'])]

#guard ['a', 'b', 'c'].map (lookupChar twice) == [some ['1'], some [], none]
example : ['a', 'b', 'c'].map (lookupChar twice) = [some ['1'], some [], none] := by decide +kernel

-- The derivative looks only at the classes that can come first.
def path : Regex := .seq (.lit "/img/".toList) (.star (.cls (.noneOf ['/'])))

#guard path.firsts == [.oneOf ['/']]
#guard (Regex.seq (.opt (.chr 'a')) (.chr 'b')).firsts == [.oneOf ['a'], .oneOf ['b']]
#guard (Regex.groups [.oneOf ['a', 'b'], .noneOf ['b']] ['a', 'b', 'c', 'd']).map (·.2) ==
  [['c', 'd'], ['b'], ['a']]

end NonjectTest.Lookup
