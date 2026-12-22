import Nonject.Fmt.Build
import Nonject.Fmt.Literal
import Nonject.Fmt.Spec

/-!
# Building block: `srcset`

`Srcset.list` is the value of a `srcset` (or `imagesrcset`) attribute as a browser reads
it (HTML, "parse a srcset attribute"): a list of image candidates, each a URL and at
most one descriptor, separated by commas.

Tokens: `url` (a candidate's URL, without the commas that end it) and `descriptor`
(`480w` or `2x`). A `url` token is a URL (see `Desc.nested`): a value in it must be the
text of a nested site of the URL block, so that both the list and the URL are checked:

```
["<img srcset=\"",
 .nest Srcset.list.format [.nest Url.ref.format ["/img/", .hole Url.encodeURIComponent, ".png"] .raw,
   " 2x"] Html.htmlEscape,
 "\">"]
```

## How the browser reads it

Candidates are separated by white space and commas: a URL runs to the next white space
(ASCII: tab, line feed, form feed, carriage return, space), and commas at its end end the
candidate (`a.png, b.png` is two candidates; `a,b.png` is one URL). After the URL and
white space comes a descriptor, up to white space or a comma.

## Fail closed

Descriptors other than one width (`[1-9][0-9]*w`) or one density (`[0-9]+(.[0-9]+)?x`)
per candidate: the browser drops a candidate whose descriptors it does not accept, so
the model does not guess. Parentheses in descriptors, more than eight commas in a row
at the end of a URL.

## Places for values

The URL of a candidate, as a nested site (above). Not in descriptors (a width or density
from a value is *not proved*).

## Compared with

An implementation of the algorithm of the HTML standard in Python, in CI
(`scripts/test-blocks.sh`).
-/

namespace Nonject.Fmt.Blocks.Srcset

open Nonject.Fmt.Desc

/-- ASCII white space, as the HTML standard defines it. -/
def ws : List Char := ['\t', '\n', '\x0c', '\r', ' ']

def digits19 : List Char := "123456789".toList
def digits : List Char := "0123456789".toList

inductive St where
  /-- Between candidates: white space and commas. -/
  | split
  /-- In a URL. -/
  | url
  /-- After commas at the end of the URL so far: they end the candidate before white
  space or the end, else they belong to the URL. -/
  | urlComma
  /-- After a URL and white space. -/
  | afterUrl
  /-- In a descriptor: the first digit, digits without (`intZ`: with) a leading zero,
  after the dot, after the fraction digits, complete width, complete density. -/
  | dInt | dIntZ | dDot | dFrac | dW | dX
  /-- After a descriptor and white space. -/
  | afterDesc
  deriving DecidableEq, Repr, Hashable

instance : BEq St := ⟨fun a b => decide (a = b)⟩

def all : List St :=
  [.split, .url, .urlComma, .afterUrl, .dInt, .dIntZ, .dDot, .dFrac, .dW, .dX, .afterDesc]

def notCovered : SAct St :=
  .fail "a srcset descriptor other than one width (480w) or density (2x) per candidate"

def incomplete : EndAct := .fail "an incomplete srcset descriptor"

/-- A descriptor so far: `rules`, with white space and commas an error. -/
def descState (rules : List (List Char × SAct St)) : SState St :=
  { name := "in a srcset descriptor", kind := some "descriptor"
    rules := [(ws ++ [','], notCovered)] ++ rules
    dflt := notCovered, atEnd := incomplete, hole := false }

/-- A complete descriptor: white space or a comma ends it. -/
def doneState : SState St :=
  { name := "after a srcset descriptor", kind := some "descriptor"
    rules := [(ws, .close .afterDesc), ([','], .close .split)]
    dflt := notCovered, hole := false }

def state : St → SState St
  | .split =>
    { name := "between srcset candidates", kind := some "url"
      rules := [(ws ++ [','], .drop .split)]
      dflt := .keep .url, atEnd := .drop [] }
  | .url =>
    { name := "in the URL of a srcset candidate", kind := some "url"
      rules := [(ws, .close .afterUrl), ([','], .go [] (.buffer 8) .urlComma)]
      dflt := .keep .url }
  | .urlComma =>
    { name := "after a comma in the URL of a srcset candidate", kind := some "url"
      rules := [(ws, .close .split), ([','], .go [] (.buffer 8) .urlComma)]
      -- The commas belong to the URL: the buffer, then the character.
      dflt := .go [] (.flushWith 0) .url, hole := false }
  | .afterUrl =>
    { name := "after the URL of a srcset candidate"
      rules := [(ws, .drop .afterUrl), ([','], .drop .split), (digits19, .keep .dInt),
        (['0'], .keep .dIntZ)]
      dflt := notCovered, atEnd := .drop [], hole := false }
  | .dInt => descState [(digits, .keep .dInt), (['w'], .keep .dW), (['x'], .keep .dX),
      (['.'], .keep .dDot)]
  | .dIntZ => descState [(digits, .keep .dIntZ), (['x'], .keep .dX), (['.'], .keep .dDot)]
  | .dDot => descState [(digits, .keep .dFrac)]
  | .dFrac => descState [(digits, .keep .dFrac), (['x'], .keep .dX)]
  | .dW => doneState
  | .dX => doneState
  | .afterDesc =>
    { name := "after a srcset descriptor"
      rules := [(ws, .drop .afterDesc), ([','], .drop .split)]
      dflt := notCovered, atEnd := .drop [], hole := false }

/-- `list`, with the state table still to be built. -/
def listBuilt : Desc :=
  { build "srcset" all .split state with
    attacks := ["a.png 2x, evil.png", "a.png, evil.png 1x", "x 2x", "x,y", "x ,", "a.png 9x"]
    sample := "a.png"
    markers := ["descriptor"]
    nested := [("url", "a URL", true)]
    -- Commas that turn out to belong to the URL come back out unchanged.
    decoders := [some] }

set_option maxRecDepth 100000 in
/-- The value of a `srcset` attribute, as a browser reads it; the state table as a literal. -/
@[implemented_by listBuilt]
def list : Desc := { listBuilt with states := states_of% listBuilt, init := init_of% listBuilt }

end Nonject.Fmt.Blocks.Srcset
