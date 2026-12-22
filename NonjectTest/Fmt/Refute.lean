import Nonject.Examples.AdHoc
import Nonject.Examples.UrlSpecs

/-!
# Tests: counterexamples as theorems (`SiteSpec.refutes`, `not_sound_of_refutes`)
-/

namespace NonjectTest.Fmt.Refute

open Nonject.Fmt Nonject.Fmt.Blocks Nonject.Examples

def one (x : String) : Val := .rep (.icons (.str x.toList .nil) .inil) .nil

/-! ## Values of the same form -/

#guard (one "a").like (one "a\nb")
#guard !(one "a").like (.rep .inil .nil)
#guard !(one "a").like (.rep (.icons (.str [] .nil) (.icons (.str [] .nil) .inil)) .nil)
#guard !(Val.str [] .nil).like .nil

/-! ## Which pairs refute (R) -/

-- A newline in a name: two lines instead of one.
#guard AdHoc.lsWcRaw.refutes (one "a") (one "a\nb")
-- Values of the same kind of tokens, or the same values, do not.
#guard !AdHoc.lsWcRaw.refutes (one "a") (one "b")
#guard !AdHoc.lsWcRaw.refutes (one "a") (one "a")
-- Values of different forms do not, even where the tokens differ.
#guard !AdHoc.lsWcRaw.refutes (one "a")
  (.rep (.icons (.str ['a'] .nil) (.icons (.str ['b'] .nil) .inil)) .nil)
-- Only values the guards let through: `ls -b` escapes the newline.
#guard !AdHoc.lsWcEscaped.refutes (one "a") (one "a\nb")
-- A list the program never writes empty.
#guard !SiteSpec.accB AdHoc.pyJoinCheckedNonEmpty.fmt AdHoc.pyJoinCheckedNonEmpty.tmpl
  (.rep .inil .nil)
#guard SiteSpec.accB AdHoc.pyJoinChecked.fmt AdHoc.pyJoinChecked.tmpl (.rep .inil .nil)

/-! ## The evidence of the verdicts -/

#guard (AdHoc.lsWcRaw.refutation 16).map (·.1) == some []
#guard (userLinkComponent.refutation 16).map (·.1) == some [0]
#guard userLinkComponent.refutation 16 ==
  some ([0], .str "a".toList .nil, .str "..".toList .nil)
#guard (searchLink.refutation 16).isNone
#guard (userLinkComponent.innerAt? 0).isSome && (userLinkComponent.innerAt? 1).isNone
#guard match userLinkComponent.refutation 16 with
  | some (p, v, v') => userLinkComponent.refutesAt p v v' && !userLinkComponent.refutesAt [] v v'
  | none => false

/-! ## The theorems -/

theorem lsWcRaw_insecure : ¬ AdHoc.lsWcRaw.Sound :=
  SiteSpec.not_sound_of_refutes _ (one "a") (one "a\nb") (by decide +kernel)

-- A site is not both: `sound_of_isProved` and `not_sound_of_refutes` exclude each other.
example (h : AdHoc.lsWcRaw.verdict.isProved = true) : False :=
  lsWcRaw_insecure (SiteSpec.sound_of_isProved _ h)

/-! ## Counterexamples that show only after `normalize`

A reader of CSV rows that throws empty cells away (JavaScript's `row.filter(Boolean)`).
`scripts/test-check.sh` runs `check --kernel` on these sites. -/

def cells : Desc.Desc :=
  { Py.csvReader with
    name := "csv.reader, empty cells dropped"
    normalize := fun ts => ts.filter fun t => t.kind != "field" || !t.text.isEmpty }

/-- `"login," + cell`. -/
def lastCell : SiteSpec where
  name := "a CSV row ending in a cell, empty cells dropped"
  fmt := cells.format
  parts := [.lit "login,", .hole Py.csvField]

/-- `cell + ",login"`. -/
def firstCell : SiteSpec where
  name := "a CSV row starting with a cell, empty cells dropped"
  fmt := cells.format
  parts := [.hole Py.csvField, .lit ",login"]

/-- `lastCell` in an HTML attribute. -/
def rowAttribute : SiteSpec where
  name := "a CSV row in an HTML attribute, empty cells dropped"
  fmt := Blocks.Html.document.format
  parts := [.lit "<p data-row=\"", .nest cells.format [.lit "login,", .hole Py.csvField]
      Blocks.Html.htmlEscape,
    .lit "\"></p>"]

def cell (x : String) : Val := .str x.toList .nil

-- The tokens are of the same kinds, what the reader returns is not.
#guard lastCell.refutation 16 == some ([], cell "a", cell "")
#guard !lastCell.refutes (cell "a") (cell "")
#guard lastCell.refutesNorm (cell "a") (cell "")
#guard !lastCell.refutesNorm (cell "a") (cell "b,\"")
#guard rowAttribute.refutation 16 == some ([0], cell "a", cell "")
#guard !rowAttribute.refutesAt [0] (cell "a") (cell "")
#guard rowAttribute.refutesNormAt [0] (cell "a") (cell "")
#guard !rowAttribute.refutesNormAt [1] (cell "a") (cell "")

theorem lastCell_insecure : ¬ lastCell.SoundNorm :=
  SiteSpec.not_soundNorm_of_refutes _ (cell "a") (cell "") (by decide +kernel)

theorem rowAttribute_insecure : ∃ t, rowAttribute.innerPath? [0] = some t ∧ ¬ t.SoundNorm :=
  SiteSpec.not_soundNorm_at _ [0] (cell "a") (cell "") (by decide +kernel)

-- (R) does not give `SoundNorm`: this site is proved, its reader still loses a cell.
theorem firstCell_sound_not_norm : firstCell.Sound ∧ ¬ firstCell.SoundNorm :=
  ⟨SiteSpec.sound_of_isProved _ (by decide +kernel),
    SiteSpec.not_soundNorm_of_refutes _ (cell "a") (cell "") (by decide +kernel)⟩

-- Without a `normalize`, the two are the same.
example : ¬ AdHoc.lsWcRaw.SoundNorm :=
  fun h => lsWcRaw_insecure ((SiteSpec.soundNorm_iff_sound _ fun _ => rfl).mp h)

end NonjectTest.Fmt.Refute
