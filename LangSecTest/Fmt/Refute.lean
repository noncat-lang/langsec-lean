import LangSec.Examples.AdHoc
import LangSec.Examples.UrlSpecs

/-!
# Tests: counterexamples as theorems (`SiteSpec.refutes`, `not_sound_of_refutes`)
-/

namespace LangSecTest.Fmt.Refute

open LangSec.Fmt LangSec.Fmt.Blocks LangSec.Examples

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

end LangSecTest.Fmt.Refute
