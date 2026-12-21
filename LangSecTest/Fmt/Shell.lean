import LangSec.Fmt.Spec
import LangSec.Shell.Lang
import LangSec.Shell.Encoders

/-!
# Tests for the format core on the shell context

The shell model of v1 is the consumer here; phase 4 replaces it with building blocks
and keeps it as a test oracle.
-/

namespace LangSecTest.Fmt

open LangSec LangSec.Core LangSec.Fmt

instance : DecidableEq Shell.lexer.Mode := inferInstanceAs (DecidableEq Shell.Mode)
instance : DecidableEq Shell.context.F := inferInstanceAs (DecidableEq Unit)

def shell : Format :=
  { Format.ofContext Shell.lexer Shell.context "shell" Shell.tokText Shell.errText with
    attackChars := [';', '|', '&', ' ', '\n', '\'', '"', '$', '`', '\\', '#', '*', '(', ')', '<', '>']
    attacks := ["x; id #", "x' ; id #", "x$(id)"]
    marker := fun (t : Shell.Tok) => t == .word "id".toList }

def status (s : SiteSpec) : String :=
  match s.verdict with
  | .proved _ => "proved"
  | .counterexample _ => "counterexample"
  | .notProved _ => "not-proved"

def reason (s : SiteSpec) : String :=
  match s.verdict with
  | .notProved r => r
  | _ => ""

def cxValue (s : SiteSpec) : Option String :=
  match s.verdict with
  | .counterexample cx => some (String.ofList cx.value)
  | _ => none

/-- `shlex.quote` as guarded alternatives: safe values stay bare, the empty value
becomes `''`, everything else goes in single quotes with `'` as `'"'"'`. -/
def shlexQuote : Fmt.Guard := .branches [
  { cond := Regex.star (.cls (.oneOf Shell.shlexSafeChars)) |> fun r => Regex.seq (.cls (.oneOf Shell.shlexSafeChars)) r },
  { cond := .eps, pre := "''".toList },
  { pre := ['\''], codec := .table ⟨[('\'', "'\"'\"'".toList)], []⟩, post := ['\''] } ]

def digits : Fmt.Guard := .regex (Regex.plus (.cls (.oneOf "0123456789".toList)))

def convert : SiteSpec where
  name := "convert"
  fmt := shell
  parts := ["convert ", .hole shlexQuote, " out.png"]

def pingRaw : SiteSpec where
  name := "ping raw"
  fmt := shell
  parts := ["ping -c 1 ", .hole .raw]

def headN : SiteSpec where
  name := "head -n"
  fmt := shell
  parts := ["head -n ", .hole digits, " file"]

/-- One argument per item, each quoted: `cmd += " " + shlex.quote(f)` in a loop. -/
def rmMany : SiteSpec where
  name := "rm many"
  fmt := shell
  parts := ["rm --", .terminated "" [" ", .hole shlexQuote]]

/-- A joined list of quoted words. -/
def echoJoined : SiteSpec where
  name := "echo joined"
  fmt := shell
  parts := ["echo ", .join " " [.hole shlexQuote]]

/-- Items that may be empty. -/
def echoDigitsMaybeEmpty : SiteSpec where
  name := "echo digits, maybe empty"
  fmt := shell
  parts := ["echo ", .join " " [.hole (.regex (Regex.star (.cls (.oneOf "0123456789".toList))))]]

def echoDigitsMaybeEmptyNonEmpty : SiteSpec where
  name := "echo digits, maybe empty, non-empty list"
  fmt := shell
  parts := ["echo x", .join " " [" ", .hole digits] (nonEmpty := true)]

def echoJoinedNonEmpty : SiteSpec where
  name := "echo joined non-empty"
  fmt := shell
  parts := ["echo ", .join " " [.hole shlexQuote] (nonEmpty := true)]

def rawInList : SiteSpec where
  name := "raw in list"
  fmt := shell
  parts := ["rm --", .terminated "" [" ", .hole .raw]]

def noContract : SiteSpec where
  name := "no contract"
  fmt := shell
  parts := ["ls ", .hole shlexQuote]
  contract := .none "the output goes to an unknown program"

#guard status convert == "proved"
#guard status pingRaw == "counterexample"
#guard cxValue pingRaw == some "x; id #"
#guard status headN == "proved"
#guard status rmMany == "proved"
#guard status echoJoined == "proved"
-- An empty unquoted word disappears: the hole has no token.
#guard status echoDigitsMaybeEmpty == "counterexample"
#guard cxValue echoDigitsMaybeEmpty == some ""
#guard status echoDigitsMaybeEmptyNonEmpty == "proved"
#guard status echoJoinedNonEmpty == "proved"
#guard status rawInList == "counterexample"
#guard status noContract == "not-proved"

end LangSecTest.Fmt
