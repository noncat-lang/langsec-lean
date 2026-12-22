import Nonject.Examples.Specs
import Nonject.Examples.ShellSpecs
import Nonject.Examples.HtmlSpecs
import NonjectTest.Reference.Examples.Specs
import NonjectTest.Reference.Examples.ShellSpecs
import NonjectTest.Reference.Examples.HtmlSpecs

/-!
# The example sites: the same verdicts on the blocks as on the version 1 models

Each example site of `Nonject/Examples/` exists twice: written for the version 1 models
(`NonjectTest/Reference/Examples/`) and for the building blocks. The verdicts must
agree, except where the blocks are more precise:

* `sortByColumn` (a value after `ORDER BY`, quote doubling) and `commandFromValue`
  (the value is the command name, `shlex.quote`): version 1 says "not proved" (a code
  position), the blocks find a counterexample (`1 OR 1=1`; the keyword `if`, which
  makes the command line a syntax error).
-/

namespace NonjectTest.Reference.Verdicts

open Nonject

def v1Sql (s : Nonject.SiteSpec) : String :=
  match s.verdict with
  | .proved _ => "proved"
  | .counterexample _ => "counterexample"
  | .notProved _ => "not-proved"

def v1Core {G : Core.Lang} (s : Core.Spec G) : String :=
  match s.verdict with
  | .proved _ => "proved"
  | .counterexample _ => "counterexample"
  | .notProved _ => "not-proved"

def new (s : Fmt.SiteSpec) : String := s.verdict.status

open Nonject.Reference.Examples in
def oldSql : List String :=
  [userLookupPostgres, userLookupMysql, userLookupMysqlEscaped, orderByIdRaw, nameSearchRaw,
   likeSearch, sortByColumn].map v1Sql

open Nonject.Examples in
def newSql : List String :=
  [userLookupPostgres, userLookupMysql, userLookupMysqlEscaped, orderByIdRaw, nameSearchRaw,
   likeSearch, sortByColumn].map new

open Nonject.Reference.Examples in
def oldShell : List String :=
  [convertShlex, grepSingleQuoted, echoDoubleQuoted, pingRaw, rmTableUnquoted, dqWithoutDollar,
   commandFromValue].map v1Core

open Nonject.Examples in
def newShell : List String :=
  [convertShlex, grepSingleQuoted, echoDoubleQuoted, pingRaw, rmTableUnquoted, dqWithoutDollar,
   commandFromValue].map new

open Nonject.Reference.Examples in
def oldHtml : List String :=
  [greeting, profileLink, imgAltNoQuote, commentRaw, linkFullUrl, onclickHandler,
   scriptString].map v1Core

open Nonject.Examples in
def newHtml : List String :=
  [greeting, profileLink, imgAltNoQuote, commentRaw, linkFullUrl, onclickHandler,
   scriptString].map new

/-- Equal, except at the positions `more`, where version 1 says "not proved" and the
block finds a counterexample. -/
def agree (old new : List String) (more : List Nat) : Bool :=
  old.length == new.length && (old.zip new).zipIdx.all fun ((o, n), i) =>
    if more.contains i then o == "not-proved" && n == "counterexample" else o == n

#guard agree oldSql newSql [6]
#guard agree oldShell newShell [6]
#guard agree oldHtml newHtml []

end NonjectTest.Reference.Verdicts
