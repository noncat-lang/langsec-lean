import NonjectTest.Fmt.Shell
import Nonject.Fmt.Blocks

/-!
# Tests: nested languages, opaque tokens, no contract
-/

namespace NonjectTest.Fmt.Nest

open Nonject Nonject.Core Nonject.Encoder Nonject.Fmt Nonject.Fmt.Blocks Nonject.Fmt.Desc
open NonjectTest.Fmt (shell shlexQuote status)

/-- `ssh host "ls -l " + shlex.quote(f)`, the remote command quoted as one argument. -/
def sshQuoted : SiteSpec where
  name := "ssh, remote command quoted"
  fmt := shell
  parts := ["ssh host ", .nest shell ["ls -l ", .hole shlexQuote] shlexQuote]

/-- The same, with the file name not quoted inside the remote command. -/
def sshInnerRaw : SiteSpec where
  name := "ssh, file name raw in the remote command"
  fmt := shell
  parts := ["ssh host ", .nest shell ["ls -l ", .hole .raw] shlexQuote]

/-- The remote command not quoted for the local shell. -/
def sshOuterRaw : SiteSpec where
  name := "ssh, remote command raw"
  fmt := shell
  parts := ["ssh host ", .nest shell ["ls -l ", .hole shlexQuote] .raw]

/-- A crontab line: five schedule fields, then the command, which is shell code. -/
def cronLine : Desc where
  name := "crontab line"
  states := List.toArray <|
    -- 0 .. 4: the schedule fields
    ((List.range 5).map fun i =>
      { name := s!"field {i}", kind := some "field",
        rules := [([' ', '\t'], .close (5 + i)), (['\n'], .fail "incomplete line")],
        dflt := .go [] .keep i, atEnd := if i = 0 then .drop [] else .fail "incomplete line" }) ++
    -- 5 .. 8: blanks after a field
    ((List.range 4).map fun i =>
      { name := s!"after field {i}",
        rules := [([' ', '\t'], .go [] .drop (5 + i)), (['\n'], .fail "incomplete line")],
        dflt := .close (i + 1), atEnd := .fail "incomplete line", hole := false }) ++
    [-- 9: blanks before the command
     { name := "before the command", kind := some "command",
       rules := [([' ', '\t'], .go [] .drop 9), (['\n'], .fail "no command"),
         (['%'], .fail "% starts the command's input")],
       dflt := .go [] .keep 10, atEnd := .fail "no command" },
     -- 10
     { name := "command", kind := some "command",
       rules := [(['\n'], .close 11), (['%'], .fail "% starts the command's input")],
       dflt := .go [] .keep 10, atEnd := .fail "no newline" },
     -- 11
     { name := "end of line", rules := [(['\n'], .go [] .drop 0)], dflt := .fail "internal",
       hole := false }]
  nested := [("command", "shell", true)]

/-- A command: no newline, no `%`, not starting with a blank. -/
def cronCmd : Guard :=
  .regex (.seq (.cls (.noneOf [' ', '\t', '\n', '%'])) (.star (.cls (.noneOf ['\n', '%']))))

def cronPlain : SiteSpec where
  name := "cron, command as a plain value"
  fmt := cronLine.format
  parts := ["0 * * * * ", .hole cronCmd, "\n"]

def cronOpaque : SiteSpec where
  name := "cron, command opaque"
  fmt := cronLine.format
  parts := ["0 * * * * ", .opaque cronCmd "reviewed", "\n"]

private def cronArg : Guard :=
  .branches [{ cond := .plus (.cls (.noneOf ['\n', '%', '\''])), pre := ['\''], post := ['\''] }]

def cronNested : SiteSpec where
  name := "cron, command modelled"
  fmt := cronLine.format
  parts := ["0 * * * * ", .nest shell ["backup ", .hole cronArg] cronCmd, "\n"]

def cronNestedRaw : SiteSpec where
  name := "cron, command modelled, argument raw"
  fmt := cronLine.format
  parts := ["0 * * * * ", .nest shell ["backup ", .hole (.regex (.plus (.cls (.noneOf ['\n', '%']))))] cronCmd, "\n"]

/-- A log line whose message is a CSV record; the logger replaces a newline by a space
(lossy). The inner site sees the record with that replacement. -/
def logLine : Guard :=
  .branches [{ codec := .table ⟨[('\n', [' '])], [('\n', [' '])]⟩ }]

private def noComma : Guard := .regex (.plus (.cls (.noneOf [','])))

def logCsv : SiteSpec where
  name := "log line holding a CSV record"
  fmt := Coreutils.lines.format
  parts := [.nest (Py.split ',').format [.join "," [.hole noComma] (nonEmpty := true)] logLine, "\n"]

/-- The same, but the record's fields may contain a newline, which the logger turns into
a space: harmless, the inner site is still proved. And a field may not hold `,`. -/
def logCsvRawInner : SiteSpec where
  name := "log line holding a CSV record, fields raw"
  fmt := Coreutils.lines.format
  parts := [.nest (Py.split ',').format [.join "," [.hole .raw] (nonEmpty := true)] logLine, "\n"]

/-- The same line format, with the command declared as data, not code: opaque is allowed. -/
def cronLineData : Desc := { cronLine with nested := [("command", "a job runner's input", false)] }

def cronOpaqueData : SiteSpec where
  name := "cron-like, opaque data"
  fmt := cronLineData.format
  parts := ["0 * * * * ", .opaque cronCmd "the job runner is reviewed separately", "\n"]

/-- Constant text in the token of a nested site: the inner text is not all of the
argument (`x` comes first), so the nested site does not say what the remote shell reads. -/
def sshPrefixed : SiteSpec where
  name := "ssh, constant text before the remote command in the same word"
  fmt := shell
  parts := ["ssh host x", .nest shell ["ls -l ", .hole shlexQuote] shlexQuote]

#guard status sshPrefixed == "not-proved"
#guard status cronOpaqueData == "proved"
#guard status sshQuoted == "proved"
#guard status sshInnerRaw == "counterexample"
-- The remote command as it is: its texts are `ls -l` and one quoted word, which the
-- local shell splits into three words (ssh joins them again with spaces). No text of
-- the inner site changes that, but the hole is not one word either.
#guard status sshOuterRaw == "not-proved"
#guard status cronPlain == "no-contract"
#guard status cronOpaque == "not-proved"
#guard status cronNested == "proved"
#guard status cronNestedRaw == "counterexample"
#guard status logCsv == "proved"
#guard status logCsvRawInner == "counterexample"

end NonjectTest.Fmt.Nest
