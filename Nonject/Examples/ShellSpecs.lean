import Nonject.Fmt.Blocks.Shell
import Nonject.Fmt.Blocks.Encoders

/-!
# Example shell command sites, for `lake exe check`

* `convertShlex`: proved (`shlex.quote` between words).
* `grepSingleQuoted`: proved (the `'\''` idiom inside single quotes).
* `echoDoubleQuoted`: proved (backslash-escaping inside double quotes).
* `pingRaw`: counterexample (no quoting).
* `rmTableUnquoted`: counterexample (a table between words: the empty value
  removes the argument).
* `dqWithoutDollar`: counterexample (double-quote escaping that forgets `$`).
* `commandFromValue`: not proved (the value is the command name).
-/

namespace Nonject.Examples

open Nonject.Fmt

def convertShlex : SiteSpec where
  name := "convert (sh, shlex.quote)"
  fmt := Blocks.Sh.command.format
  parts := ["convert ", .hole Blocks.Sh.shlexQuote, " -resize 50% out.png"]

def grepSingleQuoted : SiteSpec where
  name := "grep (sh, '\\'' inside single quotes)"
  fmt := Blocks.Sh.command.format
  parts := ["grep -r -- '", .hole Blocks.Sh.sqEscape, "' /srv/docs"]

def echoDoubleQuoted : SiteSpec where
  name := "echo (sh, backslash-escaping inside double quotes)"
  fmt := Blocks.Sh.command.format
  parts := ["echo \"Hello, ", .hole Blocks.Sh.dqEscape, "!\" > /tmp/greeting"]

def pingRaw : SiteSpec where
  name := "ping (sh, no quoting)"
  fmt := Blocks.Sh.command.format
  parts := ["ping -c 1 ", .hole .raw]

def rmTableUnquoted : SiteSpec where
  name := "rm (sh, single-quote table without the quotes)"
  fmt := Blocks.Sh.command.format
  parts := ["rm -f -- ", .hole Blocks.Sh.sqEscape]

def dqWithoutDollar : SiteSpec where
  name := "echo (sh, double-quote escaping without $)"
  fmt := Blocks.Sh.command.format
  parts := ["echo \"", .hole (.table (.ofStrings [('\\', "\\\\"), ('"', "\\\"")])), "\""]

def commandFromValue : SiteSpec where
  name := "tool --version (sh, the value is the command)"
  fmt := Blocks.Sh.command.format
  parts := [.hole Blocks.Sh.shlexQuote, " --version"]

end Nonject.Examples
