import LangSecTest.Reference.Shell.Encoders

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

namespace LangSec.Reference.Examples

open LangSec.Core LangSec.Shell LangSec.Encoder

def convertShlex : Shell.SiteSpec where
  name := "convert (sh, shlex.quote)"
  pre := "convert "
  holes := [(.encoder .none shlexQuote shlexQuote_none, " -resize 50% out.png")]

def grepSingleQuoted : Shell.SiteSpec where
  name := "grep (sh, '\\'' inside single quotes)"
  pre := "grep -r -- '"
  holes := [(.table sqEscape, "' /srv/docs")]

def echoDoubleQuoted : Shell.SiteSpec where
  name := "echo (sh, backslash-escaping inside double quotes)"
  pre := "echo \"Hello, "
  holes := [(.table dqEscape, "!\" > /tmp/greeting")]

def pingRaw : Shell.SiteSpec where
  name := "ping (sh, no quoting)"
  pre := "ping -c 1 "
  holes := [(.raw, "")]

def rmTableUnquoted : Shell.SiteSpec where
  name := "rm (sh, single-quote table without the quotes)"
  pre := "rm -f -- "
  holes := [(.table sqEscape, "")]

def dqWithoutDollar : Shell.SiteSpec where
  name := "echo (sh, double-quote escaping without $)"
  pre := "echo \""
  holes := [(.table (.ofStrings [('\\', "\\\\"), ('"', "\\\"")]), "\"")]

def commandFromValue : Shell.SiteSpec where
  name := "tool --version (sh, the value is the command)"
  pre := ""
  holes := [(.encoder .none shlexQuote shlexQuote_none, " --version")]

end LangSec.Reference.Examples
