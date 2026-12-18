import LangSec

/-!
# A project that requires LangSec by git URL

Used by `scripts/test-git-consumer.sh`, which puts this module into a fresh Lake
project whose `lakefile.toml` requires LangSec with `git = ...` and `rev = <the
commit under test>`. One site per target.
-/

namespace GitConsumer

open LangSec LangSec.Core LangSec.Sql LangSec.Encoder

def quoteDoubling : Table := .ofStrings [('\'', "''")]

def findUser : LangSec.SiteSpec where
  name := "git consumer: findUser"
  dialect := .postgres
  pre := "SELECT * FROM users WHERE name = '"
  holes := [(.table '\'' quoteDoubling, "'")]

def archive : Shell.SiteSpec where
  name := "git consumer: archive"
  pre := "tar -czf "
  holes := [(.encoder .none Shell.shlexQuote Shell.shlexQuote_none, " /srv/data")]

def banner : Html.SiteSpec where
  name := "git consumer: banner"
  pre := "<div class=\"banner\">"
  holes := [(.raw, "</div>")]

end GitConsumer
