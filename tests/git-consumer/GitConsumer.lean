import LangSec

/-!
# A project that requires LangSec by git URL

Used by `scripts/test-git-consumer.sh`, which puts this module into a fresh Lake
project whose `lakefile.toml` requires LangSec with `git = ...` and `rev = <the
commit under test>`. One site per target.
-/

namespace GitConsumer

open LangSec LangSec.Fmt LangSec.Encoder

def quoteDoubling : Table := .ofStrings [('\'', "''")]

def findUser : Fmt.SiteSpec where
  name := "git consumer: findUser"
  fmt := Blocks.Sql.postgres.format
  parts := ["SELECT * FROM users WHERE name = '", .hole (.table quoteDoubling), "'"]

def archive : Fmt.SiteSpec where
  name := "git consumer: archive"
  fmt := Blocks.Sh.command.format
  parts := ["tar -czf ", .hole Blocks.Sh.shlexQuote, " /srv/data"]

def banner : Fmt.SiteSpec where
  name := "git consumer: banner"
  fmt := Blocks.Html.document.format
  parts := ["<div class=\"banner\">", .hole .raw, "</div>"]

end GitConsumer
