import LangSec.Fmt.Blocks.Json

/-!
# Example JSON sites, for `lake exe check`

JSON built with string operations, read with `json.loads` or `JSON.parse`:

* `profileRaw`: counterexample (an f-string, the name as it is).
* `profileQuoteOnly`: counterexample (only `"` escaped: a value `\` escapes the closing
  quote).
* `profileEscaped`: proved (the JSON string escapes, inside quotes of the constant text).
* `profileDumps`: proved (`json.dumps(name, ensure_ascii=False)` as the value).
* `profileDumpsAscii`: proved (`json.dumps(name)`: characters outside ASCII as `\u`
  escapes, read back by the parser).
* `tagsStringify`: proved (`JSON.stringify` of each tag, joined with `,` inside `[...]`:
  an empty list gives `[]`, which no list of tags gives).
* `orderRaw`: counterexample (a number position, the id as it is).
* `orderDigits`: counterexample (`[0-9]+` lets `01` through, which the parsers reject).
* `orderInteger`: proved (`-?(0|[1-9][0-9]*)`).
* `nestedWrongDepth`: not proved (the items of the list leave a `[` open each).
-/

namespace LangSec.Examples

open LangSec.Core LangSec.Fmt LangSec.Fmt.Blocks

def profileRaw : SiteSpec where
  name := "profile (json, f-string)"
  fmt := Json.document.format
  parts := ["{\"name\": \"", .hole .raw, "\", \"admin\": false}"]

def profileQuoteOnly : SiteSpec where
  name := "profile (json, only \" escaped)"
  fmt := Json.document.format
  parts := ["{\"name\": \"", .hole (.table ⟨[('"', "\\\"".toList)], []⟩), "\", \"admin\": false}"]

def profileEscaped : SiteSpec where
  name := "profile (json, JSON string escapes)"
  fmt := Json.document.format
  parts := ["{\"name\": \"", .hole Json.escapeInString, "\", \"admin\": false}"]

def profileDumps : SiteSpec where
  name := "profile (json, json.dumps)"
  fmt := Json.document.format
  parts := ["{\"name\": ", .hole Json.pyDumps, ", \"admin\": false}"]

def profileDumpsAscii : SiteSpec where
  name := "profile (json, json.dumps with ensure_ascii)"
  fmt := Json.document.format
  parts := ["{\"name\": ", .hole Json.pyDumpsAscii, ", \"admin\": false}"]

def tagsStringify : SiteSpec where
  name := "tags (json, JSON.stringify each, joined)"
  fmt := Json.document.format
  parts := ["{\"tags\": [", .join "," [.hole Json.jsStringify], "]}"]

def orderRaw : SiteSpec where
  name := "order (json, number as it is)"
  fmt := Json.document.format
  parts := ["{\"id\": ", .hole .raw, "}"]

def orderDigits : SiteSpec where
  name := "order (json, [0-9]+)"
  fmt := Json.document.format
  parts := ["{\"id\": ", .hole (.regex (.plus (.cls (.oneOf "0123456789".toList)))), "}"]

def orderInteger : SiteSpec where
  name := "order (json, -?(0|[1-9][0-9]*))"
  fmt := Json.document.format
  parts := ["{\"id\": ", .hole Json.integer, "}"]

def nestedWrongDepth : SiteSpec where
  name := "nested lists (json, one [ per item)"
  fmt := Json.document.format
  parts := ["[", .join "," ["[", .hole Json.pyDumps], "]"]

end LangSec.Examples
