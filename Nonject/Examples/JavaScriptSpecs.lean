import Nonject.Fmt.Blocks.Html
import Nonject.Fmt.Blocks.JavaScript
import Nonject.Fmt.Blocks.Php

/-!
# Example sites with JavaScript in HTML

Input for `lake exe check Nonject.Examples.JavaScriptSpecs`: a value in a `<script>` element
or an event handler is two layers, the JavaScript and the HTML around it.

* `scriptJsonEncode`: counterexample. PHP's `json_encode($s)` writes a correct string, but
  `<!--` in it changes where the browser sees the end of the script;
* `scriptJsonEncodeHexTag`: proved, with `JSON_HEX_TAG`;
* `scriptStringify`: counterexample (`JSON.stringify` leaves `</script>` as it is);
* `scriptHtmlEscape`: counterexample (`htmlspecialchars` in a string of a script: `\`);
* `scriptId`: proved (an integer, also a negative one); `scriptList`: proved (a list);
* `jsonScript`: proved (`<script type="application/json">`);
* `onclickJsonEncode`: proved (`json_encode`, then `htmlspecialchars`);
* `onclickHtmlEscape`: counterexample (`htmlspecialchars` alone: the browser undoes it before
  it reads the JavaScript);
* `scriptSpringEscape`: proved (Spring's `JavaScriptUtils.javaScriptEscape` in a string);
* `onclickSpringEscape`: counterexample (the same in `onclick`, without an HTML escape);
* `callbackName`: not proved (a function name is code).
-/

namespace Nonject.Examples.JavaScript

open Nonject.Core Nonject.Fmt Nonject.Fmt.Blocks

/-- `<script>` with the JavaScript `body`, written as it is. -/
def inScript (body : List Part) : List Part :=
  ["<script>", .nest JavaScript.script.format body .raw, "</script>"]

def scriptJsonEncode : SiteSpec where
  name := "json_encode in <script>"
  fmt := Html.document.format
  parts := inScript ["var user = ", .hole Php.jsonEncode, ";"]

def scriptJsonEncodeHexTag : SiteSpec where
  name := "json_encode with JSON_HEX_TAG in <script>"
  fmt := Html.document.format
  parts := inScript ["\n  // the user\n  if (n < 3) { var user = ",
    .hole (Php.jsonEncode { hexTag := true }), "; }\n"]

def scriptStringify : SiteSpec where
  name := "JSON.stringify in <script>"
  fmt := Html.document.format
  parts := inScript ["var user = ", .hole Json.jsStringify, ";"]

def scriptHtmlEscape : SiteSpec where
  name := "htmlspecialchars in a string in <script>"
  fmt := Html.document.format
  parts := inScript ["var user = '", .hole Php.htmlspecialchars, "', admin = '';"]

def scriptSpringEscape : SiteSpec where
  name := "JavaScriptUtils.javaScriptEscape in a string in <script>"
  fmt := Html.document.format
  parts := inScript ["var user = '", .hole JavaScript.springJavaScriptEscape, "';"]

def onclickSpringEscape : SiteSpec where
  name := "JavaScriptUtils.javaScriptEscape in onclick"
  fmt := Html.document.format
  parts := ["<a onclick=\"", .nest JavaScript.script.format
    ["show('", .hole JavaScript.springJavaScriptEscape, "')"] .raw, "\">x</a>"]

def scriptId : SiteSpec where
  name := "(int) in <script>"
  fmt := Html.document.format
  parts := inScript ["load(", .hole Php.int, ", {page: ", .hole Php.int, "});"]

def scriptList : SiteSpec where
  name := "json_encode of a list in <script>"
  fmt := Html.document.format
  parts := inScript ["var tags = [",
    .join "," [.hole (Php.jsonEncode { hexTag := true })] (nonEmpty := true), "];"]

def jsonScript : SiteSpec where
  name := "json_encode in <script type=application/json>"
  fmt := Html.document.format
  parts := ["<script type=\"application/json\">", .nest Php.jsonDecode.format
    ["{\"user\":", .hole (Php.jsonEncode { hexTag := true }), "}"] .raw, "</script>"]

def onclickJsonEncode : SiteSpec where
  name := "json_encode and htmlspecialchars in onclick"
  fmt := Html.document.format
  parts := ["<button onclick=\"", .nest JavaScript.script.format
    ["remove(", .hole Php.jsonEncode, ")"] Php.htmlspecialchars, "\">x</button>"]

def onclickHtmlEscape : SiteSpec where
  name := "htmlspecialchars in a string in onclick"
  fmt := Html.document.format
  parts := ["<button onclick=\"", .nest JavaScript.script.format
    ["remove('", .hole .raw, "')"] Php.htmlspecialchars, "\">x</button>"]

def callbackName : SiteSpec where
  name := "a function name in <script>"
  fmt := Html.document.format
  parts := inScript [.hole (.regex (.plus (.cls (.oneOf (Desc.asciiLetters))))), "(1);"]

end Nonject.Examples.JavaScript
