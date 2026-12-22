import Lean
import Nonject

/-!
# `lake exe block-cases`

```
lake exe block-cases [--php | --javascript] [--count N] [--seed S]
```

Writes test cases for comparing the building blocks (`Nonject/Fmt/Blocks.lean`) with
the real functions, one JSON object per line:

* `{"block": id, "text": t, "expect": [[kind, content], ...]}`: the block's tokens
  for `t`, after the block's `normalize`; `"expect": "reject"` if the block rejects
  `t` (such cases are only counted: the model fails closed);
* `{"encoder": id, "value": v, "expect": e}`: the text the guard writes for `v`;
* `{"validator": id, "value": v, "expect": b}`: whether the guard lets `v` through.

`scripts/test-blocks.py` runs each case against the real function (Python, Java,
`wc -l`, `ls -b`). The texts are every string up to length 4 over a small alphabet of
the block's special characters, and random strings. With `--php` it writes the cases of
the PHP blocks and guards (`Nonject/Fmt/Blocks/Php.lean`) instead, for
`scripts/BlockPhp.php`; with `--javascript` those of the JavaScript block, for
`scripts/javascript/compare.js`.
-/

namespace Nonject.Check.BlockCases

open Lean Nonject Nonject.Fmt Nonject.Fmt.Blocks Nonject.Fmt.Desc Nonject.DiffTest

/-- The blocks under test, with their alphabets. -/
def blocks : List (String × Desc × List Char) :=
  [("coreutils.lines", Coreutils.lines, ['\n', 'a', '\r']),
   ("coreutils.nul", Coreutils.nulRecords, ['\x00', 'a', '\n']),
   ("py.split,", Py.split ',', [',', 'a', ' ']),
   ("py.split", Py.splitWs, [' ', 'a', '\t', '\u3000', '\x1c', '\x85']),
   ("py.splitlines", Py.splitlines, ['\n', '\r', 'a', '\x0b', '\u2028', '\x1f']),
   ("py.csv", Py.csvReader, [',', '"', '\n', '\r', 'a']),
   ("java.split,", Java.split ',', [',', 'a', ' ']),
   ("py.split[, ]", Py.splitOn ", ", [',', ' ', 'a']),
   ("py.split[--]", Py.splitOn "--", ['-', 'a']),
   ("py.split[aab]", Py.splitOn "aab", ['a', 'b', 'x']),
   ("java.split[, ]", Java.splitOn ", ", [',', ' ', 'a']),
   ("java.split[--]", Java.splitOn "--", ['-', 'a']),
   ("java.split[aab]", Java.splitOn "aab", ['a', 'b', 'x']),
   ("json", Json.document, ['[', ']', '{', '}', '"', ',', ':', '1', '\\', ' ']),
   ("url", Url.ref, ['/', '?', '#', '&', '=', '%', '.', 'a', ':', '+', '2']),
   ("url.decodedPath", Url.refDecodedPath, ['/', '%', '2', 'F', 'f', '.', 'a', '?', '5']),
   ("url.pathParams", Url.refPathParams, ['/', ';', '.', 'a', '%', '?', '=', ':', '3']),
   ("srcset", Srcset.list, [' ', ',', 'a', '1', 'x', 'w', '.', '0', '\t'])]

/-- The PHP blocks under test. -/
def phpBlocks : List (String × Desc × List Char) :=
  [("fgetcsv,", Php.fgetcsv, [',', '"', '\n', '\r', 'a', ' ']),
   ("fgetcsv;", Php.fgetcsv ';', [';', '"', '\n', ',', '\t']),
   ("fgetcsv\t", Php.fgetcsv '\t', ['\t', '"', '\n', ' ']),
   ("str_getcsv,", Php.strGetcsv, [',', '"', '\n', 'a', ' ']),
   ("explode[,]", Php.explode ",", [',', 'a', ' ']),
   ("explode[, ]", Php.explode ", ", [',', ' ', 'a']),
   ("explode[aab]", Php.explode "aab", ['a', 'b', 'x']),
   ("explode2[:]", Php.explodeLimit ":" 2, [':', 'a']),
   ("explode3[--]", Php.explodeLimit "--" 3, ['-', 'a']),
   ("explode2[aab]", Php.explodeLimit "aab" 2, ['a', 'b']),
   ("explode1[,]", Php.explodeLimit "," 1, [',', 'a']),
   ("preg_split[,;]", Php.pregSplitClass [',', ';'], [',', ';', 'a']),
   ("preg_split[\\s,]+", Php.pregSplitClass (Php.spaces ++ [',']) (many := true),
     [',', ' ', 'a', '\x0b', '\u00a0', '\u0085']),
   ("preg_split_no_empty[\\s,]+", Php.pregSplitNoEmpty (Php.spaces ++ [',']), [',', ' ', 'a', '\n']),
   ("json_decode", Php.jsonDecode, ['[', ']', '{', '}', '"', ',', ':', '1', '\\', ' '])]

/-- The PHP guards under test: encoders. -/
def phpEncoders : List (String × Fmt.Guard) :=
  [("htmlspecialchars", Php.htmlspecialchars),
   ("htmlspecialchars.compat", Php.htmlspecialcharsCompat),
   ("htmlspecialchars.noquotes", Php.htmlspecialcharsNoquotes),
   ("htmlspecialchars.html5", Php.htmlspecialcharsHtml5), ("htmlentities", Php.htmlentities),
   ("addslashes", Php.addslashes), ("mysqli_real_escape_string", Php.mysqliRealEscapeString),
   ("pdo.mysql", Php.pdoQuoteMysql), ("pdo.pgsql", Php.pdoQuote), ("pdo.sqlite", Php.pdoQuote),
   ("SQLite3::escapeString", Php.sqliteEscapeString), ("escapeshellarg", Php.escapeshellarg),
   ("escapeshellcmd", Php.escapeshellcmdUnquoted), ("urlencode", Php.urlencode),
   ("rawurlencode", Php.rawurlencode), ("fputcsv,", Php.fputcsv), ("fputcsv;", Php.fputcsv ';'),
   ("fputcsv\t", Php.fputcsv '\t'),
   ("json_encode", Php.jsonEncode),
   ("json_encode.unicode", Php.jsonEncode { unescapedUnicode := true }),
   ("json_encode.unicode.slashes",
     Php.jsonEncode { unescapedUnicode := true, unescapedSlashes := true }),
   ("json_encode.slashes", Php.jsonEncode { unescapedSlashes := true }),
   ("json_encode.hex_tag", Php.jsonEncode { hexTag := true }),
   ("json_encode.hex", Php.jsonEncode { hexTag := true, hexAmp := true, hexApos := true, hexQuot := true }),
   ("json_encode.hex.unicode", Php.jsonEncode
     { hexTag := true, hexAmp := true, hexApos := true, hexQuot := true, unescapedUnicode := true })]

/-- The PHP guards under test: checks. `int` and `strip_tags` are conversions: the guard
must let through what the function leaves as it is. -/
def phpValidators : List (String × Fmt.Guard) :=
  [("ctype_digit", Php.ctypeDigit), ("int", Php.int), ("json_encode.int", Php.jsonEncodeInt),
   ("strip_tags", Php.stripTagsOutput)]

/-- Texts for the URL block beyond the generated ones. -/
def urlTexts : List String :=
  ["https://example.com/a/b?x=1&y=a+b%20c#frag", "HTTPS://Example.COM:8443/", "http://[::1]:80/x",
   "file:///etc/passwd", "ws://h/socket", "ftp://h", "http:x", "http:/x", "http://", "http://h@evil",
   "javascript:alert(1)", "JavaScript:alert(1)#x", "vbscript:msgbox(1)", "data:text/html,%3Cscript%3E",
   "mailto:a@b.example", "tel:+1-555", "foo:", "foo:/x", "foo://h/x", "urn:isbn:123",
   "//evil.example/x", "/a/./b/../c", "/%C3%A9/%E2%82%AC/%F0%9F%98%80", "/%c3%a9", "/%2e%2e/x",
   "/%2E", "/%2fa", "?a=%26&b=%3D&c=%2B+", "?a&b=&=c&&", "#%23?x", "/%C0%80", "/%ED%A0%80",
   "/%F4%90%80%80", "/%E2%82", "/%E2%82%", "/%E2%82%A", "/%zz", "/%", "a b", "a\\b", "a\tb",
   "/é/😀?é=€#é", "1a:b", "a1+-.:x", "-a:b", ".:x", "..", ".", "./a", "?", "#", "", "/", "//",
   "/files/a%2Fb", "/files/..%2Fetc", "/.%2f", "/%2F%2Fevil.example", "/a%2fb%2F", "/a%5Cb",
   "/a%5cb", "/a%3Bb", "/a%3bb", "/a;jsessionid=1/b", "/..;/admin", "/.;x", ";x", "a;b:c",
   "foo:;x", "/a;x;y/b", "/a;x%2Fy/b", "/a;%41?q=;", "//h;x/a;b", "http://h/a;b#c;d"]

/-- Texts for the srcset block beyond the generated ones. -/
def srcsetTexts : List String :=
  ["a.png", "a.png 2x", "a.png 2x, b.png 480w", "a.png, b.png", "a,b.png 1.5x", "a.png,,",
   " ,a.png ,b.png", "a.png 0x", "a.png 0w", "a.png 01w", "a.png 2x 3x", "a.png foo",
   "a.png 2x,b.png", "a.png ,", "", "a.png 01x", "a.png .5x", "a.png 1.x", "a,,b c",
   "a.png 100w 50h", "a.png 1e2x", "a.png -1x", "a.png (2x)", "a.png\t2x\n,\x0cb.png\r1x",
   "a.png 2x,, b.png", "data:image/png;base64,AAAA 2x", "a.png, 2x", "a.png,,,,,,,,,,",
   "/img/a%20b.png 3.25x", "a.png 2X", "a.png 2x\u00a0"]


/-- Texts for the JSON block beyond the generated ones: escapes, numbers, deep nesting. -/
def jsonTexts : List String :=
  ["{\"a\": [1, -2.5e3, true, null, {\"b\": \"x\\u00e9\\n\"}], \"c\": {}}",
   "\"\\u0041\\u00e9\\u20ac\"", "\"\\ud83d\\ude00\"", "\"\\ud800\"", "\"\\uD83D\\uDE00\"",
   "\"\\udbff\\udfff\"", "\"\\ud800\\udc00x\"", "\"\\ud83dx\"", "\"\\ud83d\\u0041\"", "\"\\udfff\"",
   "\"\\ud7ff\\ue000\\uffff\\u0080\"", "\"\\/\\b\\f\\r\\t\"",
   "0", "-0", "01", "1.", ".5", "1e5", "1E+5", "1e-5", "-", "1.5e", "NaN", "Infinity", "-Infinity",
   "true", "tru", "truex", "nul", " [ ] ", "[1,]", "{\"a\":1,}", "{\"a\" 1}", "{1:2}",
   "\"a\u0001b\"", "\"\x7f\"", "\"é😀\"", "[] []", "", " ", "\u00a01"] ++
  ([5, 50, 200].flatMap fun k =>
    let o := String.join (List.replicate k "[")
    let c := String.join (List.replicate k "]")
    let oo := String.join (List.replicate k "{\"k\":")
    let cc := String.join (List.replicate k "}")
    [o ++ c, o ++ "1" ++ c, o ++ String.join (List.replicate (k - 1) "]"), oo ++ "1" ++ cc])

/-- Every string over `cs` up to length `n`. -/
def allStrings (cs : List Char) : Nat → List (List Char)
  | 0 => [[]]
  | n + 1 => [[]] ++ (allStrings cs n).flatMap fun s => cs.map (· :: s)

def blockCase (id : String) (D : Desc) (t : List Char) : Json :=
  let e : Json :=
    match Core.Lexer.lexList D.lexer t with
    | .ok ts => Json.arr ((D.normalize ts).map fun tk =>
        Json.arr #[Json.str tk.kind, Json.str (String.ofList tk.text)]).toArray
    | .error _ => Json.str "reject"
  Json.mkObj [("block", Json.str id), ("text", Json.str (String.ofList t)), ("expect", e)]

/-- The guards under test. -/
def encoders : List (String × Fmt.Guard) :=
  [("py.csvfield", Py.csvField), ("py.csvonlyfield", Py.csvOnlyField),
   ("py.shlex", Py.shlexQuote), ("coreutils.ls-b", Coreutils.lsB),
   ("py.json.dumps", Json.pyDumps), ("py.json.dumps.ascii", Json.pyDumpsAscii),
   ("js.stringify", Json.jsStringify),
   ("js.encodeURIComponent", Url.encodeURIComponent), ("js.encodeURI", Url.encodeURI),
   ("py.quote", Url.pyQuote), ("py.quote.nosafe", Url.pyQuoteNoSafe),
   ("py.quote_plus", Url.pyQuotePlus), ("java.URLEncoder", Url.javaUrlEncode)]

/-- The validators under test: whether they let a value through. -/
def validators : List (String × Fmt.Guard) :=
  [", ", "--", "aab", "abab"].flatMap fun sep =>
    [(s!"py.notin[{sep}]", without sep), (s!"py.notin+[{sep}]", withoutNonEmpty sep)]

def valCase (id : String) (g : Fmt.Guard) (v : List Char) : Json :=
  Json.mkObj [("validator", Json.str id), ("value", Json.str (String.ofList v)),
    ("expect", Json.bool (g.branchFor v).isSome)]

def encCase (id : String) (g : Fmt.Guard) (v : List Char) : Option Json :=
  if (g.branchFor v).isSome then
    some (Json.mkObj [("encoder", Json.str id), ("value", Json.str (String.ofList v)),
      ("expect", Json.str (String.ofList (g.encode v)))])
  else none

/-- The cases of the given blocks: short strings, random texts, and texts that take every
transition. -/
def blockCases (blocks : List (String × Desc × List Char)) (seed : UInt64) (count : Nat) :
    Array Json := Id.run do
  let mut out : Array Json := #[]
  let mut r : Rng := ⟨seed⟩
  for (id, D, alpha) in blocks do
    for t in (allStrings alpha 4).eraseDups do
      out := out.push (blockCase id D t)
    for _ in [0:count] do
      let (t, r') := genInput r
      r := r'
      -- Mix in the block's own special characters.
      let (k, r'') := r.below (t.length + 1)
      r := r''
      let (c, r''') := r.pick alpha
      r := r'''
      out := out.push (blockCase id D (t.take k ++ [c] ++ t.drop k))
    -- Texts that take every transition, nesting included.
    for t in D.probeTexts do
      out := out.push (blockCase id D t)
  return out

/-- Values for encoders and checks. -/
def valueInputs (seed : UInt64) (count : Nat) : List (List Char) :=
  seedInputs ++ inputs (seed + 3) count ++
    ["a,b", "a\"b", "a\r\nb", "", " ", "a b", "a\\b", "-x", "\x01\x7f",
     "é😀€\u0800\uffff\ud7ff\ue000𝄞", "\u0080\u00ff\u0100"].map String.toList

def cases (seed : UInt64) (count : Nat) : List Json := Id.run do
  let mut out := blockCases blocks seed count
  for t in jsonTexts do
    out := out.push (blockCase "json" Json.document t.toList)
  for t in urlTexts do
    out := out.push (blockCase "url" Url.ref t.toList)
    out := out.push (blockCase "url.decodedPath" Url.refDecodedPath t.toList)
    out := out.push (blockCase "url.pathParams" Url.refPathParams t.toList)
  for t in srcsetTexts do
    out := out.push (blockCase "srcset" Srcset.list t.toList)
  let values := valueInputs seed count
  for (id, g) in encoders do
    for v in values do
      if v.all (· != '\x00') then
        if let some j := encCase id g v then out := out.push j
  let sepValues := values ++ (allStrings [',', ' ', '-', 'a', 'b'] 5).eraseDups
  for (id, g) in validators do
    for v in sepValues do
      out := out.push (valCase id g v)
  return out.toList

def phpCases (seed : UInt64) (count : Nat) : List Json := Id.run do
  let mut out := blockCases phpBlocks seed count
  for t in jsonTexts do
    out := out.push (blockCase "json_decode" Php.jsonDecode t.toList)
  -- Also every character of ASCII and Latin-1, and those with a named reference.
  let values := valueInputs seed count ++ (List.range 256).map (fun n => [Char.ofNat n]) ++
    Nonject.Html.springHtmlEscape.entries.map (fun e => [e.1]) ++
    ["\u2028\u2029", "</script><!--<script>", "a\\", "\\\"", "a'b\"c", "&lt;&amp;"].map String.toList
  for (id, g) in phpEncoders do
    for v in values do
      if let some j := encCase id g v then out := out.push j
  let checked := values ++ (allStrings ['<', '>', 'a', ' ', '-', '1', '0', '\n', '"'] 4).eraseDups
  for (id, g) in phpValidators do
    for v in checked do
      out := out.push (valCase id g v)
  return out.toList

/-- Pieces of scripts for the JavaScript block. -/
def jsFragments : List String :=
  ["var ", "x", "=", " = ", "-5", "5", "0", "1.5", "2e3", "2e-3", "-", "--", "+", "++", " ", "\n", ";",
   ",", "(", ")", "[", "]", "{", "}", "'a'", "\"a\"", "'\\'", "\"\\u0041\"", "'\\x41'", "\"\\ud83d\\ude00\"",
   "'\u2028'", "'é'", "é", "/* c */", "/**/", "// c\n", "/", "*", "**", "<", "!", "<!--", "-->", ">",
   "=>", "===", "?", ":", "?.", ".", "...", "a.b", "return ", "typeof ", "f(", "if (", "&&", "||",
   "'", "\"", "\\", "`", "#", "$_1", "01", "0x1", "1n", ".5", "5.", "\r", "\t", "\u00a0"]

/-- Statements a value with a sign can stand in, for the values `-5` and `5`. -/
def jsPlaces : List (String × String) :=
  [("x = ", ";"), ("f(", ");"), ("f(a, ", ")"), ("x = [", ", 1];"), ("x = {a: ", "};"), ("x = a ? ", " : 1;"),
   ("x = a + ", ""), ("x = a * ", ""), ("x = a < ", ""), ("x = a - ", ""), ("x = a++ ", ""), ("x = a -", ""),
   ("return ", ""), ("x = ", " .y"), ("x = ", "[0]"), ("x = ", "/**/.y"), ("x = ", "?.y"), ("x = ", " * 2"),
   ("x = ", " ** 2"), ("x = ", " ? 1 : 2"), ("x = ", " - 1"), ("x = ", "\n(1)"), ("", ""), ("a ", ""), ("a--", "")]

def jsCases (seed : UInt64) (count : Nat) : List Json := Id.run do
  let D := JavaScript.script
  let mut out := blockCases [("javascript", D, ['-', '5', '+', '.', '\'', '/', '*', '=', 'a', ' '])] seed count
  for (pre, post) in jsPlaces do
    for v in ["-5", "5", "'a'", "-1.5e3", "- 5", "--5"] do
      out := out.push (blockCase "javascript" D (pre ++ v ++ post).toList)
  let mut r : Rng := ⟨seed + 7⟩
  for _ in [0:4 * count] do
    let (n, r1) := r.below 7
    r := r1
    let mut t := ""
    for _ in [0:n + 1] do
      let (f, r2) := r.pick jsFragments
      r := r2
      t := t ++ f
    out := out.push (blockCase "javascript" D t.toList)
  return out.toList

/-- Which cases to write. -/
inductive Which where
  | main | php | javascript

def parseArgs : List String → Which × Nat × UInt64 → Except String (Which × Nat × UInt64)
  | [], o => .ok o
  | "--php" :: rest, (_, o) => parseArgs rest (.php, o)
  | "--javascript" :: rest, (_, o) => parseArgs rest (.javascript, o)
  | "--count" :: n :: rest, (w, _, s) =>
    match n.toNat? with
    | some k => parseArgs rest (w, k, s)
    | none => .error s!"--count: not a number: {n}"
  | "--seed" :: n :: rest, (w, c, _) =>
    match n.toNat? with
    | some k => parseArgs rest (w, c, k.toUInt64)
    | none => .error s!"--seed: not a number: {n}"
  | a :: _, _ => .error s!"unknown argument: {a}"

def run (args : List String) : IO UInt32 := do
  match parseArgs args (.main, 500, 1) with
  | .error e =>
    IO.eprintln s!"block-cases: {e}\nusage: lake exe block-cases [--php | --javascript] [--count N] [--seed S]"
    return 2
  | .ok (which, count, seed) =>
    let stdout ← IO.getStdout
    let all := match which with
      | .main => cases seed count
      | .php => phpCases seed count
      | .javascript => jsCases seed count
    for c in all do
      stdout.putStrLn c.compress
    return 0

end Nonject.Check.BlockCases

def main (args : List String) : IO UInt32 := Nonject.Check.BlockCases.run args
