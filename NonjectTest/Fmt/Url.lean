import Nonject.Fmt.Blocks.Url
import Nonject.Fmt.Blocks.Srcset
import Nonject.Fmt.Blocks.Html
import Nonject.Fmt.Blocks.Encoders
import Nonject.Examples.UrlSpecs

/-!
# Tests: the URL block, percent escapes, URLs nested in HTML
-/

namespace NonjectTest.Fmt.Url

open Nonject Nonject.Core Nonject.Fmt Nonject.Fmt.Blocks Nonject.Fmt.Desc

def toks (s : String) : Option (List (String × String)) :=
  match Url.ref.lex s with
  | .ok ts => some (ts.map fun t => (t.kind, String.ofList t.text))
  | .error _ => none

/-! ## Tokens -/

#guard toks "https://example.com:8443/a/b?x=1&y=a+b%20c#f%23" ==
  some [("scheme", "https"), ("host", "example.com:8443"), ("segment", "a"), ("segment", "b"),
    ("name", "x"), ("value", "1"), ("name", "y"), ("value", "a b c"), ("fragment", "f#")]
-- Absolute and relative paths differ; `//` at the start is a host.
#guard toks "/a" == some [("segment", ""), ("segment", "a")]
#guard toks "a" == some [("segment", "a")]
#guard toks "//h/a" == some [("segment", ""), ("host", "h"), ("segment", "a")]
#guard toks "/a//b" == some [("segment", ""), ("segment", "a"), ("segment", ""), ("segment", "b")]
-- Dot segments are their own kind.
#guard toks "/a/../b/." == some [("segment", ""), ("segment", "a"), ("dotSegment", ".."),
  ("segment", "b"), ("dotSegment", ".")]
#guard toks "/.../.a" == some [("segment", ""), ("segment", "..."), ("segment", ".a")]
-- Schemes: the letters before the first `:`, if the first is a letter.
#guard toks "JavaScript:alert(1)#x" == some [("scheme", "JavaScript"), ("script", "alert(1)#x")]
#guard toks "data:text/html,%3Cb%3E" == some [("scheme", "data"), ("data", "text/html,<b>")]
#guard toks "mailto:a@b" == some [("scheme", "mailto"), ("segment", "a@b")]
#guard toks "1a:b" == some [("segment", "1a:b")]
#guard toks "a/b:c" == some [("segment", "a"), ("segment", "b:c")]
-- Percent escapes: UTF-8 sequences, either case.
#guard toks "/%C3%A9%e2%82%ac%F0%9F%98%80" == some [("segment", ""), ("segment", "é€😀")]
#guard toks "?%3D=%26" == some [("segment", ""), ("name", "="), ("value", "&")]
-- Fail closed.
#guard toks "/%C0%80" == none           -- overlong
#guard toks "/%ED%A0%80" == none        -- a surrogate
#guard toks "/%F4%90%80%80" == none     -- beyond U+10FFFF
#guard toks "/%E2%82" == none           -- incomplete
#guard toks "/%80" == none              -- a continuation byte first
#guard toks "/%zz" == none
#guard toks "/%2e%2e/" == none          -- an encoded dot in a path
#guard toks "?a=%2E" == some [("segment", ""), ("name", "a"), ("value", ".")]
#guard toks "http:x" == none
#guard toks "http:/x" == none
#guard toks "///x" == none
#guard toks "http:///x" == none
#guard toks "//a@b" == none
#guard toks "a b" == none
#guard toks "a\\b" == none
#guard toks "a\tb" == none

/-! ## Percent escapes and the encoders -/

#guard pctEscape 'é' == "%C3%A9".toList
#guard pctEscape '€' == "%E2%82%AC".toList
#guard pctEscape '😀' == "%F0%9F%98%80".toList
#guard pctEscape (Char.ofNat 0x10ffff) == "%F4%8F%BF%BF".toList
#guard decodePct "C3A9".toList == some ['é']
#guard decodePct "c3a9".toList == some ['é']
#guard decodePct "41".toList == some ['A']
#guard decodePct "C080".toList == none
#guard decodePct "E080".toList == none

#guard Url.encodeURIComponent.encode "a b&é/'~".toList == "a%20b%26%C3%A9%2F'~".toList
#guard Url.encodeURI.encode "a b&é/'~".toList == "a%20b&%C3%A9/'~".toList
#guard Url.pyQuote.encode "a b&é/'~".toList == "a%20b%26%C3%A9/%27~".toList
#guard Url.pyQuoteNoSafe.encode "a b&é/".toList == "a%20b%26%C3%A9%2F".toList
#guard Url.pyQuotePlus.encode "a b+é".toList == "a+b%2B%C3%A9".toList
#guard Url.javaUrlEncode.encode "a b~*é".toList == "a+b%7E*%C3%A9".toList

-- The states where a percent escape starts read every escape of a character outside
-- ASCII back (`Desc.pctOk`); the start of a URL does too, and goes on in a segment.
#guard (Url.ref.format.C.uesc .pct (Url.refBuilt.init, [])).isSome
#guard Url.ref.format.C.uesc .u (Url.refBuilt.init, []) == none

/-! ## Verdicts -/

def site (parts : List Part) : SiteSpec := { name := "test", fmt := Url.ref.format, parts := parts }
def status (s : SiteSpec) : String := s.verdict.status

#guard status (site ["/search?q=", .hole Url.encodeURIComponent]) == "proved"
#guard status (site ["/search?q=", .hole Url.pyQuote]) == "proved"
#guard status (site ["/search?q=", .hole Url.encodeURI]) == "counterexample"
#guard status (site ["/search?q=", .hole .raw]) == "counterexample"
-- A space as `+` is a space in a query, a `+` in a path.
#guard status (site ["/search?q=", .hole Url.pyQuotePlus]) == "proved"
#guard status (site ["/files/", .hole Url.pyQuotePlus]) != "proved"
-- In a path, `.` and `..` are dot segments; `quote` leaves `/`.
#guard status (site ["/files/", .hole Url.pyQuoteNoSafe]) == "counterexample"
#guard status (site ["/files/", .hole Url.pyQuote]) == "counterexample"
#guard status (site ["/files/", .hole Url.pyQuoteNoSafe, ".txt"]) == "proved"
#guard status (site ["/files/x", .hole Url.pyQuoteNoSafe]) == "proved"
-- The whole URL, or its start.
#guard status (site [.hole Url.encodeURIComponent, ".html"]) == "proved"
#guard status (site [.hole Url.encodeURIComponent]) == "counterexample"
-- A host from a validator.
#guard status (site ["https://", .hole (.regex (.plus (.cls (.oneOf (Url.alnum ++ ['.', '-']))))),
  "/x"]) == "proved"
-- `%` is not allowed in a host: the browser rejects the URL.
#guard status (site ["https://", .hole Url.encodeURIComponent, "/x"]) == "counterexample"
-- The fragment.
#guard status (site ["/a#", .hole Url.encodeURIComponent]) == "proved"
-- Code of another language.
#guard status (site ["javascript:f('", .hole Url.encodeURIComponent, "')"]) == "no-contract"
#guard status (site ["data:text/html,", .hole Url.encodeURIComponent]) == "no-contract"

/-! ## URLs in HTML attributes -/

def html (parts : List Part) : SiteSpec :=
  { name := "test", fmt := Html.document.format, parts := parts }

-- A hole that is all of a URL attribute's value must be a nested site.
#guard status (html ["<a href=\"", .hole Html.htmlEscape, "\">"]) == "not-proved"
#guard status (html ["<a href=\"", .opaque Html.htmlEscape "reviewed", "\">"]) == "not-proved"
#guard status (html ["<a href=\"java", .hole Html.htmlEscape, "\">"]) == "not-proved"
-- After constant text that fixes the scheme, a plain value as before.
#guard status (html ["<a href=\"/users/", .hole Html.htmlEscape, "\">"]) == "proved"
-- A nested site must be all of the attribute's value.
#guard status (html ["<a href=\"/x/", .nest Url.ref.format ["y"] Html.htmlEscape, "\">"]) == "not-proved"
#guard status (html ["<a href='", .nest Url.ref.format ["/s?q=", .hole Url.encodeURIComponent]
  Html.htmlEscape, "'>"]) == "proved"
-- Without html.escape the HTML layer sees the texts of the URL: encodeURIComponent never
-- writes `"`, but leaves `'`.
#guard status (html ["<a href=\"", .nest Url.ref.format ["/s?q=", .hole Url.encodeURIComponent] .raw,
  "\">"]) == "proved"
#guard status (html ["<a href='", .nest Url.ref.format ["/s?q=", .hole Url.encodeURIComponent] .raw,
  "'>"]) == "counterexample"
#guard status (html ["<a href=\"", .nest Url.ref.format ["/s?q=", .hole .raw] .raw, "\">"]) ==
  "counterexample"

/-! ## Servers that read the path otherwise -/

def toksOf (D : Desc) (s : String) : Option (List (String × String)) :=
  match D.lex s with
  | .ok ts => some (ts.map fun t => (t.kind, String.ofList t.text))
  | .error _ => none

-- The path decoded before it is split: `%2F` separates segments, and `%2E` stays an
-- error; `%5C` too (some servers read it as `/`).
#guard toksOf Url.refDecodedPath "/a%2Fb%2f..%2F" == some [("segment", ""), ("segment", "a"),
  ("segment", "b"), ("dotSegment", ".."), ("segment", "")]
#guard toksOf Url.ref "/a%2Fb" == some [("segment", ""), ("segment", "a/b")]
#guard toksOf Url.refDecodedPath "/a%2Eb" == none
#guard toksOf Url.refDecodedPath "/a%5Cb" == none
#guard toksOf Url.refDecodedPath "?q=a%2Fb" == some [("segment", ""), ("name", "q"), ("value", "a/b")]
-- `;` parameters: the segment ends at `;`, the parameters run to the next `/`.
#guard toksOf Url.refPathParams "/a;jsessionid=1/b" == some [("segment", ""), ("segment", "a"),
  ("pathParam", "jsessionid=1"), ("segment", "b")]
#guard toksOf Url.refPathParams "/..;x/" == some [("segment", ""), ("dotSegment", ".."),
  ("pathParam", "x"), ("segment", "")]
#guard toksOf Url.refPathParams "/a%3Bb" == some [("segment", ""), ("segment", "a;b")]
#guard toksOf Url.refPathParams "foo:;x" == some [("scheme", "foo"), ("segment", ""),
  ("pathParam", "x")]
#guard toksOf Url.refPathParams "?a=;" == some [("segment", ""), ("name", "a"), ("value", ";")]
#guard toksOf Url.ref "/a;b" == some [("segment", ""), ("segment", "a;b")]

#guard Url.springEncodePathSegment.encode "a b;/é".toList == "a%20b;%2F%C3%A9".toList

def siteOf (D : Desc) (parts : List Part) : SiteSpec := { name := "test", fmt := D.format, parts := parts }

#guard status (siteOf Url.refDecodedPath ["/files/", .hole Url.encodeURIComponent, ".txt"]) ==
  "counterexample"
#guard status (siteOf Url.refDecodedPath ["/s?q=", .hole Url.encodeURIComponent]) == "proved"
#guard status (siteOf Url.refPathParams ["/files/", .hole Url.springEncodePathSegment, ".txt"]) ==
  "counterexample"
#guard status (siteOf Url.refPathParams ["/files/", .hole Url.pyQuoteNoSafe, ".txt"]) == "proved"

/-! ## srcset -/

def srcset (s : String) : Option (List (String × String)) := toksOf Srcset.list s

#guard srcset "a.png 1x, b.png 2x" == some [("url", "a.png"), ("descriptor", "1x"),
  ("url", "b.png"), ("descriptor", "2x")]
-- Commas at the end of a URL end the candidate; inside it they belong to it.
#guard srcset "a.png,, b,c.png 480w" == some [("url", "a.png"), ("url", "b,c.png"),
  ("descriptor", "480w")]
#guard srcset " ,a.png" == some [("url", "a.png")]
#guard srcset "a.png 1.5x,b.png" == some [("url", "a.png"), ("descriptor", "1.5x"), ("url", "b.png")]
-- Descriptors the model does not cover.
#guard srcset "a.png 2x 3x" == none
#guard srcset "a.png 100w 50h" == none
#guard srcset "a.png 0w" == none
#guard srcset "a.png .5x" == none

-- In HTML, a srcset value must be a nested site of the srcset block, and its URLs
-- nested sites of the URL block.
#guard status (html ["<img srcset=\"/img/", .hole Html.htmlEscape, ".png 2x\">"]) == "not-proved"
#guard status (html ["<img srcset=\"", .nest Srcset.list.format
  [.nest Url.ref.format ["/img/", .hole Url.encodeURIComponent, ".png"] .raw, " 2x"] Html.htmlEscape,
  "\">"]) == "proved"
-- The URL's own check still applies: `..` is a dot segment.
#guard status (html ["<img srcset=\"", .nest Srcset.list.format
  [.nest Url.ref.format ["/img/", .hole Url.encodeURIComponent] .raw, " 2x"] Html.htmlEscape,
  "\">"]) == "counterexample"
-- A URL from the value: it could be `//evil.example`.
#guard status (html ["<img srcset=\"", .nest Srcset.list.format
  [.nest Url.ref.format [.hole Url.encodeURI] .raw, " 2x"] Html.htmlEscape, "\">"]) ==
  "counterexample"

open Nonject.Examples in
#guard [searchLink, userLinkHtmlOnly, fileLinkQuote, userLinkComponent, userLinkId, imageLink,
  nextParamEncodeUri, homepageRaw, apiRequest, apiRequestJava, scriptUrl, backendFileQuote,
  backendFileId, servletImageSpring, servletImageComponent, imageSrcset,
  imageSrcsetEncodeUri].map status ==
  ["proved", "counterexample", "counterexample", "counterexample", "proved", "proved",
   "counterexample", "counterexample", "proved", "proved", "no-contract", "counterexample",
   "proved", "counterexample", "proved", "proved", "counterexample"]

end NonjectTest.Fmt.Url
