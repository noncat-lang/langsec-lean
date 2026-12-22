import NonjectTest.Reference.Compare
import Nonject.Fmt.Blocks.Html
import NonjectTest.Reference.Html.Lang

/-!
# The HTML block against the version 1 HTML model

Version 1 emits one `attr name value` token per attribute; the block emits `attrName`
and `attrValue`. The block also has a `script` token with the content of a `<script>`
element, which version 1 drops; `scripts/test-html.sh` compares it with html5lib. There is
no other difference in the tokens.
-/

namespace NonjectTest.Reference.HtmlBlock

open Nonject Nonject.Fmt.Desc Nonject.Fmt.Blocks

def mapTok : Nonject.Html.Tok → List Tok
  | .text s => [⟨"text", s⟩]
  | .startTag n => [⟨"startTag", n⟩]
  | .attr n v => [⟨"attrName", n⟩, ⟨"attrValue", v⟩]
  | .tagEnd b => [⟨"tagEnd", if b then ['/'] else []⟩]
  | .endTag n => [⟨"endTag", n⟩]
  | .comment => [⟨"comment", []⟩]
  | .doctype => [⟨"doctype", []⟩]

def oracle (t : List Char) : Result :=
  match Core.Lexer.lexList Nonject.Html.lexer t with
  | .ok ts => .ok (ts.flatMap mapTok)
  | .error e => .error (Nonject.Html.errText e)

def allowed (_ : List Char) : Result → Result → Bool
  | .ok block, .ok oracle => block.filter (·.kind != "script") == oracle
  | _, _ => false

def alpha : List Char :=
  ['<', '>', '/', '!', '-', '&', ';', '#', 'x', '"', '\'', '=', ' ', 's', 'a', 'A', '\r', '\x00']

def cases (n count : Nat) : List (List Char) :=
  texts Html.document alpha n count ++
    ["<script>a</script>", "<script>a<b</scripts></</script>", "<SCRIPT>a</sCrIpt>", "<script><!--</script>", "<title>&amp;</title>",
     "<textarea/>", "<a href=\"x&amp;y\">", "&#x1F600;", "&#128512;", "&#0;", "&#x80;", "&lang;",
     "&abcdefghi;", "<meta content=\"x\">", "<a onclick='x'>", "<svg>", "<!DOCTYPE html>",
     "<a b c=d e>", "<a b='1'c>", "</a b>", "<!--->", "<!-- a --!>"].map String.toList

def acceptedCount (n count : Nat) : Nat := accepted Html.document oracle (cases n count)

def diffs (n count : Nat) : List Diff := compare Html.document oracle allowed (cases n count)

-- The comparison itself runs compiled, in `lake exe reference-compare`: interpreted,
-- generating the probe texts of the 2000-odd states is too slow for the build.

end NonjectTest.Reference.HtmlBlock
