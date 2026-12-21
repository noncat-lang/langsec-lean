import LangSecTest.Reference.Compare
import LangSec.Fmt.Blocks.Html
import LangSecTest.Reference.Html.Lang

/-!
# The HTML block against the version 1 HTML model

Version 1 emits one `attr name value` token per attribute; the block emits `attrName`
and `attrValue`. There is no allowed difference in the tokens.
-/

namespace LangSecTest.Reference.HtmlBlock

open LangSec LangSec.Fmt.Desc LangSec.Fmt.Blocks

def mapTok : LangSec.Html.Tok → List Tok
  | .text s => [⟨"text", s⟩]
  | .startTag n => [⟨"startTag", n⟩]
  | .attr n v => [⟨"attrName", n⟩, ⟨"attrValue", v⟩]
  | .tagEnd b => [⟨"tagEnd", if b then ['/'] else []⟩]
  | .endTag n => [⟨"endTag", n⟩]
  | .comment => [⟨"comment", []⟩]
  | .doctype => [⟨"doctype", []⟩]

def oracle (t : List Char) : Result :=
  match Core.Lexer.lexList LangSec.Html.lexer t with
  | .ok ts => .ok (ts.flatMap mapTok)
  | .error e => .error (LangSec.Html.errText e)

def allowed (_ : List Char) (_ _ : Result) : Bool := false

def alpha : List Char :=
  ['<', '>', '/', '!', '-', '&', ';', '#', 'x', '"', '\'', '=', ' ', 's', 'a', 'A', '\r', '\x00']

def cases (n count : Nat) : List (List Char) :=
  texts Html.document alpha n count ++
    ["<script>a</script>", "<SCRIPT>a</sCrIpt>", "<script><!--</script>", "<title>&amp;</title>",
     "<textarea/>", "<a href=\"x&amp;y\">", "&#x1F600;", "&#128512;", "&#0;", "&#x80;", "&lang;",
     "&abcdefghi;", "<meta content=\"x\">", "<a onclick='x'>", "<svg>", "<!DOCTYPE html>",
     "<a b c=d e>", "<a b='1'c>", "</a b>", "<!--->", "<!-- a --!>"].map String.toList

def acceptedCount (n count : Nat) : Nat := accepted Html.document oracle (cases n count)

def diffs (n count : Nat) : List Diff := compare Html.document oracle allowed (cases n count)

-- The comparison itself runs compiled, in `lake exe reference-compare`: interpreted,
-- generating the probe texts of the 2000-odd states is too slow for the build.

end LangSecTest.Reference.HtmlBlock
