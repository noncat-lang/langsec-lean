import NonjectTest.Reference.Html.Lexer

/-!
# The HTML model as a nonject language

The places where a value may go are text and quoted attribute values, with
these exceptions, where a value is code or chooses what a URL does:

* attributes whose value is code or a document: event handlers (`on*`),
  `style`, `srcdoc`; `srcset` (a list of URLs) and `<meta content>` (it can be a
  refresh URL);
* URL attributes (`href`, `src`, `action`, ...) when the constant text before the
  hole does not yet fix the URL's scheme: the value could start with
  `javascript:`. A `/`, `?`, `#` or `:` before the hole fixes it;
* the content of raw text elements (`script`, `style`, `textarea`, ...),
  comments, unquoted attribute values, and the inside of a tag.

The analysis reports such a hole as not checkable.
-/

namespace Nonject.Html

open Nonject.Core

/-- The HTML model as a generic lexer. -/
def lexer : Core.Lexer where
  Tok := Tok
  Mode := Mode
  Err := Err
  tokEq := inferInstance
  init := .data .body []
  step := step
  finish := finish

/-- The sub-lexer of a context, with the kind fixed. -/
def sub : Kind × RSub → Char → Option ((Kind × RSub) × List Char)
  | (k, r), c => (subR k r c).map fun (r', δ) => ((k, r'), δ)

/-- How content ends: `<` ends text, the quote ends an attribute value. Both are consumed. -/
def leave : Kind × RSub → Char → Option (Leave lexer (List Char × List Char))
  | (.text, .body), '<' => some (.consume fun _ => .tagOpen)
  | (.dq, .body), '"' => some (.consume fun f => .afterAttrQuoted f.1)
  | (.sq, .body), '\'' => some (.consume fun f => .afterAttrQuoted f.1)
  | _, _ => none

/-- Attributes whose value is a URL. -/
def urlAttrs : List String :=
  ["href", "src", "action", "formaction", "poster", "cite", "background", "data", "codebase",
   "longdesc", "usemap", "manifest", "ping", "lowsrc", "dynsrc", "profile", "icon", "archive",
   "classid", "xlink:href", "xmlns"]

/-- The constant text before the hole fixes the URL's scheme. Tabs and newlines do not
count: URL parsing removes them. -/
def schemeFixed (pre : List Char) : Bool :=
  pre.any fun c => c == ':' || c == '/' || c == '?' || c == '#'

/-- Why a hole in attribute `name` of `tag`, after the constant text `pre`, is not a place
for a value. -/
def attrProblem (tag name pre : List Char) : Option String :=
  let n := String.ofList name
  if n.startsWith "on" then some s!"the event handler attribute {n}: its value is JavaScript"
  else if n == "style" then some "the style attribute: its value is CSS"
  else if n == "srcdoc" then some "the srcdoc attribute: its value is an HTML document"
  else if n == "srcset" || n == "imagesrcset" then some s!"the {n} attribute (a list of URLs) is not covered"
  else if String.ofList tag == "meta" && n == "content" then
    some "<meta content> can be a refresh URL"
  else if urlAttrs.contains n && !schemeFixed pre then
    some s!"the URL attribute {n}: the value could choose the scheme (javascript:); put constant text with '/', '?', '#' or ':' before the hole"
  else none

def recognize : Mode → Except String ((Kind × RSub) × (List Char × List Char) × List Char)
  | .data .body acc => .ok ((.text, .body), ([], []), acc)
  | .data .. => .error "the hole is inside a character reference"
  | .attrValue k tag name r acc =>
    if k = .text then .error "not an attribute value"
    else if r ≠ .body then .error "the hole is inside a character reference"
    else
      match attrProblem tag name acc.reverse with
      | some msg => .error msg
      | none => .ok ((k, .body), (tag, name), acc)
  | .rawText tag _ | .rawEnd tag =>
    .error s!"the hole is inside <{String.ofList tag}>, whose content is not HTML text"
  | .attrUnquoted .. => .error "the hole is in an unquoted attribute value: put the value in quotes"
  | .comment _ => .error "the hole is inside a comment"
  | _ => .error "the hole is inside a tag, not in text or a quoted attribute value"

def specials : Kind × RSub → List Char
  | (k, .body) => [closer k, '&']
  | _ => []

theorem subR_bad {k : Kind} {r : RSub} {c : Char} (h : c = '\x00' ∨ c = '\r') :
    subR k r c = none := by
  simp [subR, h]

theorem step_of_sub {k : Kind} {r r' : RSub} {c : Char} {δ : List Char}
    (h : subR k r c = some (r', δ)) (tag name acc : List Char) :
    step (ctxMode k tag name r acc) c = .ok ([], ctxMode k tag name r' (δ ++ acc)) := by
  have hc : ¬(c = '\x00' ∨ c = '\r') := by
    intro hb
    rw [subR_bad hb] at h
    contradiction
  cases k <;> simp only [step, hc, ite_false, ctxMode, stepCtx, h]

theorem leave_consume_ok {s : Kind × RSub} {c : Char} {k : List Char × List Char → Mode}
    (h : leave s c = some (.consume k)) (f : List Char × List Char) (acc : List Char) :
    step (ctxMode s.1 f.1 f.2 s.2 acc) c =
      .ok ([match s.1 with | .text => .text acc.reverse | _ => .attr f.2 acc.reverse], k f) := by
  obtain ⟨kd, r⟩ := s
  obtain ⟨tag, name⟩ := f
  unfold leave at h
  split at h
  all_goals first
    | (rename_i heq
       simp only [Prod.mk.injEq] at heq
       obtain ⟨rfl, rfl⟩ := heq
       simp only [Option.some.injEq] at h
       cases h
       rfl)
    | simp at h

theorem plain_sub {s : Kind × RSub} {c : Char} (hs : (s.2 == .body) = true)
    (hv : (c != '\x00' && c != '\r') = true) (hc : c ∉ specials s) :
    sub s c = some (s, [c]) := by
  obtain ⟨k, r⟩ := s
  have hr : r = .body := by simpa using hs
  subst hr
  have h1 : c ≠ '\x00' := by simp at hv; exact hv.1
  have h2 : c ≠ '\r' := by simp at hv; exact hv.2
  have h3 : c ≠ closer k := fun h => hc (by simp [specials, h])
  have h4 : c ≠ '&' := fun h => hc (by simp [specials, h])
  simp [sub, subR, h1, h2, h3, h4]

theorem recognize_ok' {m : Mode} {s : Kind × RSub} {f : List Char × List Char} {A : List Char}
    (h : recognize m = .ok (s, f, A)) : m = ctxMode s.1 f.1 f.2 s.2 A := by
  cases m with
  | data r acc =>
    cases r with
    | body =>
      simp only [recognize, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
    | _ => simp [recognize] at h
  | attrValue k tag name r acc =>
    simp only [recognize] at h
    split at h
    · contradiction
    · rename_i hk
      split at h
      · contradiction
      · rename_i hr
        split at h
        · contradiction
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have hr' : r = .body := by simpa using hr
          subst hr'
          cases k <;> first | rfl | simp at hk
  | _ => simp [recognize] at h

/-- The places where a value may go: text and quoted attribute values. -/
def context : Context lexer where
  S := Kind × RSub
  sEq := inferInstance
  F := List Char × List Char
  toMode s f acc := ctxMode s.1 f.1 f.2 s.2 acc
  tok s f acc := match s.1 with
    | .text => .text acc
    | _ => .attr f.2 acc
  sub := sub
  sub_ok {s c s' δ} h f acc := by
    obtain ⟨k, r⟩ := s
    obtain ⟨k', r'⟩ := s'
    simp only [sub, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨r₁, δ₁, hsub, ⟨rfl, rfl⟩, rfl⟩ := h
    exact step_of_sub hsub f.1 f.2 acc
  leave := leave
  leave_consume h f acc := leave_consume_ok h f acc
  leave_reprocess {s c k} h := by
    obtain ⟨kd, r⟩ := s
    unfold leave at h
    split at h <;> simp at h
  final s := s == (.text, .body)
  final_ok {s} h f acc := by
    have : s = (.text, .body) := by simpa using h
    subst this
    rfl
  recognize := recognize
  recognize_ok h := recognize_ok' h
  valid c := c != '\x00' && c != '\r'
  holeCtx s := s.2 == .body
  after s := s
  after_after _ := rfl
  specials := specials
  plain hs hv hc := plain_sub hs hv hc

def tokText : Tok → String
  | .text s => s!"text({repr (String.ofList s)})"
  | .startTag n => s!"<{String.ofList n}"
  | .attr n v => s!"{String.ofList n}={repr (String.ofList v)}"
  | .tagEnd false => ">"
  | .tagEnd true => "/>"
  | .endTag n => s!"</{String.ofList n}>"
  | .comment => "comment"
  | .doctype => "doctype"

def errText : Err → String
  | .unsupported what => s!"not covered by the HTML model: {what}"
  | .unexpectedChar c => s!"unexpected character {repr c}"
  | .unterminated what => s!"unterminated {what}"

/-- The HTML model as a nonject language. -/
def lang : Lang where
  L := lexer
  C := context
  name := "html"
  tokText := tokText
  errText := errText
  attacks := ["<script>alert(1)</script>", "\" onmouseover=\"alert(1)", "' onmouseover='alert(1)",
    "x\"><script>alert(1)</script>", "&lt;", "<", "&"]
  sample := "a"
  marker t := t == .startTag "script".toList || t == .attr "onmouseover".toList "alert(1)".toList

/-- An HTML site: `def mySite : Html.SiteSpec where ...`. -/
abbrev SiteSpec := Core.Spec lang

/-- Lex a document. -/
def lex (s : String) : Except Err (List Tok) := Core.Lexer.lex lexer s

end Nonject.Html
