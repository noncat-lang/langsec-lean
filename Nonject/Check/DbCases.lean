import Lean
import Nonject

/-!
# `lake exe db-cases`

```
lake exe db-cases [--count N] [--seed S]
```

Writes test cases for comparing the lexer model with real databases, one JSON
object per line. `scripts/test-databases.py` runs each query on PostgreSQL,
MySQL or SQLite and checks that the database agrees with the model.

The proofs are about the block (`Nonject/Fmt/Blocks/Sql.lean`), so a wrong model would make them worthless for
the real database. This test checks the parts of the model the proofs rely on:

* **string literals**: `SELECT <q><body><q> AS x`. If the model lexes the query to
  `SELECT`, one string token with content `v`, `AS`, `x`, the database must return
  one column holding exactly `v`. The bodies are random text, tricky escape
  sequences, and values written by the encoders the package proves safe;
* **numbers**: `SELECT <text> AS x`. If the model lexes it to one number token, the
  database must return one column holding that number;
* **numbers with a sign**: `SELECT <pre>-5<post> AS x`. If the model reads `-5` as one
  number token, the database must give the same result (or an error in both) as for
  `SELECT <pre>(-5)<post> AS x`, where the number is one operand by its parentheses;
* **quoted identifiers** (SQLite): `SELECT 1 AS <identifier>`. The database must name the
  column as the model reads the identifier;
* **comments**: `SELECT 1 AS x<suffix>`. If the model sees only comments in the
  suffix, the database must return one column holding 1.

Each case is one line:

```
{"dialect": "postgres", "family": "string", "query": "...", "expect": {"string": "..."}}
{"dialect": "mysql", "family": "number", "query": "...", "expect": {"number": "1.5"}}
{"dialect": "mysql", "family": "comment", "query": "...", "expect": "reject"}
```

`"reject"` means the model rejects the query or lexes it to other tokens. The
model is allowed to be stricter than the database (it fails closed), so these
cases are only counted, not compared.
-/

namespace Nonject.Check.DbCases

open Lean Nonject Nonject.DiffTest Nonject.Encoder Nonject.Fmt.Desc
open Nonject.Fmt.Blocks.Sql (Dialect lexer)

def dialectName : Dialect → String
  | .postgres => "postgres"
  | .mysql => "mysql"
  | .sqlite => "sqlite"

def stringQuotes : Dialect → List Char
  | .postgres => ['\'']
  | .mysql => ['\'', '"']
  | .sqlite => ['\'']

def validChar (d : Dialect) (c : Char) : Bool := (lexer d).valid c

/-- The case for `query`, given what the tokens must be for a positive expectation. -/
def mkCase (d : Dialect) (family : String) (query : List Char)
    (expect : List Tok → Option Json) : Json :=
  let e : Json :=
    match Core.Lexer.lexList (lexer d).lexer query with
    | .ok toks => (expect toks).getD (Json.str "reject")
    | .error _ => Json.str "reject"
  Json.mkObj [("dialect", dialectName d), ("family", family),
    ("query", Json.str (String.ofList query)), ("expect", e)]

def kw (s : String) : Tok := ⟨"word", s.toList⟩

/-- `SELECT <q><body><q> AS x`. -/
def stringCase (d : Dialect) (q : Char) (body : List Char) : Json :=
  mkCase d "string" ("SELECT ".toList ++ [q] ++ body ++ [q] ++ " AS x".toList) fun
    | [t₁, ⟨"str", v⟩, t₂, t₃] =>
      if t₁ = kw "SELECT" ∧ t₂ = kw "AS" ∧ t₃ = kw "x" then
        some (Json.mkObj [("string", String.ofList v)])
      else none
    | _ => none

/-- `SELECT <text> AS x`. -/
def numberCase (d : Dialect) (text : List Char) : Json :=
  mkCase d "number" ("SELECT ".toList ++ text ++ " AS x".toList) fun
    | [t₁, ⟨"num", n⟩, t₂, t₃] =>
      if t₁ = kw "SELECT" ∧ t₂ = kw "AS" ∧ t₃ = kw "x" then
        some (Json.mkObj [("number", String.ofList n)])
      else none
    | _ => none

/-- `SELECT 1 AS <open><body><close>`. -/
def identCase (d : Dialect) (o c : Char) (body : List Char) : Json :=
  mkCase d "ident" ("SELECT 1 AS ".toList ++ [o] ++ body ++ [c]) fun
    | [t₁, _, t₂, ⟨"ident", v⟩] =>
      if t₁ = kw "SELECT" ∧ t₂ = kw "AS" then some (Json.mkObj [("column", String.ofList v)])
      else none
    | _ => none

/-- `SELECT <pre><num><post> AS x` for a number with a sign: the same result as with
`(<num>)`, if the model reads the number as one token. -/
def signedCase (d : Dialect) (pre num post : String) : Json :=
  let q := fun n => s!"SELECT {pre}{n}{post} AS x"
  mkCase d "signed" (q num).toList fun toks =>
    if toks.contains ⟨"num", num.toList⟩ then
      some (Json.mkObj [("same", q s!"({num})")])
    else none

/-- What stands before a number with a sign. -/
def signedPre : List String :=
  ["", "(", "7 = ", "7=", "7 >", "7 > ", "7 <", "7 >= ", "7 <>", "7 != ", "7 !=", "7 * ", "7*",
   "7 + ", "7+", "7 - ", "7 -", "7-", "7 / ", "7/", "7 % ", "7 %", "7 & ", "7 &", "7 | ", "7 |",
   "7 # ", "7 #", "7 ^ ", "7 ^", "7 ", "abs(", "mod(7,", "mod(7, ", "7 =/* c */", "7 = -- c\n",
   "7 = - ", "- ", "7 IN (1,", "7 =\t", "~ ", "~", "@", "@ ", "7 = @", "7 BETWEEN ", "2 * 3 * "]

/-- What follows it. -/
def signedPost : List String :=
  ["", ")", " + 2", " - 2", "-2", " * 2", " / 2", " % 3", " ^ 2", "^2", " = 3", " IS NULL",
   "::int", " ::int", "/* c */::int", " -- c\n::text", ") + 1", " | 1", " & 3", " << 1",
   " COLLATE \"C\"", " AND 1 = 1", " BETWEEN -9 AND 9"]

/-- `SELECT 1 AS x<suffix>`. -/
def commentCase (d : Dialect) (suffix : List Char) : Json :=
  mkCase d "comment" ("SELECT 1 AS x".toList ++ suffix) fun toks =>
    if toks.filter (·.kind != "comment") = [kw "SELECT", ⟨"num", "1".toList⟩, kw "AS", kw "x"] then
      some (Json.mkObj [("number", "1")])
    else none

/-- Bodies of string literals that exercise quotes and escapes. -/
def trickyBodies : List String :=
  ["", "''", "a''b", "''''", "\\", "\\\\", "\\'", "\\''", "\\\\'", "\"", "\"\"", "a\"\"b",
   "\\0", "\\b", "\\n", "\\r", "\\t", "\\Z", "\\%", "\\_", "\\x", "\\\"", "\\a", "\\\\%",
   "%_", "x' OR 1=1 -- ", "é日😀", "\\é", "\\😀", "\u2028", "-- x", "/* x */", "#x", "$$",
   "$a$", "\n", "\r\n", "\t"]

/-- Texts for number cases. -/
def numberTexts : List String :=
  ["0", "1", "007", "42", "1.5", "1.", ".5", "1e5", "1E5", "1e+5", "1e-5", "1.5e3", ".5e1",
   "1.e2", "1e", "1e+", "1ee5", "1..5", "1.2.3", "0x1F", "0b101", "0o17", "1_000", "1_",
   "x'1F'", "b'101'", "1abc", "1e5x", "١٢٣", "1 ", " 1", "99999999999999999999",
   "1d", "1f", "-1", "+1"]

/-- Suffixes for comment cases. -/
def commentPrefixes : List String :=
  [" --", " -- ", "--", "-- ", "#", " #", "/*", " /*", "/**/", "/* */", "/*/", "/* /* */ */",
   "/* /* */", "/*! 2 */", "/*+ x */", "\ufeff", " \ufeff-- x", "-- x\r+1", "/*/ x */", "-- \n", "--\t", "--\n", "\n", " ", "-", "-/**/-"] ++
  -- Nesting deeper than a fixed bound would allow: balanced, and one `*/` short.
  [12, 40].flatMap fun k =>
    let o := String.join (List.replicate k "/*")
    [o ++ " x " ++ String.join (List.replicate k "*/"),
     o ++ " x " ++ String.join (List.replicate (k - 1) "*/")]

/-- The encoders the package proves safe, with dialect and quote. -/
def safeEncoders : List (Dialect × Char × Table) :=
  [(.postgres, '\'', quoteDoubling), (.sqlite, '\'', quoteDoubling), (.mysql, '\'', backslashEscape),
   (.mysql, '\'', mysqlRealEscapeString), (.mysql, '"', mysqlRealEscapeString)]

def cases (seed : UInt64) (count : Nat) : List Json := Id.run do
  let random := inputs seed count
  let mut out : Array Json := #[]
  for d in [Dialect.postgres, .mysql, .sqlite] do
    for q in stringQuotes d do
      for b in trickyBodies.map String.toList ++ random do
        out := out.push (stringCase d q b)
    if d = .sqlite then
      for (o, c) in [('"', '"'), ('`', '`'), ('[', ']')] do
        for b in (trickyBodies ++ ["]", "a]b", "[", "``", "`", "]]"]).map String.toList ++ random do
          out := out.push (identCase d o c b)
    for t in numberTexts.map String.toList ++ random do
      out := out.push (numberCase d t)
    for pre in signedPre do
      for post in signedPost do
        for n in ["-5", "-1.5", "-2e1"] do
          out := out.push (signedCase d pre n post)
    for p in commentPrefixes do
      out := out.push (commentCase d p.toList)
    let mut r : Rng := ⟨seed + 1⟩
    for v in random do
      let (p, r') := r.pick commentPrefixes
      r := r'
      out := out.push (commentCase d (p.toList ++ v))
  for (d, q, t) in safeEncoders do
    for v in seedInputs ++ random do
      if v.all (validChar d) then
        out := out.push (stringCase d q (t.encode v))
  return out.toList

structure Options where
  count : Nat := 2000
  seed : UInt64 := 1

def parseArgs : List String → Options → Except String Options
  | [], o => .ok o
  | "--count" :: n :: rest, o =>
    match n.toNat? with
    | some k => parseArgs rest { o with count := k }
    | none => .error s!"--count: not a number: {n}"
  | "--seed" :: n :: rest, o =>
    match n.toNat? with
    | some k => parseArgs rest { o with seed := k.toUInt64 }
    | none => .error s!"--seed: not a number: {n}"
  | a :: _, _ => .error s!"unknown argument: {a}"

def run (args : List String) : IO UInt32 := do
  match parseArgs args {} with
  | .error e =>
    IO.eprintln s!"db-cases: {e}\nusage: lake exe db-cases [--count N] [--seed S]"
    return 2
  | .ok o =>
    let stdout ← IO.getStdout
    for c in cases o.seed o.count do
      stdout.putStrLn c.compress
    return 0

end Nonject.Check.DbCases

def main (args : List String) : IO UInt32 := Nonject.Check.DbCases.run args
