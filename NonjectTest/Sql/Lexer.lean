import NonjectTest.Reference.Sql.Lexer

/-!
# Tests for the SQL lexer model

Each test is a `#guard`, so a failing test fails the build. Where a test comes
from the database documentation, the section is named next to it:

* PG: PostgreSQL documentation, chapter "SQL Syntax", section "Lexical Structure"
  (4.1.1 Identifiers and Key Words, 4.1.2 Constants, 4.1.5 Comments).
* MySQL: MySQL Reference Manual, "Literal Values" > "String Literals",
  "Schema Object Names", and "Comments".
-/

namespace NonjectTest.Sql

open Nonject.Sql

def w (s : String) : Token := .word s.toList
def qi (s : String) : Token := .quotedIdent s.toList
def str (s : String) : Token := .str s.toList
def num (s : String) : Token := .num s.toList
def par (s : String) : Token := .param s.toList

/-- `s` lexes to exactly `toks` in dialect `d`. -/
def lexesTo (d : Dialect) (s : String) (toks : List Token) : Bool :=
  match lex d s with
  | .ok t => t == toks
  | .error _ => false

/-- `s` is rejected with error `e` in dialect `d`. -/
def failsWith (d : Dialect) (s : String) (e : LexError) : Bool :=
  match lex d s with
  | .ok _ => false
  | .error e' => e' == e

/-- `s` is rejected as unsupported in dialect `d`. -/
def unsupported (d : Dialect) (s : String) : Bool :=
  match lex d s with
  | .error (.unsupported _) => true
  | _ => false

/-! ## Both dialects -/

-- A typical query.
#guard ∀ d ∈ [Dialect.postgres, .mysql],
  lexesTo d "SELECT * FROM users WHERE name = 'bob' AND id = 42;"
    [w "SELECT", .op '*', w "FROM", w "users", w "WHERE", w "name", .op '=', str "bob",
     w "AND", w "id", .op '=', num "42", .op ';']

-- Doubled quote inside a string (PG 4.1.2.1; MySQL "String Literals").
#guard ∀ d ∈ [Dialect.postgres, .mysql], lexesTo d "'Dianne''s horse'" [str "Dianne's horse"]
#guard ∀ d ∈ [Dialect.postgres, .mysql], lexesTo d "''" [str ""]
#guard ∀ d ∈ [Dialect.postgres, .mysql], lexesTo d "''''" [str "'"]
#guard ∀ d ∈ [Dialect.postgres, .mysql], failsWith d "'abc" .unterminatedString

-- Number literals (PG 4.1.2.6).
#guard ∀ d ∈ [Dialect.postgres, .mysql],
  lexesTo d "42 3.5 4. .001 5e2 1.925e-3"
    [num "42", num "3.5", num "4.", num ".001", num "5e2", num "1.925e-3"]
#guard ∀ d ∈ [Dialect.postgres, .mysql], unsupported d "1e"
#guard ∀ d ∈ [Dialect.postgres, .mysql], unsupported d "1abc"
#guard ∀ d ∈ [Dialect.postgres, .mysql], unsupported d "0x1F"

-- Comments.
#guard ∀ d ∈ [Dialect.postgres, .mysql],
  lexesTo d "1 -- a comment\n2" [num "1", .comment, num "2"]
#guard ∀ d ∈ [Dialect.postgres, .mysql],
  lexesTo d "1 /* multiline\ncomment */ 2" [num "1", .comment, num "2"]
#guard ∀ d ∈ [Dialect.postgres, .mysql], failsWith d "/* open" .unterminatedComment

-- Prefixed literals are outside the model.
#guard ∀ d ∈ [Dialect.postgres, .mysql], unsupported d "E'a\\'b'"
#guard ∀ d ∈ [Dialect.postgres, .mysql], unsupported d "X'1F'"
#guard ∀ d ∈ [Dialect.postgres, .mysql], unsupported d "N'abc'"

-- Operators are single-character tokens.
#guard ∀ d ∈ [Dialect.postgres, .mysql], lexesTo d "a<=b" [w "a", .op '<', .op '=', w "b"]
#guard ∀ d ∈ [Dialect.postgres, .mysql], lexesTo d "a-b" [w "a", .op '-', w "b"]
#guard ∀ d ∈ [Dialect.postgres, .mysql], lexesTo d "a/b" [w "a", .op '/', w "b"]
#guard ∀ d ∈ [Dialect.postgres, .mysql], lexesTo d "t.c" [w "t", .op '.', w "c"]

-- Control characters outside strings are rejected.
#guard ∀ d ∈ [Dialect.postgres, .mysql], failsWith d "a\x01b" (.unexpectedChar '\x01')

/-! ## PostgreSQL -/

-- With standard_conforming_strings = on a backslash is an ordinary character (PG 4.1.2.1).
#guard lexesTo .postgres "'a\\'" [str "a\\"]
#guard lexesTo .postgres "'a\\' OR 1=1 --'"
  [str "a\\", w "OR", num "1", .op '=', num "1", .comment]

-- Quoted identifiers, with a doubled quote (PG 4.1.1).
#guard lexesTo .postgres "\"Foo\"\"Bar\"" [qi "Foo\"Bar"]
#guard failsWith .postgres "\"abc" .unterminatedQuotedIdent

-- Block comments nest (PG 4.1.5).
#guard lexesTo .postgres "/* a /* b */ c */ 1" [.comment, num "1"]

-- Parameters and dollar quoting (PG 4.1.2.4, 4.1.4).
#guard lexesTo .postgres "$1 + $23" [par "$1", .op '+', par "$23"]
#guard unsupported .postgres "$$abc$$"
#guard unsupported .postgres "$tag$abc$tag$"
#guard lexesTo .postgres "a$b" [w "a$b"]

-- `#` and `?` are operator characters in PostgreSQL.
#guard lexesTo .postgres "a # b ? c" [w "a", .op '#', w "b", .op '?', w "c"]

-- NUL is rejected anywhere, including inside strings.
#guard failsWith .postgres "'a\x00b'" (.unexpectedChar '\x00')

-- Backticks are not part of PostgreSQL.
#guard failsWith .postgres "`a`" (.unexpectedChar '`')

/-! ## MySQL -/

-- Backslash escapes (MySQL "String Literals", table of escape sequences).
#guard lexesTo .mysql "'a\\'b'" [str "a'b"]
#guard lexesTo .mysql "'\\0\\b\\n\\r\\t\\Z\\\\'"
  [str "\x00\x08\n\r\t\x1a\\"]
#guard lexesTo .mysql "'\\%\\_'" [str "\\%\\_"]
#guard lexesTo .mysql "'\\q'" [str "q"]
#guard lexesTo .mysql "'\\\"'" [str "\""]

-- The classic difference: `'a\'` is a complete string in PostgreSQL, but not in MySQL.
#guard failsWith .mysql "'a\\'" .unterminatedString

-- The demo case: an encoder that only doubles quotes, applied to the value
-- `\' OR 1=1 -- `, gives `\'' OR 1=1 -- `. Inside `'...'` that is one string in
-- PostgreSQL, but in MySQL the value breaks out of the literal.
#guard lexesTo .postgres "'\\'' OR 1=1 -- '" [str "\\' OR 1=1 -- "]
#guard lexesTo .mysql "'\\'' OR 1=1 -- '"
  [str "'", w "OR", num "1", .op '=', num "1", .comment]

-- Double quotes delimit strings (no ANSI_QUOTES), with doubling and escapes.
#guard lexesTo .mysql "\"It\"\"s\"" [str "It\"s"]
#guard lexesTo .mysql "\"a\\\"b\"" [str "a\"b"]

-- Backticks delimit identifiers, with doubling (MySQL "Schema Object Names").
#guard lexesTo .mysql "`a``b`" [qi "a`b"]

-- `--` needs whitespace or a control character after it (MySQL "Comments").
#guard lexesTo .mysql "1--2" [num "1", .op '-', .op '-', num "2"]
#guard lexesTo .mysql "1-- 2" [num "1", .comment]
#guard lexesTo .mysql "1--\t2\n3" [num "1", .comment, num "3"]
#guard unsupported .mysql "1--"
-- A newline right after `--` ends the comment at once: the next line is code.
-- Found by comparing with MySQL 8.4 (scripts/test-databases.sh).
#guard lexesTo .mysql "1--\n2" [num "1", .comment, num "2"]

-- `#` starts a comment.
#guard lexesTo .mysql "1 # c\n2" [num "1", .comment, num "2"]

-- Block comments do not nest.
#guard lexesTo .mysql "/* a /* b */ 1" [.comment, num "1"]

-- Executable comments and optimizer hints are outside the model.
#guard unsupported .mysql "/*! SELECT 1 */"
#guard unsupported .mysql "SELECT /*+ BKA(t1) */ 1"

-- `?` is a parameter, `$` cannot start an identifier.
#guard lexesTo .mysql "a = ?" [w "a", .op '=', par "?"]
#guard unsupported .mysql "$a"

-- NUL is allowed inside strings.
#guard lexesTo .mysql "'a\x00b'" [str "a\x00b"]
-- but not in comments, where MySQL's parser stops (scripts/test-databases.sh).
#guard failsWith .mysql "1 -- a\x00b\n2" (.unexpectedChar '\x00')
#guard failsWith .mysql "1 /* a\x00b */ 2" (.unexpectedChar '\x00')
#guard failsWith .mysql "1 --\x00" (.unexpectedChar '\x00')

end NonjectTest.Sql
