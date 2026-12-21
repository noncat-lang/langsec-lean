import LangSecTest.Reference.Shell.Lang

/-!
# Tests for the shell lexer model

POSIX: The Open Group Base Specifications, Shell Command Language, 2.2 Quoting,
2.3 Token Recognition, 2.7 Redirection.
-/

namespace LangSecTest.Shell

open LangSec.Shell

def w (s : String) : Tok := .word s.toList

def lexesTo (s : String) (toks : List Tok) : Bool :=
  match lex s with
  | .ok t => t == toks
  | .error _ => false

def unsupported (s : String) : Bool :=
  match lex s with
  | .error (.unsupported _) => true
  | _ => false

def fails (s : String) : Bool :=
  match lex s with
  | .error _ => true
  | .ok _ => false

-- Words, blanks and operators.
#guard lexesTo "ls -l /tmp" [w "ls", w "-l", w "/tmp"]
#guard lexesTo "a;b|c&&d" [w "a", .op ';', w "b", .op '|', w "c", .op '&', .op '&', w "d"]
#guard lexesTo "a\nb" [w "a", .op '\n', w "b"]
#guard lexesTo "  ls  " [w "ls"]

-- Quoting (2.2): single quotes keep everything, double quotes keep all but $ ` " \.
#guard lexesTo "echo 'a b' \"c d\"" [w "echo", w "a b", w "c d"]
#guard lexesTo "echo 'a\"b\\c'" [w "echo", w "a\"b\\c"]
#guard lexesTo "echo \"a'b\"" [w "echo", w "a'b"]
#guard lexesTo "echo \"a\\\"b\\\\c\\$d\\`e\\x\"" [w "echo", w "a\"b\\c$d`e\\x"]
#guard lexesTo "echo a\\ b" [w "echo", w "a b"]
#guard lexesTo "echo 'it'\\''s'" [w "echo", w "it's"]
#guard lexesTo "echo ''" [w "echo", w ""]
#guard lexesTo "echo a'b'\"c\"d" [w "echo", w "abcd"]

-- Comments start only at the beginning of a word.
#guard lexesTo "echo a#b # c" [w "echo", w "a#b"]
#guard lexesTo "echo a # c\nls" [w "echo", w "a", .op '\n', w "ls"]

-- Redirections; a word of digits right before one is an IO number (2.7).
#guard lexesTo "cmd 2>/dev/null" [w "cmd", .ioNum "2".toList, .op '>', w "/dev/null"]
#guard lexesTo "cmd a>out" [w "cmd", w "a", .op '>', w "out"]
#guard lexesTo "cmd >> log" [w "cmd", .op '>', .op '>', w "log"]
#guard unsupported "cmd <<EOF"
#guard unsupported "diff <(ls) b"
#guard unsupported "> out cmd"

-- Expansions and globbing are outside the model.
#guard unsupported "echo $HOME"
#guard unsupported "echo `id`"
#guard unsupported "echo \"$(id)\""
#guard unsupported "ls *.txt"
#guard unsupported "ls ~"
#guard unsupported "echo {a,b}"
#guard lexesTo "echo '$HOME *'" [w "echo", w "$HOME *"]

-- Keywords as the command name, and line continuation.
#guard unsupported "if true; then ls; fi"
#guard unsupported "echo a\\\nb"
#guard lexesTo "echo if" [w "echo", w "if"]

-- NUL and control characters.
#guard fails "echo a\x00b"
#guard fails "echo 'a\x00b'"
#guard fails "echo a\x07b"
#guard lexesTo "echo 'a\x07b'" [w "echo", w "a\x07b"]

-- Unterminated quotes.
#guard fails "echo 'a"
#guard fails "echo \"a"
