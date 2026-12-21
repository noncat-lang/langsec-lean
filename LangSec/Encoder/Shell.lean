import LangSec.Core.Table

/-!
# Shell encoders

`shlex.quote` (Python) and the tables for values inside `'...'` and `"..."`. Their
guards for the `sh -c` block are in `LangSec/Fmt/Blocks/Encoders.lean`.
-/

namespace LangSec.Shell

open LangSec.Encoder

/-- The characters `shlex.quote` leaves alone: ASCII letters, digits, and `_@%+=:,.` plus
slash and minus (the class `\w@%+=:,.` with slash and minus, under `re.ASCII`). -/
def shlexSafeChars : List Char :=
  "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_@%+=:,./-".toList

/-- How `shlex.quote` writes a value inside its single quotes: `'` becomes `'"'"'`. -/
def shlexInner : Table := .ofStrings [('\'', "'\"'\"'")]

/-- Python's `shlex.quote`:
```python
if not s: return "''"
if _find_unsafe(s) is None: return s
return "'" + s.replace("'", "'\"'\"'") + "'"
``` -/
def shlexQuote (v : List Char) : List Char :=
  if v = [] then "''".toList
  else if v.all (· ∈ shlexSafeChars) then v
  else '\'' :: (shlexInner.encode v ++ ['\''])

/-- The POSIX idiom for a value inside `'...'`. -/
def sqEscape : Table := .ofStrings [('\'', "'\\''")]

/-- Backslash-escaping for a value inside `"..."`. -/
def dqEscape : Table := .ofStrings [('\\', "\\\\"), ('"', "\\\""), ('$', "\\$"), ('`', "\\`")]

end LangSec.Shell
