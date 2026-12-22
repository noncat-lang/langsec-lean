import NonjectTest.Reference.ShellBlock
import NonjectTest.Reference.SqlBlock
import NonjectTest.Reference.HtmlBlock

/-!
# `lake exe reference-compare`

```
lake exe reference-compare [--count N]
```

Runs the building blocks of SQL, the shell and HTML next to their reference oracles
(the version 1 models) on many texts: all strings up to length 3 over the special
characters, the blocks' probe texts, and `N` random texts each (default 3000). Exit
code 1 if they differ anywhere the blocks' documentation does not allow.
-/

open NonjectTest.Reference

def report (name : String) (ds : List Diff) : IO Bool := do
  if ds.isEmpty then
    IO.println s!"{name}: agrees with the reference oracle"
    return true
  IO.println s!"{name}: {ds.length} differences, for example:"
  for d in ds.take 10 do
    IO.println s!"  text   {repr d.text}\n  block  {d.block}\n  oracle {d.oracle}"
  return false

def main (args : List String) : IO UInt32 := do
  let count := match args with
    | ["--count", n] => n.toNat!
    | _ => 3000
  let ok1 ← report "sh -c" (ShellBlock.diffs 3 count)
  let ok2 ← report "SQL (PostgreSQL, MySQL)" (SqlBlock.diffs 3 count)
  let ok3 ← report "HTML" (HtmlBlock.diffs 3 count)
  IO.println s!"texts both accept: sh {ShellBlock.acceptedCount 3 count}, HTML {HtmlBlock.acceptedCount 3 count}"
  return if ok1 && ok2 && ok3 then 0 else 1
