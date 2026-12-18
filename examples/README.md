# Demos

Three small data-access modules, in Python, Java and TypeScript, that build SQL
queries from strings, and their Lean models in `lean/Demo/`. Together they show
every outcome: proved, counterexample, and a model the differential test proves
wrong.

| Site | Python | Java | TypeScript |
|---|---|---|---|
| name, PostgreSQL, quote doubling | PROVED | PROVED | PROVED |
| name, MySQL, quote doubling | COUNTEREXAMPLE `x\' OR 1=1 -- ` | COUNTEREXAMPLE | COUNTEREXAMPLE |
| email, MySQL, backslash escaping | | | PROVED |
| order id, no check | COUNTEREXAMPLE `1 OR 1=1` | COUNTEREXAMPLE | COUNTEREXAMPLE |
| order id, checked | PROVED, **but the model is wrong** | PROVED | PROVED |

The last row is the reason for the differential test. All three modules check
the id with something that looks like "digits only":

- Java `s.matches("[0-9]+")` and TypeScript `/^[0-9]+$/.test(s)` really accept
  only ASCII digits, and the differential test confirms the `digits` model.
- Python `re.match(r"^\d+$", s)` also accepts `١٢٣` (`\d` matches any Unicode
  digit) and `1\n` (`$` matches before a trailing newline). The differential test
  reports both. The proof is about the model, so the Python site is not proved
  until the code is fixed, for example with `re.fullmatch(r"[0-9]+", s)`.

## Run it

```sh
lake build Demo
lake exe check Demo.Python            # likewise Demo.Java, Demo.TypeScript

lake exe difftest Demo Demo.Python.findUserByName 0 -- python3 examples/python/adapter.py escape_sql_string
lake exe difftest Demo Demo.Python.findOrderChecked 0 -- python3 examples/python/adapter.py is_valid_id

javac -d /tmp/demo-java examples/java/App.java examples/java/Adapter.java
lake exe difftest Demo Demo.Java.findOrderChecked 0 -- java -cp /tmp/demo-java Adapter isValidId

lake exe difftest Demo Demo.TypeScript.findUserByEmailMysql 0 -- node --experimental-strip-types examples/typescript/adapter.ts escapeMysqlString
```

`scripts/test-demos.sh` runs all of these and checks the expected outcomes. The
TypeScript adapter needs Node.js 22.6 or later.
