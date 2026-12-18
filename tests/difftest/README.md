# Adapters for testing `lake exe difftest`

Small Python adapters, used by `scripts/test-difftest.sh`. Each one reads
`{"input": ...}` lines and answers with the real function's result.

| Adapter | Function | Matches the model? |
|---|---|---|
| `quote_doubling.py` | `s.replace("'", "''")` | yes |
| `quote_doubling_first_only.py` | replaces only the first quote | no |
| `digits_regex.py` | `re.fullmatch(r"[0-9]+", s)` | yes |
| `digits_isdigit.py` | `s.isdigit()` | no: Python counts `١`, `²` and others as digits |
| `shlex_quote.py` | Python's `shlex.quote` (shell) | yes |
| `single_quotes_only.py` | `"'" + s + "'"` (shell) | no |
| `html_escape.py` | Python's `html.escape` (HTML) | yes |
| `html_escape_amp_last.py` | escapes `&` last, so `<` becomes `&amp;lt;` (HTML) | no |
