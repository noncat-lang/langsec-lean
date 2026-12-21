# Adapters for testing `lake exe difftest`

Small Python adapters, used by `scripts/test-difftest.sh`. An encoder or validator
adapter reads `{"input": ...}` lines and answers with the real function's result; a
consumer adapter (`--consumer`) reads `{"text": ...}` lines and answers with the
tokens the real parser finds.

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
| `csv_field.py` | one field of Python's `csv.writer` (CSV) | yes |
| `csv_field_no_doubling.py` | quotes the field but does not double `"` (CSV) | no |
| `vls_reader.py` | a strict reader of vls documents (consumer) | yes |
| `vls_reader_no_hex.py` | the same, but leaves `\xHH` undecoded (consumer) | no |
| `py_csv_reader.py` | Python's `csv.reader` (consumer) | yes |
