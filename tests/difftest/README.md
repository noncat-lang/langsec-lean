# Adapters for testing `lake exe difftest`

Small Python adapters, used by `scripts/test-difftest.sh`. An encoder or validator
adapter reads `{"input": ...}` lines and answers with the real function's result; a
consumer adapter (`--consumer`) reads `{"text": ...}` lines and answers with the
tokens the real parser finds; a whole-site adapter (`--site`) reads `{"inputs": [...]}`
lines and answers with the text the program builds. Sites made for these tests are in
`NonjectTest/DiffTest.lean`.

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
| `sse_data.py` | one line break for `\r\n`, as in Spring's `SseUtils` | yes, with `Guard.replace`; not a table alone, which writes one per character |
| `word_regex.py` | `re.fullmatch(r"[\w\-_()]+", s)` | the model accepts more: only with `--superset` |
| `site_extract.py` | a MySQL query with a checked name and a string (whole site) | yes, with `--superset`; not the model with a part of the query |
| `site_search_link.py` | a link with a nested URL (whole site) | yes; not with `swapped`, which writes the values in the other order |
| `drop_controls.py` | escapes `"` and `\`, drops control characters | yes; not with `keep-tab` |
| `content_disposition_reader.py` | a strict reader of `Content-Disposition` values (consumer) | yes |
| `sse_reader.py` | server-sent events by the HTML standard's algorithm (consumer) | yes |
| `csv_log.py` | a CSV record as a log line, fields without line breaks (whole site) | yes |
