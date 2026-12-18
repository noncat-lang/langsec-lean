# Handoff: LangSec-Ideen und lib-security-property

*Übergabe an einen anderen Agenten · Stand 18.12.2026 · Auftraggeber: Lars (GitHub `fritzClaw`)*

## 0. Wie du dieses Dokument benutzt

- Dieses Dokument fasst Lars' LangSec-Ideen zusammen und vor allem die Konzepte von `lib-security-property`. Es ist eine Landkarte, keine Quelle der Wahrheit.
- **Maßgeblich sind die Repos.** Lies vor jeder Arbeit:
  1. `fritzClaw/vericoding-kata`: `README.md`, `CLAUDE.md`, `intents/lib-security-property.md`, `lib-security-property/README.md`
  2. `fritzClaw/vericoding-lib-security-property-usage`: `README.md`, `.claude/agents/spec-auditor.md`
- Beide Repos sind öffentlich. Stand beim Schreiben: `vericoding-kata` auf `a194fc9` (11.12.2026). Das Usage-Repo vendort die Bibliothek von Upstream-Commit `6157979`.
- Abschnitt 3 und Teile von Abschnitt 8 stützen sich nicht auf die Repos, sondern auf Lars' Aussagen aus früheren Gesprächen. Sie sind als **[Lars, mündlich]** markiert. Vor einer Festlegung mit ihm abklären.

## 1. Die Kernidee in fünf Sätzen

1. Injection ist im Kern ein Sprachproblem (LangSec): Ein **Daten-Token** des Ausgabeformats erzeugt ein **Kontroll-Token**, zum Beispiel ein Dateiname, der einen `NAME:`-Header oder einen Zeilenumbruch fälscht.
2. Als Korrektheitskriterium dient der Unparser-Begriff von Hermerschmidt, Kugelmann und Rumpe (IEEE SPW 2015): **für jeden AST x gilt `parse(unparse(x)) = x`**. Aus diesem Round Trip folgen Injektivität und damit Injection-Freiheit.
3. Diese Eigenschaft wird nicht pro Anwendung getestet oder gepatcht. Sie wird **einmal generisch bewiesen** (Verus/Rust), und zwar für *jede* Escape-Tabelle, die fünf prüfbare Bedingungen (C0–C4) erfüllt.
4. Eine Anwendung erbt die Garantie, indem sie beweist, dass ihre Ausgabe *gleich* dem Unparser der Bibliothek ist. Entweder ruft sie ihn direkt auf, oder sie beweist ein Link-Theorem.
5. Organisatorisch: Verifizierte Safe-Coding-Bibliotheken werden über ein Paved-Road-Team ausgerollt. Das folgt dem Leitsatz „Architektur statt Patch“ **[Lars, mündlich]**.

## 2. Das Grundprinzip des Vericoding-Workflows

> **Der Agent kann nie ändern, was er beweist.** Specs entstehen aus einem vom Menschen gegrillten Intent, werden vom Menschen freigegeben und per Hash gesperrt. Jedes Escape Hatch, das den Verifier vertrauen statt prüfen lässt, wird abgelehnt.

Pipeline (Details: `vericoding-kata/README.md`):

| Stufe | Artefakt | Schreibt | Gibt frei |
|---|---|---|---|
| 1. Intent | `intents/NNNN-*.md`: Decisions-Tabelle, Beispiele mit **richtiger und plausibel falscher** Antwort, Properties, „Not verified“, Open questions (muss leer sein) | Mensch + Agent (grill-me / `grill-intent`) | Mensch |
| 2. Spec | alles in `katas/NNNN-*/` **außerhalb** der `// <vc-*>`-Regionen: spec fns, Verträge, Spec-Tests | Agent (`spec-from-intent`), dann Prüfung durch `spec-auditor` | Mensch, danach `tools/vc.py lock` (SHA-256 in `specs.lock.json`) |
| 3. Vericode | `// <vc-helpers>`, `// <vc-code>` | Agent (`vericode`) | Verus mit `--no-cheating` in der CI |
| 3b. Shell | `// <vc-shell>` in `src/main.rs`: nicht verifizierter I/O-Kleber ohne Logik | Agent | menschliches Review |

Gate (`scripts/verify.sh`, lokal = CI): `vc.py check` (Hashes, Escape-Hatch-Scan: `assume`, `admit`, `external*`, `assume_specification`, `axiom`, `unsafe`, `cfg`-Tricks …), Verus `--no-cheating`, `cargo test`. Die einzige erlaubte `assume`-Form ist der Pending-Stub `assume(false); unreached()`.

Regeln, die auch für dich gelten (aus `CLAUDE.md`):
- Nie zwei Stufen in einem Schritt. Nie eine Spec sperren, die der Mensch nicht freigegeben hat. `specs.lock.json` nie von Hand ändern.
- **Ein fehlschlagender Beweis ist Information, kein Hindernis.** Wenn die Spec falsch aussieht: stoppen, Gegenbeispiel melden, nicht umgehen.

## 3. Lars' übergeordnete LangSec-Thesen [Lars, mündlich]

Die Details dazu liegen nicht in den Repos. Bei Bedarf Lars nach den Originaldokumenten fragen.

- **„Architektur statt Patch“**: Sicherheit durch Konstruktion und nicht durch nachträgliches Finden und Fixen. Wiederkehrendes Motiv: der **fehlende Feedback-Loop** in AppSec-Organisationen.
- **LangSec gegen Prompt Injection** in LLM- und agentischen Systemen: Es gibt dazu eine formale PDF-Ausarbeitung und ein deutsches Markdown-Dokument von Lars. *Nicht Teil dieses Handoffs.*
- **Safe Coding (Christoph Kern, Google)** verglichen mit den OWASP Proactive Controls. Die Analyse existiert. Die Grundidee: Unsichere Konstrukte werden über die API unausdrückbar gemacht, statt dass man Entwickler schult.
- **Paved Road Team**: Bekommt verifizierte Safe-Coding-Libraries (Vericoding, Einführung nach Googles Safe-Coding-Muster). Es arbeitet die Injection-*Zielsprachen* nacheinander ab, **priorisiert nach der Anzahl gefundener Schwachstellen je Sprache**. Scope ist nur AppSec.
- **Truss** (`github.com/finiteloop/truss`): Lars prüft, ob die Idee sich dort einbauen lässt. Ein Versuch in einer anderen Session (der Trennzeichen-Beweis) hat nicht funktioniert. Lars will einen **Feature Request an Truss** schreiben, der vor allem herausstellt, *was noch nicht geht*. Siehe dazu Abschnitt 7.
- Lars sucht **Open-Source-Software mit vielen Injection-Problemen**, um den Ansatz praktisch zu erproben.
- Vortrag beim **OWASP Chapter Cologne** (Einführung, Fokus AI Vericoding).

## 4. lib-security-property: das Modell

Crate `security_property` 0.1.0, Ordner `vericoding-kata/lib-security-property/`, Status: **locked + implemented**.

### 4.1 Zwei Sicherheitseigenschaften

1. **Record Safety**: Ein Datenwert kann keinen Record-Delimiter hinzufügen oder entfernen. Die Anzahl der Delimiter ist genau die Anzahl der Records. Deshalb zählt `vls DIR | vwc -l` exakt, auch bei einem Dateinamen mit Newline.
2. **Structure Safety (keine Injection)**: Ein Datenwert kann keine Dokumentstruktur fälschen, also keinen `NAME:`-Header und keinen Gruppentrenner. Formal heißt das `parse(unparse(x)) = x`.

### 4.2 Codec = Parameter des Formats (`trait Codec`)

| Element | Bedeutung | `BackslashEscape` (= vls) |
|---|---|---|
| `code(b) -> Seq<u8>` | Escape-Tabelle: Wie wird Datenbyte `b` geschrieben? | `\`→`\\`, LF→`\n`, TAB→`\t`, `:`→`\:`, druckbares ASCII literal, sonst `\xHH` (klein) |
| `delim()` | Record-Delimiter | LF |
| `marker()` | Header-Marker am Zeilenende | `:` |
| `lemma_codec_ok()` | weist C0–C4 nach | — |

Dazu Exec-Gegenstücke: `push_code`, `delim_exec`, `marker_exec`.

### 4.3 Zwei Dokumentformen

- **Records**: `encode(r1) DELIM encode(r2) DELIM …` (`unparse_records`)
- **Grouped Documents** (`unparse_document`): Gruppen, getrennt durch eine Leerzeile. Jede Gruppe hat einen optionalen Header `encode(name) MARKER` und danach eine Zeile pro Name. AST: `Seq<GroupS { header: Option<bytes>, names: Seq<bytes> }>`. **Wohlgeformt** (`wf_document`) heißt: Alle Namen sind nicht leer, nur die erste Gruppe darf ohne Header sein, und eine Gruppe ohne Header ist nicht leer.

### 4.4 Die fünf Bedingungen (`codec_ok`)

| | Bedingung | schließt aus |
|---|---|---|
| C0 | `delim != marker` | Marker, der zugleich Zeilenende ist |
| C1 | jedes `code(b)` ist nicht leer | verschwindende Daten und falsche Trenner |
| C2 | kein `code(b)` enthält `delim` | **Daten, die einen Record spalten** (das `ls \| wc -l`-Problem) |
| C3 | präfixfrei: kein Code ist Präfix eines anderen | mehrdeutiges Decoding (impliziert Injektivität der Tabelle) |
| C4 | kein `code(b)` beginnt mit `marker` | **Daten, die einen Header fälschen** (vls-Bug B1) |

### 4.5 Escape-Family: Tabellen im C-Stil ohne eigenen Beweis (`trait EscapeFamily`)

Eine Family besteht aus einem Escape-Byte `esc`, einer Menge literaler Bytes, optionalen Kurz-Escapes `[esc, s]` und `[esc, 'x', hex, hex]` für alle übrigen Bytes. Der Nutzer weist nur die Fakten pro Byte nach:
- **F1**: Ein Literal ist nie `esc`, `delim` oder `marker`.
- **F2**: Die Kurz-Buchstaben sind verschieden (gezeigt per Umkehrfunktion `short_inv`), nie `x` und nie `delim`.
- **F3**: `esc`, `x` und die Hex-Ziffern sind nie `delim`; außerdem `delim != marker` und `esc != marker`.

`theorem_family_codec_ok` beweist einmalig F1–F3 ⇒ C0–C4. Es gibt eine generische Exec-Funktion `family_push_code`. `BackslashEscape` wird als fertige Instanz mitgeliefert. Das Template `templates/codec-escape-family.md` wurde an einem NUL-delimitierten, `=`-markierten, `%`-escapten Codec als eigenes Crate verifiziert.

### 4.6 Was bewiesen ist (für jedes `C: Codec`)

| Theorem | Aussage |
|---|---|
| T1 `theorem_record_count` | `count_byte(unparse_records::<C>(rs), C::delim()) == rs.len()` |
| T2 `theorem_records_injective` | `unparse_records(x) == unparse_records(y) ⇒ x == y` |
| T3 `theorem_document_injective` | dasselbe für wohlgeformte Dokumente |
| T4 `theorem_count_concat` | Zählen in Chunks ändert die Summe nicht |
| `theorem_family_codec_ok` | F1–F3 ⇒ C0–C4 |

Verifizierter Exec-Code, generisch über `C`: `encode_into`, `unparse_records_exec`, `count_delims` (u64 mit Prüfung: `None` bei Overflow, nie eine falsche Zahl), `decode_records` und `decode_document`, beide **strikt**. Strikt heißt: `Some(d)` genau dann, wenn die Eingabe der Unparse eines (wohlgeformten) Werts ist, und `d` ist dann eindeutig. Nicht-kanonische Eingaben werden abgelehnt (`\q`, `\x41`, fehlender letzter Delimiter). Außerdem `unparse_document_exec` und `family_push_code`.

### 4.7 Getroffene Entscheidungen, die man nicht neu verhandeln sollte

- **D6**: Die Bedingungen werden **per SMT-Fallunterscheidung** nachgewiesen, **nie** durch Aufzählen aller 256 Bytes mit `compute_only`. Das dauert im Verus-Interpreter über 10 Minuten oder läuft in einen Timeout, per SMT sind es Sekunden.
- **D12**: Der Decoder findet jedes Token, indem er alle 256 Codes prüft. Das ist einfach zu beweisen, die **Performance ist nicht verifiziert**.
- **D9**: Verteilung entweder per Vendoring (Standard) oder als Git-Abhängigkeit. **Gleicher Verus-/vstd-Pin ist Pflicht** (`vstd = "=0.0.0-2026-10-18-0147"`, Verus `0.2026.10.18.7d82994`), sonst linkt es nicht.
- Prüfen mit `cargo verus verify --fwd-verus-args-to roots -- --no-cheating`. Ohne `roots` greift `--no-cheating` auch für `vstd`, und das scheitert.
- Ghost-Items fremder Crates nicht per `use` importieren, sondern über volle Pfade oder `#[cfg(verus_only)]`.

### 4.8 Vertrauensbasis (was nicht bewiesen ist)

Verus, `vstd`, Z3; die Shell, die die Bytes tatsächlich schreibt (nur „Zeile plus Delimiter“, wird reviewt); dass die Anwendung die Funktionen tatsächlich *benutzt* oder die Gleichheit beweist; die Geschwindigkeit des Decoders.

### 4.9 Nicht abgedeckt (stoppen und den Menschen grillen, nicht die Bibliothek dehnen)

Verschachtelte Strukturen, Quoting mit balancierten Delimitern, Marker aus mehreren Bytes, alles jenseits von „Records“ und „Grouped Documents“. **SQL, HTML, Shell-Kommandos usw. sind heute nicht abgedeckt.**

## 5. Woher die Bibliothek kommt: der Beweis hat einen echten Bug gefunden

Quelle: `katas/0002-ls/vls-injection.md`.

- Kata 0002 `vls` (ein `ls`) und Kata 0003 (`vwc`, exakte Zählung). Beim Versuch, den Round Trip für vls zu beweisen, fiel **Bug B1** auf: `:` wurde nicht escaped. Eine Datei namens `a:` druckte sich genau wie der Header eines Verzeichnisses `a`. Zwei verschiedene Verzeichnisbäume ergaben byte-identische Ausgabe, der Unparser war also nicht injektiv.
- Gefunden wurde er so: AST aufschreiben und **vor dem Beweisen nach einem Gegenbeispiel zur Injektivität suchen**.
- Fix: `:` → `\:` (PR #4). Danach bewiesen: `theorem_unparse_injective`, `theorem_vls_unparses` und ein strikter `decode`.
- B3 (leerer Dateiname als falscher Trenner) ist latent, über die Shell nicht erreichbar und **bewusst offen**, explizit durch eine Vorbedingung ausgeschlossen.
- **Kata 0004** beweist, dass die Tabelle von vls ein gültiger Codec ist und dass die Ausgabe von vls *der* Unparser der Bibliothek *ist*. Das ist das Vorbild für Link-Theoreme.
- In den Specs prüfbar verankert: Die Tabelle von vls vor dem Fix verletzt C4 (Zeugen-Byte `:`). Damit fängt der Bedingungskatalog genau den realen Bug.

## 6. Anwendung in einem Projekt

Referenz-Setup: `vericoding-lib-security-property-usage` (eine Vorlage für Anwendungen, enthält noch **keine eigenen Katas**).

1. **Intent**: Wenn eine Komponente untrusted Daten zeilenbasiert ausgibt oder parst, `templates/intent-rows.md` einfügen. Festlegen: was Daten und was Struktur ist, Codec, Records oder Dokument, Decoding nötig ja oder nein. **Jedes Beispiel braucht einen Reject-Fall**: Delimiter in den Daten, Marker am Datenende, Escape-Byte in den Daten, nicht-kanonische Decoder-Eingabe, Tabelle ohne Marker-Regel.
2. **Spec**: Die Ausgabe muss *beweisbar gleich* `unparse_records::<C>` / `unparse_document::<C>` sein. Variante A: Die Bibliothek wird aufgerufen, der Vertrag liefert die Gleichheit. Variante B: Es gibt eine eigene Spec plus Link-Theorem (`templates/spec-link-theorems.md`, Kata 0004). Tabelle, Delimiter und Marker sind gefrorene Spec.
3. **Vericode**: T1–T3, `count_delims` und `decode_*` benutzen, **nie neu implementieren**.
4. **Bedingungen nie abschwächen**, um einen Beweis durchzubringen. Eine verletzte Bedingung ist eine echte Mehrdeutigkeit: Byte melden, Tabelle reparieren.
5. Der `spec-auditor` (Agent, nur lesend, adversarial) prüft in Check 7 genau das. Selbst geschriebenes Escaping, Zählen oder Parsen statt der Bibliothek zählt als Finding.
6. Vendoring: `vendored.toml` und `scripts/vendor-sync.sh check|update`; CI-Job „vendored libraries match upstream“. Die Bibliothek durchläuft dort dasselbe Gate.

## 7. Portierungen und die Frage nach der Zielsprache

- **Survey** (`docs/agent-languages-parser-roundtrip-survey.md`, Desk-Research, 10.12.2026, etwa 135 Kandidaten): **Keine agent-first Sprache** hat diesen Round Trip publiziert. Acht scheinen T3 per Induktion ausdrücken zu können, vier nur relational über flache Buffer (wie Truss). Thermite und Vera können T3 heute nicht ausdrücken; Thermite übersetzt nach Verus, also ist der bestehende Verus-Beweis dort der praktische Weg.
- **Ports in Quod, Bend 2, Muro** (`docs/agent-languages-parser-roundtrip-results.md`): Alle beweisen T1–T4 und bestehen ihre eigenen Gates. Alle drei verwenden denselben **zertifizierenden Decoder**: an Delimitern splitten, Code für Code lesen, neu aufbauen und das Ergebnis nur behalten, wenn es erneut geparst genau die Eingabe ergibt. Daraus folgt Striktheit fast gratis. Agentenzeit: Bend ≈ 37 min, Muro ≈ 60 min, Quod ≈ 89 min. Lehre: **Schnelles, deterministisches Feedback schlägt Automatisierung.** **Achtung: Die Intents und Specs der Ports sind unapprovte Entwürfe.** Bends Ergebnis ist nicht durch Lean (`--verdict`) bestätigt.
- **Truss** (`intents/lib-truss-security-property.md` und `intents/0005-truss-ls.md`, beide Status `grilled`, **keine Implementierung im Repo**): Truss-Model-Functions können nur Ganzzahlen zurückgeben, und Quantoren laufen nur über beschränkte Indizes. Deshalb ist der Round Trip relational formuliert (D5): Prädikat `unparses_*` + strikter Decoder + Injektivitätslemma + Rejection-Prädikat auf Byte-Ebene für den `None`-Fall. D14 sagt: Wenn Truss etwas davon nicht ausdrücken oder beweisen kann, **stoppen und ein Minimalbeispiel melden**, nicht stillschweigend auf eine konkrete Tabelle verengen. Laut Lars ist der Trennzeichen-Beweis in Truss gescheitert **[Lars, mündlich]**. Diese Einschränkungen sind der Stoff für den geplanten Feature Request.

## 8. Offene Fäden

Status laut Lars und den Repos. Was als „Vorschlag“ markiert ist, stammt aus der Recherche vom 18.12.2026 und ist **nicht entschieden**.

1. **Feature Request an Truss** **[Lars, mündlich]**: herausarbeiten, was fehlt (Model Functions mit `Seq`-Rückgabe, Quantoren über ASTs, Beweis des Trennzeichen-Falls). Die Fakten stehen in Abschnitt 7 und im Truss-Intent.
2. **OSS mit vielen Injection-Problemen finden**, um den Ansatz zu erproben **[Lars, mündlich]**.
3. **Weitere Injection-Ziele** (SQL, HTML/XSS, Shell, Pfade). Die Bibliothek deckt heute nur zeilenbasierte Records und Dokumente ab. *Vorschlag, um das Feld zu sondieren:*
   - **SeQLean** (Gadgil, Gupta, Nair; arXiv 2611.33181): ein Lean-Modell von SQL mit einem bewiesenen Lemma, dass Escaping von Quotes die Eingabe in einem einzigen String-Literal hält. Es behandelt numerische Slots getrennt, denn dort bewirkt Escaping nichts. Proof of Concept; Repo und Paketname noch nicht geprüft.
   - **LeanTEA** (Verilean, v0.1): Lean-Web-Framework mit `SafeQuery`, `SafeAttr`, `SafePath`, `SafeCmd`. Die Sicherheit kommt **über Typen und Kapselung, nicht über Beweise**. Eine Vorlage für die API-Seite (Safe Coding), nicht für Vericoding.
   - **Anneal (Google)** / **Aeneas**: Lean-Specs in Rust-Doc-Comments, Pipeline Charon → Aeneas → Lean. Eine mögliche Lean-Route für Rust-Code neben Verus.
   - **CSLib** (Lean Computer Science Library): allgemeine Basis, enthält noch keine Security-Properties.
4. **Specs der Ports approven** (Quod/Bend/Muro), bevor man sich auf sie beruft.
5. **Paved-Road-Rollout**: Reihenfolge der Zielsprachen nach Anzahl der Schwachstellen je Sprache **[Lars, mündlich]**. Daten dafür liegen nicht in den Repos.
6. **OWASP-Cologne-Vortrag** **[Lars, mündlich]**. Für die Pro/Contra-Einordnung des Vericoding für Anwendungssoftware (Recherche vom 18.12.2026):
   - Pro: Bertrand Meyer, *AI for software engineering: from probable to provable* (CACM, „vibe-contracting“); Martin Kleppmann, *Prediction: AI will make formal verification go mainstream* (Dez. 2025).
   - Contra: Hillel Wayne, *LLMs are bad at vibing specifications* (März 2026): LLM-Specs sind oft tautologisch.
   - Lars' Antwort darauf: Die Spec ist eine kleine, vom Menschen geprüfte, wiederverwendbare Property-Bibliothek. Sie wird nicht pro Projekt neu von einem LLM geschrieben.

## 9. Nicht in diesem Handoff

- Inhalt von Lars' LangSec/Prompt-Injection-Paper (PDF und deutsches Markdown): bei ihm anfordern.
- Die Vergleiche Safe Coding vs. OWASP Proactive Controls sowie Google „New SDLC with Vibe Coding“ vs. OWASP DSOMM: existieren, liegen aber nicht vor.
- Der Code von `lib-security-property/src/lib.rs` (≈ 92 KB). Für Details die Signaturen dort lesen.

## 10. Erste Schritte für dich

```sh
git clone https://github.com/fritzClaw/vericoding-kata
cd vericoding-kata
scripts/install-verus.sh && eval "$(scripts/install-verus.sh --print-env)"
python3 tools/vc.py status     # erwartet: 0001–0004 + lib-security-property: locked, implemented
scripts/verify.sh              # das Gate
```

Danach Lars fragen, an welchem offenen Faden aus Abschnitt 8 du arbeiten sollst. Vorher in keinem Repo etwas ändern.
