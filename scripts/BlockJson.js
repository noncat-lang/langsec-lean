// For scripts/test-blocks.py: reads one JSON-encoded string per line and answers
// {"ok": true, "v": <JSON.stringify(JSON.parse(text))>} or {"ok": false} for a text,
// or {"s": <JSON.stringify(value)>} for a line {"stringify": value}.
const lines = require("fs").readFileSync(0, "utf8").split("\n").filter((l) => l.length > 0);
const out = [];
for (const line of lines) {
  const req = JSON.parse(line);
  if (typeof req === "string") {
    try {
      out.push(JSON.stringify({ ok: true, v: JSON.stringify(JSON.parse(req)) }));
    } catch (e) {
      out.push(JSON.stringify({ ok: false }));
    }
  } else {
    out.push(JSON.stringify({ s: JSON.stringify(req.stringify) }));
  }
}
process.stdout.write(out.join("\n") + "\n");
