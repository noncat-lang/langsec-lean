// For scripts/test-blocks.py: reads one JSON request per line and answers one JSON
// line each:
//   {"url": text}                 -> {"ok": true, "protocol": ..., "host": ...} for
//                                    new URL(text, "https://base.example/dir/page"),
//                                    or {"ok": false} if the parser rejects it
//   {"encodeURIComponent": value} -> {"s": encodeURIComponent(value)}
//   {"encodeURI": value}          -> {"s": encodeURI(value)}
const lines = require("fs").readFileSync(0, "utf8").split("\n").filter((l) => l.length > 0);
const out = [];
for (const line of lines) {
  const req = JSON.parse(line);
  if ("url" in req) {
    try {
      const u = new URL(req.url, "https://base.example/dir/page");
      out.push(JSON.stringify({ ok: true, protocol: u.protocol, host: u.host }));
    } catch (e) {
      out.push(JSON.stringify({ ok: false }));
    }
  } else if ("encodeURIComponent" in req) {
    out.push(JSON.stringify({ s: encodeURIComponent(req.encodeURIComponent) }));
  } else {
    out.push(JSON.stringify({ s: encodeURI(req.encodeURI) }));
  }
}
process.stdout.write(out.join("\n") + "\n");
