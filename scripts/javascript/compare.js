// Compares the JavaScript block with acorn: reads the cases of
// `lake exe block-cases --javascript` on stdin (one JSON object per line) and tokenizes each
// text the block accepts with acorn, as a script and as a module.
//
// The block writes a punctuator as one token per character, a number with its sign as one
// token, and comments as tokens. Where acorn also parses the text, the operand of each such
// sign must be exactly the number: `-5 .x` would be `-(5 .x)`.
//
// Exit status 1 if any case differs.
"use strict";
const acorn = require("acorn");
const lines = require("fs").readFileSync(0, "utf8").split("\n").filter(Boolean);

function tokens(text, sourceType) {
  const out = [];
  const comments = [];
  const options = { ecmaVersion: "latest", sourceType, allowHashBang: false,
    onComment: (block, body, start) => comments.push([start, ["comment", ""]]) };
  for (const t of acorn.tokenizer(text, options)) {
    const slice = text.slice(t.start, t.end);
    if (t.type === acorn.tokTypes.num) out.push([t.start, ["num", slice]]);
    else if (t.type === acorn.tokTypes.string) out.push([t.start, ["str", t.value]]);
    else if (t.type === acorn.tokTypes.name || t.type.keyword) out.push([t.start, ["id", slice]]);
    else [...slice].forEach((c, i) => out.push([t.start + i, ["op", c]]));
  }
  return out.concat(comments).sort((a, b) => a[0] - b[0]).map((x) => x[1]);
}

/** The block's tokens with the sign of a number as a token of its own. */
function split(expect) {
  return expect.flatMap(([kind, text]) =>
    kind === "num" && text[0] === "-" ? [["op", "-"], ["num", text.slice(1)]] : [[kind, text]]);
}

/** Every node of a syntax tree. */
function* nodes(n) {
  if (Array.isArray(n)) for (const x of n) yield* nodes(x);
  else if (n && typeof n === "object") {
    if (n.type) yield n;
    for (const k of Object.keys(n)) yield* nodes(n[k]);
  }
}

/** How many numbers in the program have a sign right before them, as the operand of `-`. */
function signedOperands(tree, text) {
  let n = 0;
  for (const x of nodes(tree)) {
    if (x.type === "UnaryExpression" && x.operator === "-" && x.argument.type === "Literal" &&
        typeof x.argument.value === "number" && x.argument.start === x.start + 1) n++;
  }
  return n;
}

const stats = { agree: 0, rejected: 0, parsed: 0, signed: 0 };
let failures = 0;
function fail(text, why) {
  if (++failures <= 20) console.log(`MISMATCH ${JSON.stringify(text)}\n  ${why}`);
}
for (const line of lines) {
  const { text, expect } = JSON.parse(line);
  if (expect === "reject") { stats.rejected++; continue; }
  const want = JSON.stringify(split(expect));
  let same = true;
  for (const sourceType of ["script", "module"]) {
    let got;
    try { got = JSON.stringify(tokens(text, sourceType)); } catch (e) { got = String(e); }
    if (got !== want) { fail(text, `block: ${want}\n  acorn (${sourceType}): ${got}`); same = false; break; }
  }
  if (!same) continue;
  stats.agree++;
  const signed = expect.filter(([kind, t]) => kind === "num" && t[0] === "-").length;
  let tree;
  try { tree = acorn.parse(text, { ecmaVersion: "latest", allowReturnOutsideFunction: true }); } catch { continue; }
  stats.parsed++;
  stats.signed += signed;
  const n = signedOperands(tree, text);
  if (n < signed) fail(text, `${signed} numbers with a sign, ${n} of them an operand of their own`);
}
console.log(`acorn ${acorn.version}: ${stats.agree} texts agree (${stats.parsed} of them programs, ` +
  `with ${stats.signed} signed numbers), ${stats.rejected} rejected by the block`);
if (failures || !stats.agree || !stats.signed) {
  console.log(`javascript: ${failures} mismatches`);
  process.exit(1);
}
console.log("javascript: all cases agree");
