/** Adapter for `lake exe difftest`: usage: node --experimental-strip-types adapter.ts escapeString | isPageSize */
import { createInterface } from "node:readline";
import { escapeString, isPageSize } from "./catalog.ts";

const fn = process.argv[2];

for await (const line of createInterface({ input: process.stdin })) {
  const value: string = JSON.parse(line).input;
  let answer: object;
  if (fn === "escapeString") answer = { output: escapeString(value) };
  else if (fn === "isPageSize") answer = { accept: isPageSize(value) };
  else throw new Error(`unknown function: ${fn}`);
  process.stdout.write(JSON.stringify(answer) + "\n");
}
