/**
 * Adapter for `lake exe difftest`: calls one function of app.ts per input line.
 *
 * usage: node --experimental-strip-types adapter.ts escapeSqlString | escapeMysqlString | isValidId
 */
import { createInterface } from "node:readline";
import { escapeMysqlString, escapeSqlString, isValidId } from "./app.ts";

const fn = process.argv[2];

for await (const line of createInterface({ input: process.stdin })) {
  const value: string = JSON.parse(line).input;
  let answer: object;
  if (fn === "escapeSqlString") answer = { output: escapeSqlString(value) };
  else if (fn === "escapeMysqlString") answer = { output: escapeMysqlString(value) };
  else if (fn === "isValidId") answer = { accept: isValidId(value) };
  else throw new Error(`unknown function: ${fn}`);
  process.stdout.write(JSON.stringify(answer) + "\n");
}
