/**
 * A small data-access module that builds SQL queries from strings.
 *
 * Each function returns the SQL text it would send to the database. The Lean model
 * of these queries is examples/lean/Demo/TypeScript.lean.
 */

/** Escape a value for a single-quoted SQL string literal by doubling quotes. */
export function escapeSqlString(s: string): string {
  return s.replaceAll("'", "''");
}

/** Escape a value for a single-quoted MySQL string literal with backslashes. */
export function escapeMysqlString(s: string): string {
  return s.replace(/[\\']/g, "\\$&");
}

/** Check that an id is a number. */
export function isValidId(s: string): boolean {
  return /^[0-9]+$/.test(s);
}

/** PostgreSQL: quote doubling is a complete escaper there. */
export function findUserByName(name: string): string {
  return "SELECT id, name FROM users WHERE name = '" + escapeSqlString(name) + "'";
}

/** MySQL: the same escaper, but MySQL also treats the backslash as an escape. */
export function findUserByNameMysql(name: string): string {
  return "SELECT id, name FROM users WHERE name = '" + escapeSqlString(name) + "'";
}

/** MySQL: an escaper that also escapes the backslash. */
export function findUserByEmailMysql(email: string): string {
  return "SELECT id, name FROM users WHERE email = '" + escapeMysqlString(email) + "'";
}

/** PostgreSQL: the id is inserted without any check. */
export function findOrder(orderId: string): string {
  return "SELECT * FROM orders WHERE id = " + orderId;
}

/** PostgreSQL: the id is checked first. */
export function findOrderChecked(orderId: string): string {
  if (!isValidId(orderId)) {
    throw new Error("invalid id");
  }
  return "SELECT * FROM orders WHERE id = " + orderId;
}
