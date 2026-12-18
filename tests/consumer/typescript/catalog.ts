/** The program under test: a catalog module that builds MySQL queries. */

/** Escape a value for a single-quoted MySQL string literal. */
export function escapeString(s: string): string {
  return s.replace(/\\/g, "\\\\").replace(/'/g, "\\'");
}

/** A page size: 1 to 999, without leading zeros. */
export function isPageSize(s: string): boolean {
  return /^[1-9][0-9]{0,2}$/.test(s);
}

export function findByAuthor(author: string): string {
  return "SELECT * FROM books WHERE author = '" + escapeString(author) + "'";
}

export function listBooks(size: string): string {
  if (!isPageSize(size)) throw new Error("invalid page size");
  return "SELECT * FROM books ORDER BY title LIMIT " + size;
}

export function searchByTitle(term: string): string {
  return "SELECT * FROM books WHERE title LIKE '%" + escapeString(term) + "%'";
}

export function sortBooks(column: string): string {
  return "SELECT * FROM books ORDER BY " + escapeString(column);
}
