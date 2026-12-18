/**
 * A small data-access class that builds SQL queries from strings.
 *
 * <p>Each method returns the SQL text it would send to the database. The Lean model of
 * these queries is examples/lean/Demo/Java.lean.
 */
public final class App {
  private App() {}

  /** Escape a value for a single-quoted SQL string literal by doubling quotes. */
  public static String escapeSqlString(String s) {
    return s.replace("'", "''");
  }

  /** Check that an id is a number. */
  public static boolean isValidId(String s) {
    return s.matches("[0-9]+");
  }

  /** PostgreSQL: quote doubling is a complete escaper there. */
  public static String findUserByName(String name) {
    return "SELECT id, name FROM users WHERE name = '" + escapeSqlString(name) + "'";
  }

  /** MySQL: the same escaper, but MySQL also treats the backslash as an escape. */
  public static String findUserByNameMysql(String name) {
    return "SELECT id, name FROM users WHERE name = '" + escapeSqlString(name) + "'";
  }

  /** PostgreSQL: the id is inserted without any check. */
  public static String findOrder(String orderId) {
    return "SELECT * FROM orders WHERE id = " + orderId;
  }

  /** PostgreSQL: the id is checked first. */
  public static String findOrderChecked(String orderId) {
    if (!isValidId(orderId)) {
      throw new IllegalArgumentException("invalid id");
    }
    return "SELECT * FROM orders WHERE id = " + orderId;
  }
}
