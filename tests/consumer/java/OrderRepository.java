/** The program under test: a data-access class that builds MySQL queries. */
public final class OrderRepository {
  private OrderRepository() {}

  /** Escape a value for a quoted MySQL string literal, like mysql_real_escape_string. */
  public static String escapeMysql(String s) {
    StringBuilder sb = new StringBuilder();
    for (int i = 0; i < s.length(); i++) {
      char c = s.charAt(i);
      switch (c) {
        case '\0' -> sb.append("\\0");
        case '\n' -> sb.append("\\n");
        case '\r' -> sb.append("\\r");
        case '\\' -> sb.append("\\\\");
        case '\'' -> sb.append("\\'");
        case '"' -> sb.append("\\\"");
        case '\u001a' -> sb.append("\\Z");
        default -> sb.append(c);
      }
    }
    return sb.toString();
  }

  /** An order id: one to nine ASCII digits. */
  public static boolean isOrderId(String s) {
    return !s.isEmpty() && s.length() <= 9 && s.chars().allMatch(c -> c >= '0' && c <= '9');
  }

  public static String findByCustomer(String customer) {
    return "SELECT * FROM orders WHERE customer = '" + escapeMysql(customer) + "'";
  }

  public static String findById(String id) {
    if (!isOrderId(id)) {
      throw new IllegalArgumentException("invalid id");
    }
    return "SELECT * FROM orders WHERE id = " + id;
  }

  public static String findByStatus(String status) {
    return "SELECT * FROM orders WHERE status = \"" + status + "\"";
  }
}
