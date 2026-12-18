/** Builds HTML for a user profile page with the + operator. */
public final class ProfilePage {
  private ProfilePage() {}

  /** The usual five-character escaper. */
  static String escapeHtml(String s) {
    StringBuilder sb = new StringBuilder();
    for (int i = 0; i < s.length(); i++) {
      char c = s.charAt(i);
      switch (c) {
        case '&' -> sb.append("&amp;");
        case '<' -> sb.append("&lt;");
        case '>' -> sb.append("&gt;");
        case '"' -> sb.append("&quot;");
        case '\'' -> sb.append("&#39;");
        default -> sb.append(c);
      }
    }
    return sb.toString();
  }

  /** Escapes only what matters in text; quotes are left alone. */
  static String escapeText(String s) {
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;");
  }

  static String greeting(String name) {
    return "<p class=\"greeting\">Hello, " + escapeHtml(name) + "!</p>";
  }

  static String profileLink(String id, String name) {
    return "<a href=\"/users/" + escapeHtml(id) + "\">" + escapeHtml(name) + "</a>";
  }

  static String bio(String bio) {
    return "<div class=\"bio\">" + bio + "</div>";
  }

  static String status(String status) {
    return "<span title=\"" + escapeText(status) + "\">status</span>";
  }

  static String avatar(String alt) {
    return "<img src=\"/avatar.png\" alt=" + escapeHtml(alt) + ">";
  }

  static String homepage(String url) {
    return "<a rel=\"nofollow\" href=\"" + escapeHtml(url) + "\">homepage</a>";
  }
}
