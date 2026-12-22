package example;

import java.io.BufferedReader;
import java.io.InputStreamReader;
import java.io.PrintStream;
import java.nio.charset.StandardCharsets;
import java.util.Set;
import org.springframework.web.util.HtmlUtils;
import org.springframework.web.util.UriUtils;

/**
 * Adapter for {@code lake exe difftest}: reads {"input": ...} lines and answers with
 * {"output": ...} from HtmlUtils.htmlEscape(s) (FUNCTION htmlEscape) or
 * HtmlUtils.htmlEscape(s, "UTF-8") (FUNCTION htmlEscapeUtf8) or
 * UriUtils.encodePathSegment(s, UTF_8) (FUNCTION encodePathSegment). For whole
 * sites, with {@code difftest --site}: ShopController's attachment(s), script(s) and event(s)
 * (FUNCTION attachment, script, event); reads {"inputs": [...]} lines with one value and
 * answers with {"text": ...}.
 */
public final class Adapter {
  private Adapter() {}

  public static void main(String[] args) throws Exception {
    String function = args[0];
    BufferedReader in =
        new BufferedReader(new InputStreamReader(System.in, StandardCharsets.UTF_8));
    PrintStream out = new PrintStream(System.out, false, StandardCharsets.UTF_8);
    String field = Set.of("attachment", "script", "event").contains(function) ? "text" : "output";
    String line;
    while ((line = in.readLine()) != null) {
      String value = readInput(line);
      String result =
          switch (function) {
            case "htmlEscape" -> HtmlUtils.htmlEscape(value);
            case "htmlEscapeUtf8" -> HtmlUtils.htmlEscape(value, "UTF-8");
            case "encodePathSegment" -> UriUtils.encodePathSegment(value, StandardCharsets.UTF_8);
            case "attachment" -> ShopController.attachment(value);
            case "script" -> new ShopController().script(value);
            case "event" -> ShopController.event(value);
            default -> throw new IllegalArgumentException("unknown function: " + function);
          };
      out.println("{\"" + field + "\": " + jsonString(result) + "}");
      out.flush();
    }
  }

  /** The string value of {"input": "..."} or {"inputs": ["..."]}. */
  static String readInput(String line) {
    int start = line.indexOf('"', line.indexOf(':')) + 1;
    StringBuilder sb = new StringBuilder();
    for (int i = start; i < line.length(); i++) {
      char c = line.charAt(i);
      if (c == '"') {
        return sb.toString();
      }
      if (c != '\\') {
        sb.append(c);
        continue;
      }
      char e = line.charAt(++i);
      switch (e) {
        case 'n' -> sb.append('\n');
        case 'r' -> sb.append('\r');
        case 't' -> sb.append('\t');
        case 'b' -> sb.append('\b');
        case 'f' -> sb.append('\f');
        case 'u' -> {
          sb.append((char) Integer.parseInt(line.substring(i + 1, i + 5), 16));
          i += 4;
        }
        default -> sb.append(e);
      }
    }
    throw new IllegalArgumentException("unterminated string: " + line);
  }

  /** A JSON string literal; everything outside printable ASCII is written as \\uXXXX. */
  static String jsonString(String s) {
    StringBuilder sb = new StringBuilder("\"");
    for (int i = 0; i < s.length(); i++) {
      char c = s.charAt(i);
      if (c == '"' || c == '\\') {
        sb.append('\\').append(c);
      } else if (c < 0x20 || c > 0x7e) {
        sb.append(String.format("\\u%04x", (int) c));
      } else {
        sb.append(c);
      }
    }
    return sb.append('"').toString();
  }
}
