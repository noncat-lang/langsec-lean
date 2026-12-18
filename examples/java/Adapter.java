import java.io.BufferedReader;
import java.io.InputStreamReader;
import java.io.PrintStream;
import java.nio.charset.StandardCharsets;

/**
 * Adapter for {@code lake exe difftest}: calls one method of {@link App} per input line.
 *
 * <p>usage: java -cp BUILD_DIR Adapter escapeSqlString | isValidId
 */
public final class Adapter {
  private Adapter() {}

  public static void main(String[] args) throws Exception {
    String function = args[0];
    BufferedReader in =
        new BufferedReader(new InputStreamReader(System.in, StandardCharsets.UTF_8));
    PrintStream out = new PrintStream(System.out, false, StandardCharsets.UTF_8);
    String line;
    while ((line = in.readLine()) != null) {
      String value = readInput(line);
      switch (function) {
        case "escapeSqlString" ->
            out.println("{\"output\": " + jsonString(App.escapeSqlString(value)) + "}");
        case "isValidId" -> out.println("{\"accept\": " + App.isValidId(value) + "}");
        default -> throw new IllegalArgumentException("unknown function: " + function);
      }
      out.flush();
    }
  }

  /** The string value of the only field of {"input": "..."}. */
  static String readInput(String line) {
    int start = line.indexOf(':');
    start = line.indexOf('"', start) + 1;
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
