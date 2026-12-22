import java.io.BufferedReader;
import java.io.InputStreamReader;
import java.net.URLEncoder;
import java.nio.charset.StandardCharsets;

/**
 * For scripts/test-blocks.py: reads one value per line, as the hex of its UTF-8 bytes,
 * and writes URLEncoder.encode(value, UTF_8) for each, as the hex of its UTF-8 bytes.
 */
public class BlockUrlEncode {
  public static void main(String[] args) throws Exception {
    BufferedReader in = new BufferedReader(new InputStreamReader(System.in, StandardCharsets.UTF_8));
    StringBuilder out = new StringBuilder();
    String line;
    while ((line = in.readLine()) != null) {
      byte[] b = new byte[line.length() / 2];
      for (int i = 0; i < b.length; i++) {
        b[i] = (byte) Integer.parseInt(line.substring(2 * i, 2 * i + 2), 16);
      }
      String v = new String(b, StandardCharsets.UTF_8);
      byte[] e = URLEncoder.encode(v, StandardCharsets.UTF_8).getBytes(StandardCharsets.UTF_8);
      StringBuilder h = new StringBuilder();
      for (byte x : e) {
        h.append(String.format("%02x", x & 0xff));
      }
      out.append(h).append('\n');
    }
    System.out.print(out);
  }
}
