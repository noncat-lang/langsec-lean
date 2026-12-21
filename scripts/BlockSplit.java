import java.io.BufferedReader;
import java.io.InputStreamReader;
import java.nio.charset.StandardCharsets;

/**
 * For scripts/test-blocks.py: reads hex-encoded UTF-8 lines, prints `text.split(sep)`,
 * for the separator given as the first argument (default ","; no regular-expression
 * metacharacters).
 */
public class BlockSplit {
    static String hex(String s) {
        StringBuilder b = new StringBuilder();
        for (byte x : s.getBytes(StandardCharsets.UTF_8)) b.append(String.format("%02x", x));
        return b.toString();
    }

    public static void main(String[] args) throws Exception {
        String sep = args.length > 0 ? args[0] : ",";
        BufferedReader in = new BufferedReader(new InputStreamReader(System.in, StandardCharsets.UTF_8));
        String line;
        while ((line = in.readLine()) != null) {
            byte[] bytes = new byte[line.length() / 2];
            for (int i = 0; i < bytes.length; i++)
                bytes[i] = (byte) Integer.parseInt(line.substring(2 * i, 2 * i + 2), 16);
            String text = new String(bytes, StandardCharsets.UTF_8);
            StringBuilder out = new StringBuilder("r");
            for (String f : text.split(sep)) out.append(' ').append(hex(f));
            System.out.println(out);
        }
    }
}
