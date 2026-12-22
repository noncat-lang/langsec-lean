package example;

import jakarta.servlet.FilterChain;
import jakarta.servlet.ServletException;
import jakarta.servlet.http.HttpServletRequest;
import jakarta.servlet.http.HttpServletResponse;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import org.springframework.stereotype.Component;
import org.springframework.web.filter.OncePerRequestFilter;

/**
 * For scripts/test-spring.sh: a request with the header X-Echo-Path is answered with the
 * path as Tomcat hands it to the app (HttpServletRequest.getServletPath(): decoded,
 * without path parameters, dot segments resolved), not passed on.
 */
@Component
public class PathEchoFilter extends OncePerRequestFilter {
  @Override
  protected void doFilterInternal(
      HttpServletRequest request, HttpServletResponse response, FilterChain chain)
      throws ServletException, IOException {
    if (request.getHeader("X-Echo-Path") == null) {
      chain.doFilter(request, response);
      return;
    }
    response.setContentType("text/plain;charset=UTF-8");
    response.getOutputStream().write(request.getServletPath().getBytes(StandardCharsets.UTF_8));
  }
}
