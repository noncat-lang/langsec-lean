<?php
/*
 * Compares the PHP blocks and guards of Nonject/Fmt/Blocks/Php.lean with PHP itself.
 *
 * Reads the cases of `lake exe block-cases --php` on stdin (one JSON object per line):
 * a block's tokens are compared with what the reader returns, an encoder's text with what
 * the function writes, a check with the function's answer. A case the model rejects is
 * only counted: the blocks fail closed.
 *
 * `mysqli_real_escape_string` and `PDO::quote` need a connection. Settings:
 *   MYSQL_HOST, MYSQL_PORT, MYSQL_USER, MYSQL_PASSWORD, PGHOST, PGPORT, PGUSER, PGPASSWORD
 * With --no-databases those cases are skipped, and the output says so.
 *
 * Exit status 1 if any case differs.
 */
declare(strict_types=1);
error_reporting(E_ALL);
set_error_handler(function (int $no, string $msg): bool {
    throw new ErrorException($msg, 0, $no);
});

$databases = !in_array('--no-databases', $argv, true);

/** An environment variable, or the default if it is not set. */
function env(string $name, string $default): string
{
    $v = getenv($name);
    return $v === false ? $default : $v;
}

$sqlite = new PDO('sqlite::memory:');
if ($databases) {
    $my = [env('MYSQL_HOST', '127.0.0.1'), env('MYSQL_USER', 'root'), env('MYSQL_PASSWORD', ''),
        (int) env('MYSQL_PORT', '3306')];
    $mysqli = new mysqli($my[0], $my[1], $my[2], '', $my[3]);
    $mysqli->set_charset('utf8mb4');
    $pdoMysql = new PDO("mysql:host=$my[0];port=$my[3];charset=utf8mb4", $my[1], $my[2]);
    $pdoPgsql = new PDO('pgsql:host=' . env('PGHOST', '127.0.0.1') . ';port=' . env('PGPORT', '5432')
        . ';dbname=' . env('PGDATABASE', 'postgres'), env('PGUSER', 'postgres'), env('PGPASSWORD', ''));
}

/** The rows `fgetcsv` reads, as tokens. */
function csvRows(string $text, string $sep): array
{
    $h = fopen('php://memory', 'r+');
    fwrite($h, $text);
    rewind($h);
    $out = [];
    while (($row = fgetcsv($h, null, $sep, '"', '')) !== false) {
        array_push($out, ...csvTokens($row));
        $out[] = ['eor', ''];
    }
    return $out;
}

function csvTokens(array $row): array
{
    return array_map(fn(?string $f): array => $f === null ? ['null', ''] : ['field', $f], $row);
}

/** What `fputcsv` writes for a row of the value twice. */
function csvLine(string $v, string $sep): string
{
    $h = fopen('php://memory', 'r+');
    fputcsv($h, [$v, $v], $sep, '"', '');
    rewind($h);
    return stream_get_contents($h);
}

function fields(array $xs): array
{
    return array_map(fn(string $f): array => ['field', $f], $xs);
}

/** A decoded value in a form two of them can be compared in. */
function plain(mixed $v): mixed
{
    if (is_object($v)) {
        $out = [];
        foreach (get_object_vars($v) as $k => $x) {
            $out["k$k"] = plain($x);
        }
        ksort($out);
        return ['object', $out];
    }
    if (is_array($v)) {
        return ['array', array_map('plain', $v)];
    }
    return is_int($v) || is_float($v) ? (float) $v + 0.0 : $v;
}

/** The value the block's tokens stand for, in the same form. */
function fromTokens(array $toks, int &$i): mixed
{
    [$kind, $text] = $toks[$i++];
    switch ($kind) {
        case 'str':
            return $text;
        case 'num':
            return (float) $text + 0.0; // PHP reads -0 as 0
        case 'lit':
            return ['true' => true, 'false' => false, 'null' => null][$text];
    }
    $out = [];
    $close = $text === '[' ? ']' : '}';
    while ($toks[$i][1] !== $close || $toks[$i][0] !== 'op') {
        if ($toks[$i] === ['op', ',']) {
            $i++;
        }
        if ($close === '}') {
            $key = $toks[$i][1];
            $i += 2;
            $out["k$key"] = fromTokens($toks, $i);
        } else {
            $out[] = fromTokens($toks, $i);
        }
    }
    $i++;
    if ($close === '}') {
        ksort($out);
        return ['object', $out];
    }
    return ['array', $out];
}

$jsonFlags = [
    'json_encode' => 0,
    'json_encode.unicode' => JSON_UNESCAPED_UNICODE,
    'json_encode.unicode.slashes' => JSON_UNESCAPED_UNICODE | JSON_UNESCAPED_SLASHES,
    'json_encode.slashes' => JSON_UNESCAPED_SLASHES,
    'json_encode.hex_tag' => JSON_HEX_TAG,
    'json_encode.hex' => JSON_HEX_TAG | JSON_HEX_AMP | JSON_HEX_APOS | JSON_HEX_QUOT,
    'json_encode.hex.unicode' =>
        JSON_HEX_TAG | JSON_HEX_AMP | JSON_HEX_APOS | JSON_HEX_QUOT | JSON_UNESCAPED_UNICODE,
];

$splits = 0;

/**
 * The text without the '' that PHP writes since 8.3.38 between a character outside ASCII and
 * a digit or a backslash. The guards leave it out (Sh.run_quotes); here a real shell must read
 * both texts as the same words.
 */
function joinQuotes(string $text): string
{
    global $splits;
    $joined = preg_replace('/(?<=[\x80-\xff])\'\'(?=[0-9\\\\])/', '', $text);
    if ($joined !== $text) {
        $splits++;
        if (words($text) !== words($joined)) {
            throw new Exception("sh reads $text and $joined differently");
        }
    }
    return $joined;
}

/** The words sh makes of an escaped text. */
function words(string $text): string
{
    $sh = proc_open(['sh', '-c', "printf '%s\\0' $text"], [1 => ['pipe', 'w']], $pipes);
    $out = stream_get_contents($pipes[1]);
    if (proc_close($sh) !== 0) {
        throw new Exception("sh rejects $text");
    }
    return $out;
}

$encoders = [
    'htmlspecialchars' => fn(string $v) => htmlspecialchars($v),
    'htmlspecialchars.compat' => fn(string $v) => htmlspecialchars($v, ENT_COMPAT),
    'htmlspecialchars.noquotes' => fn(string $v) => htmlspecialchars($v, ENT_NOQUOTES),
    'htmlspecialchars.html5' => fn(string $v) => htmlspecialchars($v, ENT_QUOTES | ENT_HTML5),
    'htmlentities' => fn(string $v) => htmlentities($v),
    'addslashes' => fn(string $v) => addslashes($v),
    'pdo.sqlite' => fn(string $v) => $sqlite->quote($v),
    'SQLite3::escapeString' => fn(string $v) => SQLite3::escapeString($v),
    'escapeshellarg' => fn(string $v) => joinQuotes(escapeshellarg($v)),
    'escapeshellcmd' => fn(string $v) => joinQuotes(escapeshellcmd($v)),
    'rawurlencode' => fn(string $v) => rawurlencode($v),
    'urlencode' => function (string $v): string {
        $e = urlencode($v);
        // http_build_query writes a value the same way.
        return http_build_query(['q' => $v]) === "q=$e" ? $e : 'http_build_query differs';
    },
];
foreach ($jsonFlags as $id => $flags) {
    $encoders[$id] = fn(string $v) => json_encode($v, $flags);
}
if ($databases) {
    $encoders['mysqli_real_escape_string'] = fn(string $v) => $mysqli->real_escape_string($v);
    $encoders['pdo.mysql'] = fn(string $v) => $pdoMysql->quote($v);
    $encoders['pdo.pgsql'] = fn(string $v) => $pdoPgsql->quote($v);
}
$needDatabase = ['mysqli_real_escape_string', 'pdo.mysql', 'pdo.pgsql'];

$checks = [
    'ctype_digit' => fn(string $v) => ctype_digit($v),
    'int' => fn(string $v) => (string) (int) $v === $v,
    'json_encode.int' => fn(string $v) => json_encode((int) $v) === $v,
    // What strip_tags leaves alone; its output is always such a text.
    'strip_tags' => function (string $v): bool {
        $o = strip_tags($v);
        if (strip_tags($o) !== $o) {
            throw new Exception('strip_tags is not idempotent');
        }
        return $o === $v;
    },
];

/** What PHP reads from a text, as the block's tokens. */
function read(string $block, string $text): array
{
    if (preg_match('/^fgetcsv(.)$/s', $block, $m)) {
        return csvRows($text, $m[1]);
    }
    if (preg_match('/^explode(\d*)\[(.*)\]$/s', $block, $m)) {
        return fields($m[1] === '' ? explode($m[2], $text) : explode($m[2], $text, (int) $m[1]));
    }
    return match ($block) {
        'str_getcsv,' => csvTokens(str_getcsv($text, ',', '"', '')),
        'preg_split[,;]' => fields(preg_split('/[,;]/', $text)),
        'preg_split[\s,]+' => fields(preg_split('/[\s,]+/', $text)),
        'preg_split_no_empty[\s,]+' => fields(preg_split('/[\s,]+/', $text, -1, PREG_SPLIT_NO_EMPTY)),
    };
}

$counted = $rejected = $skipped = [];
$failures = 0;
while (($line = fgets(STDIN)) !== false) {
    $c = json_decode($line, true, 1024, JSON_THROW_ON_ERROR);
    $id = $c['block'] ?? $c['encoder'] ?? $c['validator'];
    $expect = $c['expect'];
    if ($expect === 'reject' && isset($c['block'])) {
        $rejected[$id] = ($rejected[$id] ?? 0) + 1;
        continue;
    }
    try {
        if ($id === 'json_decode') {
            $i = 0;
            $expect = fromTokens($expect, $i);
            $real = plain(json_decode($c['text'], false, 512, JSON_THROW_ON_ERROR));
        } elseif (isset($c['block'])) {
            $real = read($id, $c['text']);
        } elseif (isset($c['encoder'])) {
            if (!$databases && in_array($id, $needDatabase, true)) {
                $skipped[$id] = ($skipped[$id] ?? 0) + 1;
                continue;
            }
            if (preg_match('/^fputcsv(.)$/s', $id, $m)) {
                $expect = "$expect$m[1]$expect\n";
                $real = csvLine($c['value'], $m[1]);
            } else {
                $real = $encoders[$id]($c['value']);
            }
        } else {
            // An integer beyond 64 bits is not what an (int) can give.
            if (strlen($c['value']) > 18 && $id !== 'strip_tags') {
                continue;
            }
            $real = $checks[$id]($c['value']);
        }
    } catch (Throwable $e) {
        $real = get_class($e) . ': ' . $e->getMessage();
    }
    $counted[$id] = ($counted[$id] ?? 0) + 1;
    if ($real !== $expect) {
        if (++$failures <= 20) {
            echo 'MISMATCH ', rtrim($line), "\n  php: ",
                json_encode($real, JSON_INVALID_UTF8_SUBSTITUTE | JSON_PARTIAL_OUTPUT_ON_ERROR | JSON_UNESCAPED_SLASHES), "\n";
        }
    }
}

// The reason for `escape: ''`: with the default escape character, one field swallows the next.
$h = fopen('php://memory', 'r+');
@fputcsv($h, ['a\\', 'b'], ',', '"', '\\');
rewind($h);
if (@fgetcsv($h, null, ',', '"', '\\') === ['a\\', 'b']) {
    echo "fputcsv with the default escape character reads back: update Nonject/Fmt/Blocks/Php.lean\n";
    $failures++;
}

echo 'PHP ', PHP_VERSION, "\n";
ksort($counted);
foreach ($counted as $id => $n) {
    echo str_replace("\t", '\t', (string) $id), ": $n cases, ", $rejected[$id] ?? 0, " rejected by the model\n";
}
foreach ($skipped as $id => $n) {
    echo "$id: $n cases SKIPPED (--no-databases)\n";
}
$missing = array_diff(array_keys($rejected), array_keys($counted));
if ($missing || !$counted) {
    echo 'no accepted case for: ', implode(' ', $missing), "\n";
    exit(1);
}
if ($failures) {
    echo "$failures mismatches\n";
    exit(1);
}
echo "escapeshellarg, escapeshellcmd: '' left out in $splits cases\n";
echo "php: all cases agree\n";
