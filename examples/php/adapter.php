<?php
/*
 * Adapter for `lake exe difftest`: calls one function of app.php per input line.
 *
 * usage: php adapter.php escape_sql_string | is_valid_id | int
 */
declare(strict_types=1);
require __DIR__ . '/app.php';

$function = $argv[1] ?? '';
while (($line = fgets(STDIN)) !== false) {
    $value = json_decode($line, true, 512, JSON_THROW_ON_ERROR)['input'];
    $answer = match ($function) {
        'escape_sql_string' => ['output' => escape_sql_string($value)],
        'is_valid_id' => ['accept' => is_valid_id($value)],
        // A conversion: the hole's value is its result, so what it leaves alone is accepted.
        'int' => ['accept' => (string) (int) $value === $value],
    };
    echo json_encode($answer, JSON_THROW_ON_ERROR), "\n";
}
