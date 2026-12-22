<?php
/*
 * Adapter for `lake exe difftest` and for replaying counterexamples.
 *
 * usage: php adapter.php FUNCTION
 */
declare(strict_types=1);
require __DIR__ . '/shop.php';

$function = $argv[1] ?? '';
while (($line = fgets(STDIN)) !== false) {
    $request = json_decode($line, true, 512, JSON_THROW_ON_ERROR);
    $value = $request['input'] ?? $request['text'] ?? '';
    try {
        $answer = match ($function) {
            'htmlspecialchars', 'escape_legacy', 'addslashes', 'badge', 'open_command'
                => ['output' => $function($value)],
            // Without the '' that PHP writes since 8.3.38 before some digits (Blocks.Php.escapeshellarg).
            'escapeshellarg'
                => ['output' => preg_replace('/(?<=[\x80-\xff])\'\'(?=[0-9])/', '', escapeshellarg($value))],
            'csv_field' => ['output' => substr(export_orders([[$value, '#']]), 0, -strlen(";#\n"))],
            // A conversion: the hole's value is its result, so what it leaves alone is accepted.
            'int' => ['accept' => (string) (int) $value === $value],
            'import_orders' => ['tokens' => array_merge(...array_map(
                fn(array $row): array => [
                    ...array_map(fn(?string $f): array => [$f === null ? 'null' : 'field', $f ?? ''], $row),
                    ['eor', ''],
                ],
                import_orders($value)
            ))],
        };
    } catch (ValueError) {
        $answer = ['accept' => false]; // escapeshellarg and a NUL
    }
    echo json_encode($answer, JSON_THROW_ON_ERROR), "\n";
}
