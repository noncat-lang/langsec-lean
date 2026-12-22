<?php
/* The program under test: pages, an export and a command line of a small shop. */
declare(strict_types=1);

/** A template with `<?= ... ?>`. */
function product_page(string $title, string $tag): string
{
    ob_start();
    require __DIR__ . '/product.php';
    return ob_get_clean();
}

/** The flags are from PHP 5: `'` is not escaped. */
function escape_legacy(string $s): string
{
    return htmlspecialchars($s, ENT_COMPAT);
}

function badge(string $label): string
{
    return "<span class='badge' title='" . escape_legacy($label) . "'>new</span>";
}

/** The user writes the whole link. */
function homepage(string $url): string
{
    return '<a href="' . htmlspecialchars($url) . '">homepage</a>';
}

/** The settings for the page's script, in an attribute. */
function settings(string $user, int $page): string
{
    $json = json_encode(['user' => $user, 'page' => $page]);
    return '<div id="settings" data-settings="' . htmlspecialchars($json) . '"></div>';
}

/** The export: one line per order. */
function export_orders(array $orders): string
{
    $f = fopen('php://memory', 'r+');
    foreach ($orders as [$customer, $note]) {
        fputcsv($f, [$customer, $note], ';', '"', '');
    }
    rewind($f);
    return stream_get_contents($f);
}

/** The import, which reads the export. */
function import_orders(string $csv): array
{
    $f = fopen('php://memory', 'r+');
    fwrite($f, $csv);
    rewind($f);
    $rows = [];
    while (($row = fgetcsv($f, null, ';', '"', '')) !== false) {
        $rows[] = $row;
    }
    return $rows;
}

function checksum_command(string $file): string
{
    return 'sha256sum -- ' . escapeshellarg($file) . ' >> sums.txt';
}

function open_command(string $file): string
{
    return 'file -- ' . escapeshellcmd($file);
}

function orders_by_status(string $status, string $customer): string
{
    return "SELECT * FROM orders WHERE status = '" . addslashes($status) . "' AND customer IN ("
        . (int) $customer . ', 0)';
}
