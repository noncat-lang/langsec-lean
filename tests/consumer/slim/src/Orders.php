<?php
declare(strict_types=1);

namespace Shop;

use InvalidArgumentException;
use PDO;

/** Orders in an SQLite database in memory; the queries are built with string concatenation. */
final class Orders
{
    private PDO $db;

    public function __construct()
    {
        $this->db = new PDO('sqlite::memory:', options: [PDO::ATTR_ERRMODE => PDO::ERRMODE_EXCEPTION]);
        $this->db->exec('CREATE TABLE orders (id INTEGER PRIMARY KEY, customer TEXT, item TEXT)');
        $insert = $this->db->prepare('INSERT INTO orders (customer, item) VALUES (?, ?)');
        foreach ([['Ada', 'lamp'], ["O'Brien", 'desk'], ['Grüße \\', 'chair']] as $row) {
            $insert->execute($row);
        }
    }

    /** An SQL string. PDO::quote cuts a value off at a NUL, so such a value is an error here. */
    public function quote(string $value): string
    {
        if (str_contains($value, "\0")) {
            throw new InvalidArgumentException('NUL in a value');
        }
        return $this->db->quote($value);
    }

    public function customer(string $name): string
    {
        return 'SELECT customer, item FROM orders WHERE customer = ' . $this->quote($name) . ' ORDER BY id';
    }

    /** Wrong: addslashes is not an escaper for SQLite. */
    public function find(string $item): string
    {
        return "SELECT customer, item FROM orders WHERE item = '" . addslashes($item) . "' ORDER BY id";
    }

    /** @return list<array{string, string}> */
    public function run(string $sql): array
    {
        return $this->db->query($sql)->fetchAll(PDO::FETCH_NUM);
    }
}
