<?php
/*
 * A small data-access module that builds SQL queries from strings.
 *
 * Each function returns the SQL text it would send to the database. The Lean model of
 * these queries is examples/lean/Demo/Php.lean.
 */
declare(strict_types=1);

/** Escape a value for a single-quoted SQL string literal by doubling quotes. */
function escape_sql_string(string $s): string
{
    return str_replace("'", "''", $s);
}

/** Check that an id is a number. */
function is_valid_id(string $s): bool
{
    return preg_match('/^\d+$/', $s) === 1;
}

// PostgreSQL: quote doubling is a complete escaper there.
function find_user_by_name(string $name): string
{
    return "SELECT id, name FROM users WHERE name = '" . escape_sql_string($name) . "'";
}

// MySQL: the same escaper, but MySQL also treats the backslash as an escape.
function find_user_by_name_mysql(string $name): string
{
    return "SELECT id, name FROM users WHERE name = '" . escape_sql_string($name) . "'";
}

// PostgreSQL: the id is inserted without any check.
function find_order(string $id): string
{
    return "SELECT * FROM orders WHERE id = $id";
}

// PostgreSQL: the id is checked first.
function find_order_checked(string $id): string
{
    if (!is_valid_id($id)) {
        throw new InvalidArgumentException('invalid id');
    }
    return "SELECT * FROM orders WHERE id = $id";
}

// PostgreSQL: the id is converted, negative numbers included.
function find_order_cast(string $id): string
{
    return 'SELECT * FROM orders WHERE id = ' . (int) $id;
}
