"""A small data-access module that builds SQL queries from strings.

Each function returns the SQL text it would send to the database. The Lean model
of these queries is examples/lean/Demo/Python.lean.
"""
import re


def escape_sql_string(s: str) -> str:
    """Escape a value for a single-quoted SQL string literal by doubling quotes."""
    return s.replace("'", "''")


def is_valid_id(s: str) -> bool:
    """Check that an id is a number."""
    return re.match(r"^\d+$", s) is not None


# PostgreSQL: quote doubling is a complete escaper there.
def find_user_by_name(name: str) -> str:
    return "SELECT id, name FROM users WHERE name = '" + escape_sql_string(name) + "'"


# MySQL: the same escaper, but MySQL also treats the backslash as an escape.
def find_user_by_name_mysql(name: str) -> str:
    return "SELECT id, name FROM users WHERE name = '" + escape_sql_string(name) + "'"


# PostgreSQL: the id is inserted without any check.
def find_order(order_id: str) -> str:
    return "SELECT * FROM orders WHERE id = " + order_id


# PostgreSQL: the id is checked first.
def find_order_checked(order_id: str) -> str:
    if not is_valid_id(order_id):
        raise ValueError("invalid id")
    return "SELECT * FROM orders WHERE id = " + order_id
