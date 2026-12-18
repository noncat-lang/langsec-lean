"""The program under test: a data-access module that builds PostgreSQL queries."""
import re


def escape_literal(s: str) -> str:
    """Escape a value for a single-quoted PostgreSQL string literal."""
    return s.replace("'", "''")


def is_page_number(s: str) -> bool:
    """A page number: one to four ASCII digits."""
    return re.fullmatch(r"[0-9]{1,4}", s) is not None


def find_customer(name: str) -> str:
    return "SELECT * FROM customers WHERE name = '" + escape_literal(name) + "'"


def list_orders(page: str) -> str:
    if not is_page_number(page):
        raise ValueError("invalid page")
    return "SELECT * FROM orders ORDER BY id LIMIT 20 OFFSET " + page


def find_order_by_ref(ref: str) -> str:
    return "SELECT * FROM orders WHERE ref = " + ref
