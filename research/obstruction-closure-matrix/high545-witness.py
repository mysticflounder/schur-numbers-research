"""Check a 94-site maximal sum-free set with sole nonendpoint high site 545.

Run: uv run --no-project python -B research/obstruction-closure-matrix/high545-witness.py
"""

SITES = (
    2, 5, 8, 11, 14, 17, 20, 23, 26, 29, 33, 36, 39, 42, 45, 48, 51, 54,
    57, 60, 61, 64, 67, 70, 73, 76, 79, 82, 85, 88, 91, 92, 95, 98, 101,
    104, 107, 110, 113, 116, 119, 123, 126, 129, 132, 135, 138, 141, 144,
    147, 150, 154, 157, 160, 163, 166, 169, 172, 175, 178, 181, 185, 188,
    191, 194, 197, 200, 203, 206, 209, 212, 213, 216, 219, 222, 225, 228,
    231, 234, 237, 240, 243, 244, 247, 250, 253, 256, 259, 262, 265, 268,
    271, 545, 546,
)


def triple(sites):
    """Return a forbidden triple, allowing equal summands, or None."""
    for x in sites:
        for y in sites:
            if x <= y and x + y in sites:
                return x, y, x + y
    return None


def check(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    sites = set(SITES)
    check(len(SITES) == len(sites) == 94, "wrong count or duplicate")
    check(all(1 <= x <= 546 for x in sites), "site outside interval")
    check(546 in sites, "endpoint missing")
    check(sites.intersection(range(274, 546)) == {545}, "wrong high sites")
    check(triple(sites) is None, "monochromatic sum in set")
    unblocked = [z for z in range(1, 547)
                 if z not in sites and triple(sites | {z}) is None]
    check(not unblocked, f"unblocked insertions: {unblocked}")
    print("94 sites; endpoint 546; sole high site 545; sum-free; maximal")


if __name__ == "__main__":
    main()
