"""Check a saturated sum-free terminal set; this is not a six-colouring.

Run with: uv run --no-project python research/obstruction-closure-matrix/check_large_terminal_witness.py
"""

TERMINAL = (
    13, 14, 20, 22, 43, 51, 54, 58, 59, 62, 91, 92, 126, 131, 160, 164,
    201, 224, 225, 229, 250, 254, 266, 271, 298, 303, 307, 319, 336,
    337, 348, 353, 405, 413, 422, 423, 441, 452, 460, 469, 470, 493,
    494, 502, 509, 530, 534, 535, 540, 541, 546,
)


def violation(sites):
    """Return a sum triple, including equal summands, or None."""
    return next(
        ((x, y, x + y) for x in sites for y in sites
         if x <= y and x + y in sites),
        None,
    )


def check(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    terminal = set(TERMINAL)
    check(len(TERMINAL) == len(terminal) == 51, "wrong size or duplicates")
    check(all(1 <= x <= 546 for x in terminal), "site outside [1,546]")
    check(546 in terminal, "endpoint missing")
    check(273 not in terminal, "centre unexpectedly present")
    check(182 not in terminal and 364 not in terminal, "centre pair unexpectedly present")
    check(violation(terminal) is None, "terminal set is not sum-free")

    # Every site outside the set must create a sum triple when inserted.
    unblocked = [
        z for z in range(1, 547)
        if z not in terminal and violation(terminal | {z}) is None
    ]
    check(not unblocked, f"unblocked sites: {unblocked}")

    # Each pair with exactly one terminal site forces a split in any colouring
    # with this terminal class.  The nonterminal colours are not specified.
    forced_splits = [
        x for x in range(1, 273)
        if (x in terminal) != (546 - x in terminal)
    ]
    check(len(forced_splits) == 50, "wrong number of forced splits")
    print("51 terminal sites; sum-free and saturated; centre absent; 50 forced splits")


if __name__ == "__main__":
    main()
