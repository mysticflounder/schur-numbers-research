"""Check a non-saturated example of sharp local high-blocker capacity."""

from itertools import combinations_with_replacement


def sum_free(sites):
    return all(a + b not in sites for a, b in combinations_with_replacement(sorted(sites), 2))


def main():
    highs = {280 + 3 * j for j in range(13)}
    B = {1, 137, 546} | highs
    high_low = {b + d for b in highs for d in (-1, 1, 137)}
    endpoint = {546 - 137, 546 - 1}
    low_sum = {137 + 137}
    if not sum_free(B) or not sum_free(B | {4}):
        raise SystemExit("sum-free or insertability check failed")
    if len(B) != 16 or len(highs) != 13 or len(high_low) != 39:
        raise SystemExit("unexpected site or blocker count")
    all_blockers = high_low | endpoint | low_sum
    if len(endpoint) != 2 or len(low_sum) != 1 or len(all_blockers) != 42:
        raise SystemExit("blocker categories overlap or have wrong size")
    if not all(274 <= x <= 545 and x not in B for x in all_blockers):
        raise SystemExit("blocker outside the missing high sites")
    pairs = list(combinations_with_replacement(sorted(B), 2))
    sums = {a + b for a, b in pairs}
    differences = {b - a for a, b in pairs}
    halves = {b // 2 for b in B if b % 2 == 0}
    actual = {x for x in sums | differences | halves if 274 <= x <= 545 and x not in B}
    if actual != all_blockers:
        raise SystemExit("listed blockers differ from the full high blocker set")
    nominal = 2 + 13 * 3 + 3 - 1
    slack = nominal - (272 - len(highs))
    if nominal != 43 or slack != -216:
        raise SystemExit("unexpected nominal capacity or slack")
    print("verified 16 sites, 42 distinct high blockers, nominal capacity 43")
    print("site 4 insertable; not saturated; nominal slack -216")


if __name__ == "__main__":
    main()
