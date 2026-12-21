"""Fixed-assignment oracle checks for the saturation-only encoder."""
from itertools import combinations_with_replacement

from pysat.solvers import Solver

from generate import encode


def sum_free(members: set[int]) -> bool:
    return all(a + b not in members
               for a, b in combinations_with_replacement(sorted(members), 2))


def oracle(n: int, members: set[int], minimum: int, maximum: int) -> bool:
    if n not in members or not minimum <= len(members) <= maximum:
        return False
    if not sum_free(members):
        return False
    return all(not sum_free(members | {z})
               for z in range(1, n + 1) if z not in members)


def exhaustive() -> None:
    checks = 0
    positives = 0
    for n in range(1, 11):
        if n <= 8:
            ranges = [(lo, hi) for lo in range(n + 1) for hi in range(lo, n + 1)]
        else:
            ranges = [(0, n), (1, 2), (2, 3), (n // 2, n // 2), (n - 1, n)]
        for lo, hi in ranges:
            formula = encode(n, lo, hi)
            with Solver(name="cadical195", bootstrap_with=formula.clauses) as solver:
                for mask in range(1 << n):
                    members = {i + 1 for i in range(n) if mask & (1 << i)}
                    expected = oracle(n, members, lo, hi)
                    assigned = [i if i in members else -i for i in range(1, n + 1)]
                    actual = solver.solve(assumptions=assigned)
                    if actual != expected:
                        raise AssertionError((n, lo, hi, sorted(members), expected, actual))
                    checks += 1
                    positives += expected
    print(f"exhaustive n=1..10: {checks} fixed assignments, {positives} positive")


def fixed_controls() -> None:
    controls = [({3, 4}, 2, 2, True), ({3, 4}, 0, 1, False),
                ({1, 2, 4}, 0, 4, False), ({4}, 0, 4, False),
                ({2, 3}, 0, 4, False)]
    for members, lo, hi, expected in controls:
        formula = encode(4, lo, hi)
        with Solver(name="cadical195", bootstrap_with=formula.clauses) as solver:
            got = solver.solve(assumptions=[i if i in members else -i for i in range(1, 5)])
        assert got == expected == oracle(4, members, lo, hi), (members, lo, hi, got)
    print("five fixed n=4 positive/negative controls passed")

    # Check real-size sets directly, without launching a large SAT solve.
    first = set(range(1, 272, 2)) | {544, 546}
    second = set(range(110, 220)) | set(range(439, 547))
    assert len(first) == 138 and oracle(546, first, 138, 138)
    assert len(second) == 218 and oracle(546, second, 218, 218)
    assert not oracle(546, {546}, 0, 546)
    print("two independently checked real-size maximal sets and nonmaximal control passed")


if __name__ == "__main__":
    fixed_controls()
    exhaustive()
