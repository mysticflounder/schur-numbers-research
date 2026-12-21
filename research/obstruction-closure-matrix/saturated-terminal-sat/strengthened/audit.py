"""Independently audit base prefix, gate truth tables and forbidden profiles."""
from itertools import product
from pathlib import Path

BASE = Path("scratch/saturated-terminal-sat/k25-26.cnf")
TARGET = Path("scratch/saturated-terminal-sat-strengthened/k25-26.cnf")


def read_clause(stream):
    line = stream.readline()
    assert line, "unexpected end of CNF"
    numbers = [int(part) for part in line.split()]
    assert numbers and numbers[-1] == 0 and 0 not in numbers[:-1]
    return tuple(numbers[:-1])


def satisfied(clause, env):
    return any(env[abs(lit)] == (lit > 0) for lit in clause)


def main():
    count = 0
    with BASE.open() as base, TARGET.open() as new:
        bh = base.readline().split()
        th = new.readline().split()
        assert bh == ["p", "cnf", "249859", "573700"]
        assert th == ["p", "cnf", "271920", "661488"]
        for _ in range(int(bh[3])):
            assert read_clause(base) == read_clause(new), "base formula differs"
            count += 1
        assert not base.readline()
        top = int(bh[2])

        def gate_counter(inputs, bound):
            nonlocal top, count
            row = [inputs[0]]
            for i, x in enumerate(inputs[1:], start=2):
                newrow = []
                for j in range(1, min(i, bound) + 1):
                    top += 1
                    w = top
                    if j == 1:
                        args = (row[0], x)
                        relation = lambda a, b: a or b
                        size = 3
                    elif j == i:
                        args = (row[j - 2], x)
                        relation = lambda a, b: a and b
                        size = 3
                    else:
                        args = (row[j - 1], row[j - 2], x)
                        relation = lambda a, b, c: a or (b and c)
                        size = 4
                    gates = [read_clause(new) for _ in range(size)]
                    count += size
                    assert set(abs(lit) for gate in gates for lit in gate) == set(args) | {w}
                    for values in product((False, True), repeat=len(args) + 1):
                        env = dict(zip((*args, w), values))
                        actual = all(satisfied(gate, env) for gate in gates)
                        assert actual == (env[w] == relation(*(env[a] for a in args)))
                    newrow.append(w)
                row = newrow
            return row

        size_ge = gate_counter(list(range(1, 547)), 27)
        high_ge = gate_counter(list(range(274, 546)), 17)
        low_ge = gate_counter(list(range(1, 136)), 26)
        assert read_clause(new) == (-high_ge[16],)
        count += 1

        def neq(indicators, value):
            return ((-indicators[value - 1],) if value else ()) + (indicators[value],)

        forbidden = 0
        for k in (25, 26):
            for h in range(17):
                m = k - 1 - h
                for ell in range(26):
                    bad = h > (13 if k == 25 else 16) or ell > m
                    if not bad:
                        r = m - ell
                        # Twice the old coverage slack, calculated without choose().
                        twice_s = (2*m + 2*h*(m+ell) + m*(m+1)
                                   - ell*(ell+1) - 2*(272-h))
                        bad = twice_s < 2 * min(ell, r) * min(h, max(ell, r))
                    if bad:
                        want = neq(size_ge, k) + neq(high_ge, h) + neq(low_ge, ell)
                        assert read_clause(new) == want, (k, h, ell)
                        forbidden += 1
                        count += 1
        assert forbidden == 560 and top == 271920
        assert count == 661488 and not new.readline()
    print(f"PASS base prefix, gate truth tables, {forbidden} profile clauses; {count} clauses")


if __name__ == "__main__":
    main()
