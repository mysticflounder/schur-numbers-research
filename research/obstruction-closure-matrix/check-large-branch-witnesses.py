"""Check the maximal sum-free witnesses in large-branch-witnesses546.json.

For each listed set A: 546 is in A, A lies in [1,546], A is sum-free with
doubled summands included, and every z in [1,546] outside A is blocked
(adding z creates a monochromatic x + y = w with z among x, y, w).

Run from the repository root:
    python3 -B research/obstruction-closure-matrix/check-large-branch-witnesses.py
"""
import json
import pathlib

N = 546
HERE = pathlib.Path(__file__).resolve().parent


def check(A):
    S = set(A)
    if N not in S or not all(1 <= a <= N for a in S):
        return "range"
    for a in S:
        for b in S:
            if a <= b and a + b in S:
                return f"not sum-free: {a}+{b}"
    for z in range(1, N + 1):
        if z in S:
            continue
        T = S | {z}
        if not any(a + b in T for a in T for b in T if a <= b and z in (a, b, a + b)):
            return f"not maximal: {z} insertable"
    return "ok"


def main():
    data = json.loads((HERE / "large-branch-witnesses546.json").read_text())
    sizes = []
    for key, A in sorted(data["witnesses"].items(), key=lambda kv: int(kv[0])):
        result = check(A)
        assert result == "ok", (key, result)
        assert len(A) == int(key), (key, len(A))
        sizes.append(len(A))
    assert sizes == sorted(data["sizes"]), "size list mismatch"
    print(f"{len(sizes)} maximal sum-free sets containing 546 checked; "
          f"smallest {sizes[0]}, largest {sizes[-1]}")


if __name__ == "__main__":
    main()
