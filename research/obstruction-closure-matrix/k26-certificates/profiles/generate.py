"""Construct and independently test short arithmetic witnesses for the odd-site audit."""

from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("certificate generation requires assertions")

HERE = Path(__file__).resolve().parent


@lru_cache(None)
def transforms(n):
    p = {13: 1301, 39: 4057}[n]
    root = next(
        r
        for r in range(2, p)
        if pow(r, n, p) == 1 and all(pow(r, i, p) != 1 for i in range(1, n))
    )
    return p, tuple(tuple(pow(root, i * j, p) for i in range(n)) for j in range(n))


def verify(b, n, w, p, m):
    """Everything downstream of the generator needs just this simple test."""
    assert len(b) == 6 and max(b) < n and min(b) >= 0
    assert len(w) == n and 0 <= min(w) <= max(w) < 4096 and 0 < p < 4096 and 0 <= m < 16
    for i, wi in enumerate(w):
        c = wi + w[-i % n] + sum(w[(i + 2 * y) % n] + w[(i - 2 * y) % n] for y in b)
        assert c % p <= m
    t = (273 // n) * sum(w) - w[0] - sum(w[-y % n] for y in b)
    assert t + p * 4096 >= 0 and t % p > 19 * m, (b, n, t, p, m)
    return p + (m << 12) + (sum(z << (12 * i) for i, z in enumerate(w)) << 16)


def make(b, n):
    """Use the finite Fourier transform to find a witness. It is never trusted."""
    if n == 39 and all(x % 3 == 0 for x in b):
        return "mod3", verify(b, n, [0, 1, 3] * 13, 8, 0)
    p, t = transforms(n)
    inv = pow(n, -1, p)

    def back(v):
        return [sum(d * e for d, e in zip(v, t[-j % n])) * inv % p for j in range(n)]

    v = [(1 + sum(row[x] for x in b)) % p for row in t]
    h = [(v[2 * i % n] + v[-2 * i % n] - 1) % p for i in range(n)]
    a = [19] + [0] * (n - 1)
    den = [pow((hi * hi - 1) % p, p - 2, p) for hi in h]
    for i in range(1, n):
        if i % 13 == 0:
            continue
        rhs = (v[i] - h[i] * v[-i]) % p
        if not den[i]:
            if not rhs:
                raise ArithmeticError((b, i, "unresolved singularity"))
            w = [0] * n
            w[i], w[-i] = 1, -h[i]
            return "null", verify(b, n, back(w), p, 0)
        a[i] = rhs * den[i] % p

    def dual(e, limit):
        g = [sum(d * f for d, f in zip(e, row)) % p for row in t]
        w = [(h[i] * g[i] - g[-i]) * den[i] % p for i in range(n)]
        return verify(b, n, back(w), p, limit)

    points = back(a)
    if n == 13:
        for i, count in enumerate(points):
            if count > 19:
                return "coordinate", dual([int(i == j) for j in range(n)], 1)
        return "project", 0
    for i, count in enumerate(points):
        other = (i + 3) % n
        if 19 < (count - points[other]) % p < p - 19:
            return "difference", dual(
                [1 + (i == j) - (other == j) for j in range(n)], 2
            )

    def centered(x):
        return (x + p // 2) % p - p // 2

    low = [
        min(range(r, n, 3), key=lambda j: centered(points[j] - points[r]))
        for r in range(3)
    ]
    return "minima", dual([0 if j in low else 13 for j in range(n)], 13)


def cost(b, u):
    return sum(8 ** (x * u % 13) for x in b)


def project():
    counts = Counter()
    table = {}
    live = []
    for b in combinations_with_replacement(range(13), 6):
        init = cost(b, 1)
        u = next((u for u in range(2, 13) if cost(b, u) < init), 0)
        if u:
            kind, out = "unit", u
        else:
            kind, out = make(b, 13)
        counts[kind] += 1
        if not out:
            live.append(b)
        table[b] = out
    assert len(live) == 8 and len(table) == 18564
    return live, table, counts


def lifts(live):
    counts = Counter()
    answer = {}
    for b in live:
        for digits in product(range(3), repeat=6):
            c = tuple(x + 13 * y for x, y in zip(b, digits))
            kind, out = make(c, 39)
            assert out
            counts[kind] += 1
            answer[c] = out
    assert len(answer) == 5832
    return answer, counts


def main():
    live, table, counts = project()
    print("mod 13", len(table), dict(counts), flush=True)
    higher, totals = lifts(live)
    print("mod 39", len(higher), dict(totals), flush=True)
    generate(live, table, higher)


def tree39(b, higher, acc=()):
    x = b[-1]
    qs = [(x + 13 * i,) + acc for i in range(3)]
    if len(b) == 1:
        return ".row [" + ", ".join(hex(higher[q]) for q in qs) + "]"
    return ".node [\n" + ",\n".join(tree39(b[:-1], higher, q) for q in qs) + "]"


def tree13(table, depth=5, hi=13, acc=()):
    if not depth:
        return ".row [" + ", ".join(str(table[(i,) + acc]) for i in range(hi)) + "]"
    return (
        ".node [\n"
        + ",\n".join(tree13(table, depth - 1, i + 1, (i,) + acc) for i in range(hi))
        + "]"
    )


PRE = """namespace OddAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 0

"""


def merge(k):
    args = "\n".join(f"    (h{i} : Ready L d {i + 1} ({i} :: a))" for i in range(k))
    obtain = "\n".join(f"  obtain ⟨t{i}, e{i}⟩ := h{i}" for i in range(k))
    ts = ", ".join(f"t{i}" for i in range(k))
    checks = (
        " && (".join(f"sweep L d {i + 1} ({i} :: a) t{i}" for i in range(k))
        + " && true"
        + ")" * (k - 1)
    )
    es = ", ".join(f"e{i}" for i in range(k))
    return f"""theorem merge{k} (L : List (List ℕ)) (d : ℕ) (a : List ℕ)
{args} :
    Ready L (d+1) {k} a := by
{obtain}
  refine ⟨.node [{ts}], ?_⟩
  change ({checks}) = true
  rw [{es}]
  rfl
"""


def joins():
    return (
        "import Sweep\n\n"
        + PRE
        + """def Ready (L : List (List ℕ)) (d hi : ℕ) (a : List ℕ) : Prop :=
  ∃ t, sweep L d hi a t = true

def Higher (a b : List ℕ) : Prop := ∃ t, above a b t = true

theorem fuse (a : List ℕ) (x y : ℕ) (r : List ℕ)
    (h0 : Higher ((x+13*0) :: a) (y :: r))
    (h1 : Higher ((x+13*1) :: a) (y :: r))
    (h2 : Higher ((x+13*2) :: a) (y :: r)) :
    Higher a (x :: y :: r) := by
  obtain ⟨d0, e0⟩ := h0
  obtain ⟨d1, e1⟩ := h1
  obtain ⟨d2, e2⟩ := h2
  refine ⟨.node [d0, d1, d2], ?_⟩
  change (above ((x+13*0) :: a) (y :: r) d0 &&
    (above ((x+13*1) :: a) (y :: r) d1 &&
    (above ((x+13*2) :: a) (y :: r) d2 && true))) = true
  rw [e0, e1, e2]
  rfl

"""
        + "\n".join(merge(k) for k in range(1, 14))
        + "\nend OddAudit\n"
    )


def generate(live, table, higher):
    (HERE / "Joins.lean").write_text(joins())

    def high(out, prefix, b, a=()):
        claim = f"Higher {list(a)} {list(b[::-1])}"
        if len(a) == 3:
            out.append(f"""private def tab{prefix} : Data := {tree39(b, higher, a)}

theorem solved{prefix} : {claim} := ⟨tab{prefix}, by decide +kernel⟩
""")
        else:
            for i in range(3):
                high(out, prefix + str(i), b[:-1], (b[-1] + 13 * i,) + a)
            out.append(f"""theorem solved{prefix} : {claim} :=
  fuse {list(a)} {b[-1]} {b[-2]} {list(b[-3::-1])} solved{prefix}0 solved{prefix}1 solved{prefix}2
""")

    for j, b in enumerate(live):
        out = ["import Joins\n\n" + PRE]
        high(out, f"R{j}", b)
        (HERE / f"Upper{j}.lean").write_text("\n".join(out) + "\nend OddAudit\n")

    out = [
        "import Joins\n\n" + PRE,
        f"def liveList : List (List ℕ) := {[list(b) for b in live]}\n",
    ]

    def low(prefix="P", d=5, hi=13, a=()):
        claim = f"Ready liveList {d} {hi} {list(a)}"
        if len(a) == 2:
            out.append(f"""private def tab{prefix} : Data := {tree13(table, d, hi, a)}

theorem done{prefix} : {claim} := ⟨tab{prefix}, by decide +kernel⟩
""")
        else:
            for i in range(hi):
                low(f"{prefix}_{i}", d - 1, i + 1, (i,) + a)
            args = " ".join(f"done{prefix}_{i}" for i in range(hi))
            out.append(f"""theorem done{prefix} : {claim} :=
  merge{hi} liveList {d - 1} {list(a)} {args}
""")

    low()
    (HERE / "Lower.lean").write_text("\n".join(out) + "\nend OddAudit\n")


if __name__ == "__main__":
    main()
