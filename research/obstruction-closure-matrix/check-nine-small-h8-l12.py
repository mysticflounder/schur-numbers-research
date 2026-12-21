"""Exact weighted exclusion of the p=9, h=8, l=12 profile.

Requires the independently audited central enclosure for d=min R:
all eight high terminal sites lie in [546-d, 273+d].
"""

from fractions import Fraction as F
from math import factorial


def atan_sum(q, n):
    return sum((F((-1) ** k, (2 * k + 1) * q ** (2 * k + 1))
               for k in range(n)), F(0))


pi_lo = 16 * atan_sum(5, 10) - 4 * atan_sum(239, 11)
pi_hi = 16 * atan_sum(5, 11) - 4 * atan_sum(239, 10)
pi0 = F(3141592653589793, 10**15)
assert pi_lo < pi0 < pi_hi
assert pi_hi - pi_lo < F(1, 10**12)
assert F(5**30, factorial(30)) < F(4, 10**12)


def sine(x):
    return sum((F((-1) ** k, factorial(2 * k + 1)) * x ** (2 * k + 1)
                for k in range(15)), F(0))


def cosine(x):
    return sum((F((-1) ** k, factorial(2 * k)) * x ** (2 * k)
                for k in range(15)), F(0))


lam = F(9, 10)
error = F(1, 10**9)
assert F(5, 2) * F(4, 10**12) + (1 + 1 + lam) * F(4, 10**12) + F(34, 10) * F(3, 2) * F(1, 10**12) < error


def upper_g(n):
    u = pi0 * n / 364
    s = sine(u)
    c = cosine(u)
    half = cosine(u / 2)
    return (s * s if n <= 273 else 0) - half + s + lam * c + error


values = {n: upper_g(n) for n in range(1, 546)}


def top(lo, hi, count):
    assert hi - lo + 1 >= count
    return sum(sorted((values[n] for n in range(lo, hi + 1)), reverse=True)[:count], F(0))


common = (F(650) + (1 + lam) ** 2 / 4 + F(71, 100)
          + top(1, 90, 9) + top(91, 135, 3))

# R has four distinct sites with minimum d: 136 <= d <= 269.  The
# central high enclosure contains at most 2*d-272 sites, so h=8 forces d>=140.
cases = []
for d in range(140, 270):
    upper = common + top(d, 272, 4) + top(546 - d, 273 + d, 8)
    assert upper < F(6623, 10)
    cases.append((upper, d))

assert len(cases) == 130
assert F(1093, 2) + F(1274, 11) - F(11, 10192) > F(6623, 10)
worst, argmax_d = max(cases)
print(f"All {len(cases)} rational upper bounds are < 662.3.")
print(f"Worst rational upper bound: {float(worst):.9f}, at d={argmax_d}.")
