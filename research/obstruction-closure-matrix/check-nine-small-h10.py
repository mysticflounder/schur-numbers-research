"""Exact rational upper bound for the h=10, p=9 weighted profile.

The mathematical input is the weighted inequality W <= 650 + sum(f(a))
- C^2 - C from weighted-small-site-25.md, and its bound W > 6623/10.
All optimization and trigonometric error estimates below are rational.
"""
from fractions import Fraction as F
from math import factorial


def atan_sum(q, n):
    return sum((F((-1) ** k, (2 * k + 1) * q ** (2 * k + 1))
                for k in range(n)), F(0))

# Machin's identity pi = 16 atan(1/5) - 4 atan(1/239), together with
# the alternating-series bounds: 10 terms lower, 11 terms upper.
pi_lo = 16 * atan_sum(5, 10) - 4 * atan_sum(239, 11)
pi_hi = 16 * atan_sum(5, 11) - 4 * atan_sum(239, 10)
pi0 = F(3141592653589793, 10**15)
assert pi_lo < pi0 < pi_hi
assert pi_hi - pi_lo < F(1, 10**12)
assert pi_hi < F(22, 7)

# Truncated Taylor series through degree 29 (sine) and 28 (cosine).
# On |u| <= 5, both absolute errors are < 5^30/30! < 4*10^-12.
assert F(5**30, factorial(30)) < F(4, 10**12)

def sine(x):
    return sum((F((-1) ** k, factorial(2 * k + 1)) * x**(2 * k + 1)
                for k in range(15)), F(0))

def cosine(x):
    return sum((F((-1) ** k, factorial(2 * k)) * x**(2 * k)
                for k in range(15)), F(0))

t = F(39, 100)
error = F(1, 10**9)

def upper_g(n):
    u = pi0 * n / 364
    s = sine(u)
    c = cosine(u)
    half = cosine(u / 2)
    low_diagonal = s*s if n <= 273 else F(0)
    return low_diagonal - half + s + t*c + error

# The +error allowance exceeds the combined Taylor, argument and squaring
# errors: |pi-pi0|<10^-12, n/364<3/2, and |sin(u)|<=1.
# Specifically the Lipschitz constants for sin^2, cos(u/2), sin and
# t*cos are at most 1, 1/2, 1 and 39/100 respectively.
assert F(5, 2) * F(4, 10**12) + (1 + 1 + t) * F(4, 10**12) + F(289, 100) * F(3, 2) * F(1, 10**12) < error

def top(lo, hi, count):
    ranked = sorted(((upper_g(n), n) for n in range(lo, hi + 1)), reverse=True)
    return ranked[:count]

small = top(1, 90, 9)
other_low = top(91, 272, 5)
high = top(274, 545, 10)
# Endpoint f(546)+t*cos(3pi/2) = sqrt(2)/2 < 71/100.
upper = F(650) + (1+t)**2/4 + F(71, 100) + sum(
    (value for value, _ in small + other_low + high), F(0))
assert upper < F(6623, 10)
print('p=9 h=10 weighted upper < 662.3:', float(upper))
print('small sites selected by rational upper-bound ranking:', sorted(n for _, n in small))
print('other-low sites selected by rational upper-bound ranking:', sorted(n for _, n in other_low))
print('high sites selected by rational upper-bound ranking:', sorted(n for _, n in high))
