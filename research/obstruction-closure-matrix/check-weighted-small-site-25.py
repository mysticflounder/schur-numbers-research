"""Check rational comparisons in weighted-small-site-25.md."""

from fractions import Fraction as F

v = F(79, 100)
q = v - v**3 / 6 + v**5 / 120
assert q == F(852469256399, 1200000000000)
assert q < F(711, 1000)
assert 1 - v**2 / 8 == F(73759, 80000)
assert F(711, 1000) ** 2 + F(711, 1000) - F(73759, 80000) < F(3, 10)
assert 1 - v**2 / 2 > 0
assert F(90 * 22, 364 * 7) < v
assert F(3, 20) < F(39, 100) ** 2
assert F(1093, 2) + F(1274, 11) - F(11, 10192) > 662
assert F(65897, 100) + F(811, 1000) ** 2 / (4 * F(841, 10000)) < 661
print("All rational comparisons pass.")
