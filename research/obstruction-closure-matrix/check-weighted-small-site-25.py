"""Check rational comparisons in weighted-small-site-25.md."""

from fractions import Fraction as F

v = F(39, 50)
q = v - v**3 / 6 + v**5 / 120
assert q == F(8791424733, 12500000000)
assert q < F(704, 1000)
assert 1 - v**2 / 8 == F(18479, 20000)
assert F(704, 1000) ** 2 + F(704, 1000) - F(18479, 20000) < F(7, 25)
cosine_lower = 1 - v**2 / 2 + v**4 / 24 - v**6 / 720
assert cosine_lower == F(888637703471, 1250000000000)
assert cosine_lower > F(71, 100)
assert 1 - v**2 / 2 > 0
assert F(90 * 22, 364 * 7) < v
assert F(1093, 2) + F(1274, 11) - F(11, 10192) > F(6623, 10)
upper = F(65025, 100) + F(71, 100) - 13 * F(57, 50) + 11 * F(55, 24)
assert upper == F(396809, 600) < 662
assert F(122, 75) < F(5, 3)
assert F(66555, 100) - 6 * F(13, 24) == F(6623, 10)
print("All rational comparisons pass.")
