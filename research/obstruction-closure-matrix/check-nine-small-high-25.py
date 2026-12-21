"""Check exact profile and rational arithmetic in nine-small-high-25.md."""

from fractions import Fraction as F


def joint_difference(h, low):
    m = 24 - h
    surplus = m + h * (m + low) + m * (m + 1) // 2 - low * (low + 1) // 2 - (272 - h)
    pressure = min(low, m - low) * min(h, max(low, m - low))
    return surplus - pressure


maxima = [max(joint_difference(h, low) for low in range(9, 25 - h)) for h in range(8)]
assert maxima == [7, 6, 4, 1, -3, -8, -11, -4]
survivors = [(h, low) for h in range(8) for low in range(9, 25 - h) if joint_difference(h, low) >= 0]
assert survivors == [(0, 9), (1, 9), (2, 9), (3, 9)]
capacities = []
for h in range(3):
    m, r = 24 - h, 15 - h
    upper = m + h * (m + 9) + 89 + r * (r + 1) // 2
    capacities.append(upper)
    assert upper < 272 - h
assert capacities == [233, 249, 264]
assert 21 + 3 * (21 + 9) + 12 * 13 // 2 == 189
assert 269 - 189 == 80
assert (80 + 12 - 1) // 12 == 7
assert 189 + 89 - 3 * 7 == 257 < 269

v = F(39, 50)
assert F(90 * 22, 364 * 7) < v
sine = v - v**3 / 6 + v**5 / 120
cosine = 1 - v**2 / 2 + v**4 / 24 - v**6 / 720
assert sine < F(704, 1000)
assert 1 - v**2 / 8 == F(18479, 20000)
assert cosine > F(71, 100)
small = 1 - F(71, 100) ** 2 + F(3, 4) * F(71, 100) + F(704, 1000) - F(18479, 20000)
assert small == F(16169, 20000) < F(81, 100)
assert F(4, 3) + (F(5, 12) ** 2) / 6 == F(1177, 864)
assert F(707, 1000) ** 2 < F(1, 2)
assert (1 - F(707, 1000)) / 2 < F(383, 1000) ** 2
y = F(383, 1000)
assert -F(3, 4) + y + F(3, 2) * y**2 - y**3 == -F(203148387, 1000000000) < -F(1, 5)
upper = F(650) + F(49, 64) + F(71, 100) + 9 * F(81, 100) + 4 * F(1177, 864) - F(11, 5)
assert upper == F(5719807, 8640) < F(6623, 10)
assert F(1093, 2) + F(1274, 11) - F(11, 10192) > F(6623, 10)
print("All exact profile and rational checks pass.")
