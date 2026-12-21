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
values = []
for h in range(6):
    m, low = 24 - h, 12
    surplus = m + h * (m + low) + m * (m + 1) // 2 - low * (low + 1) // 2 - (272 - h)
    values.append(surplus - h * (m - low))
    assert 2 * h - low - 1 <= -3
assert values == [-26, -26, -25, -23, -20, -16]


def joint_difference(h, low):
    m = 24 - h
    surplus = m + h * (m + low) + m * (m + 1) // 2 - low * (low + 1) // 2 - (272 - h)
    pressure = min(low, m - low) * min(h, max(low, m - low))
    return surplus - pressure


maxima = [max(joint_difference(h, low) for low in range(11, 25 - h)) for h in range(8)]
assert maxima == [-14, -15, -17, -17, -16, -14, -11, -4]
assert joint_difference(8, 11) == -2
assert F(7, 25) - F(71, 200) == -F(3, 40)
assert F(259, 200) + F(91, 100) ** 2 / 6 < F(43, 30)
assert F(11, 8) < F(43, 30)
assert F(1, 2) + F(1, 3) - F(1, 9) - F(1, 27) == F(37, 54)
assert 2 - F(7, 10) - F(3, 16) == F(89, 80)
base = F(650) + F(1, 16) + F(71, 100) - 11 * F(3, 40)
assert base + 4 * F(43, 30) + 9 * F(37, 54) == F(264739, 400) < F(6623, 10)
assert base + F(89, 80) + 4 * F(43, 30) + 8 * F(37, 54) == F(894071, 1350) < F(6623, 10)

maxima10 = [max(joint_difference(h, low) for low in range(10, 25 - h)) for h in range(8)]
assert maxima10 == [-3, -4, -6, -9, -13, -13, -11, -4]
assert [joint_difference(8, low) for low in (10, 11)] == [-7, -2]
assert joint_difference(9, 10) == -3


def location_bound(v):
    sine = v - v**3 / 6 + v**5 / 120
    cosine = 1 - v**2 / 2 + v**4 / 24 - v**6 / 720
    return sine**2 + sine - 1 + v**2 / 8 - cosine / 2


for site, angle, upper in [
    (85, F(147, 200), -F(9, 50)),
    (90, F(7771, 10000), -F(87, 1000)),
    (135, F(583, 500), F(3, 4)),
]:
    assert F(site * 22, 364 * 7) < angle
    assert 1 - angle**2 / 2 > 0
    assert location_bound(angle) < upper

base10 = F(650) + F(71, 100) + F(1, 16) - 5 * F(9, 50) - 5 * F(87, 1000)
case8 = base10 + 2 * F(3, 4) + 4 * F(43, 30) + 8 * F(37, 54)
case9 = base10 + F(3, 4) + 4 * F(43, 30) + 9 * F(37, 54)
case10 = base10 + 4 * F(43, 30) + 10 * F(37, 54)
assert all(value < F(6623, 10) for value in (case8, case9, case10))
print("All rational comparisons pass.")
