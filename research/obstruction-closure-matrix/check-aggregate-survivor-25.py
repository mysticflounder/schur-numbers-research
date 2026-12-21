"""Check a nonsaturated set against selected terminal aggregate bounds."""

from itertools import combinations_with_replacement

N = 546
A = set(range(91, 99)) | set(range(230, 242)) | set(range(274, 278)) | {N}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def sum_free(sites):
    return all(a + b not in sites for a, b in combinations_with_replacement(sorted(sites), 2))


def main():
    require(len(A) == 25 and N in A and sum_free(A), "set or sum-free check failed")
    C = {a for a in A if a <= 272}
    L = {a for a in C if a <= 135}
    R = C - L
    H = {a for a in A if 274 <= a <= 545}
    p = sum(a <= 90 for a in A)
    q = sum(364 <= a <= 545 for a in A)
    k, m, l, r, h = len(A), len(C), len(L), len(R), len(H)
    E = sum(a % 2 == 0 for a in A)
    o = k - E
    require((p, q, m, l, r, h, E, o) == (0, 0, 20, 8, 12, 4, 13, 12),
            "unexpected set profile")

    choose2 = lambda n: n * (n - 1) // 2
    target = set(range(274, 546)) - H
    endpoint = {N - c for c in C if 274 <= N - c <= 545}
    cross_occurrences = [x for b in H for c in C for x in (b - c, b + c)
                         if 274 <= x <= 545]
    cross = set(cross_occurrences)
    low_occurrences = [a + b for a, b in combinations_with_replacement(sorted(C), 2)
                       if 274 <= a + b <= 545]
    low_sums = set(low_occurrences)
    covered = endpoint | cross | low_sums
    require(covered <= target and (len(target), len(endpoint), len(cross), len(low_sums),
                                   len(covered)) == (268, 20, 26, 42, 88),
            "unexpected high-blocker coverage")

    bad_pairs = {(a, b) for a, b in combinations_with_replacement(sorted(C), 2)
                 if a + b <= 273 and not (a in L and b in L)}
    D = sum(max(0, h - (272 - 2*c)) for c in L)
    D += sum(max(0, h - 2*(272-c)) for c in R)
    slack = m + h*(m+l) + choose2(m+1) - choose2(l+1) - len(target)
    pressure = min(l, r) * min(h, max(l, r))
    boundary = sum(c+d in (272, 273) for c in L for d in R)
    require((slack, pressure, D, len(bad_pairs), boundary) == (38, 32, 0, 0, 0),
            "unexpected deficits or slack")
    require(slack >= pressure and slack >= D + len(bad_pairs), "deficit bound failed")
    require(max(l, r)*slack >= max(l, r)*pressure + boundary*max(max(l, r), h),
            "boundary bound failed")
    require(546-k <= choose2(k)+choose2(m+1)+m*h+E, "global capacity failed")
    require(273-o <= 2*o*E+E and o*(2*E-1) >= 136, "odd-site bound failed")
    require((l-h)**2+l+h <= k*k+k-546, "quadratic bound failed")
    require(215*p+75*h+200*q < 4392 and p <= 9, "weighted profile bound failed")
    require(h <= 13 and (h > 5 or l <= 11), "size-25 bounds failed")

    admissible = [x for x in range(1, N+1) if x not in A and sum_free(A | {x})]
    require(len(admissible) == 354 and len(target - covered) == 180,
            "unexpected insertion or uncovered-site count")
    require(set(admissible) & target == target - covered,
            "high-site blockers disagree with direct insertability")
    print("sum-free: 25 sites; 354 insertable sites; not saturated")
    print("high targets: 268; blocked: 88; uncovered: 180")
    print("slack 38; overlap pressure 32; D=Z=t=0; checked listed aggregate bounds")


if __name__ == "__main__":
    main()
