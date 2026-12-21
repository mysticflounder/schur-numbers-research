"""Check the nonsaturated near-critical size-25 example."""

from itertools import combinations_with_replacement

L = {5, 75, 77, 79, 81, 83, 85, 87, 89, 91, 93, 95}
R = {265, 267, 269, 271}
H = {375, 377, 379, 381, 383, 385, 387, 389}
C = L | R
A = C | H | {546}
HIGH = set(range(274, 546))


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def sum_free(sites):
    return all(x+y not in sites for x, y in combinations_with_replacement(sorted(sites), 2))


def main():
    require((len(A), len(L), len(R), len(H), sum(x <= 90 for x in A)) ==
            (25, 12, 4, 8, 9) and sum_free(A), "set or profile check failed")
    edges = {(c, d) for c in L for d in R if c+d >= 274}
    require(len(edges) == 46, "unexpected edge count")
    require(all(b-d not in HIGH and b+d not in HIGH for b in H for d in R),
            "a large-low pair is not deficient")
    require(all(b-c in HIGH and b+c in HIGH for b in H for c in L),
            "a small-low pair is not double-eligible")
    require(min(H) >= 546-min(R) and max(H) <= 273+min(R), "enclosure failed")
    cross = [x for b in H for c in C for x in (b-c, b+c) if x in HIGH]
    low = [a+b for a, b in combinations_with_replacement(sorted(C), 2) if a+b in HIGH]
    endpoint = {546-c for c in C if 546-c in HIGH}
    bad = [(a, b) for a, b in combinations_with_replacement(sorted(C), 2)
           if a+b <= 273 and not (a in L and b in L)]
    D = sum(max(0, len(H)-(272-2*c)) for c in L)
    D += sum(max(0, len(H)-2*(272-c)) for c in R)
    actual_loss = len(H)*(len(C)+len(L))-len(cross)
    slack = (len(C)+len(H)*(len(C)+len(L)) + len(C)*(len(C)+1)//2
             - len(L)*(len(L)+1)//2 - (272-len(H)))
    covered = set(cross) | set(low) | endpoint
    require((D, actual_loss, len(bad), slack, len(covered)) == (8, 32, 2, 34, 88),
            "unexpected deficit, slack, or coverage")
    insertable = {x for x in range(1, 547) if x not in A and sum_free(A | {x})}
    require(len(insertable) == 357 and len(insertable & HIGH) == 176,
            "unexpected insertion counts")
    require(insertable & HIGH == HIGH - H - covered, "high blocker mismatch")
    print("verified sum-free 25-site set; D=8, actual high-low loss=32, Z=2, S=34")
    print("46 edges; 88 of 264 high targets blocked; 176 high and 357 total insertable")


if __name__ == "__main__":
    main()
