"""Generate short NoFive certificates. Independent replay uses check-pulls.pl."""
from itertools import product
from math import gcd
from pathlib import Path
import subprocess


def fold(q):
    r = q % 546
    return min(r, 546 - r)


def pullbacks(A, D):
    fixed = {fold(a): 546 - a for a in A}
    splits = set(fixed).union(D)
    # Keep one multiplier per set of folded triples with two split occurrences.
    groups = {}
    for u in range(1, 273):
        if gcd(u, 546) > 3:
            continue
        labels = [fold(u * i) for i in range(162)]
        indices = [i for i, m in enumerate(labels) if m in splits]
        triples = set()
        for x in indices:
            for y in indices:
                for z in (x + y, x - y):
                    if 0 < z <= 161:
                        triples.add(tuple(sorted([labels[x], labels[y], labels[z]])))
        groups.setdefault(frozenset(triples), u)
    for selection in product(*[(d, 546 - d) for d in D]):
        orient = fixed | dict(zip(D, selection))
        cache = {}
        for group, u in groups.items():
            candidates = set()
            for triple in group:
                if triple not in cache:
                    sites = frozenset(
                        x
                        for m in triple
                        for x in ((orient[m],) if m in splits else (m, 546 - m))
                    )
                    cache[triple] = sites if allowed(sites, D) else None
                if cache[triple] is not None:
                    candidates.add(cache[triple])
            yield (u, *selection), candidates


def allowed(sites, D):
    return all(d not in sites or 546 - d not in sites for d in D) and all(
        x + y not in sites for x in sites for y in sites
    )


def certificate(A, D):
    choices = sorted(pullbacks(A, D), key=lambda p: (len(p[1]), p[0]))
    cls = {}
    steps = []
    while True:
        for key, candidates in choices:
            common = None
            for subset in candidates:
                sites = frozenset().union(*(cls.get(x, (x,)) for x in subset))
                if not allowed(sites, D):
                    continue
                common = sites if common is None else common & sites
                if not common:
                    break
            if common is None:
                return steps + [key]
            if len(common) >= 2 and any(cls.get(x) != common for x in common):
                for x in common:
                    cls[x] = common
                steps.append(key)
                break
        else:
            raise ValueError(f"no certificate for {A}")


def main():
    census = Path(__file__).with_name("blockers.pl")
    data = subprocess.check_output(["perl", census], text=True)
    for row in data.splitlines()[1:]:
        a, b, c, hit, *D = map(int, row.split())
        if hit:
            proof = certificate([a, b, c], D)
            print(a, b, c, *(z for key in proof for z in key))


if __name__ == "__main__":
    main()
