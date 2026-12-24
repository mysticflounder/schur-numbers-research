"""Classify modular sums in the 23 locked patterns. Only uses the standard library."""

import json
from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import gcd, prod
from pathlib import Path

from scan import forbidden
from three_source import patterns, require

HERE = Path(__file__).resolve().parent
M = 546
OLD = HERE.parent / "independent-site-family/packing3072/locked-check.out"
UNITS = [i for i in range(1, M) if gcd(i, M) == 1]


def model(core):
    """Each event is (sites, colour, value). It fires if every listed site
    has the given colour. Negative values forbid that joint assignment.
    """
    fixed = [sum(1 << i for i, p in enumerate(core, 1) if p == c) for c in range(6)]
    banned = [forbidden(x) for x in fixed]
    domains = {}
    for i, p in enumerate(core, 1):
        choices = {c + 1 for c, mask in enumerate(banned) if not mask >> i & 1}
        domains[i] = choices if p == 6 else {p + 1}
        require(domains[i] and domains[i] <= choices, f"inconsistent pin at {i}")
    domains[0] = set()  # skip the zero residue
    free = {i for i in domains if len(domains[i]) > 1}
    ordinary, wraps = set(), []
    for x in range(1, M):
        for y in range(x, M):
            z = (x + y) % M
            for c in sorted(domains[x] & domains[y] & domains[z]):
                ids = frozenset(free.intersection((x, y, z)))
                if x + y < M:
                    require(ids, "ordinary sum on pins")
                    ordinary.add((ids, c, -1))
                else:
                    wraps.append((ids, c, (x, y, z)))
    return domains, sorted(ordinary, key=lambda e: (sorted(e[0]), e[1])), wraps


def components(nodes, events):
    groups = {i: {i} for i in nodes}
    for ids, _, _ in events:
        together = set().union(*(groups[i] for i in ids))
        for i in together:
            groups[i] = together
    return [frozenset(g) for i, g in groups.items() if i == min(g)]


def histogram(domains, events, combine):
    """Sum over colours at a site and multiply across disconnected components.
    Keys combine by adding exponents, or by union of excluded unit masks.
    """
    nodes = frozenset(i for i in domains if len(domains[i]) > 1)

    def branch(active, pending, assignments):
        result = Counter()
        for fixed in assignments:
            remaining, shift = [], 0
            for ids, c, weight in pending:
                if ids and ids.isdisjoint(fixed):
                    remaining.append((ids, c, weight))
                elif any(i in fixed and fixed[i] != c for i in ids):
                    continue
                elif rest := ids.difference(fixed):
                    remaining.append((rest, c, weight))
                elif weight < 0:
                    break
                else:
                    shift = combine(shift, weight)
            else:
                for key, n in visit(active.difference(fixed), tuple(remaining)).items():
                    result[combine(key, shift)] += n
        return result

    @cache
    def visit(active, pending):
        if not pending:
            return {0: prod(len(domains[i]) for i in active)}
        bans = defaultdict(set)
        for ids, c, weight in pending:
            if weight < 0 and len(ids) == 1:
                bans[next(iter(ids))].add(c)
        forced = {}
        for i, excluded in bans.items():
            choices = domains[i] - excluded
            if not choices:
                return {}
            if len(choices) == 1:
                forced[i] = next(iter(choices))
        if forced:
            return branch(active, pending, [forced])

        parts = components(active, pending)
        if len(parts) > 1:
            result = {0: 1}
            for group in sorted(parts, key=len):
                local = tuple(e for e in pending if not e[0].isdisjoint(group))
                sub = visit(group, local)
                if not sub:
                    return {}
                merged = Counter()
                for u, a in result.items():
                    for v, b in sub.items():
                        merged[combine(u, v)] += a * b
                result = merged
            return result

        degree = Counter(i for ids, _, _ in pending for i in ids)
        site = max(sorted(active), key=lambda i: degree[i] / len(domains[i] - bans[i]))
        return branch(active, pending, [{site: c} for c in domains[site] - bans[site]])

    # The empty assignment evaluates events with empty support, including pins.
    result = branch(nodes, events, [{}])
    visit.cache_clear()
    return result


def spectra(domains, ordinary, wraps):
    # Pack (matching pairs, modular sums) in a single exponent with no carry.
    stride = len(wraps) + 1
    counts = ordinary + [(ids, c, 1) for ids, c, _ in wraps]
    for x in range(1, 273):
        pair = (x, M - x)
        for c in domains[x] & domains[M - x]:
            ids = frozenset(i for i in pair if len(domains[i]) > 1)
            counts.append((ids, c, stride))
    packed = histogram(domains, counts, int.__add__)
    joint = {(272 - n // stride, n % stride): a for n, a in packed.items()}

    # Multiplying sites by the inverse unit must keep each modular sum wrapped.
    inverse = [pow(u, -1, M) for u in UNITS]
    masks = ordinary.copy()
    for ids, c, (x, y, _) in wraps:
        bad = sum(
            1 << j for j, i in enumerate(inverse) if (i * x) % M + (i * y) % M < M
        )
        masks.append((ids, c, bad))
    units = histogram(domains, masks, int.__or__)
    return joint, units


def satisfiable(domains, clauses, assumed):
    """A clause forbids one simultaneous assignment of its (site, colour) pairs."""
    choices = domains.copy()
    for i, c in assumed:
        if c not in choices[i]:
            return False
        choices[i] = {c}

    def search(available, pending):
        while True:
            remaining = []
            changed = False
            for clause in pending:
                if any(c not in available[i] for i, c in clause):
                    continue
                rest = [(i, c) for i, c in clause if len(available[i]) > 1]
                if not rest:
                    return False
                if len(rest) == 1:
                    i, c = rest[0]
                    available[i] = available[i] - {c}
                    changed = True
                else:
                    remaining.append(rest)
            pending = remaining
            if not changed:
                break
        if not pending:
            return True
        # If a site has a colour mentioned by no remaining clause, assigning
        # that colour discharges every constraint involving the site.
        used = defaultdict(set)
        for clause in pending:
            for i, c in clause:
                used[i].add(c)
        safe = {i for i in used if available[i] - used[i]}
        if safe:
            return search(
                available, [q for q in pending if all(i not in safe for i, _ in q)]
            )
        i = min(used, key=lambda v: len(available[v]))
        return any(search(available | {i: {c}}, pending) for c in available[i])

    return search(choices, clauses)


def project(domains, clauses, keep):
    """Eliminate a hidden site by forbidding each way to block all its colours."""
    clauses = set(clauses)
    hide = set(domains) - keep
    while hide:
        indexed = defaultdict(list)
        for clause in clauses:
            for literal in clause:
                indexed[literal].append(clause)
        site = min(
            hide, key=lambda i: (prod(len(indexed[i, c]) for c in domains[i]), i)
        )
        hide.remove(site)
        choices = [indexed[site, c] for c in domains[site]]
        clauses.difference_update(*choices)
        for group in product(*choices):
            new = frozenset((i, c) for q in group for i, c in q if i != site)
            if len(dict(new)) == len(new) and not any(q <= new for q in clauses):
                clauses = {q for q in clauses if not q > new}
                clauses.add(new)
    return sorted(sorted(q) for q in clauses)


def formula(domains, ordinary, wraps):
    initial = {i: cs for i, cs in domains.items() if len(cs) > 1}
    raw = {frozenset((i, c) for i in ids) for ids, c, _ in ordinary}
    real = {
        i: {c for c in cs if satisfiable(initial, raw, [(i, c)])}
        for i, cs in initial.items()
    }
    require(all(real.values()), "empty domain")
    varying = {i: cs for i, cs in real.items() if len(cs) > 1}
    clauses = {
        frozenset((i, c) for i, c in q if i in varying)
        for q in raw
        if all(c in real[i] for i, c in q)
    }
    rules = []
    for ids, c, triple in wraps:
        if not all(c in real[i] for i in ids):
            continue
        tests = sorted(ids.intersection(varying))
        if satisfiable(varying, clauses, [(i, c) for i in tests]):
            rules.append([*triple, c, tests])
    support = {i for *_, tests in rules for i in tests}
    reduced = project(varying, clauses, support)
    choices = {i: sorted(varying[i]) for i in sorted(support)}

    # Necessity of each input. Seek two assignments differing only there.
    # To switch i to an alternate colour, every clause mentioning that
    # alternative must already be avoided by the other sites.
    for i in support:
        for _, _, _, c, tests in rules:
            if i not in tests:
                continue
            for alt in varying[i] - {c}:
                extra = [
                    [lit for lit in q if lit[0] != i] for q in clauses if (i, alt) in q
                ]
                if satisfiable(varying, list(clauses) + extra, [(v, c) for v in tests]):
                    break
            else:
                continue
            break
        else:
            raise ValueError(f"no single-site witness for {i}")
    # A site can be changed without touching even the hidden sites unless
    # some attainable setting of the other sites blocks one of its colours.
    interchangeable = []
    for i in sorted(support):
        if not any(
            satisfiable(varying, clauses, [(j, c) for j, c in q if j != i])
            for q in clauses
            if i in dict(q)
        ):
            interchangeable.append(i)
    return {
        "domains": choices,
        "forbid": reduced,
        "interchangeable": interchangeable,
        "sums": rules,
    }


def routes(info):
    """Check each possible combination of sites used by the two-sum tests."""
    domains, clauses, rules = info["domains"], info["forbid"], info["sums"]
    domains = {i: set(cs) for i, cs in domains.items()}
    pairs = {(x, y) for x, y, _, _, _ in rules}
    tests = {}
    for p in range(183, 273):
        direct = [(p, 364), (M - p, M - p)]
        if all(t in pairs for t in direct):
            tests[str(p)] = direct
    for p, j in [(269, 196), (257, 238)]:
        indirect = [(p, M - j), (j, 364), (M - p, M - p)]
        if all(t in pairs for t in indirect):
            tests[f"{p}/{j}"] = indirect
    selected = {t for test in tests.values() for t in test}
    relevant = [(x, y, c, ids) for x, y, z, c, ids in rules if (x, y) in selected]
    sites = sorted({i for _, _, _, ids in relevant for i in ids})
    outputs = set()
    for values in product(*(domains[i] for i in sites)):
        pick = dict(zip(sites, values))
        if not satisfiable(domains, clauses, pick.items()):
            continue
        present = {
            (x, y) for x, y, c, ids in relevant if all(pick[i] == c for i in ids)
        }
        outputs.add(tuple(key for key in tests if present.issuperset(tests[key])))
    return sorted(outputs)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--write", action="store_true", help="regenerate the tracked catalogue"
    )
    parser.add_argument(
        "--details", type=Path, help="output directory for full histograms"
    )
    args = parser.parse_args()
    expected = list(map(int, OLD.read_text().splitlines()[2].split()[4:]))
    require(len(expected) == 23, "expected locked-check counts in pattern order")
    catalogue = {}
    if args.details:
        args.details.mkdir(parents=True, exist_ok=True)
    total = violations = 0
    for k, core, _ in patterns():
        data = model(core)
        info = formula(*data)
        tests = routes(info)
        require(all(len(row) == 1 for row in tests), f"route coverage for {k}")
        info["routes"] = [row[0] for row in tests]
        require(all(2 <= len(q) <= 3 for q in info["forbid"]), "constraint arity")
        joint, units = spectra(*data)
        n = sum(joint.values())
        require(n == sum(units.values()) == expected[k - 1], f"family {k} total")
        require(
            all(s >= 2 and 2 <= b <= s * (s + 1) // 2 - 1 for s, b in joint), "bounds"
        )
        count = sum(a for (s, b), a in joint.items() if b >= 2 * s)
        total += n
        violations += count
        info["counts"] = {
            "completions": n,
            "violations": count,
            "max_s": max(s for s, b in joint),
            "max_b": max(b for s, b in joint),
            "max_b_minus_2s": max(b - 2 * s for s, b in joint),
            "unit_sets": len(units),
            "unit_counts": sorted({len(UNITS) - m.bit_count() for m in units}),
        }
        catalogue[k] = info
        if args.details:
            (args.details / f"counts-{k}.tsv").write_text(
                "s\tb\twords\n"
                + "".join(f"{s}\t{b}\t{a}\n" for (s, b), a in sorted(joint.items()))
            )
            with (args.details / f"units-{k}.tsv").open("w") as out:
                print("units\twords", file=out)
                for mask, a in sorted(units.items()):
                    good = [str(u) for j, u in enumerate(UNITS) if not mask >> j & 1]
                    print(",".join(good), a, sep="\t", file=out)
    path = HERE / "modular-families.json"
    rows = []
    for k, info in catalogue.items():
        fields = [f'    "{key}": {json.dumps(value)}' for key, value in info.items()]
        rows.append(f'  "{k}": {{\n' + ",\n".join(fields) + "\n  }")
    text = "{\n" + ",\n".join(rows) + "\n}\n"
    if args.write:
        path.write_text(text)
    else:
        require(path.read_text() == text, "catalogue mismatch")
    print(f"{len(catalogue)} families, {violations} violations in {total} completions")


if __name__ == "__main__":
    main()
