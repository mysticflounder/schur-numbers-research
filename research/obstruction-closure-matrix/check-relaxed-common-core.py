"""Check the relaxed common-core witness and its translated domains."""

from itertools import combinations_with_replacement

LOW = "1223434542455552253333224444433335225555425543432235454243435522434342434323424545455343524545324343424245454"
UPPER = (
    "414142414141213131221313415151521515122141412141412251512135131321313122131312"
    "414141414141414141414151412515151213131221313121515151214121414141414141424"
    "145434131312213122131351515151221514121414141414141414141414131221"
)


def triples(sites):
    members = set(sites)
    return [(x, y, x + y) for x, y in combinations_with_replacement(sites, 2)
            if x + y in members]


def main():
    sites = list(range(1, 110)) + list(range(220, 439))
    if len(LOW) != 109 or len(UPPER) != 219 or set(LOW + UPPER) != set("12345"):
        raise SystemExit("invalid witness length or colours")
    colours = dict(zip(sites, LOW + UPPER))
    all_triples = triples(sites)
    low50 = [t for t in all_triples if t[2] <= 50]
    mixed = [t for t in all_triples if t[0] <= 109 and t[1] >= 220]
    later_low = [t for t in all_triples if 51 <= t[2] <= 109]
    def bad(t):
        return colours[t[0]] == colours[t[1]] == colours[t[2]]
    violations = [t for t in later_low if bad(t)]
    if (len(all_triples), len(low50), len(mixed), len(violations)) != (20846, 625, 17876, 92):
        raise SystemExit("unexpected triple or violation count")
    if any(bad(t) for t in low50 + mixed):
        raise SystemExit("relaxed constraint violated")
    for a in range(110, 129):
        shift = 2 * a - 220
        mapping = {x: x if x <= 109 else x + shift for x in sites}
        translated = sorted(mapping.values())
        terminal = set(range(a, 2 * a)) | set(range(4 * a - 1, 547))
        if set(translated) & terminal:
            raise SystemExit(f"translated domain intersects B_{a}")
        if {tuple(mapping[x] for x in t) for t in all_triples} != set(triples(translated)):
            raise SystemExit(f"triples not preserved for a={a}")
    print("verified 328 sites, 625 low-prefix and 17876 mixed triples")
    print("found 92 low-only violations with sums 51..109; checked 19 translations")


if __name__ == "__main__":
    main()
