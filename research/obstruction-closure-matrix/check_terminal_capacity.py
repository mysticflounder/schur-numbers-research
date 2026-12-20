"""Replay the terminal histogram capacity checks in terminal-saturation.md."""

from itertools import product


# For each terminal population and resolution, bit i selects target interval i.
# The final singleton {546} contributes blockers but is never a target.
CERT = {
    23: {
        4: [15, 2, 4, 8, 14, 12],
        8: [255, 8, 32, 64, 128, 254, 252],
    },
    24: {
        4: [15, 2, 4, 8, 7, 14, 12],
        8: [
            255, 2, 4, 8, 16, 32, 64, 128, 127, 254, 63, 126, 252, 62,
            241, 242, 248, 60, 226, 240, 56, 224, 192,
        ],
        16: [
            65535, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096,
            8192, 16384, 32768, 65534, 16383, 65523, 65529, 65532, 16382,
            32764, 65521, 65528, 16380, 53244, 65520, 65504,
        ],
    },
}

# (terminal population, resolution) -> (profiles tested, profiles retained)
EXPECTED_COUNTS = {
    (23, 4): (2300, 1),
    (23, 8): (360, 0),
    (24, 4): (2600, 316),
    (24, 8): (255646, 37),
    (24, 16): (80292, 0),
}


def compositions(total, parts):
    """Yield each ordered split of total into nonnegative counts."""
    if parts == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in compositions(total - first, parts - 1):
            yield (first,) + rest


def refinements(rows):
    """Split each parent count between its two child intervals."""
    for row in rows:
        for lefts in product(*(range(count + 1) for count in row)):
            yield tuple(
                child
                for count, left in zip(row, lefts)
                for child in (left, count - left)
            )


def get_tests(m, masks):
    """Precompute the contributions whose output intervals meet each target."""
    buckets = [(1 + 545 * i // m, 545 * (i + 1) // m) for i in range(m)]
    buckets.append((546, 546))
    tests = []
    for mask in masks:
        target = [bucket for i, bucket in enumerate(buckets) if mask & (1 << i)]
        required = sum(hi - lo + 1 for lo, hi in target)

        def intersects(lo, hi):
            return lo <= hi and any(lo <= end and start <= hi for start, end in target)

        cross = []
        sums = []
        gaps = []
        linear = []
        for i, (a, b) in enumerate(buckets):
            # Distinct buckets are disjoint and sorted, so all differences
            # from the later bucket to the earlier one are positive.
            for j in range(i + 1, len(buckets)):
                c, d = buckets[j]
                weight = int(intersects(a + c, b + d)) + int(intersects(c - b, d - a))
                if weight:
                    cross.append((i, j, weight))

            if intersects(2 * a, 2 * b):
                sums.append(i)
            if intersects(1, b - a):
                gaps.append(i)

            # Each site can contribute itself and half its value if even.
            weight = int(intersects(a, b)) + int(intersects((a + 1) // 2, b // 2))
            if weight:
                linear.append((i, weight))
        tests.append((required, cross, sums, gaps, linear))
    return tests


def keep(row, tests):
    """Reject a profile if even its upper bound fails to cover a target."""
    counts = row + (1,)  # The terminal colour always contains 546.
    for required, cross, sums, gaps, linear in tests:
        # Unordered sums allow repetition. Positive gaps require distinct sites.
        capacity = (
            sum(counts[i] * counts[j] * weight for i, j, weight in cross)
            + sum(counts[i] * (counts[i] + 1) // 2 for i in sums)
            + sum(counts[i] * (counts[i] - 1) // 2 for i in gaps)
            + sum(counts[i] * weight for i, weight in linear)
        )
        if capacity < required:
            return False
    return True


def main():
    stages = [(k, m) for k, steps in CERT.items() for m in steps]
    if stages != list(EXPECTED_COUNTS):
        raise SystemExit(f"Unexpected replay stages: {stages}")

    for k, steps in CERT.items():
        rows = compositions(k - 1, 4)
        for m, masks in steps.items():
            tests = get_tests(m, masks)
            retained = []
            tested = 0
            for row in rows:
                tested += 1
                if keep(row, tests):
                    retained.append(row)
            print(k, m, tested, len(retained), flush=True)
            expected = EXPECTED_COUNTS[k, m]
            if (tested, len(retained)) != expected:
                raise SystemExit(
                    f"Population {k}, resolution {m}: expected {expected}, "
                    f"got {(tested, len(retained))}"
                )
            rows = refinements(retained)
        if retained:
            raise SystemExit(f"Population {k} still has surviving profiles")


if __name__ == "__main__":
    main()
