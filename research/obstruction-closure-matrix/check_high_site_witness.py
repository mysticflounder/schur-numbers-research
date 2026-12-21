"""Check a maximal sum-free terminal set with exactly one additional high site.

Run with: uv run --no-project python research/obstruction-closure-matrix/check_high_site_witness.py
"""


def has_triple(sites):
    """Return whether x + y = z occurs with x, y, z in sites and x <= y."""
    ordered = sorted(sites)
    site_set = set(ordered)
    return any(x + y in site_set for i, x in enumerate(ordered)
               for y in ordered[i:])


def main():
    terminal = set(range(1, 272, 2)) | {544, 546}
    assert len(terminal) == 138
    assert 546 in terminal
    assert [x for x in terminal if 274 <= x <= 545] == [544]
    assert not has_triple(terminal)

    admissible_insertions = [
        z for z in range(1, 547)
        if z not in terminal and not has_triple(terminal | {z})
    ]
    assert admissible_insertions == []
    print("138 sites; sum-free; saturated; exactly one high site: 544")


if __name__ == "__main__":
    main()
