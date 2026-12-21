"""Check the high-site sharpness witness and three scaled-prefix hits."""


def triple(sites):
    for a in sites:
        for b in sites:
            if a <= b and a + b in sites:
                return a, b, a + b
    return None


def check(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    sites = {91, 546} | set(range(274, 365)) | set(range(456, 546))
    high = sites.intersection(range(274, 546))
    check(len(sites) == 183 and len(high) == 181, "wrong size")
    check(triple(sites) is None, "not sum-free")
    missing = [z for z in range(1, 547)
               if z not in sites and triple(sites | {z}) is None]
    check(not missing, f"unblocked insertions: {missing}")
    for d in (1, 2, 3):
        check(any(j * d in sites for j in range(1, 162)), f"missing hit for {d}")
    print("183 sites; 181 high; sum-free and saturated; all three scaled prefixes hit")


if __name__ == "__main__":
    main()
