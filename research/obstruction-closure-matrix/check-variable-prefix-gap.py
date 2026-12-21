"""Check a partial five-colouring on [1,50] union [220,438]."""

from itertools import combinations_with_replacement

PREFIX = "15341421334221221445333155133155424212243412414551"
UPPER = (
    "223351434554141355122434225122255434415533315533221223551433354141355122434"
    "123522155434415513315532222223551431354141355122132123122155144415513315532"
    "242221551331554444155122132123522155144415513315532222223551333551444"
)


def main():
    sites = list(range(1, 51)) + list(range(220, 439))
    word = PREFIX + UPPER
    if len(PREFIX) != 50 or len(UPPER) != 219 or set(word) != set("12345"):
        raise SystemExit("invalid witness length or colours")
    colours = dict(zip(sites, word))
    triples = 0
    for x, y in combinations_with_replacement(sites, 2):
        z = x + y
        if z in colours:
            triples += 1
            if colours[x] == colours[y] == colours[z]:
                raise SystemExit(f"monochromatic triple: {x}, {y}, {z}")
    if triples != 10300:
        raise SystemExit(f"unexpected induced triple count: {triples}")
    print(f"verified {len(sites)} sites and {triples} induced triples")


if __name__ == "__main__":
    main()
