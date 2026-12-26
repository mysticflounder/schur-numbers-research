# Independent flow check for residues modulo four

**EMPIRICALLY VERIFIED.** Starting from the 45 pairs of odd counts
after the [parity price check](README.md), the [flow replay](residue-replay.cpp)
visits 100,972 tables and retains 50,767. The [receipt](residue-replay.out)
lists each profile. Exactly four profiles fail to reach 544 units of
flow on every table.

| Odd lows | Odd highs | Tables | Best flow |
| ---: | ---: | ---: | ---: |
| 1 | 8 | 1,386 | 542 |
| 2 | 7 | 1,920 | 541 |
| 3 | 6 | 2,268 | 542 |
| 5 | 3 | 2,016 | 541 |

**EMPIRICALLY VERIFIED.** A separate [cut checker](residue-cuts.cpp)
gave exactly the same two counts of tested and passing tables for
each of the 45 profiles. Both implementations were run on Trixie.

**PROVEN by direct argument.** For any selection of $b$ buckets, at
least $68b$ occurrences must have some allowed destination in the
selection. A distinct occurrence is needed for each target site.
The cut checker tries all 255 nonempty selections. It groups
occurrences by the bitmask of all possible destinations. After
adding counts for submasks one bit at a time, entry $m$ counts all
occurrences whose destination masks are contained in $m$. Subtract
the entry for the complementary buckets from the total to count
the occurrences that could reach the selection. Failure of any cut
is sufficient for exclusion. No sufficiency claim is needed.

```sh
g++ -std=c++17 -O2 -Wall -Wextra -Wpedantic -fsanitize=undefined -fno-sanitize-recover=undefined residue-cuts.cpp -o residue-cuts
./residue-cuts > residue-cuts.out
awk 'NF==4 && $1~/^[0-9]/' residue-cuts.out > first.txt
awk 'NF==5 && $1~/^[0-9]/ {print $1,$2,$3,$4}' residue-replay.out > second.txt
cmp first.txt second.txt
```

## Allocation test

**PROVEN by direct argument, conditional on the replay.** Under
the [size-26 hypotheses](README.md), none of the four displayed
profiles can occur. The eight buckets record side and actual residue
modulo four. Each side has 272 sites, hence 68 targets per bucket.
For $r$ odd lows and $s$ odd highs, each of the four counts
$11-r,r,14-s,s$ splits between two residues, giving
$(12-r)(r+1)(15-s)(s+1)$ tables.

The replay expands a table into 25 formal members. Each occurrence
gets one or two possible target buckets.

* A member and its complement have fixed buckets on opposite sides.
  The complement of residue $i$ has residue $2-i$. An even member
  of residue $i$ offers a low half of residue $i/2$ or $i/2+2$.
* Unordered sums, including doubles, have fixed residue. A low-low
  sum can be on either side. A mixed sum can only be high. High-high
  sums are omitted.
* For distinct members on one side, a difference is low, with either
  sign allowed for its residue. A mixed difference has the residue of
  the high minus the low and can be on either side.

Invalid occurrences such as an overflowing mixed sum can be left unused.
Group occurrences by the unordered set of buckets they offer. Send the
group size as capacity from the source to its node and from that node
to each offered bucket. Give each bucket capacity 68 to the sink.
Every actual cover selects a distinct occurrence at each site, hence
supplies a flow of 544. A passing table need not admit a realization.

The code pushes integer flows along paths in the residual graph,
including reverse edges for cancellation. At termination the vertices
reachable from the source exclude the sink. All edges out of that set
are saturated and edges into it carry zero flow, so its outgoing
capacity equals the returned flow and bounds any possible flow.

## Replay on Trixie

With a fresh scratch directory in `$work`, run from this directory.

~~~sh
nice -n 19 g++ -std=c++17 -O2 -Wall -Wextra -Wpedantic \
  -D_GLIBCXX_ASSERTIONS -fsanitize=undefined -fno-sanitize-recover=all \
  residue-replay.cpp -o "$work/replay"
nice -n 19 "$work/replay" > "$work/replay.out"
cmp "$work/replay.out" residue-replay.out
~~~
