# Preliminary rotation check

**EMPIRICALLY VERIFIED on Trixie.** The preliminary [pivot search](replay.cpp)
found zero uncovered four-element sets at density 3/11 after 41,269,311
nodes. Its size-five attempt timed out before completion, and the
size-six invocation never began. No claim about either larger size
rests on this run. The recorded five-minute limit applied per invocation,
so the combined pilot took slightly over five minutes.

The complete [last-distance replay](last.cpp) used a different
enumeration. It reproduced all three rows of the [final calculation](README.md#what-was-checked)
and matched the full sorted exception list. That is the independent
check used in the proof.

The preliminary commands were as follows.

```sh
g++ -O3 -std=c++17 -Wall -Wextra -pedantic replay.cpp -o replay
timeout 300s nice -n 19 ./replay 4 > size4.txt 2> size4.stats
timeout 300s nice -n 19 ./replay 5 > size5.txt 2> size5.stats
```
