#include <algorithm>
#include <bitset>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <set>
#include <vector>

// Independent exact enumeration of sum-free distance sets not covered by
// any rho=3/11 modular rotation with denominator at most 150.
namespace {
constexpr int N = 271;
using Mask = std::bitset<N + 1>;
struct Rotation { int j, m; Mask bad; };

std::vector<Rotation> rotations;
Mask unary_bad[N + 1];
Mask pair_bad[N + 1][N + 1];
std::set<std::vector<int>> exceptions;
std::vector<int> chosen;
long long nodes = 0, hit_leaves = 0, extension_nodes = 0;
int target_size;

bool hit(const Rotation& r) {
  for (int x : chosen) if (r.bad[x]) return true;
  return false;
}

void record() {
  auto row = chosen;
  std::sort(row.begin(), row.end());
  exceptions.insert(std::move(row));
}

void extend(Mask avail, int need) {
  ++extension_nodes;
  if (need == 0) { record(); return; }
  if (avail.count() < static_cast<std::size_t>(need)) return;
  for (int x = 1; x <= N; ++x) if (avail[x]) {
    Mask next = avail;
    for (int y = 1; y < x; ++y) next.reset(y);
    next &= ~unary_bad[x];
    for (int y : chosen) next &= ~pair_bad[x][y];
    chosen.push_back(x);
    extend(next, need - 1);
    chosen.pop_back();
  }
}

void search(Mask avail) {
  ++nodes;
  if (chosen.size() == static_cast<std::size_t>(target_size)) {
    for (const Rotation& r : rotations) if (!hit(r)) return;
    ++hit_leaves;
    record();
    return;
  }

  // Pick the currently uncovered rotation with the fewest available bad
  // distances. Branch on its smallest selected witness, partitioning leaves
  // canonically by clearing every smaller witness in that rotation.
  int pivot = -1;
  Mask options;
  std::size_t best = N + 1;
  for (int r = 0; r < static_cast<int>(rotations.size()); ++r) {
    if (hit(rotations[r])) continue;
    Mask opts = avail & rotations[r].bad;
    const auto count = opts.count();
    if (count == 0) return;
    if (count < best) { pivot = r; options = opts; best = count; }
  }
  if (pivot < 0) {
    extend(avail, target_size - static_cast<int>(chosen.size()));
    return;
  }

  for (int x = 1; x <= N; ++x) if (options[x]) {
    Mask next = avail;
    for (int y = 1; y < x; ++y)
      if (rotations[pivot].bad[y]) next.reset(y);
    next.reset(x);
    next &= ~unary_bad[x];
    for (int y : chosen) next &= ~pair_bad[x][y];
    chosen.push_back(x);
    search(next);
    chosen.pop_back();
  }
}

} // namespace

int main(int argc, char** argv) {
  if (argc != 2 && argc != 3) {
    std::fprintf(stderr, "usage: replay SIZE [required-distance]\n");
    return 2;
  }
  target_size = std::atoi(argv[1]);
  const int required = argc == 3 ? std::atoi(argv[2]) : 0;
  if ((target_size != 4 && target_size != 5 && target_size != 6) ||
      (target_size == 6 ? required != 182 : required != 0)) return 2;

  for (int m = 2; m <= 150; ++m) {
    for (int j = 1; 2 * j <= m; ++j) if (std::gcd(j, m) == 1) {
      Rotation r{j, m, {}};
      for (int d = 1; d <= N; ++d) {
        const int residue = (j * d) % m;
        const int dist = std::min(residue, m - residue);
        if (11 * dist < 3 * m) r.bad.set(d);
      }
      rotations.push_back(std::move(r));
    }
  }

  for (int x = 1; x <= N; ++x) {
    if (2 * x <= N) unary_bad[x].set(2 * x);
    if (x % 2 == 0) unary_bad[x].set(x / 2);
    for (int y = 1; y <= N; ++y) {
      pair_bad[x][y].set(std::abs(x - y));
      if (x + y <= N) pair_bad[x][y].set(x + y);
    }
  }

  Mask avail;
  for (int x = 1; x <= N; ++x) avail.set(x);
  if (required) {
    chosen.push_back(required);
    avail.reset(required);
    avail &= ~unary_bad[required];
  }
  search(avail);
  for (const auto& row : exceptions) {
    for (std::size_t i = 0; i < row.size(); ++i)
      std::printf("%s%d", i ? " " : "", row[i]);
    std::putchar('\n');
  }
  std::fprintf(stderr,
      "size=%d required=%d rotations=%zu nodes=%lld hit_leaves=%lld "
      "extension_nodes=%lld unique=%zu\n",
      target_size, required, rotations.size(), nodes, hit_leaves,
      extension_nodes, exceptions.size());
}
