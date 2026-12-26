// Independent flow test for the 45 profiles after the parity price check.
// Bucket i is residue i mod 4 of an ACTUAL site, low for i<4, high otherwise.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <queue>
#include <utility>
#include <vector>

namespace {
constexpr int buckets = 8, demand = 68, target = buckets * demand;
using Counts = std::array<int, buckets>;

struct Flow {
    // 36 unordered choices of one or two buckets, then the 8 target buckets.
    static constexpr int source = 44, sink = 45, size = 46;
    struct Edge { int to, capacity, back; };
    std::array<std::vector<Edge>, size> graph;
    std::array<int, size> layer, next;

    void add(int a, int b, int cap) {
        int i = static_cast<int>(graph[a].size());
        int j = static_cast<int>(graph[b].size());
        graph[a].push_back({b, cap, j});
        graph[b].push_back({a, 0, i});
    }

    bool levels() {
        layer.fill(-1);
        layer[source] = 0;
        std::queue<int> q;
        q.push(source);
        while (!q.empty()) {
            int a = q.front();
            q.pop();
            for (auto edge : graph[a]) {
                if (edge.capacity > 0 && layer[edge.to] < 0) {
                    layer[edge.to] = layer[a] + 1;
                    q.push(edge.to);
                }
            }
        }
        return layer[sink] >= 0;
    }

    int send(int at, int amount) {
        if (at == sink) return amount;
        for (int &i = next[at]; i < static_cast<int>(graph[at].size()); ++i) {
            Edge &e = graph[at][i];
            if (e.capacity == 0 || layer[e.to] != layer[at] + 1) continue;
            int n = send(e.to, std::min(amount, e.capacity));
            if (n != 0) {
                e.capacity -= n;
                graph[e.to][e.back].capacity += n;
                return n;
            }
        }
        return 0;
    }

    int maximum() {
        int result = 0;
        while (levels()) {
            next.fill(0);
            while (int n = send(source, target)) result += n;
        }
        return result;
    }
};

struct Offers {
    std::array<Counts, buckets> count{};
    void offer(int a, int b, int n = 1) {
        assert(0 <= a && a < buckets && 0 <= b && b < buckets);
        count[std::min(a,b)][std::max(a,b)] += n;
    }
    void fixed(int a, int n = 1) { offer(a, a, n); }

    int volume() const {
        int total = 0;
        for (auto row : count) for (int w : row) total += w;
        return total;
    }

    int covered() const {
        Flow flow;
        int id = 0;
        for (int a = 0; a < buckets; ++a) {
            for (int b = a; b < buckets; ++b, ++id) {
                int n = count[a][b];
                if (!n) continue;
                flow.add(Flow::source, id, n);
                flow.add(id, 36+a, n);
                if (a != b) flow.add(id, 36+b, n);
            }
            flow.add(36+a, Flow::sink, demand);
        }
        assert(id == 36);
        return flow.maximum();
    }
};

Offers from_members(const Counts &counts) {
    // Expand into formal individual members to handle all distinct pairs
    // and all doubled summands without multiplicity formulas.
    std::array<int, 25> member{};
    int used = 0;
    for (int k = 0; k < buckets; ++k) {
        for (int j = 0; j < counts[k]; ++j) member.at(used++) = k;
        if (k == 3) assert(used == 11);
    }
    assert(used == 25);
    Offers out;
    for (int i = 0; i < used; ++i) {
        int x = member[i], r = x%4;
        out.fixed(x);
        out.fixed((x < 4 ? 4 : 0) + (546-r)%4);
        if (r%2 == 0) out.offer(r/2, r/2+2);
        for (int j = 0; j <= i; ++j) {
            int y = member[j], s = y%4;
            // x is from a high bucket whenever either site is high.
            int sum = (r+s)%4, diff = (r+4-s)%4;
            if (x < 4) out.offer(sum, 4+sum);
            else if (y < 4) out.fixed(4+sum);
            if (i == j) continue;
            if (x >= 4 && y < 4) out.offer(diff, 4+diff);
            else out.offer(diff, (4-diff)%4);
        }
    }
    return out;
}

void test_network() {
    // A flexible allocation to bucket 0 must be rerouted to bucket 1
    // to let the last flexible allocation and the fixed load coexist.
    Offers a;
    a.offer(0, 1, demand);
    a.offer(0, 2, demand);
    for (int i = 2; i < buckets; ++i) a.fixed(i, demand);
    assert(a.covered() == target);
    // Each of 0 and 1 has enough offers, but together they are short.
    Offers b;
    b.offer(0, 1, 2*demand-1);
    b.fixed(2, 1);
    for (int i = 2; i < buckets; ++i) b.fixed(i, demand);
    assert(b.volume() == target && b.covered() == target-1);
}
} // namespace

int main() {
    test_network();
    // Inclusive ranges of odd highs for each odd-low count 1 through 10.
    constexpr std::pair<int,int> ranges[] = {
        {8,8}, {7,8}, {6,8}, {5,8}, {3,12},
        {2,11}, {2,10}, {6,8}, {6,7}, {6,6}
    };
    int profiles = 0, tables = 0, accepted = 0, empty = 0;
    std::cout << "odd_low odd_high tables passed best_flow\n";
    for (int r = 1; r <= 10; ++r) {
        auto [lo, hi] = ranges[r-1];
        for (int s = lo; s <= hi; ++s) {
            int seen = 0, passed = 0, best = 0;
            for (int a = 0; a <= 11-r; ++a)
            for (int b = 0; b <= r; ++b)
            for (int c = 0; c <= 14-s; ++c)
            for (int d = 0; d <= s; ++d) {
                auto offers = from_members({a,b,11-r-a,r-b,c,d,14-s-c,s-d});
                assert(offers.volume() == 595-r-s);
                int value = offers.covered();
                best = std::max(best, value);
                passed += value == target;
                ++seen;
            }
            assert(seen == (12-r)*(r+1)*(15-s)*(s+1));
            std::cout << r << ' ' << s << ' ' << seen << ' ' << passed
                      << ' ' << best << '\n';
            ++profiles;
            tables += seen;
            accepted += passed;
            empty += passed == 0;
        }
    }
    std::cout << "profiles " << profiles << ", tables " << tables
              << ", passed " << accepted << ", empty " << empty << '\n';
}
