// C++20. Read the complete distance exceptions from exceptions.cpp.
// Each accepted witness is tested against the ordinary sum rule directly.
#include <algorithm>
#include <array>
#include <bitset>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int N = 546, high = 274, width = 272, target = 75;
using LabelSet = std::vector<int>;
using Mask = std::bitset<width>;
long long rows[7], candidates[7], rejected[7], proved[7], attempts[33], failed, extra;
std::map<LabelSet,LabelSet> supplements;
int min_added[7] = {0,0,0,0,0,width,width};

void require(bool b) {
    if (!b) throw std::logic_error("bad construction or invalid input");
}

// Ordinary sum-free test. Repeated summands participate.
bool proper(const LabelSet& sites) {
    std::bitset<N+1> member;
    for (int x : sites) {
        require(1 <= x && x <= N && !member.test(x));
        member.set(x);
    }
    for (int x : sites) for (int y : sites)
        if (x+y <= N && member.test(x+y)) return false;
    return true;
}

void read_supplements(const char* name) {
    std::ifstream file(name);
    require(file.is_open());
    std::string line;
    while (std::getline(file,line)) {
        std::istringstream in(line);
        int k = 0;
        in >> k;
        require(k == 5 || k == 6);
        LabelSet seed, added;
        for (int i = 0; i < target-1; ++i) {
            int x = 0;
            require(bool(in >> x));
            if (i < k) seed.push_back(x);
            else added.push_back(x);
        }
        in >> std::ws;
        require(in.eof());
        seed.push_back(N);
        require(supplements.emplace(seed,added).second);
    }
    require(file.eof() && !file.bad() && supplements.size() == 10);
}

void certify(LabelSet a) {
    int k = static_cast<int>(a.size());
    require(k == 5 || k == 6);
    ++candidates[k];
    a.push_back(N);
    if (!proper(a)) {
        ++rejected[k];
        return;
    }
    // Compute F in coordinates x -> x+274.
    Mask free;
    free.set();
    auto remove = [&](int h) {
        if (high <= h && h < N) free.reset(h-high);
    };
    for (int x : a) {
        remove(x);
        for (int y : a) {
            remove(x+y);
            remove(x-y);
        }
    }
    // No high h has 2h <= N. The earlier seed sites at most 271 are
    // exactly the possible forbidden positive differences.
    std::array<Mask,width> edges{};
    for (int x = 0; x < width; ++x) for (int d : a) if (x+d < width) {
        edges[x].set(x+d);
        edges[x+d].set(x);
    }
    const int needed = target-1-k;
    // A tie order is just a witness-finding device. Test the resulting
    // colouring constraint directly, regardless of how the set was found.
    for (int round = 0; round <= 32; ++round) {
        Mask remain = free;
        LabelSet chosen;
        int step = round%2 ? -1 : 1;
        int start = (round/2*17 + (step == 1 ? 0 : width-1))%width;
        while (remain.any() && int(chosen.size()) < needed) {
            int best = -1, best_degree = width;
            for (int j = 0; j < width; ++j) {
                int x = (start+j*step+width)%width;
                if (remain[x]) {
                    int deg = static_cast<int>((edges[x] & remain).count());
                    if (deg < best_degree) {
                        best = x;
                        best_degree = deg;
                    }
                }
            }
            require(best >= 0);
            chosen.push_back(high+best);
            remain.reset(best);
            remain &= ~edges[best];
        }
        if (int(chosen.size()) < needed) continue;
        LabelSet total = a;
        for (int h : chosen) {
            require(high <= h && h < N);
            total.push_back(h);
        }
        require(int(total.size()) >= target && proper(total));
        ++proved[k];
        ++attempts[round];
        min_added[k] = std::min(min_added[k],int(chosen.size()));
        return;
    }
    auto it = supplements.find(a);
    if (it != supplements.end()) {
        LabelSet total = a;
        for (int h : it->second) {
            require(high <= h && h < N);
            total.push_back(h);
        }
        require(int(total.size()) >= target && proper(total));
        ++proved[k];
        ++extra;
        min_added[k] = std::min(min_added[k],int(it->second.size()));
        supplements.erase(it);
        return;
    }
    if (++failed <= 10) {
        std::cerr << "missing";
        for (int x : a) std::cerr << ' ' << x;
        std::cerr << '\n';
    }
}

void process(const LabelSet& d) {
    int n = static_cast<int>(d.size());
    require(n == 5 || n == 6);
    require(std::is_sorted(d.begin(),d.end()) && d.front() > 0
            && d.back() < width && proper(d));
    ++rows[n];
    bool pin = std::binary_search(d.begin(),d.end(),182);
    require(n < 6 || pin);
    certify(d);
    if (n == 6) return;
    // Six earlier sites require membership at 182 or 364. At five
    // effective distances the extra site can be 272 or a high site.
    for (int e = width; e < N; ++e) {
        if (e == 273 || (!pin && e != 364)) continue;
        LabelSet a = d;
        a.push_back(e);
        certify(a);
    }
}
} // namespace

int main(int argc, char** argv) {
    require(argc == 2);
    read_supplements(argv[1]);
    std::string line;
    while (std::getline(std::cin,line)) {
        std::istringstream in(line);
        LabelSet d;
        int x;
        while (in >> x) d.push_back(x);
        require(in.eof());
        process(d);
    }
    require(std::cin.eof() && !std::cin.bad());
    for (int k : {5,6}) {
        std::cout << "k=" << k << " distance_rows=" << rows[k]
                  << " candidate_seeds=" << candidates[k] << " invalid=" << rejected[k]
                  << " witnessed=" << proved[k] << " min_added=" << min_added[k] << '\n';
    }
    for (int round = 0; round <= 32; ++round) if (attempts[round])
        std::cout << "round=" << round << " witnessed=" << attempts[round] << '\n';
    std::cout << "supplemental=" << extra << " target=" << target << " failed=" << failed << '\n';
    std::cout.flush();
    require(rows[5] == 12332 && rows[6] == 511261);
    require(failed == 0 && extra == 10 && supplements.empty());
    for (int k : {5,6}) require(proved[k] + rejected[k] == candidates[k]);
}
