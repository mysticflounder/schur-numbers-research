// Standalone checker for a preorder split tree. Every leaf must supply
// a set with fewer possible covering occurrences than targets.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <iterator>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using U = std::uint64_t;
struct Cell { int lo, hi, n; };
using State = std::vector<Cell>;
struct Invalid : std::runtime_error { using runtime_error::runtime_error; };
void require(bool b, const char *message) { if (!b) throw Invalid(message); }

struct Cut {
    int parity;
    std::array<int, 546> prefix{};
    Cut(U p, const std::array<U, 5> &words) {
        require(p <= 1, "invalid parity");
        parity = int(p);
        for (int j = 0; j < 320; ++j) {
            if (((words[j/64] >> (j%64)) & 1) == 0) continue;
            int x = j * 2 + parity;
            require(x >= 1 && x <= 545 && x != 273, "invalid target");
            prefix[x] = 1;
        }
        for (int x = 1; x <= 545; ++x) prefix[x] += prefix[x-1];
        require(prefix.back() > 0, "empty cut");
    }
    int hit(int lo, int hi) const {
        lo = std::max(lo, 1);
        hi = std::min(hi, 545);
        return lo <= hi && prefix[hi] != prefix[lo-1];
    }
    bool deficient(const State &s) const {
        int bound = 0;
        for (size_t i = 0; i < s.size(); ++i) {
            auto [a,b,m] = s[i];
            if (a%2 == parity)
                bound += m * (hit(a,b) + hit(546-b,546-a));
            if (a%2 == 0) bound += m * hit(a/2,b/2);
            for (size_t j = i; j < s.size(); ++j) {
                auto [c,d,n] = s[j];
                if ((a+c)%2 != parity) continue;
                // Sums include self-pairs. Positive differences do not.
                bound += (i == j ? m*(m+1)/2 : m*n) * hit(a+c,b+d);
                bound += (i == j ? m*(m-1)/2 : m*n)
                       * hit(std::max(a-d,c-b),std::max(b-c,d-a));
            }
        }
        return bound < prefix.back();
    }
};

int odd_low=0, even_low=0, odd_high=0, even_high=0;

struct Reader {
    const char *pos, *end;
    std::vector<Cut> cuts;
    size_t splits = 0, leaves[2]{}, depth = 0;
    explicit Reader(const std::string &s) : pos(s.data()), end(pos+s.size()) {}
    char next() {
        require(pos != end, "truncated proof");
        return *pos++;
    }
    U number() {
        require(next() == ' ', "missing space");
        U value;
        auto parsed = std::from_chars(pos, end, value);
        require(parsed.ec == std::errc{} && (parsed.ptr == pos+1 || *pos != '0'),
                "invalid decimal");
        pos = parsed.ptr;
        return value;
    }
    void newline() { require(next() == '\n', "missing newline"); }
    void node(State s, size_t level) {
        depth = std::max(depth, level);
        char op = next();
        U id = number();
        if (op == 'S') {
            newline();
            require(id < s.size(), "invalid split index");
            auto [a,b,n] = s[id];
            int width = 1+(b-a)/2;
            require(n < width, "split of full cell");
            ++splits;
            s.erase(s.begin()+id);
            int left = width/2, right = width-left, mid = a+2*left;
            // Enumerate by conservation of mass and both side capacities.
            for (int k = 0; k <= n; ++k) {
                if (k > left || n-k > right) continue;
                State child = s;
                if (k) child.push_back({a,mid-2,k});
                if (n-k) child.push_back({mid,b,n-k});
                node(child, level+1);
            }
            return;
        }
        if (op == 'W') {
            require(id == cuts.size(), "nonsequential cut");
            U parity = number();
            std::array<U, 5> words;
            for (U &word : words) word = number();
            newline();
            cuts.emplace_back(parity, words);
            require(next() == 'L' && number() == id, "unused definition");
        } else require(op == 'L', "unknown command");
        newline();
        require(id < cuts.size(), "undefined cut");
        require(cuts[id].deficient(s), "cut not deficient");
        ++leaves[cuts[id].parity];
    }
    void verify() {
        State root;
        for(Cell c : {Cell{1,271,odd_low}, Cell{2,272,even_low}, Cell{275,545,odd_high}, Cell{274,544,even_high}}) if(c.n) root.push_back(c);
        node(root, 0);
        require(pos == end, "trailing data");
    }
};

void mutations(const std::string &valid) {
    int tested = 0;
    auto reject = [&](const std::string &s, const std::string &reason) {
        try { Reader(s).verify(); }
        catch (const Invalid &e) {
            if (e.what() != reason) throw;
            ++tested;
            return;
        }
        throw Invalid("bad proof accepted");
    };
    reject("S 4\n", "invalid split index");
    reject("L 0\n", "undefined cut");
    reject("W 0 0 1 0 0 0 0\nL 0\n", "invalid target");
    reject("W 0 1 0 0 256 0 0\nL 0\n", "invalid target");
    reject("W 0 1 0 0 0 0 131072\nL 0\n", "invalid target");
    reject("W 0 1 0 0 0 0 0\nL 0\n", "empty cut");
    reject("W 0 1 1 0 0 0 0\nL 0\n", "cut not deficient");
    reject("L 18446744073709551616\n", "invalid decimal");
    reject(valid.substr(0,valid.size()-1), "truncated proof");
    reject(valid + "L 0\n", "trailing data");
    std::cout << "rejected " << tested << " invalid proofs\n";
}
}

int main(int argc, char **argv) try {
    if (argc != 5) throw Invalid("usage: verify TREE Q ODD_LOW ODD_HIGH");
    int q=std::stoi(argv[2]); odd_low=std::stoi(argv[3]); odd_high=std::stoi(argv[4]);
    if(q<1||q>14||odd_low<0||odd_low>25-q||odd_high<0||odd_high>q)throw Invalid("invalid root");
    even_low=25-q-odd_low; even_high=q-odd_high;
    std::ifstream file(argv[1], std::ios::binary);
    require(bool(file), "cannot open proof");
    std::string proof{std::istreambuf_iterator<char>(file), std::istreambuf_iterator<char>()};
    Reader r(proof);
    r.verify();
    std::cout << "verified nodes " << r.splits+r.leaves[0]+r.leaves[1]
              << " splits " << r.splits << " cuts " << r.cuts.size()
              << " even " << r.leaves[0] << " odd " << r.leaves[1]
              << " depth " << r.depth << '\n';
    mutations(proof);
} catch (const std::exception &e) {
    std::cerr << "verification failed: " << e.what() << '\n';
    return 1;
}
