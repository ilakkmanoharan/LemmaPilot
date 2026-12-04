// All but the two largest integer speeds are bounded. See two-fastest-survey.md.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using Integer = std::int64_t;
struct Fraction { Integer num, den; };
struct Interval { Fraction left, right; };
using Intervals = std::vector<Interval>;

bool less(Fraction a, Fraction b) { return a.num * b.den < b.num * a.den; }
Integer ceil_ratio(Integer a, Integer b) { return (a + b - 1) / b; }

// Use scaled time N*t. The good bands for speed v have endpoints
// (k*N+1)/v and ((k+1)*N-1)/v in these coordinates.
Intervals add_speed(const Intervals& input, int v, int N) {
    Intervals output;
    for (const auto& window : input) {
        int first = window.left.num * v / (window.left.den * N);
        int last = window.right.num * v / (window.right.den * N);
        for (int k = first; k <= last; ++k) {
            Fraction left{Integer(k) * N + 1, v};
            Fraction right{Integer(k + 1) * N - 1, v};
            if (less(left, window.left)) left = window.left;
            if (less(window.right, right)) right = window.right;
            if (!less(right, left)) output.push_back({left, right});
        }
    }
    return output;
}

Fraction widest(const Intervals& windows) {
    Fraction best{0, 1};
    for (const auto& w : windows) {
        Fraction length{w.right.num*w.left.den-w.left.num*w.right.den, w.right.den*w.left.den};
        if (less(best, length)) best = length;
    }
    if (!best.num) throw std::runtime_error("Missing positive-length interval");
    return best;
}

bool grid_hits(const Intervals& windows, Integer denominator, int N) {
    for (const auto& w : windows) {
        Integer a = ceil_ratio(denominator * w.left.num, N * w.left.den);
        if (N * a * w.right.den <= denominator * w.right.num) return true;
    }
    return false;
}

struct Survey {
    int m, B, N;
    std::vector<int> core;
    Integer cores = 0, close_pairs = 0, fastest_fails = 0, top_two_fail = 0;
    Integer next_pair_fails = 0, rank_fallback_fails = 0, Wcut = 0, Vcut = 0;
    std::vector<std::uint64_t> fallback_ranks;
    bool show_failures = false;

    void search(const Intervals& slow) {
        if (int(core.size()) < m - 2) {
            int minimum = core.empty() ? 1 : core.back() + 1;
            int maximum = B - (m - 3 - int(core.size()));
            for (int v = minimum; v <= maximum; ++v) {
                core.push_back(v);
                search(add_speed(slow, v, N));
                core.pop_back();
            }
            return;
        }
        ++cores;
        auto width = widest(slow);
        Integer limit_w = ceil_ratio((N+2)*width.den, width.num);
        Wcut = std::max(Wcut, limit_w);
        int base_gcd = 0;
        for (int v : core) base_gcd = std::gcd(base_gcd, v);
        for (int W = core.back()+1; W < limit_w; ++W) {
            Intervals augmented = add_speed(slow, W, N);
            auto full_width = widest(augmented);
            Integer limit_q = ceil_ratio(N*full_width.den, full_width.num);
            Vcut = std::max(Vcut, limit_q-W);
            for (int V = W+1; V+W < limit_q; ++V) {
                if (std::gcd(std::gcd(base_gcd, W), V) != 1) continue;
                if (grid_hits(augmented, V+W, N)) continue;
                ++close_pairs;
                bool success = false;
                for (int b : core) {
                    if (grid_hits(augmented, V+b, N)) { success=true; break; }
                }
                if (success) continue;
                ++fastest_fails;
                if (show_failures) {
                    std::cout << "fastest_fails_tuple";
                    for (int v : core) std::cout << " " << v;
                    std::cout << " " << W << " " << V << "\n";
                }
                Intervals all = add_speed(augmented, V, N);
                std::uint64_t successful_ranks = 0;
                for (std::size_t i=0; i<core.size(); ++i) {
                    if (grid_hits(all, W+core[i], N)) successful_ranks |= std::uint64_t{1} << i;
                }
                fallback_ranks.push_back(successful_ranks);
                // Bits 0,1,3,5 represent the first, second, fourth and sixth slowest.
                if (!(successful_ranks & 43)) ++rank_fallback_fails;
                if (successful_ranks & (std::uint64_t{1} << (core.size()-1))) continue;
                ++next_pair_fails;
                success = successful_ranks != 0;
                if (!success) ++top_two_fail;
                if (show_failures || !success) {
                    std::cout << (success ? "remaining_pair_fails" : "both_anchors_fail");
                    for (int v : core) std::cout << " " << v;
                    std::cout << " " << W << " " << V << "\n";
                }
            }
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 4 && argc != 5) {
        std::cerr << "Usage: two_fastest_survey B min_m max_m [show_failures]\n";
        return 2;
    }
    int bound = std::atoi(argv[1]), first = std::atoi(argv[2]), last = std::atoi(argv[3]);
    // These caps keep the advertised verification within the tested arithmetic range.
    if (bound < 1 || bound > 50 || first < 3 || last < first || last > bound+2) return 2;
    std::vector<std::uint64_t> all_ranks;
    for (int m = first; m <= last; ++m) {
        Survey run{m,bound,m+1};
        run.show_failures = argc == 5;
        run.search({{{0,1},{run.N,1}}});
        all_ranks.insert(all_ranks.end(),run.fallback_ranks.begin(),run.fallback_ranks.end());
        std::cout << "m=" << m << " B=" << bound << " cores=" << run.cores
                  << " top_pair_fails=" << run.close_pairs << " fastest_fails=" << run.fastest_fails
                  << " remaining_pair_fails=" << run.next_pair_fails << " both_anchors_fail=" << run.top_two_fail
                  << " rank_fallback_fails=" << run.rank_fallback_fails << " W_cut=" << run.Wcut << " V_cut=" << run.Vcut << std::endl;
    }
    int triples_covering = 0;
    int triples_tested = 0;
    for (int i=0; i<last-2; ++i) {
        for (int j=i+1; j<last-2; ++j) {
            for (int k=j+1; k<last-2; ++k) {
                auto ranks = (std::uint64_t{1}<<i) | (std::uint64_t{1}<<j) | (std::uint64_t{1}<<k);
                ++triples_tested;
                if (std::all_of(all_ranks.begin(),all_ranks.end(),[ranks](auto x){ return x & ranks; }))
                    ++triples_covering;
            }
        }
    }
    std::cout << "slow_rank_triples_tested=" << triples_tested
              << " covering_all_fastest_failures=" << triples_covering << "\n";
}
