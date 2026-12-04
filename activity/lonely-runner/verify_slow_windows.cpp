// Exhaustive strict slow-window check for k integer speeds, k-1 of them <= M.
// C++17. See slower-window-existence.md for the reduction of the unbounded speed.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint64_t;

struct GridPoint {
    int a, q;
    Mask blocked;
};

// Equalities count as blocked when a strict witness is required.
bool good(int a, int q, int speed, int denominator, bool strict) {
    int residue = a * speed % q;
    int scaled = denominator * std::min(residue, q - residue);
    return strict ? scaled > q : scaled >= q;
}

std::vector<GridPoint> sample_grid(int limit, int denominator, bool strict,
                                   int max_q, int extra = 0) {
    std::vector<GridPoint> points;
    for (int q = 2; q <= max_q; ++q) {
        for (int a = 1; 2 * a <= q; ++a) {
            if (std::gcd(a, q) != 1) continue;
            if (extra && !good(a, q, extra, denominator, true)) continue;
            Mask blocked = 0;
            for (int speed = 1; speed <= limit; ++speed) {
                if (!good(a, q, speed, denominator, strict))
                    blocked |= Mask{1} << (speed - 1);
            }
            points.push_back({a, q, blocked});
            if (extra && blocked == 0) return {points.back()};
        }
    }
    return points;
}

std::vector<Mask> minimal_clauses(const std::vector<GridPoint>& points,
                                  int extra, int denominator) {
    std::vector<Mask> masks;
    for (const auto& point : points) {
        if (extra && !good(point.a, point.q, extra, denominator, true)) continue;
        masks.push_back(point.blocked);
    }
    std::sort(masks.begin(), masks.end(), [](Mask a, Mask b) {
        int n = __builtin_popcountll(a), m = __builtin_popcountll(b);
        return n == m ? a < b : n < m;
    });
    masks.erase(std::unique(masks.begin(), masks.end()), masks.end());
    std::vector<Mask> minimal;
    for (Mask mask : masks) {
        bool redundant = std::any_of(minimal.begin(), minimal.end(),
            [mask](Mask smaller) { return (smaller & mask) == smaller; });
        if (!redundant) minimal.push_back(mask);
    }
    return minimal;
}

// A hypothetical bad configuration must hit each clause. Disjoint clauses
// require distinct selections. Every cover selects a member of the first clause.
bool can_hit(const std::vector<Mask>& clauses, int budget) {
    if (clauses.empty()) return true;
    if (budget == 0 || clauses.front() == 0) return false;
    Mask occupied = 0;
    int disjoint = 0;
    for (Mask clause : clauses) {
        if ((clause & occupied) == 0) {
            occupied |= clause;
            if (++disjoint > budget) return false;
        }
    }
    for (Mask options = clauses.front(); options; options &= options - 1) {
        Mask chosen = options & -options;
        std::vector<Mask> pending;
        for (Mask clause : clauses) {
            if ((clause & chosen) == 0) pending.push_back(clause);
        }
        if (can_hit(pending, budget - 1)) return true;
    }
    return false;
}

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "Usage: verify_slow_windows k M\n";
        return 2;
    }
    int k = std::stoi(argv[1]), limit = std::stoi(argv[2]);
    if (k < 2 || limit < k-1 || limit > 64)
        throw std::invalid_argument("Require 2 <= k <= M+1 and M <= 64.");

    // A weak 1/k base witness supplies strict clearance at 1/(k+2)
    // after adding any speed V > k*M/2 by the large-speed lemma.
    auto base = sample_grid(limit, k, false, 2 * limit);
    if (can_hit(minimal_clauses(base, 0, k), k-1)) {
        std::cerr << "The sampled grid did not certify the base claim.\n";
        return 1;
    }

    auto strict = sample_grid(limit, k+2, true, 2 * limit);
    int cutoff = k * limit / 2;
    for (int extra = 1; extra <= cutoff; ++extra) {
        if (!can_hit(minimal_clauses(strict, extra, k+2), k-1)) continue;
        // With a large extra speed, a short grid can miss an existing window.
        auto extended = sample_grid(limit, k+2, true, limit + extra, extra);
        if (can_hit(minimal_clauses(extended, 0, k+2), k-1)) {
            std::cerr << "The sampled grid was inconclusive at V=" << extra << ".\n";
            return 1;
        }
    }
    std::cout << "k=" << k << " M=" << limit << " finite_V=1.." << cutoff
              << " base and all strict grids certified\n";
}
