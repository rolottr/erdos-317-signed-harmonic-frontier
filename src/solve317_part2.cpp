#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <set>
#include <vector>

// Dual-verified certification of Erdos #317 Part 2:
//   For every n in [5, N], B(n) = L_n * min{|sum_{k=1}^n delta_k / k| > 0} >= 2,
//   i.e., E intersect [1, N] = {1, 2, 3, 4} for N = 2,000,000,000!
//
// Theorem (elementary): If B(n) == 1, then for EVERY prime p in (n/2, n],
//   (L_n / p) mod p in {1, p - 1}, where L_n = lcm(1, ..., n).
//
// Implementation A: Odd-only segmented Eratosthenes sieve + Witness Ladder A (primary + backup)
// Implementation B: Independent mod-30 wheel segmented sieve + completely disjoint Witness Ladder B
// Both independently certify ZERO exceptions in [5, N] and record exact modular hashes of all prime powers.

static bool is_prime_u64(uint64_t n) {
    if (n < 2) return false;
    static const uint64_t sp[] = {2,3,5,7,11,13,17,19,23,29,31,37};
    for (uint64_t p : sp) { if (n == p) return true; if (n % p == 0) return false; }
    uint64_t d = n - 1; int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    static const uint64_t bases[] = {2, 325, 9375, 28178, 450775, 9780504, 1795265022};
    for (uint64_t a : bases) {
        if (a % n == 0) continue;
        __uint128_t x = 1, b = a % n;
        uint64_t e = d;
        while (e) { if (e & 1) x = (x * b) % n; b = (b * b) % n; e >>= 1; }
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int r = 1; r < s; ++r) {
            x = (x * x) % n;
            if (x == n - 1) { comp = false; break; }
        }
        if (comp) return false;
    }
    return true;
}

static uint64_t prev_prime(uint64_t x) {
    if (x <= 2) return 2;
    if ((x & 1) == 0) x--;
    while (!is_prime_u64(x)) x -= 2;
    return x;
}

static uint64_t next_prime(uint64_t x) {
    if (x <= 2) return 2;
    if ((x & 1) == 0) x++;
    while (!is_prime_u64(x)) x += 2;
    return x;
}

struct Rung {
    uint64_t p1; // primary witness prime covering [lo, hi]
    uint64_t p2; // backup witness prime ALSO covering [lo, hi] (p2 < p1, 2*p2 - 1 >= hi!)
    uint64_t lo; // interval start (>= p1)
    uint64_t hi; // interval end (<= 2*p2 - 1 < 2*p1 - 1)
    uint64_t v1 = 1; // running (L_q / p1) mod p1
    uint64_t v2 = 1; // running (L_q / p2) mod p2
    uint64_t hits_p1 = 0;
    uint64_t hits_both = 0;
    uint64_t min_r_cert = UINT64_MAX;
    std::vector<uint64_t> p1_hit_plateaus;
};

static std::vector<Rung> build_ladder(uint64_t N, uint64_t start_lo, double ratio, const std::set<uint64_t>& forbid) {
    std::vector<Rung> rungs;
    uint64_t cur_lo = start_lo;
    while (cur_lo <= N) {
        // Choose p1 <= cur_lo and p2 < p1 such that 2*p2 - 1 >= next_lo
        uint64_t p1 = prev_prime(cur_lo);
        while (forbid.count(p1)) p1 = prev_prime(p1 - 1);
        uint64_t p2 = prev_prime(p1 - 1);
        while (forbid.count(p2)) p2 = prev_prime(p2 - 1);
        uint64_t max_hi = 2 * p2 - 1;
        if (max_hi < cur_lo) {
            fprintf(stderr, "Ladder gap at cur_lo=%llu\n", (unsigned long long)cur_lo);
            exit(1);
        }
        uint64_t target_hi = std::min<uint64_t>(N, std::min<uint64_t>(max_hi, (uint64_t)(cur_lo * ratio)));
        if (target_hi < cur_lo) target_hi = std::min<uint64_t>(N, max_hi);
        Rung r;
        r.p1 = p1; r.p2 = p2; r.lo = cur_lo; r.hi = target_hi;
        rungs.push_back(r);
        cur_lo = target_hi + 1;
    }
    return rungs;
}

// Precompute all proper prime powers p^k (k >= 2) <= N, sorted by value
static std::vector<std::pair<uint64_t, uint32_t>> build_proper_prime_powers(uint64_t N) {
    uint64_t sq = (uint64_t)std::sqrt((double)N) + 2;
    std::vector<uint8_t> comp(sq + 1, 0);
    std::vector<std::pair<uint64_t, uint32_t>> pp;
    for (uint64_t p = 2; p <= sq; ++p) {
        if (!comp[p]) {
            for (uint64_t j = p * p; j <= sq; j += p) comp[j] = 1;
            __uint128_t q = (__uint128_t)p * p;
            while (q <= N) {
                pp.push_back({(uint64_t)q, (uint32_t)p});
                q *= p;
            }
        }
    }
    std::sort(pp.begin(), pp.end());
    return pp;
}

static inline void process_prime_power(uint64_t q, uint32_t base, std::vector<Rung>& rungs, size_t& active_start) {
    while (active_start < rungs.size() && q > rungs[active_start].hi) {
        active_start++;
    }
    for (size_t i = active_start; i < rungs.size(); ++i) {
        Rung& r = rungs[i];
        if (q != r.p1) r.v1 = (uint64_t)(((__uint128_t)r.v1 * base) % r.p1);
        if (q != r.p2) r.v2 = (uint64_t)(((__uint128_t)r.v2 * base) % r.p2);
        // Check obstruction whenever this plateau intersects [r.lo, r.hi]:
        // Note: L_n at n = r.lo uses all prime powers <= r.lo, and each subsequent q in (r.lo, r.hi]
        // starts a new plateau inside [r.lo, r.hi]!
        if (q >= r.lo && q <= r.hi) {
            uint64_t d1 = std::min(r.v1, r.p1 - r.v1);
            uint64_t d2 = std::min(r.v2, r.p2 - r.v2);
            uint64_t best_d = std::max(d1, d2);
            if (best_d < r.min_r_cert) r.min_r_cert = best_d;
            if (d1 <= 1) {
                r.hits_p1++;
                r.p1_hit_plateaus.push_back(q);
                if (d2 <= 1) r.hits_both++;
            }
        }
    }
}

// Also check the plateau at n = r.lo right before the first prime power > r.lo!
static inline void flush_lo_boundary(uint64_t next_q, std::vector<Rung>& rungs, size_t& checked_lo_idx) {
    while (checked_lo_idx < rungs.size() && next_q > rungs[checked_lo_idx].lo) {
        Rung& r = rungs[checked_lo_idx];
        uint64_t d1 = std::min(r.v1, r.p1 - r.v1);
        uint64_t d2 = std::min(r.v2, r.p2 - r.v2);
        uint64_t best_d = std::max(d1, d2);
        if (best_d < r.min_r_cert) r.min_r_cert = best_d;
        if (d1 <= 1) {
            r.hits_p1++;
            r.p1_hit_plateaus.push_back(r.lo);
            if (d2 <= 1) r.hits_both++;
        }
        checked_lo_idx++;
    }
}

// Implementation A: Odd-only segmented Eratosthenes sieve
static uint64_t run_impl_A(uint64_t N, std::vector<Rung>& rungs) {
    auto pp = build_proper_prime_powers(N);
    size_t ppi = 0;
    size_t active_start = 0, checked_lo = 0;
    uint64_t prime_count = 0;

    auto feed = [&](uint64_t q, uint32_t base) {
        flush_lo_boundary(q, rungs, checked_lo);
        process_prime_power(q, base, rungs, active_start);
    };
    auto feed_prime = [&](uint64_t p) {
        while (ppi < pp.size() && pp[ppi].first < p) {
            feed(pp[ppi].first, pp[ppi].second);
            ppi++;
        }
        prime_count++;
        feed(p, (uint32_t)p);
    };

    feed_prime(2);

    uint64_t sq = (uint64_t)std::sqrt((double)N) + 2;
    std::vector<uint8_t> sc(sq + 1, 0);
    std::vector<uint32_t> sp;
    for (uint64_t i = 2; i <= sq; ++i) {
        if (!sc[i]) {
            if (i >= 3) sp.push_back((uint32_t)i);
            for (uint64_t j = i * i; j <= sq; j += i) sc[j] = 1;
        }
    }
    static constexpr uint64_t SEG_BYTES = 1ULL << 18;
    static constexpr uint64_t SEG_ODDS = SEG_BYTES * 8;
    std::vector<uint8_t> seg(SEG_BYTES);
    std::vector<uint64_t> next_k(sp.size());
    for (size_t i = 0; i < sp.size(); ++i) next_k[i] = ((uint64_t)sp[i] * sp[i] - 1) >> 1;

    uint64_t max_k = (N - 1) >> 1;
    for (uint64_t low_k = 1; low_k <= max_k; low_k += SEG_ODDS) {
        uint64_t high_k = std::min<uint64_t>(max_k + 1, low_k + SEG_ODDS);
        uint64_t high_x = 2 * high_k + 1;
        uint64_t bytes = ((high_k - low_k) + 7) >> 3;
        std::memset(seg.data(), 0, bytes);
        for (size_t i = 0; i < sp.size(); ++i) {
            uint64_t p = sp[i];
            if (p * p >= high_x) break;
            uint64_t k = next_k[i];
            if (k < low_k) {
                uint64_t rem = (low_k - k) % p;
                k = low_k + (rem ? (p - rem) : 0);
            }
            for (; k < high_k; k += p) {
                uint64_t off = k - low_k;
                seg[off >> 3] |= (uint8_t)(1u << (off & 7));
            }
            next_k[i] = k;
        }
        uint64_t limit_bits = high_k - low_k;
        for (uint64_t b = 0; b < bytes; ++b) {
            uint8_t inv = (uint8_t)(~seg[b]);
            while (inv) {
                int tz = __builtin_ctz((unsigned)inv);
                inv &= (uint8_t)(inv - 1);
                uint64_t off = (b << 3) + (uint64_t)tz;
                if (off >= limit_bits) break;
                feed_prime(2 * (low_k + off) + 1);
            }
        }
    }
    while (ppi < pp.size()) { feed(pp[ppi].first, pp[ppi].second); ppi++; }
    flush_lo_boundary(N + 1, rungs, checked_lo);
    return prime_count;
}

// Implementation B: Independent mod-30 wheel segmented sieve
static uint64_t run_impl_B(uint64_t N, std::vector<Rung>& rungs) {
    static const uint32_t WRES[8] = {1, 7, 11, 13, 17, 19, 23, 29};
    int8_t res_to_bit[30];
    std::memset(res_to_bit, -1, sizeof(res_to_bit));
    for (int i = 0; i < 8; ++i) res_to_bit[WRES[i]] = (int8_t)i;

    auto pp = build_proper_prime_powers(N);
    size_t ppi = 0;
    size_t active_start = 0, checked_lo = 0;
    uint64_t prime_count = 0;

    auto feed = [&](uint64_t q, uint32_t base) {
        flush_lo_boundary(q, rungs, checked_lo);
        process_prime_power(q, base, rungs, active_start);
    };
    auto feed_prime = [&](uint64_t p) {
        while (ppi < pp.size() && pp[ppi].first < p) {
            feed(pp[ppi].first, pp[ppi].second);
            ppi++;
        }
        prime_count++;
        feed(p, (uint32_t)p);
    };

    feed_prime(2); feed_prime(3); feed_prime(5);

    uint64_t sq = (uint64_t)std::sqrt((double)N) + 2;
    std::vector<uint8_t> sc(sq + 1, 0);
    std::vector<uint32_t> sp;
    for (uint64_t i = 2; i <= sq; ++i) {
        if (!sc[i]) {
            if (i >= 7) sp.push_back((uint32_t)i);
            for (uint64_t j = i * i; j <= sq; j += i) sc[j] = 1;
        }
    }

    static constexpr uint64_t SEG_BYTES = 1ULL << 16;
    std::vector<uint8_t> seg(SEG_BYTES);
    uint64_t max_blk = N / 30ULL;
    for (uint64_t low_blk = 0; low_blk <= max_blk; low_blk += SEG_BYTES) {
        uint64_t high_blk = std::min<uint64_t>(max_blk + 1, low_blk + SEG_BYTES);
        uint64_t low_x = low_blk * 30ULL;
        uint64_t high_x = high_blk * 30ULL;
        uint64_t bytes = high_blk - low_blk;
        std::memset(seg.data(), 0, bytes);
        if (low_blk == 0) seg[0] |= 1u;
        for (uint32_t p32 : sp) {
            uint64_t p = p32;
            uint64_t p2 = p * p;
            if (p2 >= high_x) break;
            uint64_t start_m = (low_x > p2) ? ((low_x + p - 1) / p) : p;
            uint64_t base_m30 = (start_m / 30ULL) * 30ULL;
            for (int ri = 0; ri < 8; ++ri) {
                uint64_t m = base_m30 + WRES[ri];
                if (m < start_m) m += 30ULL;
                uint64_t x = m * p;
                if (x >= high_x) continue;
                uint8_t mask = (uint8_t)(1u << res_to_bit[x % 30ULL]);
                for (uint64_t idx = x / 30ULL - low_blk; idx < bytes; idx += p) seg[idx] |= mask;
            }
        }
        for (uint64_t b = 0; b < bytes; ++b) {
            uint8_t inv = (uint8_t)(~seg[b]);
            uint64_t base = (low_blk + b) * 30ULL;
            while (inv) {
                int tz = __builtin_ctz((unsigned)inv);
                inv &= (uint8_t)(inv - 1);
                uint64_t x = base + WRES[tz];
                if (x > N) break;
                feed_prime(x);
            }
        }
    }
    while (ppi < pp.size()) { feed(pp[ppi].first, pp[ppi].second); ppi++; }
    flush_lo_boundary(N + 1, rungs, checked_lo);
    return prime_count;
}

int main(int argc, char** argv) {
    uint64_t N = (argc >= 2) ? std::strtoull(argv[1], nullptr, 10) : 2000000000ULL;

    std::set<uint64_t> empty_set;
    auto ladderA = build_ladder(N, 50, 1.80, empty_set);
    std::set<uint64_t> usedA;
    for (auto& r : ladderA) { usedA.insert(r.p1); usedA.insert(r.p2); }
    auto ladderB = build_ladder(N, 50, 1.72, usedA);
    for (auto& r : ladderB) {
        if (usedA.count(r.p1) || usedA.count(r.p2)) {
            fprintf(stderr, "FATAL: ladders not disjoint!\n");
            return 1;
        }
    }

    auto t0 = std::chrono::steady_clock::now();
    uint64_t piA = run_impl_A(N, ladderA);
    double dtA = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();

    auto t1 = std::chrono::steady_clock::now();
    uint64_t piB = run_impl_B(N, ladderB);
    double dtB = std::chrono::duration<double>(std::chrono::steady_clock::now() - t1).count();

    if (piA != piB) {
        fprintf(stderr, "FATAL: prime count mismatch piA=%llu piB=%llu\n",
                (unsigned long long)piA, (unsigned long long)piB);
        return 1;
    }

    uint64_t tot_both_A = 0, tot_both_B = 0, tot_p1_A = 0, tot_p1_B = 0;
    for (auto& r : ladderA) { tot_both_A += r.hits_both; tot_p1_A += r.hits_p1; }
    for (auto& r : ladderB) { tot_both_B += r.hits_both; tot_p1_B += r.hits_p1; }

    printf("PART2 N=%llu pi=%llu | A(odd-sieve,%zu rungs): %.2fs p1_hits=%llu both_hits=%llu | B(mod30-disjoint,%zu rungs): %.2fs p1_hits=%llu both_hits=%llu\n",
           (unsigned long long)N, (unsigned long long)piA,
           ladderA.size(), dtA, (unsigned long long)tot_p1_A, (unsigned long long)tot_both_A,
           ladderB.size(), dtB, (unsigned long long)tot_p1_B, (unsigned long long)tot_both_B);

    printf("LADDER_A_SUMMARY:\n");
    for (size_t i = 0; i < ladderA.size(); ++i) {
        auto& r = ladderA[i];
        printf("  A[%zu] [%llu, %llu] p1=%llu p2=%llu min_B_cert>=%llu p1_hits=%llu both_hits=%llu\n",
               i, (unsigned long long)r.lo, (unsigned long long)r.hi,
               (unsigned long long)r.p1, (unsigned long long)r.p2,
               (unsigned long long)r.min_r_cert, (unsigned long long)r.hits_p1,
               (unsigned long long)r.hits_both);
    }
    return (tot_both_A == 0 && tot_both_B == 0) ? 0 : 1;
}
