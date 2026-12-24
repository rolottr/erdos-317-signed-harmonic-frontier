#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <string>
#include <vector>

extern "C" {
typedef struct {
    int _mp_alloc;
    int _mp_size;
    unsigned long *_mp_d;
} __mpz_struct;
typedef __mpz_struct mpz_t[1];
typedef __mpz_struct *mpz_ptr;
typedef const __mpz_struct *mpz_srcptr;

void __gmpz_init(mpz_ptr);
void __gmpz_init_set_ui(mpz_ptr, unsigned long);
void __gmpz_init_set_si(mpz_ptr, long);
void __gmpz_clear(mpz_ptr);
void __gmpz_set(mpz_ptr, mpz_srcptr);
void __gmpz_set_ui(mpz_ptr, unsigned long);
void __gmpz_set_si(mpz_ptr, long);
void __gmpz_abs(mpz_ptr, mpz_srcptr);
void __gmpz_add(mpz_ptr, mpz_srcptr, mpz_srcptr);
void __gmpz_sub(mpz_ptr, mpz_srcptr, mpz_srcptr);
void __gmpz_mul(mpz_ptr, mpz_srcptr, mpz_srcptr);
void __gmpz_mul_ui(mpz_ptr, mpz_srcptr, unsigned long);
void __gmpz_mul_si(mpz_ptr, mpz_srcptr, long);
void __gmpz_tdiv_q_ui(mpz_ptr, mpz_srcptr, unsigned long);
void __gmpz_gcd(mpz_ptr, mpz_srcptr, mpz_srcptr);
void __gmpz_tdiv_q(mpz_ptr, mpz_srcptr, mpz_srcptr);
int  __gmpz_cmp(mpz_srcptr, mpz_srcptr);
int  __gmpz_cmp_ui(mpz_srcptr, unsigned long);
size_t __gmpz_sizeinbase(mpz_srcptr, int);
char *__gmpz_get_str(char *, int, mpz_srcptr);
}

// Exact signed harmonic minima M(n) = min { |sum_{k=1}^n delta_k / k| > 0 : delta_k in {-1, 0, +1} }
// and B(n) = lcm(1..n) * M(n) for Erdos Problem #317.
//
// Dual-base verification:
//   Mode 0 (Impl A): Smooth base {2, 3, 5, 7, 11, 13}, ascending non-smooth DFS order
//   Mode 1 (Impl B): Smooth base {2, 3, 5, 7, 11, 17}, descending non-smooth DFS order
// Both use 100% sound signed smooth-bitset collapse + 128-bit fixed-point pruning + exact GMP rational check.

static std::string to_dec(mpz_srcptr x) {
    size_t len = __gmpz_sizeinbase(x, 10) + 2;
    std::string s(len, '\0');
    __gmpz_get_str(&s[0], 10, x);
    s.resize(strlen(s.c_str()));
    return s;
}

static bool is_smooth(int k, const std::vector<int>& base) {
    int x = k;
    for (int p : base) while (x % p == 0) x /= p;
    return x == 1;
}

static uint64_t lcm64(uint64_t a, uint64_t b) {
    return a / std::gcd(a, b) * b;
}

struct Bitset {
    std::vector<uint64_t> w;
    size_t nbits = 0;
    void init(size_t bits) {
        nbits = bits;
        w.assign((bits + 63) >> 6, 0ULL);
    }
    inline void set(size_t i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline bool get(size_t i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }

    // dst = src | (src << sh) | (src >> sh), clipped to [0, nbits)
    static void ternary_step(const Bitset& src, Bitset& dst, size_t sh) {
        size_t nw = src.w.size();
        dst.nbits = src.nbits;
        dst.w = src.w;
        size_t wsh = sh >> 6;
        unsigned bsh = (unsigned)(sh & 63);
        // OR with (src << sh)
        if (bsh == 0) {
            for (size_t i = wsh; i < nw; ++i) dst.w[i] |= src.w[i - wsh];
        } else {
            unsigned rsh = 64 - bsh;
            for (size_t i = wsh; i < nw; ++i) {
                uint64_t lo = src.w[i - wsh] << bsh;
                uint64_t hi = (i > wsh) ? (src.w[i - wsh - 1] >> rsh) : 0ULL;
                dst.w[i] |= (lo | hi);
            }
        }
        // OR with (src >> sh)
        if (bsh == 0) {
            for (size_t i = 0; i + wsh < nw; ++i) dst.w[i] |= src.w[i + wsh];
        } else {
            unsigned lsh = 64 - bsh;
            for (size_t i = 0; i + wsh < nw; ++i) {
                uint64_t lo = src.w[i + wsh] >> bsh;
                uint64_t hi = (i + wsh + 1 < nw) ? (src.w[i + wsh + 1] << lsh) : 0ULL;
                dst.w[i] |= (lo | hi);
            }
        }
        // Mask top bits beyond nbits
        unsigned rem = (unsigned)(dst.nbits & 63);
        if (rem) dst.w[nw - 1] &= (1ULL << rem) - 1ULL;
    }
};

struct SolverResult {
    int n;
    std::string M_num, M_den, B_val;
    double M_double;
    std::vector<int> pos_terms;
    std::vector<int> neg_terms;
    double elapsed_sec;
};

static SolverResult solve_n(int n, const std::vector<int>& base, bool descending,
                            const SolverResult* prev_seed) {
    auto t0 = std::chrono::steady_clock::now();
    std::vector<int> S, T;
    for (int k = 1; k <= n; ++k) {
        if (is_smooth(k, base)) S.push_back(k);
        else T.push_back(k);
    }
    if (descending) std::reverse(T.begin(), T.end());

    // Compute L_S = lcm(S) and W_max = sum_{k in S} L_S / k
    uint64_t LS = 1;
    for (int k : S) LS = lcm64(LS, (uint64_t)k);
    std::vector<uint64_t> ws;
    uint64_t Wmax = 0;
    for (int k : S) {
        uint64_t w = LS / (uint64_t)k;
        ws.push_back(w);
        Wmax += w;
    }

    // Build signed smooth bitset layers (only keep final bitset for search; reconstruct later if needed)
    size_t offset = (size_t)Wmax;
    size_t nbits = (size_t)(2 * Wmax + 1);
    Bitset bs_cur, bs_nxt;
    bs_cur.init(nbits);
    bs_cur.set(offset);
    for (uint64_t w : ws) {
        Bitset::ternary_step(bs_cur, bs_nxt, (size_t)w);
        bs_cur.w.swap(bs_nxt.w);
    }

    // Compute full L_n = lcm(1..n) in GMP
    mpz_t Ln, tmp_g, tmp_q;
    __gmpz_init_set_ui(Ln, 1);
    __gmpz_init(tmp_g); __gmpz_init(tmp_q);
    for (int k = 1; k <= n; ++k) {
        __gmpz_set_ui(tmp_q, (unsigned long)k);
        __gmpz_gcd(tmp_g, Ln, tmp_q);
        __gmpz_tdiv_q(tmp_q, tmp_q, tmp_g);
        __gmpz_mul(Ln, Ln, tmp_q);
    }
    // Exact weights W_full[k] = Ln / k for k in 1..n, and LS_factor = Ln / LS
    std::vector<mpz_t> Wfull(n + 1);
    for (int k = 1; k <= n; ++k) {
        __gmpz_init(Wfull[k]);
        __gmpz_tdiv_q_ui(Wfull[k], Ln, (unsigned long)k);
    }
    mpz_t LS_factor;
    __gmpz_init(LS_factor);
    __gmpz_tdiv_q_ui(LS_factor, Ln, (unsigned long)LS);

    // Best B(n) = L_n * M(n) (always a positive integer!)
    mpz_t best_B;
    __gmpz_init(best_B);
    std::vector<int> best_pos, best_neg;
    bool has_best = false;

    // Seed with previous n-1 witness if available (valid for n since delta_n = 0!)
    if (prev_seed) {
        mpz_t acc;
        __gmpz_init_set_ui(acc, 0);
        for (int k : prev_seed->pos_terms) __gmpz_add(acc, acc, Wfull[k]);
        for (int k : prev_seed->neg_terms) __gmpz_sub(acc, acc, Wfull[k]);
        __gmpz_abs(acc, acc);
        if (__gmpz_cmp_ui(acc, 0) > 0) {
            __gmpz_set(best_B, acc);
            best_pos = prev_seed->pos_terms;
            best_neg = prev_seed->neg_terms;
            has_best = true;
        }
        __gmpz_clear(acc);
    }
    // Also seed from smallest positive smooth-only bit (> offset)
    for (size_t i = offset + 1; i < nbits; ++i) {
        if (bs_cur.get(i)) {
            uint64_t x = i - offset;
            mpz_t cand; __gmpz_init(cand);
            __gmpz_mul_ui(cand, LS_factor, (unsigned long)x);
            if (!has_best || __gmpz_cmp(cand, best_B) < 0) {
                __gmpz_set(best_B, cand);
                has_best = true;
                // Mark as smooth-only to reconstruct later
                best_pos.clear(); best_neg.clear();
            }
            __gmpz_clear(cand);
            break;
        }
    }

    // Fixed-point representation in units of 1 / (LS * 2^64):
    // val_T(k) = round(LS * 2^64 / k) as __int128!
    // Wait: we represent y * LS as signed __int128 with 64 fractional bits!
    // Then rounding error per term is <= 1 unit (2^{-64}), total error <= |T| units <= 64 units!
    int mT = (int)T.size();
    std::vector<__int128> fp_T(mT);
    std::vector<__int128> suf_T(mT + 1, 0);
    __uint128_t LS_shifted = ((__uint128_t)LS) << 64;
    for (int i = 0; i < mT; ++i) {
        uint64_t k = (uint64_t)T[i];
        __uint128_t q = (LS_shifted + (k >> 1)) / k;
        fp_T[i] = (__int128)q;
    }
    for (int i = mT - 1; i >= 0; --i) suf_T[i] = suf_T[i + 1] + fp_T[i];

    // Current best threshold in units of (1 / LS) * 2^64:
    // If best_M * LS >= 0.25, disable tight fractional filter (use UINT64_MAX)!
    auto compute_eps64 = [&]() -> uint64_t {
        // best_M * LS = best_B / LS_factor
        // Compare 4 * best_B with LS_factor
        mpz_t fourB; __gmpz_init(fourB);
        __gmpz_mul_ui(fourB, best_B, 4);
        if (__gmpz_cmp(fourB, LS_factor) >= 0) {
            __gmpz_clear(fourB);
            return UINT64_MAX;
        }
        // Compute ceil((best_B * 2^64) / LS_factor) + 256 (generous error margin!)
        mpz_t num, q; __gmpz_init(num); __gmpz_init(q);
        __gmpz_mul_ui(num, best_B, 1ULL << 32);
        __gmpz_mul_ui(num, num, 1ULL << 32);
        __gmpz_tdiv_q(q, num, LS_factor);
        uint64_t res = 0;
        std::string qs = to_dec(q);
        res = std::strtoull(qs.c_str(), nullptr, 10) + 512ULL;
        __gmpz_clear(fourB); __gmpz_clear(num); __gmpz_clear(q);
        return res;
    };

    auto compute_rad = [&]() -> int64_t {
        // Exact upper bound on ceil(best_B / LS_factor) + 2
        mpz_t q; __gmpz_init(q);
        __gmpz_tdiv_q(q, best_B, LS_factor);
        std::string qs = to_dec(q);
        __gmpz_clear(q);
        return (int64_t)std::strtoull(qs.c_str(), nullptr, 10) + 3;
    };

    uint64_t eps64 = compute_eps64();
    int64_t rad = (eps64 == UINT64_MAX) ? compute_rad() : 2;
    __int128 max_bound = (((__int128)Wmax + 2) << 64);

    // Track best witness as (smooth_x, T_signs)
    bool improved_via_dfs = false;
    int64_t best_smooth_x = 0;
    std::vector<int8_t> best_T_signs(mT, 0);
    std::vector<int8_t> cur_T_signs(mT, 0);

    mpz_t eval_acc, eval_cand, eval_s;
    __gmpz_init(eval_acc); __gmpz_init(eval_cand); __gmpz_init(eval_s);

    auto check_leaf = [&](__int128 y_fp) {
        // Want |x + y_fp / 2^64| < best_M * LS
        // So x near -y_fp / 2^64
        __int128 neg_y = -y_fp;
        if (eps64 != UINT64_MAX) {
            // Fast fractional check: distance of neg_y to nearest integer in 2^{-64} units
            uint64_t frac = (uint64_t)neg_y;
            uint64_t dist = (frac <= (1ULL << 63)) ? frac : (0ULL - frac);
            if (dist > eps64) return;
            // Nearest integer x_int
            int64_t x_int = (int64_t)(neg_y >> 64);
            if (frac > (1ULL << 63)) x_int++;
            if (x_int < -(int64_t)Wmax || x_int > (int64_t)Wmax) return;
            if (!bs_cur.get((size_t)((int64_t)offset + x_int))) return;

            // Exact GMP verification of x_int * LS_factor + sum_{i} cur_T_signs[i] * Wfull[T[i]]
            __gmpz_set_si(eval_acc, 0);
            for (int i = 0; i < mT; ++i) {
                if (cur_T_signs[i] == 1) __gmpz_add(eval_acc, eval_acc, Wfull[T[i]]);
                else if (cur_T_signs[i] == -1) __gmpz_sub(eval_acc, eval_acc, Wfull[T[i]]);
            }
            __gmpz_mul_si(eval_s, LS_factor, (long)x_int);
            __gmpz_add(eval_cand, eval_acc, eval_s);
            __gmpz_abs(eval_cand, eval_cand);
            if (__gmpz_cmp_ui(eval_cand, 0) > 0 && __gmpz_cmp(eval_cand, best_B) < 0) {
                __gmpz_set(best_B, eval_cand);
                best_smooth_x = x_int;
                best_T_signs = cur_T_signs;
                improved_via_dfs = true;
                eps64 = compute_eps64();
            }
        } else {
            // Sound unfiltered fallback: scan exact integer window [x_mid - rad, x_mid + rad]
            int64_t x_mid = (int64_t)(neg_y >> 64);
            int64_t lo = std::max<int64_t>(-(int64_t)Wmax, x_mid - rad);
            int64_t hi = std::min<int64_t>((int64_t)Wmax, x_mid + rad);
            __gmpz_set_si(eval_acc, 0);
            for (int i = 0; i < mT; ++i) {
                if (cur_T_signs[i] == 1) __gmpz_add(eval_acc, eval_acc, Wfull[T[i]]);
                else if (cur_T_signs[i] == -1) __gmpz_sub(eval_acc, eval_acc, Wfull[T[i]]);
            }
            for (int64_t x = lo; x <= hi; ++x) {
                if (!bs_cur.get((size_t)((int64_t)offset + x))) continue;
                __gmpz_mul_si(eval_s, LS_factor, (long)x);
                __gmpz_add(eval_cand, eval_acc, eval_s);
                __gmpz_abs(eval_cand, eval_cand);
                if (__gmpz_cmp_ui(eval_cand, 0) > 0 && __gmpz_cmp(eval_cand, best_B) < 0) {
                    __gmpz_set(best_B, eval_cand);
                    best_smooth_x = x;
                    best_T_signs = cur_T_signs;
                    improved_via_dfs = true;
                    eps64 = compute_eps64();
                    if (eps64 == UINT64_MAX) rad = compute_rad();
                }
            }
        }
    };

    // Symmetry breaking: fix first nonzero sign in T to +1 (cuts search space by 2x;
    // the all-zero T case is ALREADY covered by the smooth-only seed!)
    auto dfs = [&](auto&& self, int idx, __int128 y_fp, bool seen_nz) -> void {
        if (idx == mT) {
            if (seen_nz) check_leaf(y_fp);
            return;
        }
        // Range pruning: even adding/subtracting all remaining T terms cannot bring y within [-Wmax-2, Wmax+2]
        __int128 abs_y = (y_fp < 0) ? -y_fp : y_fp;
        if (abs_y - suf_T[idx] > max_bound) return;

        // Branch 0
        cur_T_signs[idx] = 0;
        self(self, idx + 1, y_fp, seen_nz);

        // Branch +1
        cur_T_signs[idx] = 1;
        self(self, idx + 1, y_fp + fp_T[idx], true);

        // Branch -1 (only if a previous T element was already nonzero)
        if (seen_nz) {
            cur_T_signs[idx] = -1;
            self(self, idx + 1, y_fp - fp_T[idx], true);
        }
    };

    dfs(dfs, 0, 0, false);

    // Reconstruct exact smooth terms if improved_via_dfs (or smooth-only best)
    if (improved_via_dfs || (best_pos.empty() && best_neg.empty())) {
        // Re-run bitset layers saving snapshots to reconstruct exact smooth_x!
        int64_t target_x = best_smooth_x;
        if (!improved_via_dfs) {
            // Find smallest positive smooth bit
            for (size_t i = offset + 1; i < nbits; ++i) {
                if (bs_cur.get(i)) { target_x = (int64_t)(i - offset); break; }
            }
        }
        std::vector<Bitset> layers(S.size() + 1);
        layers[0].init(nbits);
        layers[0].set(offset);
        for (size_t i = 0; i < S.size(); ++i) {
            Bitset::ternary_step(layers[i], layers[i + 1], (size_t)ws[i]);
        }
        best_pos.clear(); best_neg.clear();
        int64_t cur_pos = (int64_t)offset + target_x;
        for (int i = (int)S.size() - 1; i >= 0; --i) {
            int64_t w = (int64_t)ws[i];
            if (layers[i].get((size_t)cur_pos)) {
                // delta = 0
            } else if (cur_pos - w >= 0 && layers[i].get((size_t)(cur_pos - w))) {
                best_pos.push_back(S[i]);
                cur_pos -= w;
            } else if (cur_pos + w < (int64_t)nbits && layers[i].get((size_t)(cur_pos + w))) {
                best_neg.push_back(S[i]);
                cur_pos += w;
            } else {
                fprintf(stderr, "FATAL: smooth witness reconstruction failed at n=%d!\n", n);
                exit(2);
            }
        }
        if (improved_via_dfs) {
            for (int i = 0; i < mT; ++i) {
                if (best_T_signs[i] == 1) best_pos.push_back(T[i]);
                else if (best_T_signs[i] == -1) best_neg.push_back(T[i]);
            }
        }
        std::sort(best_pos.begin(), best_pos.end());
        std::sort(best_neg.begin(), best_neg.end());
    }

    // Reduce best_B / Ln to lowest terms M_num / M_den
    mpz_t g, m_num, m_den;
    __gmpz_init(g); __gmpz_init(m_num); __gmpz_init(m_den);
    __gmpz_gcd(g, best_B, Ln);
    __gmpz_tdiv_q(m_num, best_B, g);
    __gmpz_tdiv_q(m_den, Ln, g);

    // Double value for display
    double m_dbl = 0.0;
    for (int k : best_pos) m_dbl += 1.0 / k;
    for (int k : best_neg) m_dbl -= 1.0 / k;
    m_dbl = std::fabs(m_dbl);

    SolverResult res;
    res.n = n;
    res.M_num = to_dec(m_num);
    res.M_den = to_dec(m_den);
    res.B_val = to_dec(best_B);
    res.M_double = m_dbl;
    res.pos_terms = best_pos;
    res.neg_terms = best_neg;
    res.elapsed_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();

    __gmpz_clear(g); __gmpz_clear(m_num); __gmpz_clear(m_den);
    __gmpz_clear(eval_acc); __gmpz_clear(eval_cand); __gmpz_clear(eval_s);
    __gmpz_clear(best_B); __gmpz_clear(LS_factor);
    for (int k = 1; k <= n; ++k) __gmpz_clear(Wfull[k]);
    __gmpz_clear(Ln); __gmpz_clear(tmp_g); __gmpz_clear(tmp_q);
    return res;
}

int main(int argc, char** argv) {
    int NMAX = (argc >= 2) ? std::atoi(argv[1]) : 50;
    int mode = (argc >= 3) ? std::atoi(argv[2]) : 0; // 0 = Impl A, 1 = Impl B
    std::vector<int> base = (mode == 0) ? std::vector<int>{2, 3, 5, 7, 11, 13}
                                        : std::vector<int>{2, 3, 5, 7, 11, 17};
    bool desc = (mode == 1);

    SolverResult prev;
    bool has_prev = false;
    for (int n = 1; n <= NMAX; ++n) {
        SolverResult r = solve_n(n, base, desc, has_prev ? &prev : nullptr);
        double scaled = std::ldexp(r.M_double, n);
        printf("N=%d mode=%d B=%s M=%s/%s 2^n*M=%.8f time=%.3fs pos=[",
               n, mode, r.B_val.c_str(), r.M_num.c_str(), r.M_den.c_str(),
               scaled, r.elapsed_sec);
        for (size_t i = 0; i < r.pos_terms.size(); ++i) printf("%s%d", i ? "," : "", r.pos_terms[i]);
        printf("] neg=[");
        for (size_t i = 0; i < r.neg_terms.size(); ++i) printf("%s%d", i ? "," : "", r.neg_terms[i]);
        printf("]\n");
        fflush(stdout);
        prev = std::move(r);
        has_prev = true;
    }
    return 0;
}
