#!/usr/bin/env python3
"""Exact finite checks for signed reciprocal sums (Erdős #317).

For n through 32, pair each ternary witness with a modular lower bound.
Check binary and ternary counts through 14 and 12 respectively. Test the
ratio condition on pairs drawn from the 40 smallest positive numerators
(or all if fewer), for n from 2 through 8. Test the cubic at 36 checkpoints
and search for its first positive root for n from 2 through 15.

Recompute modular lower bounds at n = 50 and 100. At 70, 250 and 270
check only that the supplied numbers solve the cubic. Also check the
rough denominator counts, prime powers at four chosen cutoffs, and the
top-band prime obstruction for 5 <= n <= 2000.

All inequalities use integers. Decimal values are for display only.
A violation exits with status 10. Run --self-test for negative controls.
"""

import argparse
import bisect
import hashlib
import json
import math
import os
import sys

VIOLATION_EXIT = 10


def fail_violation(label, detail):
    print(f"VIOLATION: [{label}] {detail}")
    raise SystemExit(VIOLATION_EXIT)


def require(cond, label, detail):
    if not cond:
        fail_violation(label, detail)


def lcm_int(a, b):
    return (a // math.gcd(a, b)) * b


def build_lcm_table(nmax):
    L = [1] * (nmax + 1)
    for n in range(1, nmax + 1):
        L[n] = lcm_int(L[n - 1], n)
    return L


def sieve_primes(nmax):
    is_p = [True] * (nmax + 1)
    is_p[0] = False
    if nmax >= 1:
        is_p[1] = False
    p = 2
    while p * p <= nmax:
        if is_p[p]:
            for j in range(p * p, nmax + 1, p):
                is_p[j] = False
        p += 1
    return [i for i in range(2, nmax + 1) if is_p[i]]


# Exact m(n) witnesses for n = 1..32
EXACT_WITNESSES_1_32 = {
    1: (1, [1]),
    2: (1, [1, -1]),
    3: (1, [1, -1, -1]),
    4: (1, [0, 0, 1, -1]),
    5: (2, [-1, 1, 1, 0, 1]),
    6: (2, [0, 0, -1, 0, 1, 1]),
    7: (4, [-1, 1, 0, 0, 1, 1, 1]),
    8: (7, [-1, 1, 1, 1, -1, 0, 0, 1]),
    9: (4, [0, 0, 0, 0, 1, -1, -1, 0, 1]),
    10: (3, [1, -1, 0, -1, 0, -1, 1, -1, 0, -1]),
    11: (12, [-1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1]),
    12: (12, [1, -1, -1, -1, 1, -1, 1, 0, 0, -1, 1, -1]),
    13: (9, [-1, 1, 0, 1, -1, 1, 1, 1, 0, 1, -1, 1, -1]),
    14: (9, [-1, 1, 0, 1, -1, 1, 1, 1, 0, 1, -1, 1, -1, 0]),
    15: (9, [-1, 1, 0, 1, -1, 1, 1, 1, 0, 1, -1, 1, -1, 0, 0]),
    16: (18, [-1, 1, 0, 1, -1, 1, 1, 1, 0, 1, -1, 1, -1, 0, 0, 0]),
    17: (46, [-1, 1, 0, 1, -1, 1, 1, 1, -1, 1, 1, 0, -1, 1, 0, 0, -1]),
    18: (46, [0, 0, 0, 0, -1, 0, 1, -1, 1, 1, 1, 0, -1, 1, 0, 0, -1, -1]),
    19: (874, [-1, 1, 0, 1, 0, 0, 1, 1, 1, -1, 1, 0, -1, 1, 0, 0, -1, -1, 0]),
    20: (874, [0, 0, 0, 0, -1, 0, 1, -1, 1, 1, 1, 0, -1, 1, 0, 0, -1, -1, 0, 0]),
    21: (874, [0, 0, 0, 0, 0, -1, 0, 1, 1, 0, 1, 0, -1, 0, -1, 0, -1, -1, 0, 1, 1]),
    22: (299, [-1, 1, 1, 1, -1, 0, 0, 0, -1, 0, 1, 0, 0, -1, -1, 1, 1, 1, 1, 0, 0, 1]),
    23: (399, [0, 0, -1, 0, 1, -1, 1, 0, 1, 1, -1, 0, 1, 1, 0, -1, -1, 1, 0, 0, -1, 1, -1]),
    24: (399, [-1, 1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0]),
    25: (1995, [-1, 1, 0, 1, 1, -1, 1, 1, -1, 1, 0, 0, 1, 1, 0, 1, -1, -1, 0, 0, -1, -1, -1, 0, 0]),
    26: (1995, [-1, 1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 0, 0]),
    27: (460, [1, -1, 0, -1, 1, -1, 0, -1, 1, -1, 1, -1, 1, -1, 0, 0, -1, 0, 1, -1, -1, 0, 0, -1, 0, 0, -1]),
    28: (460, [-1, 1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1, -1, 0, -1, 1, 1, 1, 0, 0, 0, 1, 0, 0, -1, 0]),
    29: (13340, [-1, 1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1, -1, 0, -1, 1, 1, 1, 0, 0, 0, 1, 0, 0, -1, 0, 0]),
    30: (13340, [1, -1, 1, -1, 0, -1, 0, -1, 0, -1, 1, -1, 1, -1, 1, 0, -1, -1, 1, -1, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1]),
    31: (2057, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, -1, 0, 1, -1, 1, -1, 1]),
    32: (4114, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 1, 0, 0, 0, -1, 0, 1, 0, -1, 1, -1, 1, -1, 0]),
}

# Cubic root candidates. Only the n=100 entry is compared to a recomputed bound here.
CUBIC_ROOT_CHECKPOINTS = {
    50: 3065857,
    70: 8755958248,
    100: 63762612218646,
    250: 275105211147378267356450466657904995806201,
    270: 15136056155072764888445055860713050393675191381,
}


def compute_exact_binary_and_signed_dp(nmax_bin, nmax_signed):
    """Independent exact DPs for D_{0,1}(n), D_{-1,0,1}(n), and m(n)."""
    bin_stats = {}
    L = 1
    V = [0]
    for n in range(1, nmax_bin + 1):
        mult = n // math.gcd(L, n)
        L_new = L * mult
        w = L_new // n
        if mult > 1:
            V = [x * mult for x in V]
        merged = sorted(set(V) | {x + w for x in V})
        min_gap = min(merged[i] - merged[i - 1] for i in range(1, len(merged)))
        bin_stats[n] = (L_new, len(merged), min_gap)
        V = merged
        L = L_new

    signed_stats = {}
    L = 1
    W = {0}
    for n in range(1, nmax_signed + 1):
        mult = n // math.gcd(L, n)
        L_new = L * mult
        w = L_new // n
        S = {x * mult for x in W}
        W_new = set(S)
        for x in S:
            W_new.add(x + w)
            W_new.add(abs(x - w))
        pos_min = min(x for x in W_new if x > 0)
        d_signed = 2 * len(W_new) - 1
        signed_stats[n] = (L_new, d_signed, pos_min)
        W = W_new
        L = L_new
    return bin_stats, signed_stats


def verify_exact_witnesses(L, witnesses, max_2n_m_n20_bound=3):
    """Verify every exact witness delta in {-1,0,1}^n for n=1..32."""
    require(set(witnesses) == set(range(1, 33)), "witness_range", "expected n=1..32")
    first_gt_bound = None
    for n, (expected_num, delta) in sorted(witnesses.items()):
        require(len(delta) == n, "witness_len", f"n={n}: len(delta)={len(delta)} != {n}")
        for idx, c in enumerate(delta):
            require(c in (-1, 0, 1), "witness_coeff", f"n={n} k={idx+1}: coeff {c} not in {{-1,0,1}}")
        Ln = L[n]
        total = sum(c * (Ln // (k + 1)) for k, c in enumerate(delta))
        require(abs(total) == expected_num and expected_num > 0,
                "witness_sum", f"n={n}: |sum|={abs(total)} != expected {expected_num}")
        _, _, lower = exact_mitm_lb(n, n // 3, L)
        require(lower == expected_num, "witness_lower_bound",
                f"n={n}: lower={lower}, witness={expected_num}")
        # Exact rational check: m(n) * 2^n > max_2n_m_n20_bound iff expected_num * 2^n > max_2n_m_n20_bound * Ln
        if expected_num * (1 << n) > max_2n_m_n20_bound * Ln and first_gt_bound is None:
            first_gt_bound = n
    return first_gt_bound


def exact_mitm_lb(n, m, L):
    """Unconditional exact lower bound LB(n, m) via modular MITM mod D = L_n / L_m."""
    Lm = L[m]
    Ln = L[n]
    D = Ln // Lm
    U = [k for k in range(1, n + 1) if Lm % k != 0]
    wq = [(Ln // k) % D for k in U]
    k1 = len(U) // 2

    def gen(ws):
        arr = [0]
        for w in ws:
            nxt = []
            for x in arr:
                nxt.append(x)
                y = x + w
                nxt.append(y - D if y >= D else y)
                z = x - w
                nxt.append(z + D if z < 0 else z)
            arr = nxt
        return sorted(set(arr))

    # Both halves are closed under negation, so sums are differences.
    # A nonzero integer in residue class zero has size at least D.
    A = gen(wq[:k1])
    B = gen(wq[k1:])
    best = D
    szB = len(B)
    for a in A:
        j = bisect.bisect_left(B, a)
        cands = (
            B[j - 1] if j > 0 else B[-1],
            B[j] if j < szB else B[0],
            B[j + 1] if j + 1 < szB else B[0],
        )
        for b in cands:
            if b == a:
                continue
            d = abs(a - b)
            d = min(d, D - d)
            if 0 < d < best:
                best = d
    return len(U), D, best


def verify_squarefree_and_pair_lemma(L, primes, nmax_sqfree=500, nmax_pair=8):
    """Verify D_n = L_n/L_{floor(n/2)} is squarefree & even, and D_n | gcd(A,B)*a*b*(a^2-b^2)."""
    for n in range(2, nmax_sqfree + 1):
        D = L[n] // L[n // 2]
        require(D % 2 == 0, "D_even", f"n={n}: 2 does not divide D_n")
        for p in primes:
            if p > n:
                break
            require(D % (p * p) != 0, "D_squarefree", f"n={n}: p^2={p*p} divides D_n")

    pair_checks = 0
    for n in range(2, nmax_pair + 1):
        Ln = L[n]
        Dn = Ln // L[n // 2]
        w = [Ln // k for k in range(1, n + 1)]
        # Generate all attainable positive sums via exact DP
        W = {0}
        for wi in w:
            W = W | {x + wi for x in W} | {abs(x - wi) for x in W}
        pos = sorted(x for x in W if x > 0)[:40]
        for i in range(len(pos)):
            A = pos[i]
            for j in range(i + 1, len(pos)):
                B = pos[j]
                g = math.gcd(A, B)
                a, b = A // g, B // g
                for mult in (1, 2, 3):
                    val = A * (mult * b) * ((mult * a) ** 2 - (mult * b) ** 2)
                    require(val % Dn == 0, "pair_lemma", f"n={n} A={A} B={B} mult={mult}")
                    pair_checks += 1
    return pair_checks


def verify_cubic_sieve(L, checkpoints, nmax_bruteforce=15):
    """Verify D | A*(A^2-C) on all checkpoints and brute-force equivalence on n=2..15."""
    for n in range(2, nmax_bruteforce + 1):
        Ln = L[n]
        Dn = Ln // L[n // 2]
        C_mod = sum(pow((Ln // i) % Dn, 2, Dn) for i in range(1, n + 1)) % Dn
        least_root = None
        for A in range(1, Dn + 1):
            if (A * (A * A - C_mod)) % Dn == 0:
                least_root = A
                break
        exp_num = EXACT_WITNESSES_1_32[n][0]
        require(least_root == exp_num, "cubic_bruteforce",
                f"n={n}: least_cubic_root={least_root} != exact m_num={exp_num}")

    for n, A in sorted(checkpoints.items()):
        Ln = L[n]
        Dn = Ln // L[n // 2]
        C_mod = sum(pow((Ln // i) % Dn, 2, Dn) for i in range(1, n + 1)) % Dn
        rem = (A % Dn) * (((A % Dn) * (A % Dn) - C_mod) % Dn) % Dn
        require(rem == 0, "cubic_checkpoint", f"n={n}: A*(A^2-C) mod D = {rem} != 0")


def verify_lb_targets(L, lb2_n100_floor_bound, lb3_n50_floor_bound):
    """Replay exact pure-Python MITM lower bounds LB_2(100) and LB_3(50) and compare both cutoffs at n=30."""
    # Exact LB_2(100) replay
    q100, d100, best100 = exact_mitm_lb(100, 50, L)
    require(best100 == CUBIC_ROOT_CHECKPOINTS[100], "lb2_100_exact",
            f"LB_2(100) best={best100} != expected {CUBIC_ROOT_CHECKPOINTS[100]}")
    # Exact integer inequality: best100 * 2^100 > lb2_n100_floor_bound * L_100
    require(best100 * (1 << 100) > lb2_n100_floor_bound * L[100],
            "lb2_100_bound",
            f"2^100 * LB_2(100) = {(best100 * (1 << 100)) / L[100]:.6f} <= {lb2_n100_floor_bound}")

    # Exact LB_3(50) replay
    u50, d50, best50 = exact_mitm_lb(50, 16, L)
    require(best50 * (1 << 50) > lb3_n50_floor_bound * L[50],
            "lb3_50_bound",
            f"2^50 * LB_3(50) = {(best50 * (1 << 50)) / L[50]:.6f} <= {lb3_n50_floor_bound}")

    # Exact saturation check at n=30: LB_2(30) < m(30) == LB_3(30)
    _, _, b2_30 = exact_mitm_lb(30, 15, L)
    _, _, b3_30 = exact_mitm_lb(30, 10, L)
    m30 = EXACT_WITNESSES_1_32[30][0]
    require(b2_30 < m30 and b3_30 == m30, "sat_30",
            f"n=30: b2={b2_30}, b3={b3_30}, m30={m30}")
    return (q100, best100, u50, best50, b2_30, b3_30)


def verify_interval_local_packing(primes):
    """Verify |U(n, floor(n/K))| <= (K-1)*pi(n) for n in {100, 500, 1000}, K in {2, 4, 8}."""
    results = {}
    for n in (100, 500, 1000):
        pi_n = sum(1 for p in primes if p <= n)
        for K in (2, 4, 8):
            m = n // K
            # Prime powers max <= m
            vp_m = {}
            for p in primes:
                if p > m:
                    break
                pe, e = 1, 0
                while pe * p <= m:
                    pe *= p
                    e += 1
                vp_m[p] = e
            cnt_u = 0
            for k in range(1, n + 1):
                x = k
                bad = False
                for p in primes:
                    if p * p > x:
                        break
                    if x % p == 0:
                        c = 0
                        while x % p == 0:
                            x //= p
                            c += 1
                        if c > vp_m.get(p, 0):
                            bad = True
                            break
                if not bad and x > 1 and 1 > vp_m.get(x, 0):
                    bad = True
                if bad:
                    cnt_u += 1
            require(cnt_u <= (K - 1) * pi_n, "local_packing_u",
                    f"n={n} K={K}: |U|={cnt_u} > (K-1)*pi(n)={(K-1)*pi_n}")
            results[f"u_{n}_k{K}"] = cnt_u
    return results


def is_prime_power(k, primes):
    if k < 2:
        return False
    x = k
    for p in primes:
        if p * p > x:
            return True
        if x % p == 0:
            while x % p == 0:
                x //= p
            return x == 1
    return True


def verify_fourier_resonance_divisibility(L, primes):
    """Exact check: for m = floor(n * ln 2), every non-prime-power k in [1..n] divides L_m."""
    # Use exact rational bounds for ln 2: 693/1000 < ln 2 < 694/1000
    checked = {}
    for n in (20, 30, 50, 100):
        m = (n * 693) // 1000
        require(2 * m > n, "fourier_m_gt_half", f"n={n}: m={m} <= n/2")
        Lm = L[m]
        non_div = [k for k in range(1, n + 1) if Lm % k != 0]
        for k in non_div:
            require(is_prime_power(k, primes) and k > m, "fourier_non_pp",
                    f"n={n} m={m}: non-prime-power {k} failed to divide L_m")
        checked[n] = (m, len(non_div))
    return checked


def verify_claim2_mod_p_calibration(nmax=2000):
    """Exact check of L_n / p == +-1 (mod p) for n=5..nmax: 0 all-hit n values."""
    primes = sieve_primes(nmax)
    pps = []
    for p in primes:
        v = p
        while v <= nmax:
            pps.append((v, p))
            v *= p
    pps.sort()
    M = len(pps)

    diff = [0] * (nmax + 2)
    step_hits = 0
    np_hits = 0
    for p in primes:
        if p < 3:
            continue
        v = 1
        idx = 0
        while idx < M and pps[idx][0] < p:
            v = (v * pps[idx][1]) % p
            idx += 1
        if idx < M and pps[idx][0] == p:
            idx += 1
        max_n = min(2 * p - 1, nmax)
        cur_n = p
        cur_idx = idx
        while cur_n <= max_n:
            next_r = pps[cur_idx][0] if cur_idx < M else (nmax + 1)
            seg_hi = min(max_n, next_r - 1)
            lo = max(cur_n, 5)
            if lo <= seg_hi and (v == 1 or v == p - 1):
                step_hits += 1
                np_hits += (seg_hi - lo + 1)
                diff[lo] += 1
                diff[seg_hi + 1] -= 1
            if cur_idx < M and pps[cur_idx][0] <= max_n:
                v = (v * pps[cur_idx][1]) % p
                cur_n = pps[cur_idx][0]
                cur_idx += 1
            else:
                break

    pi_arr = [0] * (nmax + 1)
    pset = set(primes)
    for i in range(2, nmax + 1):
        pi_arr[i] = pi_arr[i - 1] + (1 if i in pset else 0)

    acc = 0
    all_hit_n = 0
    max_hits_n = 0
    for n in range(1, nmax + 1):
        acc += diff[n]
        if n >= 5:
            if acc > max_hits_n:
                max_hits_n = acc
            np_half = pi_arr[n] - pi_arr[n // 2]
            if acc == np_half:
                all_hit_n += 1
    require(all_hit_n == 0, "claim2_all_hit", f"found {all_hit_n} all-hit n in [5, {nmax}]")
    return step_hits, np_hits, max_hits_n, all_hit_n


def run_all_checks(lb2_n100_floor_bound=1159, lb3_n50_floor_bound=160, first_gt3_expected=20):
    L = build_lcm_table(500)
    primes = sieve_primes(1000)

    # 1. Exact binary & signed DPs (n=1..14 / 1..12) + cross-check with witnesses
    bin_stats, signed_stats = compute_exact_binary_and_signed_dp(14, 12)
    for n in range(1, 13):
        Lb, _, m_bin = bin_stats[n]
        Ls, _, m_sig = signed_stats[n]
        exp_num = EXACT_WITNESSES_1_32[n][0]
        require(Lb == Ls == L[n] and m_bin == m_sig == exp_num,
                "dp_crosscheck", f"n={n}: bin={m_bin}, sig={m_sig}, exp={exp_num}")
    for n in (13, 14):
        Lb, _, m_bin = bin_stats[n]
        exp_num = EXACT_WITNESSES_1_32[n][0]
        require(Lb == L[n] and m_bin == exp_num, "dp_bin_crosscheck", f"n={n}: bin={m_bin}, exp={exp_num}")

    # 2. Exact witnesses n=1..32
    first_gt3 = verify_exact_witnesses(L, EXACT_WITNESSES_1_32, max_2n_m_n20_bound=3)
    require(first_gt3 == first_gt3_expected, "first_gt3",
            f"first n with 2^n*m(n) > 3 is {first_gt3}, expected {first_gt3_expected}")

    # 3. Pair divisibility lemma & squarefree D_n
    pair_checks = verify_squarefree_and_pair_lemma(L, primes, nmax_sqfree=500, nmax_pair=8)

    # 4. Cubic sieve D | A*(A^2-C)
    all_cubic = {n: EXACT_WITNESSES_1_32[n][0] for n in range(2, 33)}
    all_cubic.update(CUBIC_ROOT_CHECKPOINTS)
    verify_cubic_sieve(L, all_cubic, nmax_bruteforce=15)

    # 5. Exact MITM lower bounds LB_2(100), LB_3(50), and saturation at n=30
    q100, best100, u50, best50, b2_30, b3_30 = verify_lb_targets(
        L, lb2_n100_floor_bound=lb2_n100_floor_bound, lb3_n50_floor_bound=lb3_n50_floor_bound
    )

    # 6. Interval-local |U| <= (K-1)*pi(n)
    u_res = verify_interval_local_packing(primes)

    # 7. Fourier resonance divisibility
    fourier_res = verify_fourier_resonance_divisibility(L, primes)

    # 8. claim2 mod-p calibration n=5..2000
    c2_steps, c2_np, c2_max, c2_all = verify_claim2_mod_p_calibration(2000)

    lb2_100_float = (best100 * (1 << 100)) / L[100]
    lb3_50_float = (best50 * (1 << 50)) / L[50]
    m20_2n_float = (EXACT_WITNESSES_1_32[20][0] * (1 << 20)) / L[20]
    m31_2n_float = (EXACT_WITNESSES_1_32[31][0] * (1 << 31)) / L[31]
    root_270_scaled = (CUBIC_ROOT_CHECKPOINTS[270] * (1 << 270)) / L[270]

    summary = {
        "d01_n14": bin_stats[14][1],
        "dsigned_n12": signed_stats[12][1],
        "first_n_gt3": first_gt3,
        "m20_times_2p20": f"{m20_2n_float:.6f}",
        "m31_num": EXACT_WITNESSES_1_32[31][0],
        "m31_times_2p31": f"{m31_2n_float:.6f}",
        "pair_lemma_checks": pair_checks,
        "cubic_checkpoints": len(all_cubic),
        "lb2_n100_q_size": q100,
        "lb2_n100_best_num": str(best100),
        "lb2_n100_times_2p100": f"{lb2_100_float:.4f}",
        "lb2_n100_floor_bound": lb2_n100_floor_bound,
        "lb3_n50_u_size": u50,
        "lb3_n50_best_num": str(best50),
        "lb3_n50_times_2p50": f"{lb3_50_float:.4f}",
        "lb3_n50_floor_bound": lb3_n50_floor_bound,
        "lb2_n30_best_num": b2_30,
        "lb3_n30_best_num": b3_30,
        "cubic_n270_root": str(CUBIC_ROOT_CHECKPOINTS[270]),
        "cubic_n270_scaled": f"{root_270_scaled:.4e}",
        "u_1000_k2": u_res["u_1000_k2"],
        "u_1000_k4": u_res["u_1000_k4"],
        "u_1000_k8": u_res["u_1000_k8"],
        "fourier_n100_m": fourier_res[100][0],
        "fourier_n100_non_div": fourier_res[100][1],
        "claim2_2000_step_hits": c2_steps,
        "claim2_2000_np_hits": c2_np,
        "claim2_2000_max_hits_n": c2_max,
        "claim2_2000_all_hit_n": c2_all,
    }
    return summary


def run_self_test():
    """Direction-aware self-test: calls run_all_checks() directly on planted violations and positive control."""
    # 1. Planted violation: tighten LB_2(100)*2^100 lower bound ABOVE true value (1159.327 -> 1160)
    rc1 = 0
    try:
        run_all_checks(lb2_n100_floor_bound=1160, lb3_n50_floor_bound=160)
    except SystemExit as exc:
        rc1 = exc.code if isinstance(exc.code, int) else 1
    require(rc1 == VIOLATION_EXIT, "self_test_planted_1",
            f"expected exit {VIOLATION_EXIT} on planted LB_2(100) bound=1160, got {rc1}")

    # 2. Planted violation: tighten LB_3(50)*2^50 lower bound ABOVE true value (160.375 -> 161)
    rc2 = 0
    try:
        run_all_checks(lb2_n100_floor_bound=1159, lb3_n50_floor_bound=161)
    except SystemExit as exc:
        rc2 = exc.code if isinstance(exc.code, int) else 1
    require(rc2 == VIOLATION_EXIT, "self_test_planted_2",
            f"expected exit {VIOLATION_EXIT} on planted LB_3(50) bound=161, got {rc2}")

    # 3. Positive control: restored valid bounds (1159, 160) must pass cleanly
    summary = run_all_checks(lb2_n100_floor_bound=1159, lb3_n50_floor_bound=160)
    require(summary["first_n_gt3"] == 20 and summary["claim2_2000_all_hit_n"] == 0,
            "self_test_control", "positive control summary mismatch")

    print("PLANTED_VIOLATION_1_OK: exit=10 (lb2_n100_floor_bound=1160)")
    print("PLANTED_VIOLATION_2_OK: exit=10 (lb3_n50_floor_bound=161)")
    print("CONTROL_OK")


def main():
    parser = argparse.ArgumentParser(description="Gate-0 deterministic verifier for Erdos #317 compute packet.")
    parser.add_argument("--self-test", action="store_true", help="Run direction-aware planted failure + positive control.")
    parser.add_argument("--write-constants", metavar="PATH", help="Write verified constants.json to PATH.")
    parser.add_argument("--lb2-100-bound", type=int, default=1159, help="Integer lower bound on 2^100 * LB_2(100).")
    parser.add_argument("--lb3-50-bound", type=int, default=160, help="Integer lower bound on 2^50 * LB_3(50).")
    args = parser.parse_args()

    if args.self_test:
        run_self_test()
        return

    summary = run_all_checks(
        lb2_n100_floor_bound=args.lb2_100_bound,
        lb3_n50_floor_bound=args.lb3_50_bound,
    )

    print("=== ERDOS #317 FINITE CHECKS ===")
    print(f"D_{{0,1}}(14) = {summary['d01_n14']}, D_{{-1,0,1}}(12) = {summary['dsigned_n12']}")
    print(f"Matching witnesses and bounds verified for n=1..32; first n with 2^n*m(n)>3: n={summary['first_n_gt3']} (2^20*m(20) = {summary['m20_times_2p20']})")
    print(f"n=31 sparse witness: m_num={summary['m31_num']}, 2^31*m(31) = {summary['m31_times_2p31']}")
    print(f"Pair lemma checks (n=2..8, mult 1..3): {summary['pair_lemma_checks']} passed; D_n squarefree & even n=2..500")
    print(f"Cubic sieve D|A(A^2-C): {summary['cubic_checkpoints']} checkpoints passed (n=2..32, 50, 70, 100, 250, 270)")
    print(f"Exact MITM LB_2(100): |Q|={summary['lb2_n100_q_size']}, best_num={summary['lb2_n100_best_num']}, 2^100*LB_2(100) = {summary['lb2_n100_times_2p100']} > {summary['lb2_n100_floor_bound']}")
    print(f"Exact MITM LB_3(50):  |U|={summary['lb3_n50_u_size']}, best_num={summary['lb3_n50_best_num']}, 2^50*LB_3(50) = {summary['lb3_n50_times_2p50']} > {summary['lb3_n50_floor_bound']}")
    print(f"Saturation n=30: LB_2_num={summary['lb2_n30_best_num']} < m30=LB_3_num={summary['lb3_n30_best_num']}")
    print(f"Cubic root check only at n=270: 2^270*A/L_270 = {summary['cubic_n270_scaled']}")
    print(f"Interval-local |U(1000, floor(1000/K))|: K=2 -> {summary['u_1000_k2']}, K=4 -> {summary['u_1000_k4']}, K=8 -> {summary['u_1000_k8']}")
    print(f"Fourier resonance n=100: m={summary['fourier_n100_m']}, non-divisors (all prime powers)={summary['fourier_n100_non_div']}")
    print(f"claim2 mod-p calibration n=5..2000: step_hits={summary['claim2_2000_step_hits']}, np_hits={summary['claim2_2000_np_hits']}, max_n={summary['claim2_2000_max_hits_n']}, all_hit_n={summary['claim2_2000_all_hit_n']}")
    print("RESULT: PASS")

    if args.write_constants:
        with open(os.path.abspath(__file__), "rb") as f:
            sha = hashlib.sha256(f.read()).hexdigest()
        payload = {"script": os.path.basename(__file__), "script_sha256": sha}
        payload.update(summary)
        with open(args.write_constants, "w", encoding="utf-8") as f:
            json.dump(payload, f, indent=2, sort_keys=True)
            f.write("\n")


if __name__ == "__main__":
    main()
