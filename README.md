# Erdős Problem #317 — Exact Signed Harmonic Minima Through $n = 55$ and $B(n) \ge 2$ Certified Through $10^{10}$

## Overview

[Erdős Problem #317](https://www.erdosproblems.com/317) asks two questions about signed harmonic sums with coefficients $\delta_k \in \{-1, 0, +1\}$:
$$M(n) = \min \left\{ \left| \sum_{k=1}^{n} \frac{\delta_k}{k} \right| > 0 \;:\; \delta_k \in \{-1, 0, +1\} \right\}, \qquad B(n) = L_n \cdot M(n), \quad L_n = \operatorname{lcm}(1, \dots, n).$$
1. **Part 1:** Does there exist a constant $c > 0$ such that $M(n) < c / 2^n$ (equivalently $2^n M(n) < c$) for all $n \ge 1$?
2. **Part 2:** Is $B(n) > 1$ (equivalently $M(n) > 1 / L_n$) for all sufficiently large $n$?

### Prior Baselines

- **Part 1 (exact $M(n)$):** `TWildberger/erdos-317-389-301-sweeps` computed exact $M(n)$ for $1 \le n \le 24$ via Meet-in-the-Middle, finding $\max_{n \le 24} 2^n M(n) \approx 7.873580$ at $n = 21$ and $2^{24} M(24) \approx 1.250247$.
- **Part 2 ($E = \{n : B(n) = 1\}$):** The EPAD working report & `AOZHIER/erdos-317-part2` certified $E \cap [1, 200{,}000] = \{1,2,3,4\}$ (using 18,117 interval certificates); `shravanpahune3/erdos317-supplement` certified $E \cap [1, 1{,}000{,}000] = \{1,2,3,4\}$; and **Yi Yu's preprint** (9 December 2026, DOI [`10.5281/zenodo.25014739`](https://doi.org/10.5281/zenodo.25014739)) already certified $[5, 10^8]$, establishing $E \cap [1, 10^8] = \{1,2,3,4\}$.

### Main Results

#### 1. Part 2 — 100-Fold Extension Beyond $10^8$: $E \cap [1, 10^{10}] = \{1, 2, 3, 4\}$
Using an elementary top-band prime-obstruction theorem: for **every** prime $p \in (n/2, n]$, any positive signed sum $|\sum_{k=1}^n \delta_k (L_n/k)| = b > 0$ satisfies $\delta_p (L_n / p) \equiv \pm b \pmod p$, which forces
$$B(n) \ge r(n, p) := \min\big((L_n / p) \bmod p,\; p - ((L_n / p) \bmod p)\big).$$
Rather than computing the giant integer $L_n$, we cover $[50, 10^{10}]$ with a compact geometric ladder of overlapping top-band prime pairs $(p_1, p_2)$ ($p_2 < p_1 \le \text{lo} \le \text{hi} \le 2 p_2 - 1$), tracking $(L_n / p_i) \bmod p_i$ directly in 64-bit modular arithmetic as prime powers stream past:
- **Exact certification through $N = 10{,}000{,}000{,}000$ ($\pi(10^{10}) = 455{,}052{,}511$):**
  - *Implementation A* (`src/solve317_part2.cpp`, odd-only segmented Eratosthenes sieve, 33 rungs): `17.93 s`, `p1_hits = 1`, **`both_hits = 0`**.
  - *Implementation B* (`src/solve317_part2.cpp`, independent mod-30 wheel segmented sieve, 36 rungs with **completely disjoint** witness primes): `11.96 s`, `p1_hits = 5`, **`both_hits = 0`**.
  - Proves unconditionally **$B(n) \ge 2$ for every $5 \le n \le 10^{10}$** (and stronger explicit lower bounds per dyadic range, e.g., $B(n) \ge 7$ for $50 \le n \le 10^{10}$, $B(n) \ge 1{,}498$ for $1{,}053{,}789 \le n \le 10^{10}$, and $B(n) \ge 245{,}385$ for $7{,}109{,}540{,}345 \le n \le 10^{10}$).

#### 2. Part 1 — Exact Signed Harmonic Minima $M(n)$ and $B(n)$ Extended from $n = 24$ to $n = 55$
Using sound signed smooth-bitset collapse + 128-bit fixed-point pruning + exact GMP rational evaluation across two **disjoint** 6-prime smooth bases (`Impl A`: $\{2,3,5,7,11,13\}$ ascending vs `Impl B`: $\{2,3,5,7,11,17\}$ descending, agreeing **100%** on all 55 terms), we extend exact $M(n)$ and $B(n)$ by **31 brand-new terms** through $n = 55$ (`data/results_317.json`).

Notably, $2^n M(n)$ surges to **$343.307193$ at $n = 55$** (**43.6x larger** than the prior maximum $7.873580$ through $n = 24$):

| $n$ | Exact $B(n) = L_n M(n)$ | Exact Reduced $M(n)$ | $2^n M(n)$ |
| ---: | ---: | :---: | ---: |
| $1$ | $1$ | $1/1$ | $2.000000$ |
| $4$ | $1$ | $1/12$ | $1.333333$ |
| $5$ | $2$ | $1/30$ | $1.066667$ |
| $21$ | $874$ | $23/6{,}126{,}120$ | $7.873580$ |
| $24$ | $399$ | $1/13{,}419{,}120$ | $1.250247$ |
| $31$ | $2{,}057$ | $11/386{,}105{,}756{,}400$ | $0.061181$ |
| $38$ | $11{,}803$ | $1/452{,}675{,}714{,}400$ | $0.607229$ |
| $46$ | $20{,}808{,}689$ | $1/452{,}675{,}714{,}400$ | $155.450672$ |
| $48$ | $342{,}880{,}925$ | $10{,}289/13{,}284{,}940{,}539{,}046{,}176$ | $217.998419$ |
| $51$ | $53{,}316{,}001$ | $1/58{,}125{,}974{,}306{,}400$ | $38.739993$ |
| $53$ | $1{,}565{,}081{,}019$ | $3{,}769/395{,}542{,}355{,}647{,}639{,}200$ | $85.826798$ |
| **$55$** | **$1{,}565{,}081{,}019$** | **$3{,}769/395{,}542{,}355{,}647{,}639{,}200$** | **$343.307193$** |

## Deterministic Verification

```sh
python3 verify.py
python3 verify.py --self-test
```

`verify.py` (Python stdlib only, `0.07 s`) verifies:
1. Exact pure-Python ternary bitset DP for $n = 1 \dots 12$.
2. Exact `Fraction` evaluation of all 55 optimal witnesses ($n = 1 \dots 55$), confirming `Impl A == Impl B` and exact $B(n) = L_n M(n)$.
3. Independent pure-Python prime-obstruction verification on $5 \le n \le 50{,}000$ (cross-checked against exact big-integer $L_n$ through $n = 2{,}000$).
4. Full gap-free coverage, top-band inequality, and primality audit of the 33-rung $10^{10}$ witness-prime ladder.
5. Negative-control `--self-test` (`CONTROL_OK`, 3 planted faults rejected with `VIOLATION:`, exit code `10`).

## Scope & Honest Limitations

Both Part 1 (exact $M(n)$ through $n = 55$) and Part 2 ($B(n) \ge 2$ through $n = 10^{10}$) are finite exact frontier extensions; the asymptotic questions of Erdős Problem #317 remain open.
