# Erdős Problem #317 — Exact Signed Harmonic Minima Through $n = 55$ and $B(n) \ge 2$ Certified Through $10^{10}$

**Version 0.2.0** · Nicolas Fernando Martini <nmartini.dev@gmail.com> · [Apache 2.0](LICENSE)

**Both upstream questions of Erdős #317 remain open.** This release adds
[19 Lean theorems](lean/RESULT.md) and [two finite verification packets](packets/)
to the original C++ programs, data and Python verifier. The Lean results are
independently stated partial results. The computations use exact integer
comparisons and do not establish either asymptotic claim.

## Overview

[Erdős Problem #317](https://www.erdosproblems.com/317) asks two questions about signed harmonic sums with coefficients $\delta_k \in \{-1, 0, +1\}$:
$$M(n) = \min \left\{ \left| \sum_{k=1}^{n} \frac{\delta_k}{k} \right| > 0 \;:\; \delta_k \in \{-1, 0, +1\} \right\}, \qquad B(n) = L_n \cdot M(n), \quad L_n = \operatorname{lcm}(1, \dots, n).$$
1. **Part 1:** Does there exist a constant $c > 0$ such that $M(n) < c / 2^n$ (equivalently $2^n M(n) < c$) for all $n \ge 1$?
2. **Part 2:** Is $B(n) > 1$ (equivalently $M(n) > 1 / L_n$) for all sufficiently large $n$?

## What v0.2.0 adds

### Packing and gaps

Let $V_n$ be the set of distinct signed sums, including zero. For
$n<K(m+1)$, any finite subset of $V_n$ of diameter less than $1/L_m$
has at most $3^{(K-1)\pi(n)}$ points. To see the counting mechanism,
record the coefficients only at denominators that do not divide $L_m$.
Two sums with the same record differ by a multiple of $1/L_m$, so they
must agree inside the interval. Each exceptional denominator is a
multiple of the smallest power $p^e>m$ of some prime $p$, with at most
$K-1$ multiples per prime.

[Local317.lean](lean/Local317.lean) uses this bound in `no_local_net`.
For every fixed rational $c>0$, eventually every rational $t$ has a
rational $z$ with $t\le z<t+2^{-\lfloor n/2\rfloor}$ and
$|z-x|>c/2^n$ for every $x\in V_n$. The proof finds a gap near $t$.
It gives no lower bound for the distance at $t$ itself.

### A cubic condition and its limits

Put $H=L_{\lfloor n/2\rfloor}$, $D=L_n/H$, $w_i=L_n/i$ and
$C=\sum_{i=1}^n w_i^2$. For distinct indices $D\mid w_i w_j$.
Thus the mixed terms vanish modulo $D$ when cubing a signed numerator.
Since $\delta_i^3=\delta_i$, each $A=L_n|x|>0$ with $x\in V_n$ satisfies
$$D\mid A(A^2-C).$$
If $a,b$ are integers with $b|x|=a|y|$ for two nonzero signed sums,
`ratio_integral` gives $H|x|b(a^2-b^2)\in\mathbb Z$.

- **Part 1.** If the least positive cubic root $r_n$ has unbounded
  $2^n r_n/L_n$, then no constant works (`refute_of_cubic`).
- **Part 2.** If eventually $D\nmid 1-C$, then $B(n)>1$ eventually
  (`strict_of_no_unit`).

Both hypotheses remain open here. At $n=21$ the first positive root is
attained and Lean proves $M(21)=874/232792560$. At $n=26$ the root 385
fails a separate test modulo 13. A root need not lift to a signed sum.

### Finite checks and reproduction

The [local packet](packets/317_local/proof.md) checks 1,189,386 window
starts and 33,774 pairs. The [compute packet](packets/e317_camp40_compute/report.md)
combines ternary witnesses and modular lower bounds through $n=32$ and
proves $2^{50}M(50)>160$ and $2^{100}M(100)>1159$ by finite searches.
At $n=270$ the check only verifies a supplied cubic root.

Use Bash, Python 3.10 or later, GNU coreutils and [Elan](https://github.com/leanprover/elan).
From the repository root run

```sh
sha256sum --check SHA256SUMS
./verify_finite.sh
(cd lean && lake exe cache get)
./verify_lean.sh
```

Lean and Mathlib are pinned to v4.34.1. The last command builds the
library, replays the local module with `leanchecker` and audits all 19
public theorems. Each uses exactly `propext`, `Classical.choice` and
`Quot.sound`. The finite checks include negative controls, so expected
violation messages appear during testing. The wrapper checks the original
self-test for exit code 10 and both success markers. The original
Python verifier checks the stored witnesses and ladder structure and
recomputes smaller ranges. It does not rerun the full C++ searches.

### Prior work checked on 30 December 2026

[Erdős Ledger](https://erdosledger.com/problems/317),
[Erdős Problems AI](https://erdosproblems.ai/problems/317) and
[Erdős Problem a Day](https://erdosproblemaday.com/problem/317) list
the problem as open. Both questions are marked open in
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/317.lean).
[PR #7899](https://github.com/google-deepmind/formal-conjectures/pull/7899)
proves the non-strict lower bound. Juan Beltran's
[finite table](https://erdosproblemaday.com/submission/788227) reports
exact scaled minima through 172. The comparisons below describe the
original computations relative to their stated baselines.

[Ao Yuan's v0.3.1 preprint](https://github.com/AOZHIER/erdos-317-part2)
reports asymptotic spacing of at least $6/5-o(1)$ between exceptions on
different lcm plateaus and short-interval results. The
[five-record analysis](https://github.com/AOZHIER/erdos-317-part2/blob/main/manuscript/Records_FiveRecord_Bounds_zh.md)
gives a quartic two-value divisibility relation in §1 and an exponent
of 0.8699 in §2. [Open Math Agents PR #323648](https://github.com/lefttosolve2/open-math-agents/pull/323648)
reduces part 2 to two eventual bounds on the normalized first and second
moments of residues over primes $n/4<p\le n$, with weights $p^2$.
The reduction assumes both estimates. We make no priority claim.

## Original finite computations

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
Using sound signed smooth-bitset collapse + 128-bit fixed-point pruning + exact GMP rational evaluation across two **disjoint** 6-prime smooth bases (`Impl A`: $\{2,3,5,7,11,13\}$ ascending vs `Impl B`: $\{2,3,5,7,11,17\}$ descending, agreeing **100%** on all 55 terms), we extend exact $M(n)$ and $B(n)$ by **31 additional terms relative to the cited 24-term table** through $n = 55$ (`data/results_317.json`).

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

### Original Python verifier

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

### Scope

Both Part 1 (exact $M(n)$ through $n = 55$) and Part 2 ($B(n) \ge 2$ through $n = 10^{10}$) are finite exact frontier extensions; the asymptotic questions of Erdős Problem #317 remain open.
