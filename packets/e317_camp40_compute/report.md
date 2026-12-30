# Finite bounds from ternary residues

Run `./verify_finite.sh` from the repository root with Python 3.10 or later.
It compares the recomputed values and verifier hash to `constants.json`,
then tests two deliberately false lower bounds and restores the valid bounds.

## Why the modular search gives a lower bound

Let $L_j$ be the lcm through $j$, with $L_0=1$. Fix $m<n$ and put
$D=L_n/L_m$. The weight $L_n/k$ vanishes modulo $D$ whenever $k$ divides
$L_m$. Split the remaining denominators into two lists and enumerate the
ternary sums in each list modulo $D$. Both sets are closed under negation,
so taking pairwise differences gives every attainable residue.

For each residue in the first set, the closest distinct residue in the
second lies immediately before or after it in cyclic order. If the values
coincide, skip that match and test its neighbours. Any nonzero numerator
with residue zero has absolute value at least $D$. Thus the minimum of
$D$ and all positive circular distances is a lower bound on $B(n)$.
A matching ternary witness proves equality.

## What the verifier establishes

- For $1\le n\le32$ the bound with $m=\lfloor n/3\rfloor$ matches every
  witness. The first $n$ with $2^n M(n)>3$ is <!-- const:first_n_gt3 -->20<!-- /const -->.
  At $n=30$ the half-length cutoff gives <!-- const:lb2_n30_best_num -->2698<!-- /const -->
  while the one-third cutoff gives <!-- const:lb3_n30_best_num -->13340<!-- /const -->.
- At $n=50$, $m=16$, the bound on $B(n)$ is <!-- const:lb3_n50_best_num -->441432281<!-- /const -->.
  At $n=100$, $m=50$, it is <!-- const:lb2_n100_best_num -->63762612218646<!-- /const -->.
  Integer comparisons give $2^{50}M(50)>160$ and $2^{100}M(100)>1159$.
- The script checks <!-- const:cubic_checkpoints -->36<!-- /const --> cubic
  congruences. At $n=70,250,270$ it only checks root membership.
  In particular the scaled value printed at 270 need not be a lower bound.
- The ratio test uses up to 40 smallest positive numerators at each length
  from 2 through 8 and three multiples of each reduced ratio. It makes
  <!-- const:pair_lemma_checks -->10197<!-- /const --> checks. The local packet
  separately tests every positive pair through length 7.
- For each $5\le n\le2000$ at least one prime $n/2<p\le n$ fails
  $L_n/p\equiv\pm1\pmod p$, ruling out $B(n)=1$ on this finite interval.

All decimal approximations are for display. Neither asymptotic question
follows from these finite computations.

## Reproduction values

Counts of remaining denominators use the pair $(n,m)$. Scaling a numerator
$A$ gives $2^n A/L_n$. The final four rows refer to the prime congruence
above for lengths 5 through 2000.

| Quantity | Value |
| --- | ---: |
| Binary sums at length 14 | <!-- const:d01_n14 -->7424<!-- /const --> |
| Ternary sums at length 12 | <!-- const:dsigned_n12 -->16443<!-- /const --> |
| Scaled minimum at 20 (approx.) | <!-- const:m20_times_2p20 -->3.936790<!-- /const --> |
| Minimum numerator at 31 | <!-- const:m31_num -->2057<!-- /const --> |
| Scaled minimum at 31 (approx.) | <!-- const:m31_times_2p31 -->0.061181<!-- /const --> |
| Remaining denominators at (50, 16) | <!-- const:lb3_n50_u_size -->17<!-- /const --> |
| Scaled lower bound at 50 (approx.) | <!-- const:lb3_n50_times_2p50 -->160.3748<!-- /const --> |
| Strict integer threshold at 50 | <!-- const:lb3_n50_floor_bound -->160<!-- /const --> |
| Remaining denominators at (100, 50) | <!-- const:lb2_n100_q_size -->12<!-- /const --> |
| Scaled lower bound at 100 (approx.) | <!-- const:lb2_n100_times_2p100 -->1159.3270<!-- /const --> |
| Strict integer threshold at 100 | <!-- const:lb2_n100_floor_bound -->1159<!-- /const --> |
| Cubic root checked at 270 | <!-- const:cubic_n270_root -->15136056155072764888445055860713050393675191381<!-- /const --> |
| Scaled root at 270 (approx.) | <!-- const:cubic_n270_scaled -->9.4715e+10<!-- /const --> |
| Remaining denominators at (1000, 500) | <!-- const:u_1000_k2 -->79<!-- /const --> |
| Remaining denominators at (1000, 250) | <!-- const:u_1000_k4 -->186<!-- /const --> |
| Remaining denominators at (1000, 125) | <!-- const:u_1000_k8 -->318<!-- /const --> |
| Prime-power test cutoff at length 100 | <!-- const:fourier_n100_m -->69<!-- /const --> |
| Remaining denominators at this cutoff, all prime powers | <!-- const:fourier_n100_non_div -->7<!-- /const --> |
| Prime and constant-lcm interval hits through 2000 | <!-- const:claim2_2000_step_hits -->81<!-- /const --> |
| Pairs (n, p) satisfying the congruence | <!-- const:claim2_2000_np_hits -->453<!-- /const --> |
| Most primes satisfying it at one length | <!-- const:claim2_2000_max_hits_n -->2<!-- /const --> |
| Lengths with all top-band primes satisfying it | <!-- const:claim2_2000_all_hit_n -->0<!-- /const --> |
