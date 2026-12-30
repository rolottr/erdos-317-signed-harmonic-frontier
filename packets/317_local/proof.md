# Exact probes for #317

For each n from 1 through <!-- const:pack -->13<!-- /const -->, form all distinct scaled ternary sums by exact set addition. For each K from 1 through n+1, put H = lcm through floor(n/K) and L = lcm through n. Check every half-open window of length L/H starting at an attainable integer. Moving a window to its first included point cannot lose any included point. The bound is three to the number of denominators not dividing H. This checks <!-- const:windows -->1189386<!-- /const --> windows. Also compare the minimum to the error at the reciprocal of the largest prime after omitting that prime (use 1 at n = 1).

Through n = <!-- const:pair -->7<!-- /const --> test all <!-- const:pairs -->33774<!-- /const --> unordered distinct positive pairs A < B. Write A/B = u/v in lowest terms. Check that A v (v² − u²) is a positive multiple of L/L_floor(n/2).

Until n = <!-- const:cover -->512<!-- /const --> test the cover by multiples of the first power of each prime above floor(n/K), for K in {1,2,3,5,8,16,32,n+1} after the small exhaustive range. Sample the off-diagonal divisibility at n = 16,64,256,512.

Run `python3 verify.py --self-test` for three planted faults and restored controls. Normal execution validates the manifest. These are exploratory checks. Neither original theorem follows from this finite domain.

For each tested small mesh take radii just below the sufficient cutoff 1/(5 H Q), where Q is the sharper bound using the exact rough count. Check uncovered points on the progression with step three radii starting at zero, 1/p, and 1/(2n+1). For the large-n conversion test integer exponents and the product inequality at the hypothetical worst-case prime count floor(n/256). That count is an eventual hypothesis, not a claim about actual small n. The script does not use floats for decisions.

For the cubic obstruction put D = L/L_floor(n/2) and C = sum of (L/i)² over all denominators. Test D dividing x(x² − C) for every small attainable numerator. For n from 1 through 20 compare the full modular root set with direct addition of ternary residues. All denominators dividing L_floor(n/2) contribute zero. A match modulo D does not imply attainment of the least positive representative as an integer.

At n = 21 check the explicit coefficient list in examples() and exclude all smaller positive cubic roots. At n = 26 check that the smallest positive cubic root, 385, is excluded by a separate direct mod-13 sum. These are calibration cases for the two directions of the obstruction. The already reported exact tables cover both lengths.
