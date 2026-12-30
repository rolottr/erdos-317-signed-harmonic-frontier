# Local317 verification

Nicolas Fernando Martini <nmartini.dev@gmail.com>

Lean and Mathlib are pinned to **v4.34.1**. The SHA-256 digest of
[Local317.lean](Local317.lean) is
`255c5bb966464b65b1abe339bc2977cbf898da2013b1b117de63eb02f36dd4b1`.

Run [verify_lean.sh](../verify_lean.sh) from the root after fetching the
Mathlib cache as described in the [README](../README.md). The script
builds the library, replays the local module with `leanchecker` and runs
[Audit.lean](Audit.lean) against the compiled library. The replay covers
the local module, with dependencies trusted at the pinned revisions.

All 19 public theorems build and replay. Each reports exactly
`[propext, Classical.choice, Quot.sound]`.

| Theorems in the `Local317` namespace | Scope |
| --- | --- |
| `of_range`, `rough_card`, `local_packing` | Encode the coefficients as integers and bound the number of distinct sums in a short interval. |
| `hole`, `no_local_net` | Find uncovered rational points near every rational centre. The centre itself may still be covered. |
| `clear_denominators`, `cubic`, `root_of_signed` | Every positive scaled magnitude satisfies the cubic congruence. |
| `strict_of_no_unit`, `refute_of_cubic` | Sufficient conditions for eventual strictness and for refuting the exponential bound. Both hypotheses remain unproved. |
| `squarefree_D`, `ratio`, `ratio_integral` | Squarefreeness of the modulus, a divisibility law for pairs of roots and an integrality law for ratios of sums. |
| `root_21`, `attained_21`, `minimum_21`, `constant_barrier` | The minimum is $874/232792560$ at length 21, forcing $c>1832910848/232792560$ in part 1. |
| `root_26`, `spurious_root` | The root 385 at length 26 is unattainable. The local Python packet checks that it is the least positive root. |

The statements use the project's own definitions. No equivalence to an
imported upstream conjecture has been formally checked.
