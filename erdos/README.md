# Erdős problems

This directory holds Lean 4 formalizations, structural reductions, and computational verifications for Erdős problems and their Formal Conjectures variants.

## Settled problems and variants

| Problem | Result | Build / verification | Main declaration(s) |
| --- | --- | --- | --- |
| [#211 (constant $1/6$ variant)](211-one-sixth/) | **Disproved.** Arbitrarily large planar point sets with $\le O(n^{2/3})$ per line determine $\le 0.166\,n^2$ lines. | `lake exe cache get && lake build` (Lean 4.33.1) | `main : ¬ type_of% @Erdos211.erdos_211.variants.one_sixth` |
| [#338 (restricted order bound)](338-restricted-order/) | **Proved.** Restricted order of an additive basis of order $h$ is bounded by an explicit $f(h)$. | `lake exe cache get && lake build` (Lean 4.33.1) | `main : type_of% @Erdos338.erdos_338.variants.bounded_by_order` |
| [#344 ($\sqrt{2N}$ variant)](344-sqrt-two/) | **Proved.** Subset sums of $A \subseteq \mathbb{N}$ with $|A \cap [1, N]| \ge \sqrt{2N}$ contain an infinite AP. | `lake exe cache get && lake build` (Lean 4.33.1) | `main : type_of% @Erdos344.erdos_344.variants.sqrt_two` |
| [#387 (Schinzel's conjecture, large $k$)](387-schinzel/) | **Proved.** Every sufficiently large non-prime-power $k$ has an $n$ where none of $n, \ldots, n-k+1$ divides $\binom{n}{k}$. | `lake exe cache get && lake build` (Lean 4.33.1) | `main : type_of% @Erdos387.erdos_387.variants.schinzel` |
| [#602 (Property B without singleton intersections)](602-property-b/) | **Proved in full (ZFC).** Countably infinite sets with finite, non-singleton pairwise intersections are 2-colorable. | `lake exe cache get && lake build` (Lean 4.33.1) | `main : type_of% @Erdos602.erdos_602` |
| [#708 (six integers: $g(6) = 8$)](708-six/) | **Proved.** Formalizes Bergström's proof of $g(6) = 8$. | `lake exe cache get && lake build` | `Erdos708.isLeast_six`, `IntervalSix.six_integer` |
| [#1066 (higher dimensions)](1066-higher-dimensions/) | **Disproved.** Equiangular-line corollary beats $g_d(n) \ge cn/d$. | `lake exe cache get && lake build` (Lean 4.33.1) | `main : ¬ type_of% @Erdos1066.erdos_1066.variants.higher_dim`, `Sol1066.gDim_upper` |

## Partial results, bounds, and computational proofs

| Problem | Result | Build / verification | Main declaration(s) |
| --- | --- | --- | --- |
| [#64 (power-of-two cycles)](64-power-of-two-cycles/) | Rules out counterexamples through 41 vertices ([order-41](64-power-of-two-cycles/notes/order-41.md)), proves triangle-packing and $P_{15} \sqcup K_1$-free reductions. | `lake build` and C++23 | `Erdos64.cycle_of_P15_plus_isolate_free`, `Erdos64.TrianglePacking.liftCycle` |
| [#160 (coloring 4-term APs)](160-four-term-ap/) | Proves the growth exponent $\alpha = \lim \log h(N) / \log N$ exists as an infimum over odd cyclic groups and checks finite coloring certificates. | `lake exe cache get && lake build` | `GrowthLimit.exists_limit`, `PaletteMinima`, `Deletions`, `ProgressionFamilies` |
| [#272 (AP-intersecting families)](272-ap-intersections/) | Exact maxima 82 ([N=13](272-ap-intersections/thirteen/)), 95 ([N=14](272-ap-intersections/fourteen/)), 109 ([N=15](272-ap-intersections/fifteen/)), and range $124$ to $132$ ([N=16](272-ap-intersections/sixteen/)), plus general Szabó-formula regimes. | `lake build` and C++23 | `Erdos272.exists_family_82`, `Erdos272Fourteen.exists_family_95`, `Erdos272Fifteen.exists_family_109`, `Erdos272Sixteen.exists_family_124` |
| [#311 (unit-fraction approximation to 1)](311-unit-fractions/) | Prime congruence characterization, iterated-grid and symmetric-gap asymptotics, four-record $\liminf$ bound $< 0.812741$, and certified exact values for $58 \le N \le 200$. | Python verifiers | - |
| [#475 (Graham's rearrangement problem)](475-graham-rearrangement/) | Full proofs at primes 41, 43, 47, and 53, plus a constructive proof for all primes with at most 4 omitted nonzero residues. | C++23 and Python | - |
| [#556 ($R_3(C_9)$)](556-cycle-ramsey/) | Verifies $K_{32}$ lower bound and reduces $K_{33}$ to two cases. | `lake build` | `Ramsey556.monoC9_of_independent15`, `Ramsey556.k33_iff_final_two_cases` |
| [#617 (missing colors in cliques)](617-missing-colors/) | Proved for $3 \le r \le 10$ and structured families for all $r \ge 3$. | `lake exe cache get && lake build` | `Erdos617.missing_of_at_most_ten_colors`, `Erdos617.missing_of_all_but_two_parallel_rows` |
| [#677 (equal LCMs of consecutive integers)](677-equal-lcms/) | Classifies $k = 2, 3, 4$ in Lean and settles $k = 6$ with elliptic-curve arithmetic ([length-six](677-equal-lcms/cubic/length-six.md)). | `lake exe cache get && lake build` | `Erdos677.three_collision_iff`, `Erdos677.four_collision_iff`, `Erdos677.six_collision_iff_three_of_affine_cover` |
| [#835 (17-color rainbow colorings at $k = 16$)](835-coloring-subsets/) | Rules out regular abelian groups of order 32, involutions with $\ge 4$ fixed points, orders 11 and 13, and structured order-17 cases. | `lake exe cache get && lake build` | `Erdos835.involution_moves_at_least_thirty`, `Erdos835.no_regular_abelian_symmetry` |
