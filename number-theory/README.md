# Number theory

This directory contains Lean 4 proofs and computational bounds on reciprocal Rado numbers (unit-fraction colorings), Diophantine equations, sums of three cubes, and arctangent sums.

| Problem | Result | Build command | Main declaration(s) |
| --- | --- | --- | --- |
| [Reciprocal Rado numbers](unit-fractions/) | Proves $f_2(k) = 3k^2$ for all even $k \ge 4$ ([even proof](unit-fractions/even.md)) and for $k = 33$ ([k = 33 proof](unit-fractions/k33.md)) in pure Lean 4 stdlib. | `lake build` | `EvenUnitFractions.forces_iff`, `UnitFractions33.forces_iff` |
| [Arctangent-sum conjecture](arctangent-sum/) | Sharpens sparsity of integer values of $\tan(\sum_{k=1}^n \arctan k)$ to $O((\log N)^{3/4})$, proves $n > 10^6$ and $|x_n| > 10^{60}$ for any counterexample $n \ge 5$, and rules out infinite residue classes. | `lake exe cache get && lake build` | `Arxiv.«2607.05739».positive_integer_count_isBigO`, `counterexample_constraints` |
| [Integer cubic $z^2 + y^2 z + x^3 = 2$](integer-cubic/) | Proves $\deg x \ge 6$ for rational polynomial families, constructs an infinite denominator-13 family, proves Pell amplification and a quintic obstruction, and finds solutions with $|x| > 3 \times 10^7$. | `lake exe cache get && lake build && lake exe boundedSearch` | `IntegerCubic.infinitely_many_with_two_integer_coordinates`, `SmallCubic.MixedPell.infinite_of_nonconstant_quartic_chart`, `SmallCubic.QuinticSquareObstruction.no_negative_square_lift` |
| [Sum of three cubes $x^3 + y^3 + z^3 = 114$](three-cubes-114/) | Unbounded moduli with cube roots of 114 outside the $\mathbb{Z}[\sqrt[3]{114}]$ norm family, plus modular sieves and bounded negative searches. | `lake exe cache get && lake build` | `ThreeCubes114.TernaryNorm.unbounded_normalized_moduli` |
| [Two triples producing nine squares](square-triples/) | Any bipartite Diophantine $K_{3,3}$ solution ($uv + 1 = \square$) has a triple with max/min ratio $> 1{,}000$. | `lake build` | `SquareTriples.solution_ratio_1000` |
