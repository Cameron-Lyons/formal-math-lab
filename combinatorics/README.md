# Combinatorics

This directory collects proofs and verifications in Ramsey theory, grid snakes, box-free colorings, covering designs, queen domination, impartial games, graph conjectures, and extremal combinatorics.

## Settled problems and exact values

| Problem | What is proved | Build / verification | Main declaration(s) |
| --- | --- | --- | --- |
| [Seven slabs tiling a cube](seven-slabs/) | Slabs of orders $1$ to $7$ cannot tile a cube, even with arbitrary real positions and 3D rotations. | `lake exe cache get && lake build` | `SevenSlabs.no_seven_slab_tiling` |
| [Five-row matchstick grid](five-row-matchsticks/) | Minimum edges to remove in a $5 \times n$ grid to break every axis-aligned rectangle is $5$ ($n=1$) and $\lfloor (10n+4)/3 \rfloor$ ($n \ge 2$). | `lake build` | `Matchsticks.five_row_matchstick_theorem` |
| [Box-free $6 \times 7 \times n$ grid](box-free/6x7/) | Maximum box-free 2-coloring height is $n = 52$ (Genkin Question 8.1). | `lake build` | `BoxFree.exists_boxFree_iff` |
| [Queen domination on $Q_{48}$ (combinatorial)](queen-domination-48/combinatorial/) | Non-SAT exhaustive Lean program proves $\gamma(Q_{48}) = 25$. | `lake exe queens48` | `main` |
| [Queen domination on $Q_{48}$ (SAT)](queen-domination-48/sat/) | Kernel-checked reduction and compiled LRAT verification proving $\gamma(Q_{48}) = i(Q_{48}) = 25$ ([encoder](queen-domination-48/sat-encoder/), [checker](queen-domination-48/sat-checker/)). | `lake exe cache get && lake build && lake env lean Certified48.lean` | `QueenDom.gamma_48_eq_25_of_formulas_unsat`, `QueenDom.igamma_48_eq_25_of_formulas_unsat`, `QueenDom.gamma_48` |
| [Seven-cycle Ramsey threshold](seven-cycle/) | Exact 3-color, $\le 2$-change threshold $R_3^2(C_7) = 11$ (Allen et al. Problem 22). | `lake build` | `SevenCycle.exact_threshold` |
| [Manabe subtraction games](manabe-subtraction/) | Unique Grundy value $3$ and exact preperiod/period for both $\{3, 8, 11k+1\}$ ([residue 1](manabe-subtraction/notes/residue-one.md)) and $\{3, 8, 11k+7\}$ ([residue 7](manabe-subtraction/notes/residue-seven.md)). | `lake build` | `SubtractionGame.ResidueOne.grundy_eq_three_iff`, `SubtractionGame.grundy_eq_three_iff` |
| [Covering design $C(14, 6, 3)$](covering/14-6-3/) | Exact minimum is 25 six-element blocks (standalone C++23 verifier and explicit cover). | C++23 verifier | - |
| [Height-13 grid snakes](grid-snakes/height-13/) | Exact 6-column increment $+48$ for $n \ge 7$ (C++23 frontier checker and Python constructor). | C++23 and Python | - |
| [Height-14 grid snakes](grid-snakes/height-14/) | Exact formula for all $n \ge 1$ ($+52$ every 6 columns for $n \ge 18$, 8 small exceptions). | `lake build` | `Height14.longest_snake`, `Height14.lower_bound`, `Height14.upper_bound` |
| [Height-15 grid snakes](grid-snakes/height-15/) | Exact formula $\lfloor (28n+10)/3 \rfloor$ for all $n \ge 1$ with 11 explicit exceptions (C++23 frontier check). | C++23 and Python | - |

## Partial results, bounds, and obstructions

| Problem | Partial result | Build / verification | Main declaration(s) |
| --- | --- | --- | --- |
| [Box-free $5 \times 8 \times n$ grid](box-free/5x8/) | Kernel-checked 45-layer box-free stack, narrowing maximum height to $45$ or $46$. | `lake build` | `BoxFree5x8.coloring45_boxFree`, `BoxFree5x8.exists_boxFree_43` |
| [Three stacks in series](three-stacks/) | 21-card deck is unsortable and minimal; every $\le 19$-card deck sorts modulo audited coverage. | `lake build` | `ThreeStacks.published_no_physical_run`, `ThreeStacks.smallest_of_bulk_coverage` |
| [Three-color T-tetromino boards](three-color-t-boards/) | At least $45{,}083{,}592$ valid boards, standalone $> 60$ proof, and global orbit-size-12 theorem. | `lake build` | `TBoards.at_least_45083592`, `TBoards.Simple.problem_solved`, `TBoards.ExactOrbit.twelve_distinct_images` |
| [Frankl's union-closed sets conjecture](union-closed-sets/) | Kernel-checked lower bound $c_{\mathrm{UC}} \ge 1533/4000 = 0.38325$ (no `native_decide`). | `lake exe cache get && lake build` | `UCBound.frankl_union_closed_bound` |
| [Written on the Wall II #133](written-on-the-wall-133/) | Floored bound $p \ge r + \lfloor l(G) \rfloor$ for orders $\le 29$, floors $\le 4$, and bipartite/regular/diameter $\le 2$ graphs. | `lake exe cache get && lake build` | `Wall133.floored_of_order_le_29`, `Wall133.floored_of_floor_le_four` |
| [Book Ramsey $R(B_{63}, B_{64})$](book-ramsey/) | $253 \le R(B_{63}, B_{64}) \le 255$ and order-254 identical-circulant obstruction. | `lake build` | `BookRamsey.Lower252.exists_252`, `BookRamsey.Upper255.upper` |
| [Classical Ramsey $R(3, 10)$](ramsey-3-10/) | Two non-isomorphic 39-vertex witnesses, $R(3, 9) \ge 36$, structural dichotomy, and circulant/Cayley obstructions. | `lake build` | `Ramsey310.ramsey_lower_bound`, `Ramsey310.Structural.r310_40_dichotomy`, `Ramsey310.Dense39.dense39_witness` |
| [No-three-in-line $75 \times 75$](no-three-in-line-75/) | $148 \le \max \le 150$, non-extendability, strip separation, and symmetry/polynomial obstructions. | `lake build` | `Grid75.maximum_in_range`, `Grid75.omitted_rows_separated` |
| [42 consecutive-size squares](consecutive-squares-21/) | Rules out $22 \times 301$ and $43 \times 154$, leaving only $77 \times 86$. | `lake build` | `Squares42.exists_tiling_iff_77_by_86` |
| [Nine-bit snake-in-the-box ($Q_9$)](nine-bit-snake/) | 156-step prefix bank yields no 192-step snake or 132nd 191-step class, plus 17-step endpoint novelty test. | `lake build` | `Snake.bank_no_192`, `Snake.bank_no_new_191`, `Snake.outside_bank_of_end_profiles` |
| [Five 30-sided Go First Dice](five-30-sided-dice/) | Mod-4 obstruction, 15 mirrored-block exclusions, and verification of Meyer's `5 d60`. | `lake build` | `FiveDice.EqualCuts.needs_distinct_residues`, `FiveDice.Mirrored.no_fifteen_mirrored` |
| [Covering design $C(61, 25, 3)$](covering/61-25-3/) | Any 26-block cover reuses at most 20 of the 27 published blocks. | `lake build` | `Covering61.RepairSearch.published_six_for_five_screen` |

## Grouped families

- [Box-free 3D grid colorings](box-free/) (`5x8`, `6x7`)
- [Covering designs](covering/) (`14-6-3`, `61-25-3`)
- [Grid snakes](grid-snakes/) (`height-13`, `height-14`, `height-15`)
- [Queen domination on $Q_{48}$](queen-domination-48/) (`combinatorial`, `sat`, `sat-encoder`, `sat-checker`)
