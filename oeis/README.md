# OEIS formulas and recurrences

This directory contains Lean 4 proofs of exact closed forms and linear polynomial recurrences for sequences in the On-Line Encyclopedia of Integer Sequences.

| Sequence | Result | Build command | Main declaration |
| --- | --- | --- | --- |
| [A026019 (binomial recurrence)](a026019-binomial-recurrence/) | Proves R. J. Mathar's three-term polynomial recurrence for $a(n) = \binom{3n}{n} - \binom{3n}{n-3}$ for all $n \ge 2$ over $\mathbb{Z}$. | `lake exe cache get && lake build` | `A026019.recurrence` |
| [A176755 (nonlinear-to-linear recurrence)](a176755-linear-recurrence/) | Proves Mathar's five-term linear polynomial recurrence for $a(n+1) = \sum a(p)a(n-p) - 2$ for all $n \ge 4$ via formal power series over $\mathbb{Z}[[x]]$. | `lake exe cache get && lake build` | `A176755.mathar` |
| [A401159 (three-column binary matrices)](a401159-three-column-matrices/) | Proves the number of $n \times 3$ zero-one matrices with row and column sums $\le 2$ equals $H^3 - n^4 + \binom{n}{2}$ ($H = 1 + n + \binom{n}{2}$) for all $n \ge 0$. | `lake exe cache get && lake build` | `ThreeColumnMatrices.card_validMatrices` |
