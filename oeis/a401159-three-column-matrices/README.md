# OEIS A401159: counting $n \times 3$ binary matrices with at most two ones per row and column

Count the labeled $n \times 3$ `(0, 1)`-matrices with at most two $1$s in every row and at most two $1$s in every column. For every $n \ge 0$, the exact number is

$$
H^3 - n^4 + \binom{n}{2}, \qquad \text{where } H = 1 + n + \binom{n}{2}.
$$

For $n = 1$, $H = 2$ gives $2^3 - 1^4 + 0 = 7$, matching all $8$ binary rows except `(1, 1, 1)`. For $n = 2$, $H = 4$ gives $4^3 - 2^4 + 1 = 49 = 7^2$, since the column bound holds automatically on $2$ rows and each row independently has $7$ valid patterns.

This proves in Lean 4 the degree-6 polynomial conjectured by R. J. Mathar on 18 November 2026 in [OEIS A401159](https://oeis.org/A401159). The identity also follows from Adler and Ross's 2001 inclusion-exclusion formula for random subset coverings.

| Field | Summary |
| --- | --- |
| Problem | OEIS A401159, R. J. Mathar conjecture for labeled $n \times 3$ `(0, 1)`-matrices with row and column sums $\le 2$ |
| Status | Proved in Lean 4 for all $n \ge 0$ (also follows from Adler and Ross 2001). |
| Main theorems | `ThreeColumnMatrices.card_validMatrices`, `ThreeColumnMatrices.mathar_polynomial`, `ThreeColumnMatrices.count_correct` in [ThreeColumnMatrices.lean](ThreeColumnMatrices.lean) |
| Verification | `lake exe cache get && lake build` (Lean 4.36.0 and mathlib v4.36.0; pure kernel proof) |
| Prior art | Checked 22 November 2026. Confirms Mathar's conjecture in OEIS A401159; implied by Adler and Ross (2001), Corollary 1, eq. (6); no earlier Lean formalization was found. |

## How the proof works

Because each row has $3$ entries, requiring at most two $1$s per row is equivalent to forbidding the all-ones row `(1, 1, 1)`. The proof counts all matrices obeying the column bound independently, then uses inclusion-exclusion to remove matrices with one or more all-ones rows.

1. **Count column-valid matrices ($H^3$).** Each of the $3$ columns independently chooses $0$, $1$, or $2$ row positions for its $1$s. This gives $H = 1 + n + \binom{n}{2}$ valid columns and $H^3$ matrices meeting the column bound.
2. **Subtract matrices with one specified all-ones row ($-n^4$).** Choose which row is all-ones ($n$ choices). Each column spends one of its $1$s in that row and places at most one $1$ among the other $n - 1$ rows, leaving $1 + (n - 1) = n$ choices per column. That gives $n^3$ matrices for each chosen row, and $n \cdot n^3 = n^4$ across all $n$ rows.
3. **Add back matrices with two specified all-ones rows ($+\binom{n}{2}$).** Step 2 subtracts every matrix with two all-ones rows twice. Choose the pair of rows ($\binom{n}{2}$ choices). Every column has used both allowed $1$s, so all remaining entries must be $0$, fixing the matrix.
4. **Stop at two all-ones rows.** Since each column holds at most two $1$s, no matrix can have three all-ones rows. Inclusion-exclusion terminates at $H^3 - n^4 + \binom{n}{2}$.

## Reproduce

Run from this directory with Lean and mathlib pinned to v4.36.0:

```sh
lake exe cache get
lake build
```

In namespace `ThreeColumnMatrices` ([ThreeColumnMatrices.lean](ThreeColumnMatrices.lean)):

* `card_validMatrices` proves the exact count $H^3 - n^4 + \binom{n}{2}$.
* `mathar_polynomial` proves this equals Mathar's expanded degree-6 polynomial.
* `count_correct` checks the executable counting function `count`.

## References

* [OEIS A401159](https://oeis.org/A401159) and [Mathar (2014), §2 and Table 2](https://oeis.org/A247158/a247158.pdf#page=2)
* [Adler and Ross (2001), Corollary 1, equation (6)](https://adler.ieor.berkeley.edu/ilans_pubs/coupons_2001.pdf#page=2)
