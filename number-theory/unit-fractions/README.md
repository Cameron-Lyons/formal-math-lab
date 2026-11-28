# Reciprocal Rado numbers $f_2(k) = 3k^2$

Color $\{1, \ldots, N\}$ red or blue; $f_2(k)$ is the smallest $N$ forcing a monochromatic solution (repeated denominators allowed) to $1/x_1 + \cdots + 1/x_k = 1/y$ (Gaiser–Ramezanpour Conjecture 1.3, `arXiv:2607.04373`).

| Case | Main theorem | Result | Write-up |
| --- | --- | --- | --- |
| All even $k \ge 4$ | `EvenUnitFractions.forces_iff` | Proves $f_2(k) = 3k^2$ for every even $k \ge 4$ in pure Lean 4 stdlib. | [Even-$k$ proof](even.md) · [Lean](EvenUnitFractions.lean) |
| Odd case $k = 33$ | `UnitFractions33.forces_iff` | Proves $f_2(33) = 3267 = 3 \cdot 33^2$ using 15 identities and the shared lower bound. | [$k = 33$ proof](k33.md) · [Lean](UnitFractions33.lean) |

Both proofs share the general lower bound $f_2(k) \ge 3k^2$ ($k \ge 3$) in [EvenUnitFractions/Lower.lean](EvenUnitFractions/Lower.lean).

## Verification

Run from this directory with Lean 4.36.0 (stdlib only; pure kernel proofs):

```sh
lake build
lake env leanchecker EvenUnitFractions
lake env leanchecker UnitFractions33
```
