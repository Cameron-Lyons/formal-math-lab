# Manabe's subtraction games $\{3, 8, 11k + 1\}$ and $\{3, 8, 11k + 7\}$

This package gives pure Lean 4 kernel proofs of Manabe's positive-preperiod predictions (`arXiv:2609.05358v2`, Example 1) for both infinite residue classes modulo 11:

| Family | Main theorem(s) | Result | Write-up |
| --- | --- | --- | --- |
| $\{3, 8, 11k + 1\}$ ($k \ge 1$) | `SubtractionGame.ResidueOne.grundy_eq_three_iff`, `periodic_from_iff` | Heap $11k + 4$ is the unique heap with Grundy value $3$; least preperiod $11k + 5$. | [Residue $1 \bmod 11$ proof](notes/residue-one.md) · [Lean](ManabeSubtraction/ResidueOne.lean) |
| $\{3, 8, 11k + 7\}$ ($k \ge 1$) | `SubtractionGame.grundy_eq_three_iff`, `tail_period`, `lower_bound_on_preperiod` | Heap $11k + 10$ is the unique heap with Grundy value $3$; least preperiod $11k + 11$, eventual period $11k + 10$. | [Residue $7 \bmod 11$ proof](notes/residue-seven.md) · [Lean](ManabeSubtraction/ResidueSeven.lean) |

Both proofs share the subtraction-game definitions in [ManabeSubtraction/Game.lean](ManabeSubtraction/Game.lean) and the base-word pattern in [ManabeSubtraction/Pattern.lean](ManabeSubtraction/Pattern.lean).

## Verification

Run from this directory with Lean 4.36.0 (stdlib only; pure kernel proofs):

```sh
lake build
lake env leanchecker --fresh ManabeSubtraction
```
