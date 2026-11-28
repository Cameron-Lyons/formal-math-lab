# Shared order-10 magma SAT/LRAT infrastructure

Shared Lean 4 library used by [Equation 670 at order 10](../e670-order-10/) and [Equation 677 at orders 9 and 10](../e677-e255-order-9/) so the two heavy SAT proofs do not depend on one another.

| Module | Contents |
| --- | --- |
| [Order10Sat/Basic.lean](Order10Sat/Basic.lean) | Finite surjection-implies-injection lemma on `Fin n`. |
| [Order10Sat/Normal.lean](Order10Sat/Normal.lean) | Canonical element renaming (`0 ◇ y ≤ y + 1` and idempotence normalization) for any renaming-invariant property of 10-element magmas. |
| [Order10Sat/Encoding.lean](Order10Sat/Encoding.lean) | 1,000-variable propositional CNF encoding for 10-element multiplication tables and soundness lemmas. |
| [Order10Sat/Cubes.lean](Order10Sat/Cubes.lean) | Cube-and-conquer refutation soundness (`unsat_of_cubes`) and the `refute` tactic calling Lean's bundled CaDiCaL solver and LRAT checker. |

## Build

Run from this directory with Lean 4.36.0 (stdlib only):

```sh
lake build
```
