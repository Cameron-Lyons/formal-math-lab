# Queen domination on the $48 \times 48$ chessboard

These packages provide two independent verifications of $\gamma(Q_{48}) = 25$ (and $i(Q_{48}) = 25$):

- [`combinatorial/`](combinatorial/) contains a non-SAT exhaustive Lean 4 executable that rules out 24 queens and checks a 25-queen cover.
- [`sat/`](sat/) proves Lean 4 kernel-checked CNF encoding soundness and the main theorems establishing $\gamma(Q_{48}) = i(Q_{48}) = 25$.
- [`sat-encoder/`](sat-encoder/) provides a Mathlib-free Lean 4 CNF encoder (`QueenDomSat`) for Jason Davies' frame split.
- [`sat-checker/`](sat-checker/) provides a Mathlib-free proof-carrying Lean 4 LRAT certificate verifier (`QueenDomCheck` / `qdcheck`).
