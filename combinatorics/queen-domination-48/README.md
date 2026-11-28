# Queen domination on the $48 \times 48$ chessboard

Two independent verifications of $\gamma(Q_{48}) = 25$ (and $i(Q_{48}) = 25$):

- [`combinatorial/`](combinatorial/) — Non-SAT exhaustive Lean 4 executable ruling out 24 queens and checking a 25-queen cover.
- [`sat/`](sat/) — Lean 4 kernel-checked CNF encoding soundness and main theorems establishing $\gamma(Q_{48}) = i(Q_{48}) = 25$.
- [`sat-encoder/`](sat-encoder/) — Mathlib-free Lean 4 CNF encoder (`QueenDomSat`) for Jason Davies' frame split.
- [`sat-checker/`](sat-checker/) — Mathlib-free proof-carrying Lean 4 LRAT certificate verifier (`QueenDomCheck` / `qdcheck`).
