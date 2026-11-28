# `sat-encoder`: Mathlib-free Lean 4 CNF encoder for queen domination

This standalone Lean 4 package (`QueenDomSat`, Lean 4.36.0 stdlib only) encodes Jason Davies' frame-method case list and Conjunctive Normal Form (CNF) formulas for queen domination on $Q_n$ directly in Lean.

- `QueenDomSat.enumCases n k` enumerates the frame cases (47,580 cases for $n = 48, k = 24$).
- `QueenDomSat.caseFormula n k cs : Std.Sat.CNF Nat` builds the CNF formula for each case.

It is shared as a local path dependency by both the kernel-checked soundness proof ([`../sat/`](../sat/)) and the compiled proof-carrying LRAT certificate checker ([`../sat-checker/`](../sat-checker/)).

## Build

Run from this directory:

```sh
lake build
```
