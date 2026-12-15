# Three-color prismatic T-tetromino ziggurats

The ziggurat $Z_9$ is a 10-row triangular pyramid of 100 unit squares whose centered rows have lengths $1, 3, 5, 7, 9, 11, 13, 15, 17, 19$. Color every square red (`0`), green (`1`), or blue (`2`), and consider every upright T-tetromino (one cell directly above the middle of three consecutive cells in the next row):

```text
      t
    l m r
```

Only translates of this upright orientation count. Inside $Z_9$, there are $1 + 3 + 5 + \cdots + 17 = 81$ such T placements, and $3^4 = 81$ possible ordered 3-color T patterns. A coloring is `(T, 3)`-prismatic (a valid three-color T board, or ternary de Bruijn polyomino) if each of those 81 patterns appears once.

Qiyuan Ma (`10.5281/zenodo.23631079`, v1.0, 25 October 2026) proved that valid boards exist and exhibited 60 labeled boards (5 symmetry orbits of 12). The exact total number of valid boards remains open.

The Lean 4 proofs in this folder establish larger lower bounds together with a global symmetry theorem:

* **At least 45,083,592 distinct valid labeled boards.** There are 3,756,966 disjoint orbits of size 12 under the 6 color permutations and horizontal reflection, verified in `TBoards.at_least_45083592` ([SplicePalCertificates.lean](src/SplicePalCertificates.lean)).
* **Standalone proof of $> 60$ boards.** Six explicit witnesses generate 72 distinct valid boards, and board A lies outside all 60 published boards (`TBoards.Simple.problem_solved` in [SimpleProof.lean](src/SimpleProof.lean)).
* **Global symmetry theorem.** Every valid ternary T board has a trivial stabilizer and generates 12 distinct valid images under color permutations and horizontal reflection (`TBoards.ExactSymmetry.stabilizer_trivial` in [ExactSymmetry.lean](src/ExactSymmetry.lean) and `TBoards.ExactOrbit.twelve_distinct_images` in [ExactOrbit.lean](src/ExactOrbit.lean)).

| Field | Summary |
| --- | --- |
| Problem | `(T, 3)`-prismatic coloring of the 100-cell ziggurat $Z_9$ (81 ordered T patterns), ternary de Bruijn polyominoes, Qiyuan Ma (`10.5281/zenodo.23631079`) |
| Status | Lower bound $\ge 45{,}083{,}592$ labeled boards and global orbit-size-12 theorem proved in Lean 4. Exact total is still open. |
| Main theorems | `TBoards.at_least_45083592` ([SplicePalCertificates.lean](src/SplicePalCertificates.lean)); `TBoards.Simple.problem_solved`, `at_least_72`, `more_than_60` ([SimpleProof.lean](src/SimpleProof.lean)); `TBoards.ExactSymmetry.stabilizer_trivial` ([ExactSymmetry.lean](src/ExactSymmetry.lean)); `TBoards.ExactOrbit.twelve_distinct_images` ([ExactOrbit.lean](src/ExactOrbit.lean)) |
| Verification | `lake build SimpleProof` (small proof); `lake build ExactSymmetry ExactOrbit` (global symmetry); `lake build SplicePalCertificates` (45,083,592 lower bound); Lean 4.36.0, stdlib only (kernel-checked) |
| Prior art | Checked 22 November 2026. Qiyuan Ma v1.0 proved existence with 60 boards; no earlier proof of $> 60$ or $\ge 45{,}083{,}592$ boards was found (bounded search, not a claim of absolute priority). |

## Proof overview

The proofs in this folder rely on two structural properties.

**1. Why every valid board lies in an orbit of size 12.**
Two operations preserve validity: permuting the three colors globally ($3! = 6$ ways) and reflecting every row left-to-right ($2$ orientations). Together these form a 12-element symmetry group. No nontrivial element of this group can fix a valid board, because a valid board puts the 81 T placements in bijection with the 81 color patterns, so any symmetry fixing the board must fix the same number of placements and patterns:

* An unreflected color permutation leaves all 81 placements fixed, whereas only the identity fixes all 81 patterns (a color swap fixes 1 pattern; a 3-cycle fixes 0).
* A horizontal reflection (possibly combined with a color permutation) fixes the 9 center-column placements, whereas on patterns it fixes 27, 3, or 0 patterns, never 9.

Thus the stabilizer is trivial, and every valid board produces 12 distinct labeled boards.

**2. How splicing multiplies the lower bound.**
Fixing row 5 (11 cells, called the pivot) splits the remaining nine rows into a 5-row cap above (covering 25 T patterns with the pivot) and a 4-row tail below (covering the remaining 56 T patterns). Whenever $C$ different caps induce the same 25 patterns with the pivot and $T$ tails induce the complementary 56 patterns, every cap pairs validly with every tail. That yields $C \times T$ valid boards, and applying the 12 symmetries multiplies that count by 12. Combining binary caps, palindromic pivots, tail transfers, lexicographic continuations, and palindromic prefixes reaches 45,083,592 labeled boards (3,756,966 disjoint orbits of size 12).

## Main lower bound: at least 45,083,592 boards

There are at least 45,083,592 distinct valid labeled boards, forming 3,756,966 disjoint orbits under color permutation and horizontal reflection ([SplicePalCertificates.lean](src/SplicePalCertificates.lean)).

```sh
lake build SplicePalCertificates
```

The [exact-count theorems](exact-count.md) document the kernel-checked global orbit-size-12 proof (`lake build ExactSymmetry ExactOrbit`), reduced marginal characterization and counterexample (`ExactMarginals`, `MarginalCounterexample`), modular/parity saturation (`ExactParity`), and $\mathbb{F}_3$ moment equivalence (`ExactNativeMoments`). The unrestricted ternary total is still unknown.

## The six-board standalone proof (> 60 boards)

[SimpleProof.lean](src/SimpleProof.lean) gives a short, self-contained kernel proof (`TBoards.Simple.at_least_72`, `TBoards.Simple.more_than_60`, and `TBoards.Simple.problem_solved`) that six explicit boards generate 72 distinct valid labeled boards and that board A lies outside all 60 published boards:

```lean
MoreThanSixty ∧ Valid board0 ∧ board0 ∉ TBoards.published
```

To verify this small proof on its own:

```sh
lake build SimpleProof
```

## Source and attribution

The original five published representatives reused in [BoardData.lean](src/BoardData.lean) come from Qiyuan Ma, *Explicit Three- and Four-Color Prismatic T-Tetrominoes*, version 1.0, 25 October 2026, [DOI 10.5281/zenodo.23631079](https://doi.org/10.5281/zenodo.23631079), licensed under CC-BY-4.0. Original attribution and license terms are kept under [sources/LICENSE_SCOPE.txt](sources/LICENSE_SCOPE.txt) and [sources/LICENSES/CC-BY-4.0.txt](sources/LICENSES/CC-BY-4.0.txt).
