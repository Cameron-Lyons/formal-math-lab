# Formal Math Lab

A collection of machine-checked Lean 4 proofs, explicit finite-case constructions, structural obstructions, and reproducible computational verifications across combinatorics, Ramsey theory, finite algebra (the Equational Theories Project), number theory, Erdős problems, OEIS conjectures, and discrete geometry.

Each Lean project folder is a standalone [Lake](https://lean-lang.org/) package with its own pinned Lean toolchain, `warningAsError = true`, and README. Every folder states the math problem in plain terms, explains how the proof works, links the source references, lists the exact Lean theorem names and build commands, and spells out its verification boundary.

---

## Repository layout

Problems are organized into five domain directories—each with its own index of results, build commands, and Lean declaration names:

- [`combinatorics/`](combinatorics/) — Ramsey theory, grid snakes, box-free colorings, coverings, queen domination, impartial games, graph conjectures, and extremal combinatorics.
- [`erdos/`](erdos/) — Erdős problems and variants (Lean formalizations and computational/written proofs).
- [`etp/`](etp/) — Finite magma spectrum and implication results for the Equational Theories Project (plus [shared order-10 SAT infrastructure](etp/common/)).
- [`number-theory/`](number-theory/) — Unit-fraction colorings, Diophantine equations, sums of three cubes, and arctangent sums.
- [`oeis/`](oeis/) — OEIS exact formulas and recurrences.

---

## How to read the verification levels

Different problems here use different verification pipelines, and every folder explicitly states which one it relies on:

- **Pure Lean kernel proof** — Every deduction and finite check is verified directly by Lean's small trusted kernel (no `sorry`, no `native_decide`, standard axioms only).
- **Lean + `native_decide` or SAT/LRAT certificates** — Lean's kernel proves the mathematical reduction, while large finite checks or SAT refutations (LRAT proofs) are verified by Lean's compiled runtime evaluator (placing Lean's compiler/runtime inside the trust boundary).
- **Written proof + standalone C++/Python verifiers** — A human-readable mathematical reduction paired with fast, self-contained C++23 or Python checkers (often with Lean checking the constructive lower bound independently).

---

## Highlights: settled problems and exact values

See each domain README for the complete tables of partial results, bounds, build commands, and theorem names.

### Combinatorics, geometry, and grids ([full index](combinatorics/))

| Problem | What is proved | Prior art and status |
| --- | --- | --- |
| [Seven slabs tiling a cube](combinatorics/seven-slabs/) | Slabs of orders $1$–$7$ cannot tile a cube, even with arbitrary real positions and 3D rotations. | Jandhyala ruled out $4, 5, 6$ slabs and left $7$ untested. |
| [Five-row matchstick grid](combinatorics/five-row-matchsticks/) | Minimum edges to remove in a $5 \times n$ grid to break every rectangle is $5$ ($n=1$) and $\lfloor (10n+4)/3 \rfloor$ ($n \ge 2$). | Niu and Tang (`10.1016/j.tcs.2026.116199`) bounded the height-5 minimum within 1. |
| [Box-free $6 \times 7 \times n$ grid](combinatorics/box-free/6x7/) | Exact maximum box-free 2-coloring height is $n = 52$ (pure kernel proof). | Settles Genkin Question 8.1 (`10.5281/zenodo.24457907`). |
| [Queen domination on $Q_{48}$](combinatorics/queen-domination-48/) | $\gamma(Q_{48}) = i(Q_{48}) = 25$ via both a [non-SAT Lean search](combinatorics/queen-domination-48/combinatorial/) and [kernel-checked CNF + LRAT](combinatorics/queen-domination-48/sat/). | Independent verification alongside Đukić (22 Nov 2026) and Östergård–Weakley (2001). |
| [Seven-cycle Ramsey threshold](combinatorics/seven-cycle/) | Exact 3-color, $\le 2$-change threshold $R_3^2(C_7) = 11$. | Settles one finite case of Allen et al. Problem 22 (`arXiv:2607.03243`). |
| [Manabe subtraction games](combinatorics/manabe-subtraction/) | Exact unique Grundy value $3$ and preperiod/period for both $\{3, 8, 11k+1\}$ and $\{3, 8, 11k+7\}$. | Proves Manabe `arXiv:2609.05358` Example 1 for both residue classes. |
| [Covering design $C(14, 6, 3)$](combinatorics/covering/14-6-3/) | Exact minimum is 25 six-element blocks (C++23 exclusion + explicit cover). | Exact determination for $C(14, 6, 3)$. |
| [Grid snakes (heights 13, 14, 15)](combinatorics/grid-snakes/) | Exact periodicity/formulas for $13 \times n$, $14 \times n$ (Lean 4), and $15 \times n$. | Extends Niu (`arXiv:2611.26640`, heights $\le 12$). |

### Number theory, ETP, Erdős, and OEIS

| Domain & Problem | What is proved | Index |
| --- | --- | --- |
| [Reciprocal Rado numbers](number-theory/unit-fractions/) | $f_2(k) = 3k^2$ for **all even $k \ge 4$** and for **$k = 33$** in pure Lean 4 stdlib (Gaiser–Ramezanpour Conjecture 1.3). | [Number theory](number-theory/) |
| [ETP Equations 1486, 670, 677](etp/) | Settles all five open finite orders of E1486 ($12, 14, 15, 17, 26$), rules out order 10 for E670 and E677, and proves `E677 -> E255` at order 9. | [ETP](etp/) |
| [Erdős #602, #708 ($n=6$), and Formal Conjectures variants](erdos/) | Proves #602 in full (ZFC), #708 ($g(6)=8$), #344 ($\sqrt{2N}$), #387 (Schinzel, large $k$), #338 (restricted order), and disproves #211 ($1/6$) and #1066 (higher dim). | [Erdős](erdos/) |
| [Erdős #160, #272, #311, #475, #64](erdos/) | Existence of the #160 growth exponent; exact #272 maxima on $13, 14, 15$ points; #311 prime congruences, $\liminf < 0.812741$, and exact values through $N=200$; #475 at primes $41, 43, 47, 53$ and $\le 4$ omissions; #64 through 41 vertices. | [Erdős](erdos/) |
| [OEIS A026019, A176755, A401159](oeis/) | Lean 4 proofs of Mathar's recurrences and exact degree-6 formula for three-column binary matrices. | [OEIS](oeis/) |

---

## Toolchains and verification

With [`elan`](https://github.com/leanprover/elan) installed, `cd` into any Lean package directory and run `lake build` (or `lake exe cache get && lake build` for Mathlib packages):

- **Lean 4.36.0 (stdlib only, 30 packages):** pure stdlib proofs and SAT/LRAT checkers across `combinatorics/`, `erdos/`, `etp/`, and `number-theory/`.
- **Lean 4.36.0 + Mathlib `v4.36.0` (16 packages):** analytic, algebraic, and graph-theoretic formalizations.
- **Lean 4.33.1 + Mathlib / Formal Conjectures (6 packages):** `erdos/{211-one-sixth,338-restricted-order,344-sqrt-two,387-schinzel,602-property-b,1066-higher-dimensions}` (pinned to upstream `formal-conjectures`'s Lean 4.33.1 toolchain).

CI verifies every pull request via:

- `python3 -m scripts.ci.check_repo` — static Lean proof hygiene (`sorry`/`admit`/axioms/`unsafe`/`@[implemented_by]`/`native_decide` disclosure), package reachability, `warningAsError = true`, `snake_case` package names, Markdown links and `#anchors`, and `SHA256SUMS`.
- `uv sync --locked --group dev --group flint --group sat` + Ruff, `ty`, auto-discovered unit tests, and fast standalone verifiers (`python3 -m scripts.ci.run_checks`).
- `python3 -m scripts.ci.check_c_cpp` — strict `-Wall -Wextra -Wpedantic -Werror` C23/C++23 builds on both GCC and Clang.
- Affected Lean package builds + `leanchecker` via `.github/actions/build-lean-package`, with package overrides declared in [scripts/ci/packages.toml](scripts/ci/packages.toml).

---

## Supporting tools and attribution

[lake-compat](https://github.com/Cameron-Lyons/lake-compat) is a separate repository for checking Lean dependency upgrades.

When adding a new result, record its assumptions, named proof endpoint, reproduction command, source problem identifier, and dated prior-art check. Search for general theorems and alternate phrasings as well as the exact title, since conjecture labels in catalogues can fall out of date.

## License

Original collection material uses the [MIT License](LICENSE), except where separate license or attribution notices apply:

- [Written on the Wall II #133](combinatorics/written-on-the-wall-133/LICENSE) keeps its Apache-2.0 license, including attribution in the [adapted radius bound](combinatorics/written-on-the-wall-133/Wall133/Chung.lean).
- [Equation 1486](etp/e1486-order-15/LICENSE) keeps its Apache-2.0 license and the copyright notice of the Equational Theories Project contributors.
- [Queen domination on $Q_{48}$ (SAT)](combinatorics/queen-domination-48/sat/LICENSE) keeps the Apache-2.0 license of Jason Davies' [queen-domination](https://github.com/jasondavies/queen-domination), whose files it uses, adapts, and transcribes; see its [source notes](combinatorics/queen-domination-48/sat/README.md#source-and-license).
- The Formal Conjectures interval definition in [UpstreamInterval.lean](erdos/677-equal-lcms/Erdos677/UpstreamInterval.lean) keeps its [Apache-2.0 license](erdos/677-equal-lcms/LICENSE-FormalConjectures) and copyright notice.
- The four definitions from Formal Conjectures in [ArctanBridge.lean](number-theory/arctangent-sum/ArctanSum/ArctanBridge.lean) keep their Apache-2.0 license and copyright notice.
- The Formal Conjectures statements quoted in the comments of [#211](erdos/211-one-sixth/Erdos211.lean), [#338](erdos/338-restricted-order/Erdos338.lean), [#344](erdos/344-sqrt-two/Erdos344.lean), [#387](erdos/387-schinzel/Erdos387.lean), and [#1066](erdos/1066-higher-dimensions/Erdos1066.lean) remain under that project's [Apache-2.0 license](https://github.com/google-deepmind/formal-conjectures/blob/main/LICENSE).
- Qiyuan Ma's attribution and [CC-BY-4.0 license notice](combinatorics/three-color-t-boards/sources/LICENSE_SCOPE.txt) apply to the first five representatives and their symmetry images reused in the T-board data; see [source and attribution](combinatorics/three-color-t-boards/README.md#source-and-attribution).

The root MIT license does not replace these notices or relicense third-party material.
