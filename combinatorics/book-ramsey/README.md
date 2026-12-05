# Book Ramsey number $R(B_{63}, B_{64})$

A book graph $B_k$ consists of $k$ triangles sharing a single edge, called the spine, with the $k$ triangles as its pages. In a red-blue coloring of the edges of the complete graph $K_N$, a red edge $uv$ is the spine of a red $B_k$ when $u$ and $v$ have at least $k$ common neighbors joined to both of them by red edges.

The book Ramsey number $R(B_{63}, B_{64})$ is the smallest vertex count $N$ such that every red-blue edge coloring of $K_N$ forces either a red $B_{63}$ or a blue $B_{64}$. Constructing a 254-vertex coloring avoiding both a red $B_{63}$ and a blue $B_{64}$ would settle $R(B_{63}, B_{64}) = 255$, a question Chung and Wesley (`arXiv:2610.36522`) list as open.

This Lean 4 package formally verifies the known bounds $253 \le R(B_{63}, B_{64}) \le 255$, checking Dai and Lin's 252-vertex witness for the lower bound and proving Rousseau and Sheehan's 255-vertex upper bound. It also proves a symmetry obstruction at order 254 that rules out all vertex-transitive graphs. Whether a 254-vertex witness exists (and thus whether $R(B_{63}, B_{64})$ is 253, 254, or 255) remains open.

| Field | Summary |
| --- | --- |
| Problem | Book Ramsey number $R(B_{63}, B_{64})$, Chung and Wesley (`arXiv:2610.36522`, Appendix A), Dai and Lin (`arXiv:2606.07214`, Theorem 1.1), Rousseau and Sheehan ($R(B_{n-1}, B_n) \le 4n - 1$) |
| Status | $253 \le R(B_{63}, B_{64}) \le 255$ verified and circulant/Cayley obstruction at 254 proved; existence of a 254-vertex witness remains open. |
| Main theorems | `BookRamsey.Lower252.exists_252` ([Lower252.lean](BookRamsey/Lower252.lean)), `BookRamsey.Upper255.upper` ([Upper255.lean](BookRamsey/Upper255.lean)), `BookRamsey.DegreeObstruction.no_identical_circulant_layers` ([CayleyObstruction.lean](BookRamsey/CayleyObstruction.lean)) |
| Verification | `lake build` (Lean 4.36.0, stdlib only; pure kernel proofs) |
| Prior art | Checked 23 November 2026. The 252-vertex lower bound follows Dai and Lin and the upper bound 255 follows Rousseau and Sheehan; Chung and Wesley list the 254-vertex construction as open. |

## Lean results

A circulant graph on $m$ vertices places its vertices on $\mathbb{Z}/m\mathbb{Z}$ and connects pairs whose cyclic difference lies in a fixed set. A vertex-transitive graph is one whose automorphisms map any vertex to any other vertex.

| Lean declaration | File | What it proves |
| --- | --- | --- |
| `BookRamsey.Lower252.exists_252` | [Lower252.lean](BookRamsey/Lower252.lean) | Verifies a 252-vertex graph from Dai and Lin's conference-matrix construction: every edge in either color has at most 62 common neighbors in its own color (`avoids_63_both` proves no $B_{63}$ in either color), establishing $R(B_{63}, B_{64}) \ge 253$. |
| `BookRamsey.Upper255.upper` | [Upper255.lean](BookRamsey/Upper255.lean) | Proves $R(B_{63}, B_{64}) \le 255$. Avoiding both a red $B_{63}$ and a blue $B_{64}$ on 255 vertices forces every vertex to have red degree 127. That violates handshaking parity, since the sum of all red degrees would be $255 \times 127 = 32{,}385$ (odd), which cannot equal twice the number of red edges. |
| `BookRamsey.DegreeObstruction.no_identical_circulant_layers` | [CayleyObstruction.lean](BookRamsey/CayleyObstruction.lean) | Rules out all 254-vertex graphs built from two identical 127-vertex circulant layers joined by a circulant cross-block. This covers both groups of order 254, and combined with McKay and Praeger's Theorem 1(b) for order $2p$ ($p = 127 \equiv 3 \pmod 4$), rules out every vertex-transitive graph of order 254. |

## Verification

Run from this directory with Lean 4.36.0 (stdlib only; all theorems are pure kernel proofs):

```sh
lake build
```

## References

- [Chung and Wesley, `arXiv:2610.36522v1`, Introduction and Appendix A](https://arxiv.org/html/2610.36522v1)
- [Dai and Lin, `arXiv:2606.07214v1`, Theorem 1.1](https://arxiv.org/html/2606.07214v1)
- [McKay and Praeger, vertex-transitive graphs of order $2p$, Theorem 1(b)](https://users.cecs.anu.edu.au/~bdm/papers/cheryl1.pdf)
