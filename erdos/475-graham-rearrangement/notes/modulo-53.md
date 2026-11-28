# Graham’s rearrangement conjecture modulo 53

At $p = 53$, there are nearly $8.5 \times 10^{13}$ zero-sum subsets of $\mathbb{F}_{53}^\times$. Because $53 \equiv 1 \pmod 4$, $-1$ is a square modulo $53$, so the nonzero squares $Q$ and nonsquares $N$ are each closed under negation. Every nonempty zero-sum set reduces to a pair $(A, B)$ with $A \subseteq Q$, $B \subseteq N \cup \{1\}$, and $\sum A \equiv \sum B \equiv 1 \pmod{53}$. Just **three partitions** $\mathbb{F}_{53} \setminus \{0, 1\} = U_i \sqcup W_i$ suffice: every qualifying $A$ walks from $0$ to $1$ inside at least **two** of the $U_i$, and every qualifying $B$ walks from $0$ to $1$ inside at least **two** of the $W_i$. Since $2 + 2 = 4 > 3$, they share a partition, and tracing $A$ forward and $B$ backwards glues them into a simple cycle.

**Theorem.** Every subset of the nonzero residues modulo $53$ has an ordering with pairwise distinct nonempty partial sums.

## Gluing two $0 \to 1$ walks

By the [reduction to sets of sum zero](../README.md#reduction-to-sets-of-sum-zero), it suffices to order every nonempty zero-sum set $S \subseteq \mathbb{F}_{53}^\times$.

Suppose a nonzero scalar multiple of $S$ partitions as $A \sqcup (-B)$ with $\sum A \equiv \sum B \equiv 1 \pmod{53}$, and let $\mathbb{F}_{53} \setminus \{0, 1\} = U \sqcup W$ be any partition of the $51$ interior residues. Suppose we have:

* an ordering $(a_1, \ldots, a_j)$ of $A$ with distinct interior partial sums $u_1, \ldots, u_{j-1} \in U$ (ending at $u_j = 1$), and
* an ordering $(b_1, \ldots, b_k)$ of $B$ with distinct interior partial sums $v_1, \ldots, v_{k-1} \in W$ (ending at $v_k = 1$).

Then the concatenated ordering of $A \sqcup (-B)$,
$$a_1, \ldots, a_j,\; -b_k, -b_{k-1}, \ldots, -b_1,$$
walks forward from $0$ to $1$ through $U$ and then retraces $B$’s vertices backwards from $1$ to $0$ through $W$: its nonempty partial sums are
$$u_1, \ldots, u_{j-1},\; 1,\; v_{k-1}, \ldots, v_1,\; 0.$$
Because $\{0\}$, $\{1\}$, $U$, and $W$ are pairwise disjoint, all $j + k$ partial sums are pairwise distinct.

## The finite lemma

Let $Q = \{x^2 \bmod 53 : x \in \mathbb{F}_{53}^\times\}$ be the $26$ nonzero squares modulo $53$, and $N = \mathbb{F}_{53}^\times \setminus Q$ the $26$ nonsquares.

**Lemma (verified by finite search with independent path replay).** Define three partitions $\mathbb{F}_{53} \setminus \{0, 1\} = U_i \sqcup W_i$ ($i = 0, 1, 2$), where bit $v$ ($2 \le v \le 52$) of the $53$-bit mask belongs to $U_i$ when $1$ and to $W_i$ when $0$:

* $U_0 =$ `0x04f426660bec70` ($|U_0| = 24$, $|W_0| = 27$),
* $U_1 =$ `0x10fef4724704e0` ($|U_1| = 25$, $|W_1| = 26$),
* $U_2 =$ `0x108fe123874ff8` ($|U_2| = 27$, $|W_2| = 24$).

Then:

* For every subset $A \subseteq Q$ with $\sum A \equiv 1 \pmod{53}$ (**1,266,208** subsets), at least **2 of the 3** sets $U_i$ contain the interior vertices of a simple $0 \to 1$ walk for $A$.
* For every subset $B \subseteq N \cup \{1\}$ with $\sum B \equiv 1 \pmod{53}$ (**2,532,431** subsets), at least **2 of the 3** sets $W_i$ contain the interior vertices of a simple $0 \to 1$ walk for $B$.

**How the finite lemma is verified.** The standalone C++23 verifier [verify_half_paths_53.cpp](../scripts/verify_half_paths_53.cpp) checks $|Q| = |N| = 26$, $-1 \in Q$, $2 \in N$, and $U_i \subseteq \mathbb{F}_{53} \setminus \{0, 1\}$, enumerates all $3{,}798{,}639$ qualifying subsets via a bijective half-split cross-checked against dynamic programming, and **independently replays all 7,597,278 returned walks** (two partitions per subset). Because every witness walk is replayed independently, the search routine sits outside the trust boundary.

## Proof of the theorem

1. **Orient the quadratic split.** Because $-1 \equiv 23^2 \pmod{53}$ is a square, $-Q = Q$ and $-N = N$, while $2 \in N$ swaps $Q$ and $N$. Given a nonempty zero-sum set $S \subseteq \mathbb{F}_{53}^\times$, replace $S$ by $2S$ if needed so that either $\sum(S \cap Q) \in Q$, or else $\sum(S \cap Q) \equiv 0 \pmod{53}$ and $S \cap Q \ne \emptyset$. (If $\sum(S \cap Q) = t \in N$, then $\sum(2S \cap Q) = 2\sum(S \cap N) = -2t \in Q$; if $\sum(S \cap Q) \equiv 0$ and $S \cap Q = \emptyset$, then $S \cap N \ne \emptyset$ and $2S \cap Q \ne \emptyset$.)
2. **Normalize both halves to sum $1$.** Put $X = S \cap Q \subseteq Q$ and $Y = -(S \cap N) \subseteq N$, so $S = X \sqcup (-Y)$ and $\sum X \equiv \sum Y \equiv s \pmod{53}$.
   * If $s \equiv 0 \pmod{53}$, pick any $a \in X$ and move it across: replace $(X, Y)$ by $(X \setminus \{a\},\; Y \cup \{-a\})$. Since $-(-a) = a$, the disjoint union $S = X \sqcup (-Y)$ is unchanged, while both halves now sum to $s = -a \in Q$.
   * Now in every case $s \in Q$, $X \subseteq Q$, and $Y \subseteq N \cup \{s\}$. Scaling by $s^{-1} \in Q$ gives $s^{-1} S = A \sqcup (-B)$ with $A = s^{-1} X \subseteq Q$, $B = s^{-1} Y \subseteq N \cup \{1\}$, and $\sum A \equiv \sum B \equiv 1 \pmod{53}$.
3. **Match a partition and glue.** By the finite lemma, $A$ succeeds in at least $2$ of the $3$ regions $U_i$, and $B$ succeeds in at least $2$ of the $3$ complementary regions $W_i$. Since $2 + 2 = 4 > 3$, some index $i \in \{0, 1, 2\}$ works for both. Gluing $A$’s forward walk in $U_i$ to $B$’s reversed negated walk in $W_i$ produces a simple cycle for $s^{-1} S$; undoing the nonzero scaling yields a valid ordering of $S$. $\square$

## Prior art and status (checked 2026-11-28)

Graham’s rearrangement conjecture ([Erdős problem #475](https://www.erdosproblems.com/475), Graham 1971) has been proved asymptotically for all sufficiently large primes $p$ — combining Bedert–Kravitz’s sparse bound (`arXiv:2409.07403`), the dense/large-set work of Bedert–Bucić–Kravitz–Montgomery–Müyesser, and Pham–Sauermann’s intermediate-size resolution (`arXiv:2602.15797`), with Kuang–Wang (`arXiv:2610.34424`) extending the large-subset regime to arbitrary finite abelian groups — while small primes still require finite verification. Prior complete verifications in this lab settled $p = 41$, $43$, and $47$; the proof here settles all $2^{52}$ subsets of $\mathbb{F}_{53}^\times$.

## Reproduction and trust boundary

The proof combines the written elementary reductions above with the standalone C++23 finite check in [verify_half_paths_53.cpp](../scripts/verify_half_paths_53.cpp) (outside a proof-assistant kernel; every witnessed walk is independently replayed and exact subset counts are cross-checked by dynamic programming). Run from the `erdos/475-graham-rearrangement` directory with a C++23 compiler (OpenMP is optional):

~~~sh
c++ -std=c++23 -O3 -march=native -Wall -Wextra -Wpedantic -Werror -fopenmp scripts/verify_half_paths_53.cpp -o /tmp/graham53-paths
/tmp/graham53-paths
~~~

Without OpenMP:

~~~sh
c++ -std=c++23 -O3 -march=native -Wall -Wextra -Wpedantic -Werror scripts/verify_half_paths_53.cpp -o /tmp/graham53-paths
/tmp/graham53-paths
~~~
