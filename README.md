# Erdős Problem #1015 — Burr–Erdős–Spencer (1975) Packing Theorem

A complete, self-contained Lean 4 (`v4.36.0`) formalization of `Erdos1015.erdos_1015` from `google-deepmind/formal-conjectures` (pinned commit `384a0d0e79b08027ae992a3feda8fa75c794806a`):

$$\forall t \ge 3,\ \forall^\infty n,\ f(t, n) = R(t, t - 1) - 1 + \bigl((n - (R(t, t - 1) - 1)) \bmod t\bigr),$$

where $f(t, n)$ is the minimum integer $b$ such that every 2-edge-coloring of $K_n$ admits vertex-disjoint monochromatic copies of $K_t$ leaving at most $b$ vertices uncovered.

## Proof Outline

1. **Elementary Ramsey's Theorem (`exists_hasRamsey`, `classicalRamsey_spec`):** Proves existence of $R(k, l)$ by strong induction on $k + l$ (Erdős–Szekeres neighborhood split), together with symmetry $R(k, l) = R(l, k)$, positivity, $R(t, t-1) \ge t$ for $t \ge 3$, and the existence of an extremal $(K_t, K_{t-1})$-free 2-coloring $H_0$ on $R(t, t-1) - 1$ vertices.
2. **Lower Bound (`answer_le_f`):** For $n \ge R(t, t-1) - 1$, place $H_0$ on $m = R(t, t-1) - 1$ vertices, make the remaining $n - m$ vertices a red clique $B$, and color all edges between $H_0$ and $B$ blue. Every monochromatic $K_t$ is red and lies entirely in $B$, so the leftover satisfies $b \ge m$ and $b \equiv n \pmod t$, hence $b \ge m + ((n - m) \bmod t)$.
3. **Upper Bound (`canLeave_answer_of_large`):** For sufficiently large $n$, take a maximum-cardinality packing $P$ of vertex-disjoint monochromatic $K_t$'s with uncovered set $U$. Maximality gives $|U| < R(t, t)$. Assuming for contradiction $|U| \ge R(t, t-1) + t - 1$, pigeonhole on the adjacency signature to $U$ followed by $t$ iterations of 2-color Ramsey produces $M = t(t-1)$ cliques whose columns $V_0, \dots, V_{t-1}$ are monochromatic of colors $c_0, \dots, c_{t-1}$ with uniform adjacency to $U$. Letting $U_i^+ = \{u \in U : f(i, u) = c_i\}$ and $U_i^- = U \setminus U_i^+$:
   - $|U_i^+| \le t - 1$ (otherwise partition the $t(t-1)$-vertex column $V_i$ into $t$ disjoint groups of $t - 1$ vertices, add a distinct vertex from $U_i^+$ to each group to form $t$ monochromatic $K_t$'s, and repack the remaining $t - 1$ columns into $(t - 1)^2$ monochromatic $K_t$'s to obtain $t + (t - 1)^2 = M + 1$ cliques).
   - $U_i^+ = \emptyset$ (otherwise $|U_i^-| \ge R(t, t-1)$ yields a $\overline{c_i}$-colored $K_{t-1}$ in $U_i^-$, allowing a $2$-for-$1$ split of a $t$-block of $V_i$ into $M + 1$ cliques).
   - Since $t \ge 3$, two distinct columns $i \neq j$ satisfy $c_i = c_j$; $|U| \ge R(t, t-1) + t - 1$ gives two disjoint $\overline{c_i}$-colored $K_{t-1}$'s in $U$, replacing one packed clique $K_0$ by two monochromatic $K_t$'s.

   Thus $|U| < R(t, t-1) - 1 + t$, and congruence $|U| \equiv n \pmod t$ yields $|U| \le \text{answer}(t, n)$.

## Build & Verification

```bash
lake exe cache get
lake build
```

All files start with `module`. The proof uses zero `sorry`, zero `native_decide`, no weakened hypotheses, and only standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
