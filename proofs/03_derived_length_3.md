# Every Cayley graph of a solvable group of derived length ≤ 3 contains a cycle whose length is a power of 2

**Andy Casafranca** · November 2026 · version 1.0 (not peer reviewed)

**Reproduce the computational part:** `python verify_all.py` (14/14 blocks, ~70–90 s; `--complete` adds all the
intermediate ladders, the finite residuals of type XX and the GAP groups).

---

## Summary

The **Erdős–Gyárfás conjecture** (1995; Erdős Problem #64) states that every graph of minimum degree $\ge 3$
contains a simple cycle whose length is a power of $2$. For Cayley graphs of solvable groups, the metabelian
case ($G'' = 1$, optimal bound $\le 32$; [`01_metabelian.md`](01_metabelian.md)) and the type XX case in derived
length $\le 3$ (optimal bound $\le 64$, which includes groups of odd order and torsion-free groups with
$G''' = 1$; [`02_derived_length_3_type_XX.md`](02_derived_length_3_type_XX.md)) were proved before.

Here we close the two remaining cubic types (**III** and **IT**) and prove the full theorem for **all** solvable
groups of derived length $\le 3$:

> **Main theorem (DL3).** Let $G$ be a solvable group, **finite or infinite**, of derived length
> $\le 3$ ($G''' = \lbrace e \rbrace$), and let $S \subseteq G \setminus \lbrace e \rbrace$ be a symmetric subset ($S = S^{-1}$)
> with $|S| \ge 3$. Then $\mathrm{Cay}(G, S)$ contains a simple cycle of length $2^k$ with
> **$2 \le k \le 8$ (length $\le 256$)**.

More precisely, if $S' \subseteq S$ is the symmetric subset chosen by Lemma B:
* **Type XX** ($S' = \lbrace x^{\pm 1}, y^{\pm 1} \rbrace$, $\mathrm{ord}(x), \mathrm{ord}(y) \ge 3$; in
  particular every group with $G''' = 1$ that is **torsion-free** or of **odd order**): length **$\le 64$**,
  an **optimal** bound (`02_derived_length_3_type_XX.md`, Theorems DL3-XX and R7).
* **Type III** ($S' = \lbrace a, b, c \rbrace$, three distinct involutions): length **$\le 128$** (**Theorem DL3-III**);
  the optimal bound lies in $\lbrace 64, 128 \rbrace$ (§6).
* **Type IT** ($S' = \lbrace x^{\pm 1}, t \rbrace$, $\mathrm{ord}(x) \ge 3$ and $t^2 = e$): length **$\le 256$**
  (**Theorem DL3-IT**); the optimal bound lies in $\lbrace 64, 128, 256 \rbrace$ (§6).

**Dependencies and verification.** This document is self-contained modulo:
1. `01_metabelian.md`: Lemmas A, B, E, G″, I, Propositions 3.1 and 3.2, Theorem M and the certificates without
   invariance hypotheses `cert_Y_K33.json`, `cert_Y_M8.json`, `cert_Y_P3.json` and `cert_Y_P5.json` (plus
   Theorem O2 for $Q_3$);
2. `02_derived_length_3_type_XX.md`: Theorem DL3-XX (for type XX) and Theorem R7 (for the lower bounds of §6);
3. **23 JSON certificates** for the cubic case (**4** for DL3-III and **19** for DL3-IT, in `data/`), each
   checked from scratch by **two independently written verifiers** (an exact SymPy verifier and an independent
   two-level verifier), plus **1 509** navigations in actual groups, checked by multiplying directly in $G_1$
   (§5).

**Structure.**
* §1 sets up the general reduction to $G_1 = \langle S' \rangle$, $N = G_1''$ and $K = G_1 / N$, and proves by
  hand the two cubic lifting lemmas (**I′** and **U3**).
* §2 solves by hand the collapses of generators in $K$ (**Lemmas D-III** and **D-IT**).
* §3 solves the case $\bar{S}' \cap K' \neq \emptyset$ (**Theorem A1-III** by hand without computational
  residues, and **Theorem A1-IT** with $A_4$ as its only residue, of 8 nodes).
* §4 develops the **two-level architecture** (Level 1 $Q$-invariant, Level 2 $K$-invariant, and the ladder
  window without wrap-around $W_{\mathrm{lad}}(9)$).
* §5 presents the exhaustive classification of quotients, the inventory of the 23 certificates and the
  instructions to reproduce them.
* §6 discusses the bounds $(64, 128, 256)$, proves the lower bounds (R7 on $Q_3$) and collects remarks and
  open problems.

---

## 1. General reduction and lifting lemmas (I′ and U3)

**Notation.** We follow the notation of `01_metabelian.md` §1: $\mathrm{Cay}(H, S)$ has vertex set $H$
and edges $\lbrace g, gs \rbrace$ ($s \in S$); "cycle $C_L$" means a simple cycle of length $L \ge 3$, and "$2^k$-cycle"
means $C_{2^k}$ with $k \ge 2$. In type IT we write $X := x^{-1}$ inside words over the alphabet $\lbrace x, X, t \rbrace$.
In a $3$-regular graph there are no *figure-eights* (two cycles sharing one vertex would need degree $\ge 4$);
the basic configurations are **handcuffs** (two disjoint cycles joined by a simple bridge of length $b \ge 1$)
and the window **$U_3$** of three $4$-cycles.

### 1.1 Reduction to abelian coverings of cubic metabelian graphs

Let $G$ be a group (finite or infinite) with $G''' = \lbrace e \rbrace$ and let $S \subseteq G \setminus \lbrace e \rbrace$ be
symmetric with $|S| \ge 3$. By **Lemma B** of `01_metabelian.md`, there is $S' \subseteq S$ of type XX, III or
IT. Let $G_1 := \langle S' \rangle \le G$; then $G_1''' = \lbrace e \rbrace$ and every simple cycle of
$\mathrm{Cay}(G_1, S')$ is a simple cycle of $\mathrm{Cay}(G, S)$.

* **If $S'$ is of type XX:** Theorem DL3-XX (`02_derived_length_3_type_XX.md`) gives a simple cycle of length
  $\le 64$.
* **If $S'$ is of type III or IT:** let $N := G_1'' \trianglelefteq G_1$ (abelian, since $G_1''' = \lbrace e \rbrace$) and
  $K := G_1 / N$ (metabelian, since $K'' = \lbrace e \rbrace$), with projection $\pi: G_1 \twoheadrightarrow K$ and
  $\bar{S}' := \pi(S')$. There are four cases:
  1. **$S' \cap N \neq \emptyset$:** by **Lemma G″** (`01_metabelian.md` §2, without finiteness),
     $\mathrm{Cay}(G_1, S')$ contains a $C_4$ or a $C_8$.
  2. **$K$ is abelian:** then $G_1' \subseteq N = G_1''$, hence $G_1' = G_1'' = G_1''' = \lbrace e \rbrace$. So $G_1$ is
     abelian and **Lemma A2** of `01_metabelian.md` gives a $C_4$ (without finiteness).
  3. **$S' \cap N = \emptyset$, $K$ is non-abelian and $|\bar{S}'| < 3$ (collapse in $K$):**
     * In type **III** ($S' = \lbrace a, b, c \rbrace$): $\bar{a}, \bar{b}, \bar{c}$ are non-trivial elements of order
       $2$ in $K$. The three cannot coincide (that would give $K = \langle \bar{a} \rangle \cong C_2$, abelian).
       Up to a permutation of $\lbrace a, b, c \rbrace$, $\bar{a} = \bar{b} \neq \bar{c}$ and
       $K = \langle \bar{a}, \bar{c} \rangle \cong D_d$ with $d \ge 3$ or $d = \infty$: this is solved by
       **Lemma D-III** (§2, length $\le 16$).
     * In type **IT** ($S' = \lbrace x, x^{-1}, t \rbrace$): $\bar{x}, \bar{t} \neq \bar{e}$ and $\bar{t}^2 = \bar{e}$.
       If $\bar{x} = \bar{t}$ or $\bar{x}^{-1} = \bar{t}$, then $K = \langle \bar{t} \rangle \cong C_2$ is
       abelian, which is excluded. The only remaining non-injectivity is $\bar{x} = \bar{x}^{-1} \neq \bar{t}$,
       that is, $x^2 \in N \setminus \lbrace e \rbrace$ and $K = \langle \bar{x}, \bar{t} \rangle \cong D_d$ with
       $d \ge 3$ or $d = \infty$: this is solved by **Lemma D-IT** (§2, length $\le 16$).
  4. **Remaining case:** $S' \cap N = \emptyset$, $K$ is **non-abelian metabelian** and $|\bar{S}'| = 3$ in
     $K$. By **Proposition 3.1** of `01_metabelian.md`, $\mathrm{Cay}(K, \bar{S}')$ is a **simple
     $3$-regular** graph, and $\mathrm{Cay}(G_1, S') \to \mathrm{Cay}(K, \bar{S}')$ is a regular
     covering with abelian group $N$ (free action on vertices and edges, without inversions).

No step of this reduction assumes that $G$ or $K$ is finite.

### 1.2 Two cubic lifting lemmas (by hand, without finiteness)

**Lemma I′ (handcuffs of unequal lengths).** Let $\Gamma \to X$ be a regular covering of a simple graph $X$
with abelian group $N$. Suppose that $X$ contains two disjoint simple cycles $C_1, C_2$ of lengths
$\ell_1 = 2^{k_1}$ and $\ell_2 = 2^{k_2}$ ($k_1, k_2 \ge 2$) joined by a simple path $B$ of length $b \ge 1$
that meets $C_1$ only at its initial endpoint $v_1$ and $C_2$ only at its final endpoint $v_2$, and such that
$$\ell_1 + \ell_2 + 2b = 2^s.$$
Then $\Gamma$ contains a simple cycle of length $\ell_1$, $\ell_2$, $2^s$ or $2^{s+1}$. *(This lemma generalizes
Lemma I of `01_metabelian.md` §3, for m ≥ 1, to cycles of possibly different lengths.)*

*Proof.* Normalizing along a spanning tree that contains $B$, we may assume $\mathrm{vol}(B) = 0$; let
$\alpha = \mathrm{vol}(C_1)$ and $\gamma = \mathrm{vol}(C_2)$ in $N$.
1. If $\alpha = 0$ or $\gamma = 0$, the corresponding cycle lifts to a simple cycle of length $\ell_1$ or
   $\ell_2$.
2. If $\alpha = \pm \gamma \neq 0$, the walk $C_1 B C_2^{\mp 1} B^{-1}$ (from $(v_1, 0)$) has length
   $\ell_1 + \ell_2 + 2b = 2^s$ and voltage $0$. Its two lifts of $B$ start at the fibers $0$ and $\alpha$
   (distinct), while $C_1$ and $C_2$ are traversed once each, so it is simple.
3. If $\alpha, \gamma \neq 0$ and $\alpha \neq \pm \gamma$, the commutator
   $C_1 B C_2 B^{-1} C_1^{-1} B C_2^{-1} B^{-1}$ has length $2(\ell_1 + \ell_2 + 2b) = 2^{s+1}$ and voltage $0$.
   The four fibers at the endpoints of $B$ are $\lbrace 0, \alpha, \alpha + \gamma, \gamma \rbrace$, all distinct: $C_1$ is
   lifted from $0$ and $\gamma$, $C_2$ from $\alpha$ and $0$, and $B$ from the four fibers, so all lifts are
   disjoint and the walk is a simple cycle of length $2^{s+1}$. ∎

---

**Why is a second lemma needed?** Not every cubic metabelian Cayley graph contains handcuffs. For example, the
infinite group $K_\infty = \mathrm{Dih}(\mathbb{Z} \times C_2)$ with $S = \lbrace s, zs, rs \rbrace$ (of type III) has
a Cayley graph formed by an infinite chain of disjoint $4$-cycles $Q_j$ in which each pair of neighbouring
blocks is linked by two edges between opposite vertices (a *necklace of squares*). In that graph every simple
cycle that spans $r \ge 2$ blocks has length $4r - 2 \equiv 2 \pmod 4$, so the **only** $2^k$-cycles are the
$4$-cycles $Q_j$; moreover the graph is bipartite, with the right and left exits of each $Q_j$ in opposite
classes, so every simple bridge between two distinct $Q_j$ has **odd** length, while Lemma I′ with
$\ell_1 = \ell_2 = 4$ requires $b$ to be even. Thus $K_\infty$ has no handcuffs of any length. The next lemma
closes every window of three consecutive squares of the necklace with bound $\le 16$.

**Lemma U3 (window of three squares).** *Let $U_3$ be the simple graph with $12$ vertices $(j, p)$
($j \in \lbrace 0, 1, 2 \rbrace$, $p \in \lbrace 0, 1, 2, 3 \rbrace$) and $16$ edges formed by:*
* *three disjoint $4$-cycles $Q_j = (j,0)\text{--}(j,1)\text{--}(j,2)\text{--}(j,3)\text{--}(j,0)$ ($j = 0, 1, 2$);*
* *four links $(0,0)\text{--}(1,1)$, $(0,2)\text{--}(1,3)$, $(1,0)\text{--}(2,1)$ and $(1,2)\text{--}(2,3)$.*

*Then **every** regular abelian covering (finite or infinite) $\Gamma \to U_3$ contains a simple cycle of length
**$4$ or $16$**.*

*Proof.* Choose as spanning tree $T$ of voltage $0$ the three paths $(j,0)\text{--}(j,1)\text{--}(j,2)\text{--}(j,3)$
($j = 0, 1, 2$) together with the two links $(0,0)\text{--}(1,1)$ and $(1,0)\text{--}(2,1)$. There remain
$\beta(U_3) = 5$ oriented cotree edges with voltages in the abelian group $N$:
$$\alpha_j := \mathrm{vol}\bigl((j,3) \to (j,0)\bigr) \quad (j = 0, 1, 2), \qquad
  \gamma_0 := \mathrm{vol}\bigl((0,2) \to (1,3)\bigr), \qquad
  \gamma_1 := \mathrm{vol}\bigl((1,2) \to (2,3)\bigr).$$
Suppose that $\Gamma$ contains no $C_4$ and no $C_{16}$.
1. Since $\mathrm{vol}(Q_j) = \alpha_j$, the absence of $C_4$ forces $\alpha_0, \alpha_1, \alpha_2 \neq 0$.
2. Apply **Lemma E** (`01_metabelian.md` §3) to the two thetas $\Theta(2, 2, 4)$ contained in $Q_0 \cup Q_1$
   between $(0,0)$ and $(0,2)$:
   * $\Theta_{0,1}^+$ with paths $P = (0,0)\text{--}(0,1)\text{--}(0,2)$ (voltage $0$),
     $Q = (0,0)\text{--}(0,3)\text{--}(0,2)$ (voltage $-\alpha_0$) and
     $R^+ = (0,0)\text{--}(1,1)\text{--}(1,2)\text{--}(1,3)\text{--}(0,2)$ (voltage $-\gamma_0$). Their
     voltages cannot be pairwise distinct (that would give a $C_{16}$); since $\alpha_0 \neq 0$,
     $\gamma_0 \in \lbrace 0, \alpha_0 \rbrace$.
   * $\Theta_{0,1}^-$ replacing $R^+$ by $R^- = (0,0)\text{--}(1,1)\text{--}(1,0)\text{--}(1,3)\text{--}(0,2)$
     (voltage $-\alpha_1 - \gamma_0$). Similarly, $\alpha_1 + \gamma_0 \in \lbrace 0, \alpha_0 \rbrace$.
   * Combining both conditions with $\alpha_0, \alpha_1 \neq 0$: if $\gamma_0 = 0$, then $\alpha_1 = \alpha_0$;
     if $\gamma_0 = \alpha_0$, then $\alpha_1 = -\alpha_0$.
3. By the same argument in $Q_1 \cup Q_2$ (between $(1,0)$ and $(1,2)$), necessarily
   $(\gamma_1, \alpha_2) \in \lbrace (0, \alpha_1), (\alpha_1, -\alpha_1) \rbrace$.
4. Exactly $4$ configurations of $(\alpha_0, \alpha_1, \alpha_2, \gamma_0, \gamma_1) = \alpha_0 \cdot v$ remain,
   and for each of them we give an explicit closed walk of length $16$, without backtracking (also at the
   closing step), of total voltage $0$:
   * $v = (1, 1, 1, 0, 0)$:
     $(0,0)\text{--}(0,1)\text{--}(0,2)\text{--}(0,3)\text{--}(0,0)\text{--}(0,1)\text{--}(0,2)\text{--}(1,3)\text{--}(1,2)\text{--}(2,3)\text{--}(2,2)\text{--}(2,1)\text{--}(1,0)\text{--}(1,3)\text{--}(1,2)\text{--}(1,1)\text{--}(0,0)$;
   * $v = (1, 1, -1, 0, 1)$:
     $(0,0)\text{--}(0,1)\text{--}(0,2)\text{--}(0,3)\text{--}(0,0)\text{--}(0,1)\text{--}(0,2)\text{--}(1,3)\text{--}(1,2)\text{--}(2,3)\text{--}(2,0)\text{--}(2,1)\text{--}(1,0)\text{--}(1,3)\text{--}(1,2)\text{--}(1,1)\text{--}(0,0)$;
   * $v = (1, -1, -1, 1, 0)$:
     $(0,0)\text{--}(0,1)\text{--}(0,2)\text{--}(0,3)\text{--}(0,0)\text{--}(0,1)\text{--}(0,2)\text{--}(1,3)\text{--}(1,0)\text{--}(2,1)\text{--}(2,2)\text{--}(2,3)\text{--}(1,2)\text{--}(1,3)\text{--}(1,0)\text{--}(1,1)\text{--}(0,0)$;
   * $v = (1, -1, 1, 1, -1)$:
     $(0,0)\text{--}(0,1)\text{--}(0,2)\text{--}(0,3)\text{--}(0,0)\text{--}(0,1)\text{--}(0,2)\text{--}(1,3)\text{--}(1,0)\text{--}(2,1)\text{--}(2,0)\text{--}(2,3)\text{--}(1,2)\text{--}(1,3)\text{--}(1,0)\text{--}(1,1)\text{--}(0,0)$.

In all four cases every repeated base vertex appears exactly twice, with height difference $\pm \alpha_0 \neq 0$
(even if $2\alpha_0 = 0$). Hence the lift is a simple $C_{16}$: contradiction. ∎

*(Also checked separately on 5 600 random coverings with `tools/check_u3_random.py` and on 1 500 coverings by
brute force with `tools/check_u3_bruteforce.py`.)*

---

## 2. Collapses of $S' \to K$: Lemmas D-III and D-IT (by hand)

Both lemmas treat the case of §1.1(3) in which $K = G_1 / N$ is non-abelian dihedral ($D_d$ with $d \ge 3$ or
$d = \infty$), without assuming finiteness or that the extension $1 \to N \to G_1 \to D_d \to 1$ splits.

### 2.1 Lemma D-III (collapse $\bar{a} = \bar{b} \neq \bar{c}$ in type III)

**Lemma D-III.** *Let $G_1 = \langle a, b, c \rangle$ be generated by three distinct involutions $a, b, c$, and
let $N \trianglelefteq G_1$ be an abelian normal subgroup with $\lbrace a, b, c \rbrace \cap N = \emptyset$. If
$\bar{a} = \bar{b} \neq \bar{c}$ in $K = G_1 / N$ and $K = \langle \bar{a}, \bar{c} \rangle \cong D_d$ is
non-abelian ($d \ge 3$ or $d = \infty$), then $\mathrm{Cay}(G_1, \lbrace a, b, c \rbrace)$ contains a **$C_4$ or a
$C_{16}$**.*

*Proof.* Let $z := ab \in N \setminus \lbrace e \rbrace$ and $w := czc \in N \setminus \lbrace e \rbrace$. Since $a^2 = b^2 = c^2 = e$,
we have $aza = bzb = z^{-1}$, $b = az = z^{-1}a$, $cwc = z$ and $zw = wz$ (because $N$ is abelian).
1. **Case $z^2 = e$:** then $(ab)^2 = e$ and $a, b$ are distinct commuting involutions; the word `abab` is a
   **$C_4$**.
2. **Case $z^2 \neq e$ and $w \notin \lbrace z, z^{-1} \rbrace$:** first, $w \neq z^{\pm 2}$; indeed, if
   $w = z^{\pm 2}$, conjugating by $c$ gives $z = w^{\pm 2} = z^4$, hence $z^3 = e$ and
   $w = z^{\pm 2} = z^{\mp 1}$, absurd. Consequently the six elements $\lbrace e, z, z^2, w, zw, z^2 w \rbrace \subseteq N$
   are pairwise distinct (any coincidence would give $z^p w^q = e$ with $|p| \le 2, |q| \le 1, (p, q) \neq (0, 0)$,
   which is ruled out by $z, z^2, w \neq e$ and $w \neq z^{\pm 1}, z^{\pm 2}$).

   Consider the word of length $16$
   $$W_{16} = (ab)^2 c (ab) c (ba)^2 c (ba) c = \texttt{ababcabcbabacbac}.$$
   Using only $b = z^{-1}a$, $ab = z$, $cb = w^{-1}ca$, $cab = wc$ and $zw = wz$ (no relation on $awa$ or on the
   order of $ca$ is needed), its $16$ prefixes close at $e$ and fall into only four cosets of $N$:
   * over $\bar{e}$: $\lbrace e,\; z,\; z^2,\; z^2 w,\; zw,\; w \rbrace$ (steps $0, 2, 4, 8, 10, 12$);
   * over $\bar{a}$: $\lbrace e,\; z,\; zw,\; w \rbrace \cdot a$ (steps $1, 3, 9, 11$);
   * over $\bar{c}$: $\lbrace z^2,\; z^2 w,\; w,\; e \rbrace \cdot c$ (steps $5, 7, 13, 15$);
   * over $\bar{c}\bar{a}$: $\lbrace z^2,\; e \rbrace \cdot ca$ (steps $6, 14$).

   The four cosets $\bar{e}, \bar{a}, \bar{c}, \bar{c}\bar{a}$ are distinct in any dihedral group $D_d$,
   because $\bar{a}, \bar{c} \neq \bar{e}$ and $\bar{a} \neq \bar{c}$, and within each coset the prefixes lie
   in $\lbrace e, z, z^2, w, zw, z^2 w \rbrace$. Hence $W_{16}$ is a **simple $C_{16}$**.
3. **Case $z^2 \neq e$ and $w = z^\epsilon$ with $\epsilon \in \lbrace +1, -1 \rbrace$:** then $aza = bzb = z^{-1}$ and
   $czc = z^\epsilon$, so the cyclic subgroup $\langle z \rangle$ is normal in $G_1$ and every word in
   $\lbrace a, b, c \rbrace$ is evaluated through the projection from the universal group
   $\Gamma_\epsilon = \mathbb{Z} \rtimes D_\infty$ (with $D_\infty = \langle \bar{a}, \bar{c} \rangle$,
   $\bar{a}$ acting by $-1$ and $\bar{c}$ by $\epsilon$, taking $a = (0, \bar{a})$, $b = (-1, \bar{a})$ and
   $c = (0, \bar{c})$).

   If a word $W$ in $\lbrace a, b, c \rbrace$ closes in $\Gamma_\epsilon$ (or closes modulo $3$ when
   $\mathrm{ord}(z) = 3$) and its prefixes in $D_\infty$ visit at most $3$ consecutive powers of the
   rotation $\rho = \bar{c}\bar{a}$ (**rotation width $\le 3 \le d$**), then two prefixes of $W$ fall into the
   same coset of $D_d$ **if and only if** they coincide in $D_\infty$, whether or not the extension
   $G_1 \twoheadrightarrow D_d$ splits (no subwalk can run around a rotation cycle of length $d$). Writing each
   prefix as $p_i = z^m \hat{g}$ (with $g \in D_\infty$ and listing `i:m` in each class), the following four
   words of length $16$ have rotation width $3$ and close in $G_1$ without collisions:

   | $\epsilon$, $\mathrm{ord}(z)$ | Word | Final | $e$ | $\rho$ | $\rho^2$ (or $\rho^{-1}$) | $\bar{a}$ | $\rho\bar{a}$ | $\rho^2\bar{a}$ (or $\rho^{-1}\bar{a}$) |
   |---|---|---|---|---|---|---|---|---|
   | $+1,\; \ge 4$ | `abababcbcabcabac` | $z^0$ | `0:0, 2:1, 4:2, 6:3` | `8:2, 12:1, 14:0` | `10:2` | `1:0, 3:1, 5:2` | `7:3, 13:1, 15:0` | `9:2, 11:1` |
   | $+1,\; = 3$ | `ababcbabcbabacbc` | $z^3$ | `0:0, 2:1, 4:2` | `6:1, 8:0, 14:2` | `10:1, 12:2` | `1:0, 3:1` | `5:2, 7:1, 15:3` | `9:0, 11:1, 13:2` |
   | $-1,\; \ge 4$ | `abababcacabcbabc` | $z^0$ | `0:0, 2:1, 4:2, 6:3` | `8:3, 12:2, 14:1` | `10:3` | `1:0, 3:1, 5:2` | `7:3, 13:1, 15:0` | `9:3, 11:2` |
   | $-1,\; = 3$ | `babcababcbcbabac` | $z^3$ | `0:0, 2:-1, 10:1` | `12:2, 14:3` | $(\rho^{-1})$ `4:-2, 6:-1, 8:0` | `1:-1, 3:-2, 9:0` | `11:1, 13:2, 15:3` | $(\rho^{-1}\bar{a})$ `5:-2, 7:-1` |

   Within each class of $D_\infty$, the differences between exponents lie in $\lbrace 1, 2, 3 \rbrace$ (when
   $\mathrm{ord}(z) \ge 4$ or $\infty$) or in $\lbrace 1, 2 \rbrace$ (when $\mathrm{ord}(z) = 3$). In all four
   subcases we get a **simple $C_{16}$**. ∎

*(Checked symbolically in both universal models and in actual groups: 800/800 extensions with
`tools/check_d_iii_a1_iii.py`, and 303 GAP groups, 231 of them non-split, with `tools/audit_dl3_iii.py`.)*

### 2.2 Lemma D-IT (collapse $\bar{x}^2 = \bar{e}$ in type IT)

**Lemma D-IT.** *Let $G_1 = \langle x, t \rangle$ with $\mathrm{ord}(x) \ge 3$ (finite or infinite) and
$t^2 = e$, and let $N \trianglelefteq G_1$ be an abelian normal subgroup with $\lbrace x, x^{-1}, t \rbrace \cap N = \emptyset$.
Suppose that $z := x^2 \in N \setminus \lbrace e \rbrace$ and that $K = G_1 / N = \langle \bar{x}, \bar{t} \rangle \cong D_d$
is non-abelian ($d \ge 3$ or $d = \infty$). Then:*
* *either $G_1$ is **metabelian** ($G_1'' = \lbrace e \rbrace$, which is impossible when $N = G_1''$ and $K$ is
  non-abelian, and in general gives a cycle of length $\le 32$ by `01_metabelian.md`);*
* *or $\mathrm{Cay}(G_1, \lbrace x, x^{-1}, t \rbrace)$ contains a **$C_4$ or a $C_{16}$**.*

*Proof.* Since $z = x^2 \in N$, we have $xzx^{-1} = z$ and $x^{-1} = z^{-1} x = x z^{-1}$. Let
$w := tzt \in N \setminus \lbrace e \rbrace$; then $twt = z$ and $zw = wz$ because $N$ is abelian.
1. **Case $z^2 = e$:** then $x^4 = e$ (with $\mathrm{ord}(x) \ge 3$), and `xxxx` is a **$C_4$**.
2. **Case $z^2 \neq e$ and $w \notin \lbrace z, z^{-1} \rbrace$:** as in D-III, conjugating $w = z^{\pm 2}$ by $t$ would
   give $z^3 = e$ and $w = z^{\mp 1}$, impossible. Hence $\lbrace e, z, z^2, w, zw, z^2 w \rbrace \subseteq N$ has $6$
   distinct elements. Consider the word of length $16$
   $$W_{16} = [x^4, t x^2 t] = \texttt{xxxxtxxtXXXXtXXt}.$$
   Using only $x^2 = z$, $x^{-1} = z^{-1}x$, $tzt = w$ and $zw = wz$ (no hypothesis on $xwx^{-1}$ or on
   $(tx)^d$), its $16$ prefixes close at $e$ and fall into the four distinct cosets
   $\bar{e}, \bar{x}, \bar{t}, \bar{t}\bar{x}$ of $D_d$ ($d \ge 3$):
   * over $\bar{e}$: $\lbrace e,\; z,\; z^2,\; z^2 w,\; zw,\; w \rbrace$ (steps $0, 2, 4, 8, 10, 12$);
   * over $\bar{x}$: $\lbrace e,\; z,\; zw,\; w \rbrace \cdot x$ (steps $1, 3, 9, 11$);
   * over $\bar{t}$: $\lbrace z^2,\; z^2 w,\; w,\; e \rbrace \cdot t$ (steps $5, 7, 13, 15$);
   * over $\bar{t}\bar{x}$: $\lbrace z^2,\; e \rbrace \cdot tx$ (steps $6, 14$).

   Each coset contains distinct elements, so $W_{16}$ is a **simple $C_{16}$**.
3. **Case $w = z^\epsilon$ with $\epsilon \in \lbrace +1, -1 \rbrace$:** consider the subgroup
   $H := \langle (tx)^2, z \rangle \le G_1$.
   * Since $(tx) z (tx)^{-1} = t(xzx^{-1})t = tzt = z^\epsilon$, we have
     $(tx)^2 z (tx)^{-2} = z^{\epsilon^2} = z$, so **$H$ is abelian**.
   * Clearly $xzx^{-1} = z \in H$ and $tzt = z^\epsilon \in H$. Moreover $(tx)^{-1} = x^{-1} t = z^{-1} xt$,
     hence $xt = z (tx)^{-1}$ and therefore
     $$t(tx)^2 t = (xt)^2 = z (tx)^{-1} z (tx)^{-1} = z^{1+\epsilon} (tx)^{-2} \in H, \qquad
       x(tx)^2 x^{-1} = (xt)^2 \in H.$$
     So $t H t \subseteq H$ and $x H x^{-1} \subseteq H$. For the inverses (needed when $G_1$ is infinite):
     $t^{-1} = t$, and since $x^{-1} = z^{-1} x$ with $z \in H$, we get
     $x^{-1} H x = z^{-1}(x H x^{-1}) z \subseteq H$. Hence **$H \trianglelefteq G_1$ is an abelian normal
     subgroup**.
   * In the quotient $G_1 / H$ we have $\bar{x}^2 = \bar{t}^2 = (\bar{t}\bar{x})^2 = \bar{e}$, so $G_1 / H$ is a
     quotient of $C_2 \times C_2$ (abelian). Consequently $G_1' \subseteq H$ is abelian, that is,
     **$G_1'' = \lbrace e \rbrace$**. ∎

*(Also checked on 800 extensions with `tools/check_d_it_a1_it.py`, and on 16 GAP groups of order up to 93 312
with `tools/audit_dl3_it.py`.)*

---

## 3. The case $\bar{S}' \cap K' \neq \emptyset$: Theorems A1-III and A1-IT

In the remaining case §1.1(4), $K$ is a non-abelian metabelian group generated by $\bar{S}'$
($|\bar{S}'| = 3$; to lighten the notation we write $S' = \lbrace a, b, c \rbrace$ or $\lbrace x, x^{-1}, t \rbrace$ in $K$). Before
passing to the abelian quotient $Q = K / K'$, we solve here the case $S' \cap K' \neq \emptyset$.

### 3.1 Theorem A1-III (by hand, no computational residues, bound ≤ 32)

**Lemma A1-III.** *Let $K = \langle a, b, c \rangle$ be a non-abelian metabelian group, finite or infinite,
generated by three distinct involutions $a, b, c$. If $a \in K'$, then **$a \in Z(K)$** and
**$K = \langle b, c \rangle \cong D_{2d}$** (of order $4d$) for some **finite even integer $d \ge 2$**, with
$a = (bc)^d$. In particular, $\mathrm{Cay}(K, \lbrace a, b, c \rbrace) \cong M_{4d}$.*

*Proof.* Let $A_0 := \langle\langle a \rangle\rangle_K \trianglelefteq K$ be the normal closure of $a$ in $K$.
Since $a \in K'$ and $K'$ is abelian with $a^2 = e$, $A_0 \subseteq K'$ is an elementary abelian $2$-group (an
$\mathbb{F}_2$-vector space) on which $K'$ acts trivially by conjugation.

1. **Action of $\mathbb{F}_2[C_2^2]$.** Let $\beta, \gamma \in \mathrm{Aut}(A_0)$ be conjugation by $b$
   and by $c$. Clearly $\beta^2 = \gamma^2 = \mathrm{id}$, and since $(bc)^2 = bcbc = [b, c] \in K'$
   centralizes $A_0$, also $(\beta \gamma)^2 = \mathrm{id}$, hence $\beta \gamma = \gamma \beta$. So $A_0$
   is a cyclic module (generated by $a$) over the local ring
   $R := \mathbb{F}_2[C_2^2] = \mathbb{F}_2[\beta, \gamma] / (\beta^2 - 1, \gamma^2 - 1)$. Let
   $\mathfrak{m} := \langle \beta - 1, \gamma - 1 \rangle \trianglelefteq R$ be the augmentation ideal. With
   $u := \beta - 1$ and $v := \gamma - 1$ we have $u^2 = v^2 = 0$ and $uv = vu$, so
   $\mathfrak{m}^2 = \mathbb{F}_2 uv$ and **$\mathfrak{m}^3 = 0$**.
2. **Passing to the quotient $\overline{K} := K / [A_0, K]$.** In additive notation on $A_0$, the subgroup
   $[A_0, K]$ equals $\mathfrak{m} A_0$. Let $\bar{g}$ be the image of $g \in K$ in $\overline{K}$.
   * **$\bar{a} \neq \bar{e}$:** if $a \in \mathfrak{m} A_0$, then $A_0 = R \cdot a \subseteq \mathfrak{m} A_0$,
     hence $A_0 = \mathfrak{m} A_0 = \mathfrak{m}^2 A_0 = \mathfrak{m}^3 A_0 = 0$ and $a = e$, absurd.
   * **$\bar{a} \in Z(\overline{K}) \cap \overline{K}'$:** $\bar{a}$ is central in $\overline{K}$ by
     construction and belongs to $\overline{K}'$ because $a \in K'$.
3. **Determination of $\bar{a}$; $d$ is finite and even.** Since
   $\overline{K} = \langle \bar{a} \rangle \cdot \langle \bar{b}, \bar{c} \rangle$ with
   $\bar{a} \in Z(\overline{K})$, every commutator of $\overline{K}$ is a commutator of elements of
   $H := \langle \bar{b}, \bar{c} \rangle$. Let $\bar{\rho} := \bar{b}\bar{c}$; since
   $\bar{b}\bar{\rho}\bar{b} = \bar{c}\bar{\rho}\bar{c} = \bar{\rho}^{-1}$, the subgroup
   $\langle \bar{\rho}^2 \rangle$ is normal in $H$ with abelian quotient and contains
   $[\bar{b}, \bar{c}] = \bar{\rho}^2$, so $\overline{K}' = H' = \langle \bar{\rho}^2 \rangle$ is cyclic.

   Since $\bar{a}$ is a non-trivial involution in the cyclic group $\langle \bar{\rho}^2 \rangle$, the order
   $d := \mathrm{ord}_{\overline{K}}(\bar{\rho}^2)$ must be **finite and even** ($d \ge 2$), the order of
   $\bar{\rho}$ is exactly $2d$, and the only involution of $\langle \bar{\rho}^2 \rangle$ is
   $\bar{a} = \bar{\rho}^d$. *(This rules out at once odd $d$, $d = \infty$ and the degenerate cases
   $\bar{b} = \bar{c}$ or $\bar{b} = \bar{e}$.)*
4. **Collapse of $A_0$ (explicit Nakayama).** The equality $\bar{a} = \bar{\rho}^d$ in
   $\overline{K} = K / \mathfrak{m} A_0$ means that $j_0 := (bc)^d \in a \cdot \mathfrak{m} A_0 \subseteq A_0$,
   that is, $j_0 = a + m_0$ with $m_0 \in \mathfrak{m} A_0$ in additive notation. Moreover, since every element
   of $A_0$ has order $\le 2$,
   $$b j_0 b = (cb)^d = (bc)^{-d} = j_0^{-1} = j_0, \qquad c j_0 c = (cb)^d = (bc)^{-d} = j_0^{-1} = j_0,$$
   so $\mathfrak{m} \cdot j_0 = 0$. Substituting $a = j_0 + m_0$ in
   $A_0 = R \cdot a = \mathbb{F}_2 a + \mathfrak{m} A_0$ gives $A_0 = \mathbb{F}_2 j_0 + \mathfrak{m} A_0$.
   Multiplying successively by $\mathfrak{m}$ and using $\mathfrak{m} \cdot j_0 = 0$ and $\mathfrak{m}^3 = 0$:
   $$\mathfrak{m} A_0 = \mathfrak{m}(\mathbb{F}_2 j_0 + \mathfrak{m} A_0) = \mathfrak{m}^2 A_0 = \mathfrak{m}^3 A_0 = 0.$$
   Hence $A_0 = \mathbb{F}_2 j_0$, and since $a \in A_0 \setminus \lbrace 0 \rbrace$, necessarily
   **$a = j_0 = (bc)^d \in Z(K)$**.
5. **Structure of $K$ and of $\mathrm{Cay}(K, \lbrace a, b, c \rbrace)$.** Since $\mathfrak{m} A_0 = 0$, we have
   $K = \overline{K} = \langle b, c \rangle$ with $\rho := bc$ of order $2d$ ($d \ge 2$ even) and
   $a = \rho^d$. Neither $b$ nor $c$ can lie in $\langle \rho \rangle$ (the only involution of
   $\langle \rho \rangle$ is $\rho^d = a$, and $b, c \neq a$), so
   $K = \langle \rho \rangle \rtimes \langle b \rangle \cong D_{2d}$ of order $4d$. The edges labelled $b$ and
   $c$ alternate, forming a Hamiltonian cycle of length $4d$, and since $(bc)^d = (cb)^d = \rho^d = a$, the
   edges $a$ join each vertex to its antipode at distance $2d$: this is exactly the Möbius ladder
   **$M_{4d}$**. ∎

**Corollary A1-III.** *Under the hypotheses of §1.1(4) for type III, if $S' \cap K' \neq \emptyset$, then
$\mathrm{Cay}(G_1, S')$ contains a simple cycle of length **$\le 32$**.*

*Proof.* By Lemma A1-III, $\mathrm{Cay}(K, S') \cong M_{4d}$ with $d \ge 2$ even.
* If $d = 2$, then $\mathrm{Cay}(K, S') \cong M_8$; the certificate `data/cert_Y_M8.json` of
  `01_metabelian.md` §5.5 (valid for **every** simple abelian covering of $M_8$, without any group-invariance
  assumption) gives a simple cycle of length $\le 16$.
* If $d \ge 4$ is even, then $4d \ge 16 \ge 12$, and $M_{4d}$ contains the explicit handcuffs $(C_4, B_4, C_4)$
  of Theorem M (`01_metabelian.md` §4, item 2); Lemma I ($k = 2, m = 1$) gives a simple cycle of length $4, 16$
  or $32$. ∎

*(Also checked in GAP on all groups of order $\le 100$: 4 136 triples with $a \in K'$ and none with $a$
non-central; only the 12 dihedral groups $D_{2d}$ with $d$ even appear.)*

### 3.2 Theorem A1-IT (bound ≤ 64, only residue $A_4$)

**Theorem A1-IT.** *Under the hypotheses of §1.1(4) for type IT ($S' = \lbrace x, x^{-1}, t \rbrace$ in a non-abelian
metabelian $K$, $\mathrm{ord}(x) \ge 3$, $t^2 = e$), if $S' \cap K' \neq \emptyset$, then
$\mathrm{Cay}(G_1, S')$ contains a simple cycle of length **$\le 64$**.*

*Proof.* We distinguish which generator lies in $K'$.

**Case 1 ($x \in K'$).** Since $K = \langle x, t \rangle$ is non-abelian, $t \notin K'$ and
$K / K' = \langle \bar{t} \rangle \cong C_2$. Every element of $K$ is $u$ or $ut$ with $u \in K'$, and the
commutators have the form $[u, t] = u^{-1}(tut)$ or $[ut, vt] = [u, t]^{-1}[v, t]$; since $t^2 = e$ and $K'$
is abelian, $t [u, t] t = [u, t]^{-1}$, so $t$ acts by inversion on all of $K'$. In particular $txt = x^{-1}$,
hence $K = \langle x \rangle \rtimes \langle t \rangle \cong D_d$ ($d = \mathrm{ord}(x) \ge 3$ or
$d = \infty$) and $\mathrm{Cay}(K, S') \cong P_d$:
* If $d \in \lbrace 3, 4, 5 \rbrace$, the certificates without invariance hypotheses `cert_Y_P3.json`, Theorem O2
  ($P_4 = Q_3$) and `cert_Y_P5.json` (`01_metabelian.md` §5.4–5.5) give a simple cycle of length $\le 16$.
* If $d \ge 6$ or $d = \infty$, $P_d$ contains the handcuffs $(C_4, B_4, C_4)$ of Theorem M, and Lemma I gives a
  simple cycle of length $\le 32$.

**Case 2 ($t \in K'$ and $x \notin K'$).** Let $A_0 := \langle\langle t \rangle\rangle_K \subseteq K'$. Since
$K / A_0 = \langle \bar{x} \rangle$ is cyclic (abelian), $K' \subseteq A_0$, so **$K' = A_0$** is a cyclic
$\mathbb{F}_2[X^{\pm 1}]$-module generated by $t$ (where $X \cdot u := xux^{-1}$). Let
$d := \mathrm{ord}_{K/A_0}(\bar{x}) \in \lbrace 2, 3, \dots, \infty \rbrace$ (if $d = 1$, $K = A_0$ would be
abelian). Moreover $(X + 1) \cdot t \neq 0$, because $xtx^{-1} = t$ would make $K$ abelian.

* **Subcase 2a ($d \ge 7$ or $d = \infty$, by hand, bound $\le 64$).** Consider the universal group
  $U := \mathbb{F}_2[X^{\pm 1}] \rtimes \mathbb{Z}$ with $x = (0, 1)$, $t = (1, 0)$ and product
  $(p, k)(q, l) = (p + X^k q, k + l)$. In $U$, the words
  $$C_1 = \texttt{XtxtXtxt}\; (\ell_1 = 8), \qquad B = \texttt{xxtXtxxx}\; (b = 8), \qquad C_2 = \texttt{xtXtxtXt}\; (\ell_2 = 8)$$
  (where $C_1$ starts at $(0, 0)$, $B$ goes from $(0, 0)$ to $(X + X^2, 4)$ and $C_2$ starts at
  $(X + X^2, 4)$) close in $U$, and their $23$ vertices are distributed over the $7$ consecutive levels
  $k \in \lbrace -1, 0, 1, 2, 3, 4, 5 \rbrace$ as follows:

  | Level $k$ | Positions $p \in \mathbb{F}_2[X^{\pm 1}]$ |
  |---:|---|
  | $-1$ | $0,\; X^{-1},\; 1 + X^{-1},\; 1$ ($C_1$) |
  | $0$ | $0$ ($C_1$ and start of $B$), $X^{-1},\; 1 + X^{-1},\; 1$ ($C_1$) |
  | $1$ | $0,\; X^2,\; X + X^2$ ($B$) |
  | $2$ | $0,\; X^2,\; X + X^2$ ($B$) |
  | $3$ | $X + X^2$ ($B$) |
  | $4$ | $X + X^2$ (end of $B$ and start of $C_2$), $X + X^2 + X^5,\; X + X^2 + X^4 + X^5,\; X + X^2 + X^4$ ($C_2$) |
  | $5$ | $X + X^2,\; X + X^2 + X^5,\; X + X^2 + X^4 + X^5,\; X + X^2 + X^4$ ($C_2$) |

  Since the width is $7 \le d$, two vertices of the handcuffs project to the same coset of $K / A_0$ **if and
  only if** they have the same $k$ in $U$ (whether or not the extension $K$ splits). The table shows directly
  that the difference in $A_0$ between any two vertices with the same $k$ has the form $X^j \cdot 1$ or
  $X^j \cdot (1 + X)$ ($j \in \mathbb{Z}$). Since $X$ is an automorphism of $A_0$, none of these differences
  can vanish ($1 = 0$ would give $t = e$; $1 + X = 0$ would give $xtx^{-1} = t$). Hence $(C_1, B, C_2)$ are
  simple handcuffs $(C_8, B_8, C_8)$ in $\mathrm{Cay}(K, S')$, and **Lemma I with $k = 3$ and $m = 1$**
  (or Lemma I′ with $\ell_1 = \ell_2 = b = 8$) gives a simple cycle of length **$\le 64$** in
  $\mathrm{Cay}(G_1, S')$.

* **Subcase 2b ($d \in \lbrace 2, 3, 4, 5, 6 \rbrace$).** Here $x^d \in A_0$ acts trivially on $A_0$, so
  $A_0 \cong \mathbb{F}_2[X] / (f(X))$ for some divisor $f(X) \mid (X^d + 1)$ with $\deg f \ge 1$ and
  $f(X) \neq X + 1$. Since $K = A_0 \langle x \rangle$, we have $K' = [A_0, x] = (X + 1) A_0$. The hypothesis
  $t \in K'$ is equivalent to $1 \in (X + 1) \mathbb{F}_2[X] / (f)$, that is, $\gcd(X + 1, f) = 1$, or
  **$f(1) = 1$**.
  * But $f(1) = 1$ implies that multiplication by $(X + 1)$ is **bijective** on $A_0$, so the fixed subspace is
    $A_0^X = \ker(X + 1) = \lbrace 0 \rbrace$. Since $b_0 := x^d \in A_0$ satisfies $x b_0 x^{-1} = b_0$, necessarily
    **$b_0 = 0$**: every extension in this subcase **splits** ($K = (\mathbb{F}_2[X]/(f)) \rtimes C_d$).
  * Factoring $X^d + 1$ in $\mathbb{F}_2[X]$ for $2 \le d \le 6$, the only non-trivial divisors with
    $f(1) = 1$ give exactly **4 groups**:
    * $d = 2, 4$: $X^2 + 1 = (X+1)^2$, $X^4 + 1 = (X+1)^4$ $\implies$ none;
    * $d = 5$, $f = X^4 + X^3 + X^2 + X + 1$ ($|K| = 80$): it contains handcuffs $(C_8, B_8, C_8)$ ($\le 64$);
    * $d = 6$, $f = X^2 + X + 1$ ($|K| = 24$, $A_4 \times C_2$) and $f = (X^2 + X + 1)^2$ ($|K| = 96$): both
      contain handcuffs $(C_8, B_8, C_8)$ ($\le 64$);
    * $d = 3$, $f = X^2 + X + 1$ ($|K| = 12$, **$K \cong A_4$**, $\beta = 7$): the only residue, closed by the
      $K$-invariant Level 2 certificate `data/cert_dl3_IT_A4_A1.json` (**8 nodes, length $\le 32$**; §4). ∎

*(Checked independently with `tools/check_d_it_a1_it.py` and `tools/audit_dl3_it.py`.)*

---

## 4. Two-level architecture and window without wrap-around

What remains is the generic case: $K = \langle S' \rangle$ is non-abelian metabelian, $|S'| = 3$ and
$S' \cap K' = \emptyset$. Let $A := K'$ (abelian and non-trivial) and $Q := K / K'$ (abelian, generated by the
images $\tilde{S}'$ of $S'$). By Proposition 3.1 of `01_metabelian.md`, we have a tower of two regular abelian
coverings:
$$\mathrm{Cay}(G_1, S') \xrightarrow{\; N \;} \mathrm{Cay}(K, S') \xrightarrow{\; A \;} Y := \mathrm{Cay}(Q, \tilde{S}'),$$
where $\mathrm{Cay}(G_1, S')$ and $\mathrm{Cay}(K, S')$ are simple $3$-regular graphs and $Y$ is a
labelled $3$-regular multigraph without loops.

### 4.1 Level 1 ($Q$-invariant, over a finite $Y$)

Having fixed a spanning tree $T$ of $Y$, the covering $\mathrm{Cay}(K, S') \to Y$ is determined by the
lattice $L_1 := \ker(\phi_1: H_1(Y; \mathbb{Z}) \to A) \subseteq \mathbb{Z}^{\beta(Y)}$ (Proposition 3.2 of
`01_metabelian.md`).

1. **$Q$-invariance.** Left multiplication by each $s \in S'$ in $K$ covers the translation
   $\bar{g} \mapsto \tilde{s}\bar{g}$ of $Y$ (preserving the label of each directed step; on parallel edges
   between two vertices, it permutes them according to the label). Conjugating the monodromy in $A$, it
   induces a linear automorphism $M_s \in \mathrm{GL}(\beta(Y), \mathbb{Z})$ that preserves $L_1$:
   $M_s(L_1) = L_1$.
2. **Valid prunings.**
   * *Simplicity ($F_{\mathrm{simple}}$):* no difference of parallel edges (a digon $s t^{-1}$ with $s \neq t$
     having the same endpoint in $Q$) lies in $L_1$, because $|S'| = 3$ in $K$.
   * *Non-commutativity (commutators):* the set of commutator vectors
     ($\lbrace v_{[a,b]}, v_{[a,c]}, v_{[b,c]} \rbrace$ in type III; $\lbrace v_{[x,t]} \rbrace$ in type IT) cannot be entirely
     contained in $L_1$, because $K$ is non-abelian.
3. **Nodes and branching.** A Level 1 tree starts at the root $M = \lbrace 0 \rbrace$; each node stands for all the
   non-pruned $Q$-invariant lattices $L_1 \supseteq M$:
   * **Witness node:** it has **handcuffs** $(C_{\ell_1}, B_b, C_{\ell_2})$ (with $f(C_1), f(C_2) \in M$ and
     $\ell_1 + \ell_2 + 2b = 2^s$) or a **$U_3$ window** (the three $4$-cycles and two pairs of links close in
     $M$), with a finite collision set $D \subset \mathbb{Z}^{\beta(Y)} \setminus M$.
     * If $D \cap L_1 = \emptyset$, the witness lifts without collisions to an isomorphic subgraph of
       $\mathrm{Cay}(K, S')$, and Lemma I′ or Lemma U3 produces a simple $2^k$-cycle in
       $\mathrm{Cay}(G_1, S')$.
     * If some $d \in D$ lies in $L_1$, then $L_1$ contains the $Q$-closure
       $M_{\mathrm{child}} := M + \langle Q \cdot d \rangle$ (strictly larger than $M$, because $d \notin M$).
       If $M_{\mathrm{child}}$ is not pruned by $F_{\mathrm{simple}}$ or by commutators, the tree contains a
       child $M' \subseteq M_{\mathrm{child}}$ (in all our certificates, $M' = M_{\mathrm{child}}$).
     The strict inclusion $M \subsetneq M_{\mathrm{child}}$ automatically makes the directed graph
     **acyclic**.
   * **Finite leaf (full rank):** when $\mathrm{rank}(M) = \beta(Y)$, the index
     $[\mathbb{Z}^{\beta(Y)} : M]$ is finite; so **every** $L_1 \supseteq M$ (even if $G_1$ is infinite) has
     finite index and determines a finite cubic graph $X_{L_1}$ of order
     $|Q| \cdot [\mathbb{Z}^{\beta(Y)} : L_1]$ (a divisor of $|Q| \cdot [\mathbb{Z}^{\beta(Y)} : M]$). No Level 1
     tree has unresolved leaves of rank $< \beta(Y)$.

### 4.2 Resolution of finite leaves and Level 2 ($K$-invariant)

At each finite leaf $M$ of Level 1, **all** non-pruned $Q$-invariant superlattices $L_1 \supseteq M$ are
enumerated. Each one is resolved, in a certified way, by one of five mechanisms:
1. **Direct handcuffs in $X_{L_1}$:** Lemma I′ lifts them to $\mathrm{Cay}(G_1, S')$.
2. **Direct $U_3$ window in $X_{L_1}$:** Lemma U3 lifts it to a $C_4$ or a $C_{16}$ in
   $\mathrm{Cay}(G_1, S')$.
3. **$S_3$ equivalence (in $\theta_3$ of type III):** if $L_1' = P_\pi L_1$ for some permutation
   $\pi \in S_3$ of $\lbrace a, b, c \rbrace$, then $X_{L_1'}$ is the same Cayley graph with the generators relabelled by
   $\pi$ (checking that the redirection graph is acyclic and ends in an effective resolution).
4. **Certificate $\mathcal{Y}$ without invariance hypotheses ($X_{L_1} \cong K_{3,3}$ in $\theta_3$ of III):**
   `data/cert_Y_K33.json` proves that every simple abelian covering of $K_{3,3}$ contains a simple cycle of
   length $\le 32$, whatever the translation group.
5. **Level 2 ($K$-invariant over $X_{L_1}$):** the labelled graph $X_{L_1}$ is rebuilt and checked to be a
   Cayley graph (if it were not, no group $K$ would realize $L_1$; in practice every $X_{L_1}$ is a Cayley
   graph). Then the upper covering $\mathrm{Cay}(G_1, S') \to X_{L_1} = \mathrm{Cay}(K, S')$ is
   determined by $L_2 := \ker(H_1(X_{L_1}; \mathbb{Z}) \to N) \subseteq \mathbb{Z}^{\beta(X_{L_1})}$. Since left
   multiplication by each $s \in S'$ in $G_1$ covers the translation $g \mapsto sg$ of $X_{L_1}$ and conjugates
   the closed cycles inside $N$ ($w \mapsto sws^{-1}$), **$L_2$ is $K$-invariant**. A $K$-invariant word tree
   (root $\lbrace 0 \rbrace$, **without full-rank leaves**) works as in Level 1: each node
   $M \subseteq \mathbb{Z}^{\beta(X_{L_1})}$ exhibits a cyclically backtrack-free word $w$ of length $2^k$
   ($\le 32$, except `P3_ord42`, which uses $64$) closing in $M$, with its finite collision set
   $D_2(w) \subset \mathbb{Z}^{\beta(X_{L_1})} \setminus M$. If $L_2 \cap D_2(w) = \emptyset$, $w$ lifts to a
   simple $2^k$-cycle in $\mathrm{Cay}(G_1, S')$; if some $d \in L_2 \cap D_2(w)$, then $L_2$ contains the
   $K$-closure $M_{\mathrm{child}} := M + \langle K \cdot d \rangle$ (strictly larger than $M$, which ensures
   acyclicity), which appears as a child in the tree. By induction on the finite acyclic tree, every $L_2$
   yields a simple $2^k$-cycle in $\mathrm{Cay}(G_1, S')$.

### 4.3 Ladder window without wrap-around $W_{\mathrm{lad}}(9)$ (type IT)

To cover at once the infinite family of prisms $P_d$ ($d \ge 10$ and $d = \infty$) and Möbius ladders $M_d$
($d \ge 20$ even) of type IT, we extend the method of windows without wrap-around of
`02_derived_length_3_type_XX.md` §5:

* **The window.** Let $W_{\mathrm{lad}}(9)$ be the subgraph of $P_\infty$ induced on the $20$ vertices
  $[0, 9] \times \lbrace 0, 1 \rbrace$, with $28$ edges ($18$ horizontal edges $x/X$ and $10$ rungs $t$). Its first homology
  group $H_1(W_{\mathrm{lad}}(9); \mathbb{Z}) \cong \mathbb{Z}^9$ has as canonical basis the $9$ elementary
  squares $e_0, \dots, e_8$, where $e_j$ runs around the face between columns $j$ and $j + 1$ (the word
  $[x, t] = x t X t$ starting at $(j, 0)$).
* **Injective embedding (without wrap-around).**
  * In $P_d$ ($d \ge 10$ or $d = \infty$): the $10$ columns $0, \dots, 9 \pmod d$ are distinct, so
    $W_{\mathrm{lad}}(9) \hookrightarrow P_d$ is injective on vertices.
  * In $M_d$ ($d \ge 20$ even): identifying $(j, 0) \mapsto j \pmod d$ and $(j, 1) \mapsto j + d/2 \pmod d$, the
    blocks $\lbrace 0, \dots, 9 \rbrace$ and $\lbrace d/2, \dots, d/2 + 9 \rbrace$ are disjoint modulo $d$ because $d/2 \ge 10$, so
    $W_{\mathrm{lad}}(9) \hookrightarrow M_d$ is also injective on vertices.
* **Canonical one-step closure and pruning.** The restriction of the covering
  $\mathrm{Cay}(K, S') \to Y$ to the image of $W_{\mathrm{lad}}(9)$ is governed by
  $L_W := \ker(H_1(W_{\mathrm{lad}}(9); \mathbb{Z}) \to A)$. If a collision vector $d \in \mathbb{Z}^9$ (with
  minimal support in the squares $[a, b] \subseteq [0, 8]$) lies in $L_W$, then for every horizontal shift
  $s \in [-a, 8 - b]$ the translated $1$-chain $\sigma^s(d)$ stays entirely inside $W_{\mathrm{lad}}(9)$ and also
  lies in $L_W$ (by conjugation by $x^s$ in $K$; conjugation by $t$ sends $e_j \mapsto -e_j$, which is already
  in $\langle d \rangle$). Taking the **one-step closure**
  $$M_{\mathrm{child}} := M + \bigl\langle \lbrace \, \sigma^s(d) : -a \le s \le 8 - b \, \rbrace \bigr\rangle \subseteq L_W,$$
  the child is canonical and independent of the chosen Hermite normal form.
  * **Only pruning:** if $e_0 \in M$ (or any $e_j \in M$), then $[x, t] = e$ in $K$, contradicting that $K$ is
    non-abelian.
* **Witnesses.** At each non-pruned node $M$, the certificate exhibits handcuffs
  $(C_{\ell_1}, B_b, C_{\ell_2})$ contained in $W_{\mathrm{lad}}(9)$ with $\ell_1 + \ell_2 + 2b \le 128$ (lifted
  bound $\le 256$ by Lemma I′). The certificate `data/cert_dl3_IT_Wlad9.json` has **200 nodes**, is acyclic,
  has **all children exact** and **0 unresolved leaves**, closing every $P_d$ ($d \ge 10, \infty$) and every
  $M_d$ ($d \ge 20$ even) with bound **$\le 256$**.

---

## 5. Classification of quotients, inventory of certificates and reproduction

### 5.1 Exhaustive coverage of all quotients $Q = K / K'$

In the generic case (§4), $S' \cap K' = \emptyset$, so no generator projects to $0 \in Q$. As in **Theorem M**
of `01_metabelian.md` §4:

1. **Type III:** $\tilde{a}, \tilde{b}, \tilde{c}$ are non-zero elements of order $2$ in the abelian group $Q$,
   so $Q \cong C_2^r$ with $r \in \lbrace 1, 2, 3 \rbrace$. The multigraph $Y = \mathrm{Cay}(Q, \tilde{S}')$ is
   **exactly** one of **4** cases:
   * $r = 1$: $\theta_3$;
   * $r = 2$: $C_4^{(2,1)}$ (two equal images) or $K_4$ (three distinct images);
   * $r = 3$: $Q_3$.

   All four are covered by their two-level certificates (Table 1, bound $\le 128$). Together with §1.1,
   Lemma D-III (§2.1) and Corollary A1-III (§3.1), this completes the proof of **Theorem DL3-III (bound
   $\le 128$)**. ∎

2. **Type IT:** let $d := \mathrm{ord}_Q(\tilde{x}) \in \lbrace 2, 3, \dots, \infty \rbrace$ ($d = 1$ would mean
   $x \in K'$, covered by A1-IT; moreover $\tilde{t} \neq 0$ because $t \notin K'$).
   * $d = 2$: $Y = \theta_3$ (if $\tilde{x} = \tilde{t}$) or $Y = C_4^{(2,1)}$ (if $\tilde{x} \neq \tilde{t}$).
   * $d \ge 3$ (including $d = \infty$) with $\tilde{t} \notin \langle \tilde{x} \rangle$: $Y = P_d$. The $7$
     cases $P_3, \dots, P_9$ have their own two-level certificate (Table 2), and every $d \ge 10$ (including
     $d = \infty$) is covered by the window $W_{\mathrm{lad}}(9)$ (§4.3).
   * $d \ge 3$ with $\tilde{t} \in \langle \tilde{x} \rangle$: since neither $\mathbb{Z}$ nor $C_d$ with $d$ odd
     contains involutions, necessarily $d \ge 4$ is finite and even, and $Y = M_d$. The $8$ cases
     $M_4, M_6, \dots, M_{18}$ have their own two-level certificate (Table 2), and every even $d \ge 20$ is
     covered by the window $W_{\mathrm{lad}}(9)$ (§4.3).

   Together with §1.1, Lemma D-IT (§2.2) and Theorem A1-IT (§3.2, which also uses the certificate of $A_4$),
   this completes the proof of **Theorem DL3-IT (bound $\le 256$)**, and with Theorem DL3-XX
   (`02_derived_length_3_type_XX.md`) the **Main theorem (DL3)** is proved. ∎

### 5.2 Inventory of the 23 cubic certificates (in `data/`)

**Table 1 — DL3-III (4 certificates needed; 1 731 Level 1 nodes, 30 distinct Level 2 trees, 669.0 KB):**

| Base $Y$ | $\|V\|, \beta$ | L1 nodes | Finite leaves | Distinct superlattices (resolution) | Max. bound | JSON file |
|---|---:|---:|---:|---|---:|---|
| $\theta_3$ | 2, 2 | 839 | 784 | 894 (`630` $S_3$, `1` $K_{3,3}$, `233` handc., `15` $U_3$, `15` L2) | $\le 128$ | `cert_dl3_III_theta3.json` |
| $C_4^{(2,1)}$ | 4, 3 | 518 | 22 | 37 (`16` handc., `8` $U_3$, `13` L2) | $\le 128$ | `cert_dl3_III_C421.json` |
| $K_4$ | 4, 3 | 66 | 2 | 5 (`1` handc., `3` $U_3$, `1` L2) | $\le 128$ | `cert_dl3_III_K4.json` |
| $Q_3$ | 8, 5 | 308 | 7 | 12 (`7` handc., `4` $U_3$, `1` L2) | $\le 128$ | `cert_dl3_III_Q3.json` |

*(Note: `data/cert_dl3_III_X16_A1.json`, 4 nodes, bound $\le 32$, stays in the repository and passes both
verifiers, but is no longer needed thanks to Lemma A1-III of §3.1 — in fact its group $X_{16}$ has $|K'| = 2$
with $a, b, c \notin K'$, so it already falls under $Q_3$.)*

**Table 2 — DL3-IT (19 certificates; 3 569 nodes in total, 22 distinct Level 2 trees, 3 893.7 KB):**

| Base / Window | $\|V\|, \beta$ | Nodes | Finite leaves | Distinct superlattices (resolution) | Max. bound | JSON file |
|---|---:|---:|---:|---|---:|---|
| $A_4$ (A1-IT) | 12, 7 | 8 | — | 1 $K$-invariant Level 2 tree ($\le 32$) | $\le 32$ | `cert_dl3_IT_A4_A1.json` |
| $\theta_3$ | 2, 2 | 44 | 7 | 10 (`3` handc., `2` $U_3$, `5` L2) | $\le 128$ | `cert_dl3_IT_theta3.json` |
| $C_4^{(2,1)}$ | 4, 3 | 157 | 7 | 12 (`5` handc., `2` $U_3$, `5` L2) | $\le 128$ | `cert_dl3_IT_C421.json` |
| $M_4$ | 4, 3 | 45 | 2 | 3 (`1` handc., `1` $U_3$, `1` L2) | $\le 128$ | `cert_dl3_IT_M4.json` |
| $P_3$ | 6, 4 | 60 | 5 | 5 (`1` handc., `4` L2; `P3_ord42` $\le 64$) | $\le 128$ | `cert_dl3_IT_P3.json` |
| $M_6$ | 6, 4 | 87 | 6 | 7 (`3` handc., `4` L2) | $\le 256$ | `cert_dl3_IT_M6.json` |
| $P_4$ | 8, 5 | 89 | 3 | 4 (`2` handc., `1` $U_3$, `1` L2) | $\le 128$ | `cert_dl3_IT_P4.json` |
| $M_8$ | 8, 5 | 19 | 0 | 0 | $\le 128$ | `cert_dl3_IT_M8.json` |
| $P_5$ | 10, 6 | 33 | 0 | 0 | $\le 128$ | `cert_dl3_IT_P5.json` |
| $M_{10}$ | 10, 6 | 16 | 1 | 1 (`1` handc.) | $\le 128$ | `cert_dl3_IT_M10.json` |
| $M_{12}$ | 12, 7 | 289 | 0 | 0 | $\le 256$ | `cert_dl3_IT_M12.json` |
| $M_{14}$ | 14, 8 | 205 | 1 | 1 (`1` L2) | $\le 256$ | `cert_dl3_IT_M14.json` |
| $M_{16}$ | 16, 9 | 142 | 0 | 0 | $\le 256$ | `cert_dl3_IT_M16.json` |
| $M_{18}$ | 18, 10 | 245 | 0 | 0 | $\le 256$ | `cert_dl3_IT_M18.json` |
| $P_6$ | 12, 7 | 899 | 2 | 2 (`2` handc.) | $\le 256$ | `cert_dl3_IT_P6.json` |
| $P_7$ | 14, 8 | 236 | 0 | 0 | $\le 256$ | `cert_dl3_IT_P7.json` |
| $P_8$ | 16, 9 | 543 | 0 | 0 | $\le 256$ | `cert_dl3_IT_P8.json` |
| $P_9$ | 18, 10 | 252 | 0 | 0 | $\le 256$ | `cert_dl3_IT_P9.json` |
| $W_{\mathrm{lad}}(9)$ | 20, 9 | 200 | — | window without wrap-around ($P_{\ge 10, \infty}, M_{\ge 20}$) | $\le 256$ | `cert_dl3_IT_Wlad9.json` |

### 5.3 Independent double verification, actual groups and reproduction

* **Independent verifiers of the 23 certificates:**
  * **Two-level verifier** (`tools/verify_two_level.py`, written from scratch, sharing no code with the
    certificate generator): it rebuilds $Y = \mathrm{Cay}(Q)$, a basis of $H_1$, the matrices of $Q$, the
    prunings, the collisions and the children by $Q$-closure; it enumerates on its own all $Q$-invariant
    superlattices of each finite leaf, checks the $S_3$ matrices, rebuilds $X_L$ checking that it is a Cayley
    graph, computes the $K$-action and checks the Level 2 trees, as well as $W_{\mathrm{lad}}(9)$ (exact
    children and acyclicity). Result: **1 731/1 731** nodes in DL3-III (plus the 4 of $X_{16}$) and
    **3 569/3 569** nodes in DL3-IT, **0 gaps**.
  * **Exact SymPy verifiers** (`tools/verify_two_level_sympy_iii.py` and `tools/verify_two_level_sympy_it.py`):
    they check every Hermite normal form exactly with `sympy.matrices.normalforms.hermite_normal_form`,
    $Q/K$-invariance, witnesses, the enumeration of superlattices and Level 2. Result: **23/23** certificates
    OK (plus $X_{16}$), **0 failures**.
* **Navigation in actual groups (multiplying directly in $G_1$):** with `python tools/navigate_two_level_iii.py 64`
  and `python tools/navigate_two_level_it.py` (both need GAP), using $K$ from SmallGroups ($|K| \le 64$) and
  $G_1 \le \mathbb{F}_p[K] \rtimes K$ ($p \in \lbrace 2, 3, 5 \rbrace$): **843 navigations** in DL3-III (the 4 quotients,
  $S_3$ equivalences, $K_{3,3}$ and Level 2) and **666 navigations** in DL3-IT (including 18 through
  $W_{\mathrm{lad}}(9)$ in $P_{16}$): **1 509/1 509 OK, 0 failures**.
* **Commands to reproduce:**
  * `python verify_all.py` (**14/14 blocks OK, ~70–90 s**): it includes the 7 metabelian blocks, the 3 blocks of
    Lemma S′ (type XX) and 4 blocks for the cubic case (`tools/audit_dl3_iii.py` parts A and C, the 5 DL3-III
    certificates, `tools/audit_dl3_it.py` parts A and B, and the 9 small bases + $A_4$ + $W_{\mathrm{lad}}(9)$ of
    DL3-IT).
  * `python verify_all.py --complete`: adds the 8 intermediate ladders (`M12..M18` and `P6..P9`, ~6 min), the GAP
    groups (`tools/audit_dl3_iii.py` part B, `tools/audit_dl3_it.py` part C) and the residuals of type XX.
  * Exact SymPy verifiers: `python tools/verify_two_level_sympy_iii.py` (~22–24 s) and
    `python tools/verify_two_level_sympy_it.py` (~3 min for the 19 certificates).

---

## 6. Bounds (64, 128, 256), lower bounds (R7) and remarks

### 6.1 Summary of bounds and proved lower bounds

| Type of $S'$ | Proved upper bound | Proved lower bound | Range of the optimal bound |
|---|---:|---:|---|
| **XX** (incl. odd order and torsion-free) | **64** (`02_derived_length_3_type_XX.md`) | **64** (R7) | **64 (optimal)** |
| **III** (three involutions) | **128** (Theorem DL3-III) | **64** (R7 on $Q_3$) | **$\lbrace 64, 128 \rbrace$** |
| **IT** (one inverse pair + an involution) | **256** (Theorem DL3-IT) | **64** (R7 on $Q_3 = P_4$) | **$\lbrace 64, 128, 256 \rbrace$** |

**Lower bound $\ge 64$ in types III and IT (Theorem R7 applied to $Q_3$).**
The cube $Q_3$ is a simple $3$-regular graph of girth $g = 4$ without $K_{2,3}$ (two vertices at distance $2$
differ in exactly two coordinates and have only two common neighbours), which is realized both:
* **as type III:** $Q_3 = \mathrm{Cay}(C_2^3, \lbrace e_1, e_2, e_3 \rbrace)$, a quotient of the free product
  $\Gamma_{\mathrm{III}} := C_2 * C_2 * C_2 = \langle a, b, c \mid a^2 = b^2 = c^2 = 1 \rangle$;
* **as type IT:** $Q_3 = P_4 = \mathrm{Cay}(C_4 \times C_2, \lbrace (\pm 1, 0), (0, 1) \rbrace)$, a quotient of
  $\Gamma_{\mathrm{IT}} := \mathbb{Z} * C_2 = \langle x, t \mid t^2 = 1 \rangle$.

In both cases every torsion element of the free product $\Gamma$ is conjugate to a generator of order $2$
($a, b, c$ in $\Gamma_{\mathrm{III}}$; $t$ in $\Gamma_{\mathrm{IT}}$), whose image in $C_2^3$ or $C_4 \times C_2$
is non-trivial. Hence the kernel $R := \ker(\Gamma \twoheadrightarrow Q)$ is **torsion-free**, and by the Kurosh
subgroup theorem (or Bass–Serre theory) it is a free group of rank $\beta(Q_3) = 5$, isomorphic to $\pi_1(Q_3)$.
For $p = 0$ or any integer $p \ge 3$, define in two steps:
$$R_K := R' R^p, \qquad K := \Gamma / R_K, \qquad G := \Gamma / (R_K' R_K^p).$$
Then $K$ is metabelian ($K'' = 1$), $G$ has derived length $\le 3$ ($G''' = 1$), and the generators keep type
III ($a^2 = b^2 = c^2 = 1$) or IT ($t^2 = 1$, $\mathrm{ord}(x) \ge 4$). Since
$R / R_K \cong H_1(Q_3; \mathbb{Z}/p\mathbb{Z})$ and
$R_K / R_K' R_K^p \cong H_1(\mathrm{Cay}(K); \mathbb{Z}/p\mathbb{Z})$, the **girth lemma for abelian
coverings** (`02_derived_length_3_type_XX.md` §7, R7) applied twice gives:
* For $p = 3$ (**finite** groups of order $|K| = 8 \cdot 3^5 = 1\,944$, $\beta(K) = 973$,
  $|G| = 8 \cdot 3^{978}$): $\mathrm{girth}(\mathrm{Cay}(K)) \ge 3 \cdot 4 = 12$ and
  $\mathrm{girth}(\mathrm{Cay}(G)) \ge 3 \cdot 12 = \mathbf{36 > 32}$.
* For $p = 0$ (**infinite** groups; in particular $(C_2 * C_2 * C_2) / (C_2 * C_2 * C_2)'''$ in type III) or
  $p \ge 5$ (finite): since $Q_3$ has no $K_{2,3}$, $\mathrm{girth}(\mathrm{Cay}(K)) \ge 14$ and
  $\mathrm{girth}(\mathrm{Cay}(G)) \ge 3 \cdot 14 = \mathbf{42 > 32}$.

Consequently none of these groups has cycles of length $4, 8, 16$ or $32$: the optimal bound in III and in IT is
at least **$64$**.

### 6.2 Remarks and open problems

* **Why does the two-level method reach $256$ in IT?** With handcuffs $(C_\ell, B_\ell, C_\ell)$ whose cycles
  and bridge have length $\ell$, Lemma I′ produces a lifted cycle of length
  $2(\ell + \ell + 2\ell) = \mathbf{8\ell}$. In the extremal group $\Gamma_5$ (R5, order $3\,750$, of type IT
  over $M_6 = K_{3,3}$) the shortest $2^k$-cycle has length $\ell = 32$ (and a computational observation, not
  audited and not used in the proof, suggests the same for the universal abelian covering
  $\widetilde{P_\infty}^{\mathrm{ab}}$), so handcuffs $(C_{32}, B_{32}, C_{32})$ in $K$ lift to the bound
  $8 \cdot 32 = 256$ in $G_1$. This explains why $256$ appears in the method, but it is **not** a lower bound
  $> 64$ (in fact $\mathrm{girth}(\Gamma_5) = 12$ — by a theta $\Theta(2,2,2)$ of $K_{3,3}$ and the girth
  lemma —, so R7 only guarantees $\mathrm{girth}(\widetilde{\Gamma_5}^{\mathrm{ab}}) \ge 36$, which is
  compatible with a $C_{64}$).
* **Caveats.** This document has not been peer reviewed, and it depends in part on finite certificates checked
  by computer (with two independent verifiers).
* **Open problems:**
  1. Determine the exact optimal bounds for the cubic types of DL3 ($\lbrace 64, 128 \rbrace$ in III and $\lbrace 64, 128, 256 \rbrace$ in
     IT).
  2. Solvable groups of **derived length $\ge 4$** (by the corollary of R7, any bound must grow at least
     exponentially with the derived length: $\mathrm{girth}(F_2 / F_2^{(d)}) \ge 14 \cdot 3^{d-2}$).
  3. **Non-solvable** groups (for example $A_5$, $\mathrm{PSL}(2, q)$ or finite simple groups). For infinite
     non-solvable groups the statement is false: $\mathrm{Cay}(F_2, \lbrace x^{\pm 1}, y^{\pm 1} \rbrace)$ is a tree.
