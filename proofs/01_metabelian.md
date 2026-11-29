# Every Cayley graph of a metabelian group contains a cycle whose length is a power of 2

**Andy Casafranca** · November 2026 · version 1.0 (not peer reviewed)

**Reproduce the computational part:** `python verify_all.py` (about 30 s for the blocks of this document; it
uses two independently written verifiers).

---

## Summary

The **Erdős–Gyárfás conjecture** (1995; Erdős Problem #64) states that every graph of minimum degree ≥ 3
contains a cycle whose length is a power of 2. It is still open. For Cayley graphs it was known in these
cases:
* groups of odd order and nilpotent groups (Burkhart, arXiv 2611.05060, 2026);
* dihedral, generalized quaternion, semidihedral groups and groups of order p³ (Ghaffari–Mostaghim, 2018);
* orders 2p² and 4p (Ghasemi–Varmazyar, 2021).

Here we prove:

> **Main theorem.** Let H be a **metabelian** group (H′ abelian), finite or infinite, and let
> S ⊆ H∖{e} be symmetric with |S| ≥ 3. Then Cay(H, S) contains a cycle of length **4, 8, 16 or 32**.

Moreover:
* the bound 32 is **optimal**: there is a metabelian group of order 3750 whose cubic Cayley graph has no
  cycles of length 4, 8 or 16 (§7);
* the bound **≤ 16** holds if S contains three involutions, or two pairs {x, x⁻¹} of non-involutions (in
  particular for **every metabelian group of odd order or without torsion**), and for every **generalized
  dihedral** group.

The proof **does not depend on external results** apart from the standard theory of regular coverings
(Gross–Tucker). It combines elementary lemmas, a classification theorem for the small quotients (11
multigraphs) and their elimination. For C₄^{(2,1)} and Q₃ there is a proof by hand. The other 9 are closed by
finite arguments checked by computer: **tree certificates**, each one checked by **two independently written
verifiers**.

---

## 1. Notation

* **Cayley graph.** Cay(H, S) has vertex set H and edges {g, gs} with s ∈ S, where S = S⁻¹ and e ∉ S.
  It is simple and |S|-regular, and the left translations g ↦ hg are automorphisms.
* **Words.** A word (s₁, …, s_L) with s_i ∈ S describes the walk e, s₁, s₁s₂, …. It is a
  **cycle** (simple, of length L ≥ 3) if s₁⋯s_L = e and the prefixes e, s₁, …, s₁⋯s_{L−1} are distinct.
  "2^k-cycle" means a cycle of length 2^k with k ≥ 2.
* **Types.** A symmetric S′ ⊆ S is of
  * type **III** if S′ = {a, b, c} consists of three involutions;
  * type **IT** if S′ = {x, x⁻¹, t}, with ord(x) ≥ 3 (possibly ∞) and t an involution;
  * type **XX** if S′ = {x, x⁻¹, y, y⁻¹}, with ord(x), ord(y) ≥ 3 (possibly ∞) and y ∉ {x, x⁻¹}.
* **Multigraphs.** They have no loops, but may have parallel edges.
* **Coverings.** A regular covering Γ → Y with (abelian) group A is described, after fixing a spanning tree
  T of Y, by voltages in A: the edges of T carry voltage 0 and each cotree edge carries an element of A
  (Gross–Tucker).
* **Betti number.** For finite connected Y, β(Y) = |E| − |V| + 1.

---

## 2. Elementary lemmas

**Lemma A (easy cycles).** Let s, t ∈ S.
* (A1) If ord(s) = m ≥ 3 is finite, (s, …, s) (m times) is a cycle of length m.
* (A2) If t ∉ {s, s⁻¹} and st = ts, then (s, t, s⁻¹, t⁻¹) is a C4.
* (A3) If t ∉ {s, s⁻¹}, st ≠ ts and ord(st) = m is finite, then m ≥ 2 (because t ≠ s⁻¹) and (s, t)^m is
  a cycle of length 2m.

*Proof.*
* (A1): the powers s^i with 0 ≤ i < m are distinct.
* (A2): the vertices e, s, st and t are distinct because s, t ≠ e, t ≠ s and t ≠ s⁻¹.
* (A3): the prefixes are (st)^i and (st)^i s, with 0 ≤ i < m, and within each family they are distinct. If
  (st)^i s = (st)^j, then s ∈ ⟨st⟩, hence t = s⁻¹(st) ∈ ⟨st⟩, and s, t commute: contradiction. ∎

**Lemma B (reduction).** Every symmetric S with |S| ≥ 3 (and e ∉ S) contains an S′ of type III, IT or XX.
Moreover Cay(⟨S′⟩, S′) is a component of a subgraph of Cay(H, S).
*Proof.* Write S = I ⊔ N, where I is the set of involutions and N is a union of pairs {x, x⁻¹} with
x ≠ x⁻¹.
* If |I| ≥ 3, take III.
* If 1 ≤ |I| ≤ 2 and N ≠ ∅, take IT.
* If I = ∅, then N has at least two pairs, and we take XX.
* The case 1 ≤ |I| ≤ 2 with N = ∅ would give |S| ≤ 2. ∎

**Lemma D1 (commutator, type IT).** Let S′ = {x, x⁻¹, t} be of type IT and u = x⁻¹tx. Suppose that u ≠ t,
that ord(ut) = 2^r with r ≥ 1, and that x ∉ D := ⟨u, t⟩. Then (x⁻¹, t, x, t)^{2^r} is a cycle of length
2^{r+2}.
*Proof.*
1. The elements (ut)^a and (ut)^a u, with 0 ≤ a < 2^r, are distinct.
   * Within each family they are, because ord(ut) = 2^r.
   * If (ut)^a = (ut)^b u, then u ∈ ⟨ut⟩, so u commutes with ut and therefore with t. That gives
     (ut)² = e, that is, r = 1 and u ∈ {e, ut}: absurd, because u, t ≠ e.
2. This set is closed under right multiplication by u and by t (because (ut)^a t = (ut)^{a−1} u),
   so it is D.
3. The prefixes of the word are (ut)^a ∈ D, (ut)^a x⁻¹ ∈ Dx⁻¹, (ut)^a x⁻¹t = (ut)^a u x⁻¹ ∈ Dx⁻¹ and
   (ut)^a x⁻¹tx = (ut)^a u ∈ D.
4. Since x ∉ D, the cosets D and Dx⁻¹ are disjoint, and within each of them the prefixes are distinct
   by (1). ∎

**Lemma G (a generator of order ≥ 3 in an abelian normal subgroup).** Let A ⊴ H be abelian and let S be
symmetric with **|S| ≥ 3**. If there is x ∈ S ∩ A with ord(x) ≥ 3 (possibly ∞), Cay(H, S) has a C4 or a C8.
*Proof.* Since |S| ≥ 3, there is y ∈ S∖{x, x⁻¹}.
1. If y ∈ A, apply A2.
2. Otherwise let z = yxy⁻¹ ∈ A. The cosets A and Ay are disjoint because y ∉ A.
   * If z = x, apply A2.
   * If z = x⁻¹, the word (x, y, x, y⁻¹) visits e, x ∈ A and xy, xyx = y ∈ Ay. Since e ≠ x and
     xy ≠ y, it is a C4.
   * If z ∉ {x, x⁻¹}, the word (x, y, x, y⁻¹, x⁻¹, y, x⁻¹, y⁻¹) visits e, x, xz, z ∈ A and
     xy, xzy, zy, y ∈ Ay. We use that xyx = xzy, that xzx⁻¹ = z because A is abelian, and that
     zyx⁻¹ = y. The four vertices in each coset are distinct because x, z ≠ e and z ≠ x^{±1}. It is a C8. ∎

**Lemma G″ (S meets an abelian normal subgroup).** Let A ⊴ H be abelian with S ∩ A ≠ ∅ and |S| ≥ 3. Then
Cay(H, S) has a **C4 or a C8**.
*Proof.*
1. If some element of S ∩ A has order ≥ 3, apply Lemma G.
2. Otherwise let t ∈ S ∩ A be an involution and let u ∈ S∖{t}.
   * If u ∈ A or u commutes with t, apply A2.
   * Otherwise v := u⁻¹tu ∈ A is an involution different from t that commutes with t, because A is abelian.
     Hence vt has order 2. There are two cases:
     * if u² = e, then (ut)² = utu·t = vt, so ord(ut) = 4 and A3 gives a C8;
     * if ord(u) ≥ 3, then [u, t] = vt has order 2 and D = ⟨v, t⟩ ≅ C2² does not contain u, so
       Lemma D1 with r = 1 gives a C8. ∎

**Lemma H (two non-involutions in one coset).** Let A ⊴ H be abelian and let s, t ∈ S∖A with
ord(s), ord(t) ≥ 3, t ∉ {s, s⁻¹} and sA = tA. Then Cay(H, S) has a C4 or a C8.
*Proof.* Let a = s⁻¹t ∈ A∖{e} and b = sas⁻¹ ∈ A, so that t = sa = bs.
1. If b = a, s and t commute, and A2 applies.
2. If b = a⁻¹, the word (s, t⁻¹, t⁻¹, s) visits e, s, a, s⁻¹, which are distinct (a C4).
3. Otherwise the word (s, t⁻¹, s⁻¹, t, t, s⁻¹, t⁻¹, s) visits
   v₀…v₇ = e, s, b⁻¹, b⁻¹s⁻¹, b⁻¹a, as, a, s⁻¹. We use that b⁻¹ab = a.
   * **In A:** v₀, v₂, v₄ and v₆ are distinct, because a, b ≠ e and b ≠ a^{±1}.
   * **Same side outside A:** v₁ ≠ v₅ because a ≠ e, and v₃ ≠ v₇ because b ≠ e.
   * **Crossed collisions** (they can only occur if s² ∈ A):
     * v₁ = v₇ gives s = s⁻¹;
     * v₁ = v₃ gives sas = e, that is, t = s⁻¹;
     * v₅ = v₇ gives sas = e again;
     * v₅ = v₃ gives bas² = e, hence t² = sasa = bs²a = bas² = e.

     All of them contradict the hypotheses, so it is a C8. ∎

---

## 3. Abelian coverings

**Proposition 3.1 (quotient by an abelian normal subgroup).** Let S′ be symmetric, H₁ := ⟨S′⟩ and A ⊴ H₁ a
subgroup that is **normal in H₁** and abelian, with S′ ∩ A = ∅. Let Γ = Cay(H₁, S′) and let Y be the
multigraph of orbits of the left action of A. Then:
* the vertices of Y are the cosets gA = Ag;
* at each vertex of Y there is **one edge for each element of S′**, so Y = Cay(H₁/A, S̄′) with S̄′ taken
  as a **multiset**. For example, if x² ∈ A with x ≠ x⁻¹, there are two parallel edges between gA and gxA;
* Γ → Y is a regular covering with group A, where Γ is simple and Y has no loops.

*Proof.*
1. Left translation by a ∈ A commutes with the right edges g ↦ gs.
2. The action is free on vertices.
3. It is free on edges and has no inversions: if a{g, gs} = {g, gs} with a ≠ e, then ag = gs, so
   s = g⁻¹ag ∈ A, which contradicts S′ ∩ A = ∅.
4. **Multiplicity.** If the edges {g, gs₁} and {ag, ags₂} (with s₁ ≠ s₂, from the same coset gA)
   were in the same orbit, then either ag = g, that is a = e and s₁ = s₂, or ag = gs₁ and
   ags₂ = g. In the second case s₁ = g⁻¹ag ∈ A: impossible.
5. An edge with gs ∈ Ag would force s ∈ A, so there are no loops. ∎

**Proposition 3.2 (lattice model).** Let Y be finite and connected. Fix a spanning tree T and number the β
cotree edges. Each edge traversed in one direction has a vector h(e) ∈ Z^β: 0 on T and ±e_i on cotree edge
i. For a walk W, h(W) is the sum of those vectors.
* Each component of a regular abelian covering Γ → Y is determined by a subgroup L ⊆ Z^β: the kernel of the
  voltage map Z^β → A.
* Γ is simple if and only if L contains no difference h(e) − h(e′) of parallel edges. This finite set is
  called **F**.
* **Word criterion.** Let W = (W₀, …, W_ℓ = W₀) be a closed walk in Y, cyclically without backtracking, of
  length ℓ ≥ 3. Its lift is a simple cycle of length ℓ in Γ if and only if:
  * f(W) := h(W) ∈ L, and
  * D(W) ∩ L = ∅, where **D(W) = {h(W[i..j]) : 0 ≤ i < j < ℓ and W_i = W_j}**.

*Proof.* The lifted walk closes if and only if its voltage is 0. Two of its first ℓ vertices lie over the same
base vertex exactly when W_i = W_j, and they coincide if and only if the subwalk between them has voltage 0.
In a simple graph, a closed walk of length ℓ ≥ 3 with ℓ distinct vertices is a simple cycle. ∎

**Lemma E (theta).** Let Γ be simple and let Θ ⊆ Y be a theta: internally disjoint paths P, Q, R between
v ≠ w, of lengths p, q, r ≥ 1. Let π, κ, ρ be their voltages. Then:
* either one of PQ⁻¹, PR⁻¹, QR⁻¹ has voltage 0 and lifts to a cycle of its length;
* or π, κ, ρ are pairwise distinct and W = P Q⁻¹ R P⁻¹ Q R⁻¹ lifts to a **cycle of length 2(p+q+r)**.

*Proof.* Starting from (v, 0), W visits the fibers as follows:
* over v: 0, π−κ and ρ−κ;
* over w: π, π−κ+ρ and ρ.

These points are distinct if and only if π, κ, ρ are. P is lifted from 0 and from ρ−κ; Q from π−κ and from
ρ−κ; R from π−κ and from 0. In each pair the starting points are distinct, so the two lifts of each path are
disjoint (A acts freely). ∎

**Lemma I (handcuffs).** Let m ≥ 0 and k ≥ 2, and let C₁ and C₂ be simple cycles of length 2^k in Y. If
m ≥ 1, they are disjoint and joined by a simple path B, internally disjoint from C₁ ∪ C₂, of length
(2^m − 1)·2^k. If m = 0, they share exactly one vertex (a figure-eight). Then Γ has a cycle of length
**2^k, 2^{k+m+1} or 2^{k+m+2}**.
*Proof.* Normalize vol(B) = 0 and let α = vol(C₁) and γ = vol(C₂).
1. If α = 0 or γ = 0, that cycle lifts.
2. If α = ±γ (≠ 0), use C₁ B C₂^{∓1} B⁻¹, of length 2^{k+m+1}. The fibers at the endpoints are {0, α}.
3. Otherwise use the commutator C₁ B C₂ B⁻¹ C₁⁻¹ B C₂⁻¹ B⁻¹, of length 2^{k+m+2}. The fibers at the
   endpoints are {0, α, α+γ, γ}, all distinct. C₁ is lifted from 0 and from γ; C₂ from α and from 0; B from
   0, α, α+γ and γ. ∎

**Lemma L1 (handcuffs of 2-cycles).** Same statement with k = 1. Here the C_i are pairs of parallel edges
between v_i and w_i; if m = 0 we require w₁ ≠ w₂; the bridge has length (2^m − 1)·2. Since Γ is simple,
α, γ ≠ 0. We get a cycle of length **2^{m+2} or 2^{m+3}**, with the same proof as Lemma I.

**Lemma L2.** Let M4^dbl be the 4-cycle 0–1–2–3 plus double edges P, Q (from 0 to 2) and P₂, Q₂ (from 1 to 3).
Every simple abelian covering of M4^dbl has a **C4 or a C8**.
*Proof.* Normalize the tree 0–1–2–3 to voltage 0. Let π, κ be the voltages of P and Q; since Γ is simple,
π ≠ κ.
1. If π, κ ≠ 0, then π, κ and 0 (the voltage of 0–1–2) are pairwise distinct, and Lemma E on the theta
   (P, Q, 0–1–2) gives a **C8**.
2. Otherwise there is an edge e₀₂ ∈ {P, Q} of voltage 0. The same argument with the theta (P₂, Q₂, 1–2–3)
   gives a C8 or an edge e₁₃ of voltage 0.
3. If e₀₂ and e₁₃ exist, the 4-cycle 0 →e₀₂→ 2 → 3 →e₁₃⁻¹→ 1 → 0 has voltage 0 and lifts to a
   **C4**. ∎

---

## 4. Theorem M: classification of the quotients

**Theorem M.** Let H₁ = ⟨S′⟩ be metabelian, with S′ of type III, IT or XX, and let A = H₁′. Suppose that
none of A2 (H₁ abelian), G″ (S′ ∩ A ≠ ∅), H, I, L1 or L2 applies. Then Y = Cay(H₁/A, S̄′) is one of the
**11** multigraphs of

𝒴 = {θ₃, C₄^{(2,1)}, K₄, P₃, K_{3,3}, Q₃, M₈, P₅, M₁₀, K₅, K_{2,2,2}},

where θ₃ is two vertices with three edges, C₄^{(2,1)} is the 4-cycle with two opposite edges doubled,
P_d = C_d □ K₂ is the prism with vertices (j, s) (j ∈ Z_d, s ∈ {0,1}) and M_d is the Möbius ladder (the
cycle C_d with chords j — j + d/2).

*Proof.* Since G″ does not apply, S′ ∩ A = ∅, so 0 ∉ S̄′ and Proposition 3.1 applies. H̄ = H₁/A is
abelian and written additively.
1. **III.** ā, b̄, c̄ have order 2, so H̄ ≅ C₂^r with **r ∈ {1, 2, 3}**:
   * r = 1 gives θ₃;
   * r = 2 with two equal images gives C₄^{(2,1)}; with three distinct images, K₄;
   * r = 3 gives Q₃.
2. **IT.** Let d = ord(x̄) ∈ {2, 3, …, ∞}.
   * d = 2: θ₃ if x̄ = t̄, and C₄^{(2,1)} otherwise.
   * d ≥ 3 with t̄ ∉ ⟨x̄⟩: Y = P_d. For d ≥ 6, including d = ∞, there are handcuffs (C4, B4, C4):
     * C₁ = (0,0)–(1,0)–(1,1)–(0,1);
     * C₂ = (4,0)–(5,0)–(5,1)–(4,1);
     * **B = (1,0)–(2,0)–(2,1)–(3,1)–(4,1)**, of length 4.

     Lemma I with k = 2 and m = 1 gives a cycle of length 4, 16 or 32. What remains is P₃, P₄ = Q₃ and P₅.
   * d ≥ 3 with t̄ ∈ ⟨x̄⟩: then d is even and finite (Z has no involutions), and Y = M_d. For d ≥ 12 the
     same handcuffs exist, with (j,1) := j + d/2. What remains is M₄ = K₄, M₆ = K_{3,3}, M₈ and M₁₀.
3. **XX.** Since H does not apply, x̄ ≠ ±ȳ. Let d_x = ord(x̄) and d_y = ord(ȳ).
   * d_x = d_y = 2: the 2-cycles {0, x̄} and {0, ȳ} meet only at 0, so L1 with m = 0 applies.
   * d_x = 2 and d_y ≥ 3: it is a prism or a Möbius ladder with double rungs. The double rungs at columns 0
     and 2, joined by 0–1–2, give L1 with m = 1, except for M4^dbl, which falls under L2.
   * d_x, d_y ≥ 3: Y is 4-regular and simple. Consider two figure-eights of C4 at 0:
     * F₊ = {0, −x̄, −x̄−ȳ, −ȳ} ∪ {0, ȳ, x̄+ȳ, x̄};
     * F₋ = {0, x̄, x̄−ȳ, −ȳ} ∪ {0, ȳ, −x̄+ȳ, −x̄}.

     F₊ fails only if one of ȳ = −2x̄, x̄ = −2ȳ or 2(x̄+ȳ) = 0 holds. F₋ fails only if one of ȳ = 2x̄,
     x̄ = 2ȳ or 2(x̄−ȳ) = 0 holds. The **9 pairs**:
     * (ȳ = −2x̄, ȳ = 2x̄) gives 2ȳ = 0, and (x̄ = −2ȳ, x̄ = 2ȳ) gives 2x̄ = 0: both are impossible;
     * (ȳ = −2x̄, x̄ = 2ȳ) and (x̄ = −2ȳ, ȳ = 2x̄) give 5x̄ = 0, H̄ = C₅ and Y = **K₅**;
     * the four mixed pairs, of the form (ȳ = ±2x̄, 2(x̄∓ȳ) = 0) or (x̄ = ±2ȳ, 2(x̄∓ȳ) = 0), give
       6x̄ = 0 (or 6ȳ = 0). Since d = 3 would force x̄ = ±ȳ, H̄ = C₆ and Y = **K_{2,2,2}**;
     * (2(x̄+ȳ) = 0, 2(x̄−ȳ) = 0): H̄ is a quotient of Z²/⟨(2,2),(2,−2)⟩ ≅ C₄×C₂. Since no abelian group of
       order ≤ 4 has two distinct inverse pairs of elements of order ≥ 3, H̄ = C₄×C₂ with x̄ = (1,0) and
       ȳ = (1,1). Then Y = K_{4,4}, which has the explicit figure-eight
       C₁ = (0,0)–(1,0)–(2,0)–(1,1) and C₂ = (0,0)–(3,0)–(0,1)–(3,1), so Lemma I with m = 0 applies.

     In particular, an infinite H̄ is never in 𝒴. ∎

---

## 5. Elimination of the 11 multigraphs of 𝒴

**5.1 The tree method.** By Proposition 3.2 we must show that **every** L ⊆ Z^β with L ∩ F = ∅ admits a
valid word. A **proof tree** is a **finite acyclic** directed graph whose nodes are subgroups M ⊆ Z^β
(meaning "all L ⊇ M"). Each node is of one of these kinds:
* **simplicity leaf**: M ∩ F ≠ ∅;
* **word leaf**: there is a word w with f(w) ∈ M, D(w) ∩ M = ∅ and (M + Zd) ∩ F ≠ ∅ for every d ∈ D(w);
* **branch**: there is a word w with f(w) ∈ M and D(w) ∩ M = ∅, and for each d ∈ D(w) that is not pruned, a
  child M′ ⊆ M + Zd;
* **full-rank leaf**: rank(M) = β, so [Z^β : M] < ∞. Then every L ⊇ M has finite index, even if A is
  infinite, and all of them are enumerated.

*Correctness.* Let L ⊇ M. If D(w) ∩ L = ∅, w is valid. Otherwise L ⊇ M + Zd for some d ∈ D(w), and we use
induction, which terminates because the graph is finite and acyclic. The root is M = {0}. This covers
**every** L, of finite or infinite index. ∎

With the chosen certificates, **all 11 multigraphs have trees without full-rank leaves**.

**5.2 θ₃: Theorem N.** In every simple abelian covering of θ₃, **each connected component** is a Haar graph
H(⟨u,v⟩, {0, u, v}), with 0, u, v distinct. Let B′ = Z²/L. The words (a, b, c are the centers 0, u, v) are:
* w₁ = `abababcabacabcbc` and w₂ = `ababcacbcabcbcbc`, which close identically;
* `abab` (2u = 0), `acac` (2v = 0), `bcbc` (2(u−v) = 0), and `abcb`, `acbc`, `abac`, which are the three
  arithmetic progressions v = 2u, u = 2v and u + v = 0.

Let V be the union of their vectors (17 nonzero vectors up to sign). There are three cases:
* L ∩ V = {0}: w₁ works;
* L ∩ V lies on a line: there are 17 virtual lattices Z·m·z₀ (3 excluded by simplicity and 14 allowed), and
  for each of them some word works;
* L ∩ V has rank 2: the index is ≤ 9. There are 44 simple lattices, checked one by one.

All cycles have length ≤ 16. There is also a tree certificate (`data/cert_Y_theta3.json`, 15 nodes).
**Corollary N′:** every Cay(Dih(B), S) with B abelian has a cycle of length ≤ 16, because outside B every
element is an involution and the involutions of B are central.

**5.3 C₄^{(2,1)}: Theorem O1 (proof by hand).**
*Notation.* Vertices 0, 1, 2, 3; double edges a₀, a₁ (0→1) and c₀, c₁ (2→3); single edges b (1→2) and
d (3→0). Tree {a₀, b, d}. Voltages: α = vol(a₁), β = vol(c₀), γ = vol(c₁), δ = γ − β, with α, δ ≠ 0 by
simplicity. Suppose there is no C4, C8 or C16.
1. The 4-cycles (a_i, b, c_j, d) have voltages β, γ, α+β and α+γ, so all four are ≠ 0. The walk
   (a₀a₁⁻¹)², with fibers {0, −α} over 0 and over 1, gives **2α ≠ 0**.
2. **From 2**, the walk (b⁻¹, a₀⁻¹, a₁, a₀⁻¹, a₁, b, c₀, c₁⁻¹) has voltage 2α − δ. Its fibers are {0, α}
   over 0, {0, α, 2α} over 1, {0, 2α} over 2 and {2α+β} over 3. Hence **2α ≠ δ**, and exchanging c₀ and c₁,
   **2α ≠ −δ**.
3. W₁₆⁽⁰⁾ = (a₀a₁⁻¹)² d⁻¹ (c₀⁻¹c₁) d (a₁a₀⁻¹)² d⁻¹ (c₁⁻¹c₀) d, from 0, closes identically. Its fibers are:
   * over 0: {0, −α, −2α, δ−2α, δ−α, δ};
   * over 1: {0, −α, δ−α, δ};
   * over 2: {−2α−β, −β};
   * over 3: {−2α, δ−2α, δ, 0}.

   The differences lie in {±α, ±2α, ±δ, ±(δ±α), ±(δ±2α)}, so **δ = ±α**. We may assume δ = α, that is,
   γ = β + α.
4. W₁₆⁽¹⁾ = (a₀, a₁⁻¹, a₀, b, c₀, c₁⁻¹, b⁻¹, a₀⁻¹, d⁻¹, c₀⁻¹, b⁻¹, a₀⁻¹, a₁, b, c₁, d), from 0. With
   γ = β+α, its fibers are:
   * over 0: {0, −α, −2α, −2α−β};
   * over 1: {0, −α, −2α, −2α−β, −α−β};
   * over 2: {−α, −2α, −2α−β, −α−β};
   * over 3: {β−α, −2α, 0}.

   The differences lie in {±α, ±2α, ±β, ±(α+β), ±(2α+β), ±(β−α)}, so **β = α** and γ = 2α.
5. (a₀, a₁⁻¹, a₀, a₁⁻¹, a₀, b, c₁, d) has fibers {0, −α, −2α} over 0 and over 1, {−2α} over 2 and {0} over
   3. It is a **C8**: contradiction. ∎

**5.4 Q₃: Theorem O2 (proof by hand).**
*Notation.*
* Vertices 0, …, 7 in binary (adjacent if they differ in one bit).
* Tree: {0–1, 0–2, 0–4, 1–3, 1–5, 2–6, 3–7}.
* Cotree edges: x₀ = vol(2→3), x₁ = vol(4→5), x₂ = vol(4→6), x₃ = vol(5→7), x₄ = vol(6→7).
* Faces oriented outwards:
  * B = (0–2–3–1) = x₀;
  * T = (4–5–7–6) = x₁ − x₂ + x₃ − x₄;
  * F = (0–1–5–4) = −x₁;
  * K = (2–6–7–3) = x₄ − x₀;
  * L = (0–4–6–2) = x₂;
  * R = (1–3–7–5) = −x₃.

  They add up to B + T + F + K + L + R = 0.

Suppose there is no C4, C8 or C16.
1. The six faces are ≠ 0.
2. The walk 0–1–3–2–0–1–5–4–0 has voltage F − B and fibers {0, −B} over 0 and over 1. Hence **B ≠ F**.
3. The theta between 0 and 3 with P = 0–1–3 (voltage 0), Q = 0–2–3 (voltage B) and R₁ = 0–4–5–7–3 (voltage
   −(F+R)) has differences −B, F+R and B+F+R. By Lemma E, since there is no C16: **F+R = 0 or B+F+R = 0**.
4. With R₂ = 0–4–6–7–3 (voltage B+L+K), the differences are −B, −(B+L+K) and −(L+K): **L+K = 0 or
   B+L+K = 0**.
5. Combinations:
   * F+R = 0 and B+L+K = 0 give T = 0; B+F+R = 0 and L+K = 0 give T = 0. Both are absurd.
   * **Case I** (F+R = 0 and L+K = 0). The theta between 0 and 5 with P′ = 0–1–5 (0), Q′ = 0–4–5 (−F) and
     R₃ = 0–2–3–7–5 (B+R) gives B+R = 0 (hence B = F, absurd) or F+B+R = 0 (hence B = 0, absurd).
   * **Case II** (B+F+R = 0 and B+L+K = 0), which gives T = B. With R₄ = 0–2–6–7–5 (B+K+R) the differences are
     F, F+L+T and L+T.
     * L+T = 0 gives K = 0, absurd.
     * F+L+T = 0 gives B+F+L = 0, K = F, R = L and x₄ = −x₂. Then the walk
       0–1–3–2–0–1–3–7–6–2–3–1–0–2–6–4–0 closes. Its fibers are {0, −B, L} over 0, 1 and 3,
       {−B, L−B, L} over 2, {L−B, L} over 6, and a single one over 4 and over 7. The differences B, L and
       B+L = −F are ≠ 0, so it is a **C16**: contradiction. ∎

**5.5 The rest: tree certificates** (`data/`, **14** JSON files in total; none of the chosen ones has
full-rank leaves):

| Y | β | Certificate(s) | Nodes | Longest cycle used |
|---|---|---|---|---|
| θ₃ | 2 | `cert_Y_theta3.json` (in addition to the argument of 5.2) | 15 | 16 |
| C₄^{(2,1)} | 3 | `cert_Y_C4_21_a.json`, `cert_Y_C4_21_b.json` (in addition to 5.3) | 17 / 21 | 16 |
| K₄ | 3 | `cert_Y_M4.json` (the alternative `cert_Y_K4.json` uses 6 full-rank leaves) | 26 / 34 | 16 |
| Q₃ | 5 | `cert_Y_P4.json`, `cert_Y_Q3.json` (in addition to 5.4) | 13 / 19 | 16 |
| K₅ | 6 | `cert_Y_K5.json` | 38 | 16 |
| K_{2,2,2} | 7 | `cert_Y_K222.json` | 53 | 16 |
| P₃ | 4 | `cert_Y_P3.json` | 20 | 16 |
| K_{3,3} | 4 | `cert_Y_K33.json` | 50 | **32** |
| M₈ | 5 | `cert_Y_M8.json` | 27 | 16 |
| P₅ | 6 | `cert_Y_P5.json` | 15 | 16 |
| M₁₀ | 6 | `cert_Y_M10.json` | 12 | 16 |

The certificates were produced by two independent search programs. They are checked by **two
independently written verifiers**, `tools/verify_tree_certificates.py` and
`tools/verify_tree_certificates_sympy.py` (SymPy). Both accept the 14 certificates and reject corrupted
certificates (mutation tests).

---

## 6. Proof of the main theorem

Let H be metabelian and S symmetric with |S| ≥ 3.
1. By **Lemma B** there is an S′ ⊆ S of type III, IT or XX. H₁ = ⟨S′⟩ is metabelian (H₁′ ≤ H′), and it is
   enough to find the cycle in Cay(H₁, S′).
2. Let A = H₁′, which is abelian and normal in H₁.
   * If H₁ is abelian, A2 applies (C4).
   * If S′ ∩ A ≠ ∅, **G″** applies (C4 or C8).
3. Otherwise, by **Proposition 3.1**, Cay(H₁, S′) → Y = Cay(H₁/A, S̄′) is a simple regular abelian covering.
   By **Theorem M**, either H, I, L1 or L2 applies, or Y ∈ 𝒴.
4. In the second case Y is eliminated in §5, applied to the corresponding component. ∎

---

## 7. Bounds and sharpness

**Bounds by case:**

| Case | Lemma | Cycle length |
|---|---|---|
| H₁ abelian | A2 | 4 |
| S′ meets H₁′ | G″ | 4, 8 |
| Two non-involutions in one coset | H | 4, 8 |
| Handcuffs of 2-cycles | L1, L2 | 4, 8, 16 |
| Figure-eight of C4 (XX) | I with m = 0 | 4, 8, 16 |
| Handcuffs (C4, B4, C4) (IT with P_d, d ≥ 6, or M_d, d ≥ 12) | I with m = 1 | 4, 16, **32** |
| 𝒴 | N, O1, O2, certificates | ≤ 16, except K_{3,3}: **32** |

* Types III and XX: ≤ 16, because 32 only appears in type IT. This includes the metabelian groups of odd
  order and those without torsion, which have no involutions and fall under XX.
* Generalized dihedral groups: ≤ 16.

**Sharpness (result R5).** Let Γ₅ be the covering of K_{3,3} = Cay(C₆, {±1, 3}) that corresponds to
L = 5Z⁴ (3750 vertices).
* **Explicit group (checked in GAP).** Take
  G̃ = ⟨x, a₀, a₁, a₂, a₃ | a_i⁵ = [a_i, a_j] = 1, x⁶ = a₀, x a_j x⁻¹ = ∏_i a_i^{M_ij}⟩ with
  M = ((1,0,0,4), (0,0,0,4), (0,1,0,0), (0,0,1,0)) ∈ GL(4, F₅).
  * It has |G̃| = 3750, G̃′ ≅ C₅³ abelian (so G̃ is **metabelian**) and G̃/G̃′ ≅ C₃₀.
  * With x̃ = x (of order 30) and t̃ = x³a₁ (of order 2), Cay(G̃, {x̃, x̃⁻¹, t̃}) coincides with Γ₅
    vertex by vertex.
* **No cycles of length 4, 8 or 16.** This is confirmed by an exhaustive search from e (which is enough
  because the graph is vertex-transitive) and, independently, by an exhaustive search from one vertex of
  each of the 6 fibers of Γ₅ → K_{3,3}.
* **It has a C32**: x̃²⁴ t̃ x̃⁶ t̃. It closes because x̃⁶ = a₀ is central and t̃² = e.
* Hence the bound 32 **cannot be lowered**. The conceptual reason is that the maximal abelian covering of
  K_{3,3} has no non-degenerate homologically trivial walks of length ≤ 16.

**The three bounds of the theorem are optimal** (result R6):
* **32 in general (type IT):** the group of order 3750 above.
* **16 in type XX and for odd order:** K₄₀₅ = F₃[t]/(t⁴+t³+t²+t+1) ⋊ C₅ is metabelian of odd order 405.
  With x = (0, 1) and y = (e₀, 2), it has no C4 and no C8, and its smallest 2^k-cycle has length 16. The
  reason: no simple graph has closed, backtrack-free, homologically trivial walks of length 4 or 8.
* **16 in type III and for generalized dihedral groups:** D₁₉ (order 38) with reflections with centers
  {0, 1, 8} has no C4 and no C8. For every D_n with n < 19 a cycle of length ≤ 8 is enough.

---

## 8. Computational verification

`python verify_all.py` re-runs, among its blocks for this document (about 30 seconds):
1. explicit certificates of Lemmas A, D1, G, G″ and H in concrete groups;
2. tests of the lifting lemmas E, I and L2 in actual coverings (L1 is proved like I);
3. Theorem N plus a cross-check on 3000 random lattices;
4. the certificates of the 11 multigraphs of 𝒴 with the first verifier;
5. the same 14 certificates with the second (SymPy) verifier;
6. 3200 random coverings by brute force, without lattice algebra;
7. sharpness: Γ₅ and the explicit group G̃ of order 3750.

The tools are tested against brute force (`tools/test_cayley_core.py`) and with mutation tests.

**Additional independent check.** An exhaustive search with GAP (SmallGroups) confirmed the conjecture for
the Cayley graphs of **all** groups of order ≤ 200: 414 groups with O₂ = 1 and 2.8 million generating sets.
The scripts of that search are not part of this release.

---

## 9. Literature and status

* Literature searches found **no** previous results on the Erdős–Gyárfás conjecture for Cayley graphs of
  metabelian groups or of generalized dihedral groups, nor the uniform bound 32. All previously known cases
  (dihedral, quaternion, semidihedral, p³, 2p², 4p) are metabelian and are contained here. Nilpotent groups
  of class ≥ 3 and non-metabelian groups of odd order are **not** contained (they are covered by Burkhart).
* **Caveats.**
  * This is a draft without peer review.
  * Part of the proof depends on computation, checked by two independent programs.
