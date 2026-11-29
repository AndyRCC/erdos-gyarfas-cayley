# Erdős–Gyárfás conjecture for Cayley graphs of solvable groups of derived length ≤ 3

**Andy Casafranca** · November 2026

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24641531.svg)](https://doi.org/10.5281/zenodo.24641531)

**The conjecture (Erdős–Gyárfás, 1995; Erdős Problem #64):** every graph of minimum degree ≥ 3 contains a cycle
whose length is a power of 2. It is still open. This repository proves it for every Cayley graph of a group
with G‴ = 1 (solvable of derived length ≤ 3), finite or infinite, with an explicit bound on the cycle length.

## Main result

> **Theorem.** Let G be a group, finite or infinite, with G‴ = 1, and let S ⊆ G∖{e} be symmetric with
> |S| ≥ 3. Then Cay(G, S) contains a simple cycle of length 2^k with 2 ≤ k ≤ 8 (length ≤ 256).

Every such S contains a subset S′ of one of three types (Lemma B): **III** (three involutions), **IT** (an
element of order ≥ 3, its inverse and an involution) or **XX** (two inverse pairs of elements of order ≥ 3).
The bounds by type are:

| Type of S′ | Metabelian (G″ = 1) | Derived length ≤ 3 (G‴ = 1) |
|---|---|---|
| XX (includes every group of odd order and every torsion-free group) | ≤ 16, optimal | ≤ 64, optimal |
| III | ≤ 16, optimal | ≤ 128 (optimal bound is 64 or 128) |
| IT | ≤ 32, optimal | ≤ 256 (optimal bound is 64, 128 or 256) |

The lower bounds come from explicit groups: a metabelian group of order 3750 whose cubic Cayley graph has no
cycle of length 4, 8 or 16, and groups of derived length 3 built from free products whose Cayley graphs have
girth ≥ 36 (Theorem R7). The bound has to grow with the derived length: the free group F₂ has quotients
F₂/F₂^{(d)} whose Cayley graphs have girth ≥ 14·3^{d−2}. For infinite non-solvable groups the statement is false
(the Cayley graph of a free group is a tree).

Previously known cases for Cayley graphs include groups of odd order and nilpotent groups (Burkhart,
arXiv 2611.05060), and several families of metabelian groups (dihedral, generalized quaternion and semidihedral
groups, and orders p³, 2p² and 4p); see the references in the first proof. **The proofs have not been peer
reviewed.**

## Documents

1. [`proofs/01_metabelian.md`](proofs/01_metabelian.md): every Cayley graph of a metabelian group has a cycle
   of length 4, 8, 16 or 32, and the three bounds are optimal.
2. [`proofs/02_derived_length_3_type_XX.md`](proofs/02_derived_length_3_type_XX.md): derived length 3, type XX
   (bound 64, optimal).
3. [`proofs/03_derived_length_3.md`](proofs/03_derived_length_3.md): derived length 3, types III and IT (bounds
   128 and 256), and the full theorem.

## How the proofs work

* **Reduction.** Take G₁ = ⟨S′⟩ and an abelian normal subgroup N (G₁′ in the metabelian case, G₁″ in derived
  length 3). Unless an elementary lemma applies, Cay(G₁, S′) → Cay(G₁/N, S̄′) is a regular covering with abelian
  group N.
* **Lifting lemmas.** Some configurations in the base graph always lift to a power-of-2 cycle in every abelian
  covering: figure-eights and handcuffs of 2^k-cycles (Lemmas I and I′), thetas (Lemma E) and a window of three
  squares (Lemma U3).
* **Lattices.** An abelian covering of a finite base graph Y is determined by a sublattice L of the cycle space
  ℤ^β(Y), invariant under the translations of the group. The bases that need it are closed by finite **proof
  trees** over these lattices; each node gives a closed walk and the finite set of lattice vectors that would
  make it collide. Windows without wrap-around handle infinite families of bases (prisms and Möbius ladders).
* **Verification.** Every certificate is a JSON file in `data/`, and each one is checked by independently
  written programs in `tools/`. Some checks are repeated in actual groups built with GAP.

## Reproduce

Python 3.10 or later:

```
pip install -r requirements.txt
python verify_all.py                           # 14 blocks, about 1–2 minutes
python verify_all.py --complete                # also the finite residuals, the intermediate ladders and the GAP checks (about 10 minutes)
python tools/verify_two_level_sympy_iii.py     # second, exact verifier of the 5 type III certificates (about 25 s)
python tools/verify_two_level_sympy_it.py      # second, exact verifier of the 19 type IT certificates (about 3 minutes)
```

Run the scripts from the root of the repository. The GAP checks (`--complete`, and the `navigate_*` scripts)
need [GAP 4](https://www.gap-system.org/) with the SmallGroups library: either `gap` on the `PATH`, or the
environment variable `GAP_EXECUTABLE` pointing to it, or, with the official Windows installer, `GAP_DIR` set to
its installation folder. Each proof says which script checks which claim.

## Layout

```
proofs/          the three proofs
verify_all.py    runs every computational check of the three proofs
tools/           verifiers, independent checks and the shared core (cayley_core.py)
data/            certificates (JSON): proof trees, two-level trees and windows
```

## How to cite

Andy Casafranca (2026). *Erdős–Gyárfás conjecture for Cayley graphs of solvable groups of derived length ≤ 3*.
Zenodo. https://doi.org/10.5281/zenodo.24641531

The metadata are in [`CITATION.cff`](CITATION.cff).

## License

Code (`verify_all.py` and `tools/`) under the MIT License ([`LICENSE`](LICENSE)). Text and data (`proofs/`,
`data/` and this README) under CC BY 4.0 ([`LICENSE-docs.md`](LICENSE-docs.md)).
