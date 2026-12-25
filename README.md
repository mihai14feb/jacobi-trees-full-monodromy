# Periodic Jacobi matrices on trees: the spectral curve has full symmetric monodromy

A proof of Conjecture 16.1 of Yusuke Watanabe, *Gaussian Belief Propagation and Periodic Jacobi Matrices on Trees*
([arXiv 2611.29381](https://arxiv.org/abs/2611.29381)), for every finite connected multigraph, verified in Lean 4.

**Paper:** [Full symmetric monodromy for periodic Jacobi matrices on trees](paper/jacobi-trees-full-monodromy.pdf) (6 pages, Typst
source in `paper/src/`). The same proof in Markdown: [PROOF.md](PROOF.md).
**Lean 4:** the statement is in [Statement.lean](lean/JacobiMonodromy/Statement.lean), the final theorem in
[Main.lean](lean/JacobiMonodromy/Main.lean).

**Status (2026-12-25).** The theorem is formalized in Lean 4 without `sorry` and without extra hypotheses. It uses only the standard
axioms `propext`, `Classical.choice` and `Quot.sound`. The proof was also accepted by `nanoda`, a type checker written independently
of Lean (59413 declarations, including the parts of Mathlib that are used). No human expert has reviewed it. A search of arXiv, Zenodo,
GitHub and the web on 2026-12-25 found no earlier proof.

## The statement

Let G be a finite connected multigraph with a number D_i at each vertex and a weight w_e on each edge. For an energy z consider the
system

    (D_i - z) V_i = 1 + sum of f_e over the edge ends at i,        f_e (1 + f_e) = w_e^2 V_i V_j   for e = ij,

with all V_i nonzero. For generic coefficients and all but finitely many z it has L(G) solutions, where L(G) is the number of edge sets
in which no vertex has degree one (Watanabe, Theorem 2). When z moves along a closed loop, the solutions are permuted.

**Theorem.** For generic (D, w) every permutation of the L(G) solutions comes from a loop of energies. The monodromy group is the full
symmetric group.

```lean
def HasFullMonodromy (G : Multigraph V E) (D : V → ℂ) (w : E → ℂ) : Prop :=
  ∃ F : Set ℂ, F.Finite ∧ ∃ h : IsCoveringMap (energy G D w F),
    ∀ z, Nat.card (energy G D w F ⁻¹' {z}) = leaflessCount G ∧
      Function.Surjective (h.monodromyPerm z)

theorem exists_generic_hasFullMonodromy (G : Multigraph V E) (hG : G.Connected) :
    ∃ P : MvPolynomial (E ⊕ V) ℂ, P ≠ 0 ∧
      ∀ (D : V → ℂ) (w : E → ℂ), MvPolynomial.eval (Sum.elim w D) P ≠ 0 → HasFullMonodromy G D w
```

Here `energy G D w F` is the projection (z, V, f) ↦ z from the admissible solutions with z ∉ F to ℂ ∖ F. "Generic" means: outside the
zero set of one nonzero polynomial in (D, w), which also covers generic real coefficients. The conjecture is stated for graphs without
loops (`conjecture161`); the theorem holds with loops as well.

Watanabe proved that the group is transitive and found it for several graphs, among them the dipoles D3, D4 and D5, K4, the prism and
K3,3.

## The idea

1. The system depends on z and the coefficients only through one coupling c_e for each edge. For zero couplings the solutions are
   labelled by the edge sets without vertices of degree one.
2. For a graph with one vertex, explicit circles of couplings give all transpositions.
3. Let e join two different vertices. When c_e tends to 1 and the couplings next to e are scaled, L(G/e) of the solutions behave like the
   solutions for the contracted graph G/e. This is more than half of all solutions.
4. A transitive group that contains a transposition and induces all permutations on more than half of the points is the full symmetric
   group. Induction on the number of edges gives the theorem for the space of all couplings.
5. For generic coefficients the line of energies has the same group as the space of all couplings, because the bad points of the line move
   continuously and never meet.

| Statement | Paper | Lean 4 |
| --- | --- | --- |
| Conjecture 16.1 | Theorem 1 | `conjecture161`, `exists_generic_hasFullMonodromy` |
| Full group over the space of couplings | Theorem 9 | `loopGroup_eq_top_of_lines`, `exists_generic_full` |
| One vertex with loops | Lemma 3 | `IsBouquet.loopGroup_eq_top` |
| L(G) < 2 L(G/e) | Lemma 4 | `leaflessCount_lt` |
| Contraction of an edge | Proposition 5 | `exists_contraction` |
| A loop that acts as a transposition | Lemma 6 | `oneSwap_of_links` |
| Generic lines have the full group | Proposition 7 | `exists_constant_lineGroup`, `loopGroup_le` |
| The criterion for the symmetric group | Lemma 8 | `eq_top_of_large_part` |

[PROOF.md](PROOF.md) contains the full proof from the paper in Markdown, with the names of the Lean theorems.
[EARLIER_PROOF.md](EARLIER_PROOF.md) contains a first proof on paper by a different route, with circles around the zeros of signed
determinants. It is not formalized. An AI review by Gemini found no error in this first proof and asked for three clarifications, which
are in the text.

## What comes from others

- The conjecture, the system, the number L(G) and the facts that generic coefficients have exactly L(G) solutions, all simple, are due to
  Yusuke Watanabe, arXiv 2611.29381.
- The eleven files in [lean/BetheGeometry](lean/BetheGeometry) are from his formalization
  [ywatanabex/gaussian-bp-jacobi-lean](https://github.com/ywatanabex/gaussian-bp-jacobi-lean), commit `18e6de1`,
  [MIT License](lean/BetheGeometry/LICENSE). Only import lines were changed. The first two theorems in
  [Covering.lean](lean/JacobiMonodromy/Covering.lean) are adapted from the same project.

## Checking the proof

```
cd lean
lake exe cache get
lake build
```

This needs [elan](https://github.com/leanprover/elan); the versions are Lean 4.35.0 and Mathlib v4.35.0. To see the axioms, add
`#print axioms JacobiMonodromy.conjecture161` to a file that imports `JacobiMonodromy`.

The mathematics and the code were developed with AI assistance. Apart from the files named above, the repository is licensed under the
[Apache License 2.0](LICENSE). Corrections are welcome as issues.
