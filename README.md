# Periodic Jacobi matrices on trees: the spectral curve has full symmetric monodromy

A proof of Conjecture 16.1 of Yusuke Watanabe, *Gaussian Belief Propagation and Periodic Jacobi Matrices on Trees*
([arXiv 2611.29381](https://arxiv.org/abs/2611.29381)), for every finite connected loopless multigraph.

**Proof:** [PROOF.md](PROOF.md).

**Status (2026-12-25).** This is a proof on paper. No human expert has reviewed it. An AI review by Gemini found no error and asked for three clarifications,
which are now in the text. A formalization in Lean 4 has been started and is not finished, so nothing here is machine-checked yet. A search of arXiv,
Zenodo and GitHub on 2026-12-25 found no earlier proof.

## The statement

Let G be a finite connected multigraph without loops, with a number D_i at each vertex and a weight w_e on each edge. For an energy z consider the system

    (D_i - z) V_i = 1 + sum of f_e over the edges e at i,        f_e (1 + f_e) = w_e^2 V_i V_j   for e = ij,

with all V_i nonzero. For generic coefficients and all but finitely many z it has L(G) solutions, where L(G) is the number of edge sets in which no vertex has
degree one (Watanabe, Theorem 2). When z moves along a closed loop, the solutions are permuted.

**Theorem.** For generic (D, w) every permutation of the L(G) solutions comes from a loop of energies. The monodromy group is the full symmetric group.

Watanabe proves that the group is transitive and finds it for several graphs, among them the dipoles D3, D4 and D5, K4, the prism and K3,3.

## The idea

1. For small weights the solutions are labelled by the edge sets without vertices of degree one: the empty set, the cycles, and larger sets.
2. For each cycle C there is a small loop that exchanges the solutions of the empty set and of C and fixes all the others. The loop goes round a point where
   det(D - z + A) = 0 for a signed weight matrix A of a connected spanning subgraph whose only cycle is C.
3. Induction on the number of edges turns these exchanges into all transpositions.
4. The group of a generic z-line is normal in the group over all coefficients and contains a transposition, so it is the full symmetric group.

## Remarks

The mathematics was developed with AI assistance. Corrections are welcome as issues.
