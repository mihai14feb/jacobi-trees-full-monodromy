# Full symmetric monodromy (Conjecture 16.1 of arXiv 2611.29381, Y. Watanabe)

This is the first proof, on paper, 25 December 2026. Not refereed and not formalized. The proof that is verified in Lean 4 takes a different, shorter
route: see [PROOF.md](PROOF.md) and the [paper](paper/jacobi-trees-full-monodromy.pdf).

## Statement

G = (V, E) finite connected loopless multigraph, n = |V|, omega_e = w_e^2.
Covariance system, unknowns V_i != 0 and f_e:

    (D_i - z) V_i = 1 + sum_{e at i} f_e,      f_e (1 + f_e) = omega_e V_i V_j   (e = ij).        (1)

Sheets for small omega are labelled by the leafless edge sets S (d_S(i) != 1 for all i): f_e -> -1 on S,
f_e -> 0 off S. Let LL(G) be the set of leafless sets, L(G) = |LL(G)|.

**Theorem.** For generic (D, w) the monodromy group over the z-line is Sym(LL(G)).

Notation: Gamma(G) = monodromy group over the whole space of (D, omega), D in C^n, omega in (C*)^E
(z absorbed in D). More generally (G, c) is the system with integer constants c_i in place of 1.

## Step 1. Gamma(G) is transitive

(1) solves for D_i = (1 + sum f)/V_i and omega_e = f_e(1+f_e)/(V_i V_j). So the total space of solutions is
an open subset of the (V, f)-space, hence irreducible. Its degree over (D, omega) is L(G): at omega = 0 the
quadrics f_e(1+f_e) = omega_e s_i s_j/(D_i D_j), s_i = 1 + sum f, have 2^|E| simple solutions, and the ones
of non-leafless sets keep some s_i = 0 identically: a vertex i of degree 1 in S gives s_i = 0 at omega = 0, the locus V_i = 0
is a subsystem, and by uniqueness of the simple solution the sheet stays in it.

No solution escapes to infinity as omega -> 0 with D in (C*)^n fixed. Let M = max |f_e|. The vertex equations give
|V_i| = O(1 + M), so at an edge e = ij with |f_e| = M we get |f_e (1 + f_e)| = |omega_e V_i V_j| = O(|omega| (1 + M)^2). If M
were unbounded, the left side would grow like M^2, which is impossible for small omega. So near omega = 0 all solutions are bounded and are power series
in omega. The same holds with integer constants c_i in place of 1.

## Step 2. Restriction to subgraphs

Put omega_e = 0 for e in T'. The sheets split according to T1 = {e in T' : f_e = -1}; on T1 they solve the
system of G - T' with constants c_i = 1 - d_{T1}(i). All sheets stay simple in the T'-directions
(1 + 2 f_e = +-1), so a loop in the parameters of G - T' lifts to omega_{T'} small and nonzero with the same
permutation. Hence, taking T1 empty:

* e not a bridge: elements of Gamma(G) induce on A_e = {S : e not in S} = LL(G-e) all of Gamma(G-e);
* b a bridge, G - b = G1 + G2: on A_b = LL(G1) x LL(G2) they induce all of Gamma(G1) x Gamma(G2).

## Step 3. Key lemma

Let G0 be connected with exactly one cycle C (|E0| = n), and let c_i <= 1 be integers.
Let N be the closure of the set of (D, omega) with

    D_i u_i = - sum_{e=ij} w_e u_j,    u in (C*)^n, w in (C*)^{E0} free,

that is det(D + A_w) = 0. N is an irreducible hypersurface, and the z-direction is transversal to it at a
generic point because sum u_i^2 != 0.

**Lemma.** A small z-circle around a generic p in N acts on the sheets of (G0, c)
(a) as the swap of the two sheets {} and C if c = (1,...,1);  (b) trivially otherwise.

*Finite sheets are unramified (any c).* Suppose a solution (V, f) over a generic p in N is critical. By generic
smoothness on a stratification of the critical set over N, the image of the differential is the tangent space
of N, so the left kernel (alpha_i, beta_e) of the linearised system is the conormal of N:

    alpha_i V_i = u_i^2,     beta_e V_i V_j = - u_i u_j / w_e.

The f_e-equation of the kernel is beta_e (1 + 2 f_e) = alpha_i + alpha_j. With V_i = u_i^2 x_i this gives
1 + 2 f_e = - w_e u_i u_j (x_i + x_j). Since (1 + 2 f_e)^2 = 1 + 4 omega_e V_i V_j,

    x_i - x_j = +- 1/(w_e u_i u_j)     for every edge e = ij.

Going round C, some signed sum of the numbers 1/(w_e u_i u_j), e in C, is 0. That fails for generic (u, w).

*No sheet tends to a point with some V_i = 0.* Let (V, f) be a finite solution over a generic p in N and let Z, not empty, be the set of i
with V_i = 0. For e at Z we have f_e in {0, -1}, and the equations with V_Z = 0 and these f_e fixed form a subsystem: the system
on G0 - Z with new integer constants. The parameters of G0 - Z are generic, because N can be solved for D_i with i in Z. So the solution
is simple for the subsystem. In the directions V_Z the linearisation is diagonal, with entries

    D_i - sum_{e=ij, j not in Z} +- omega_e V_j,      i in Z.

If all of them are nonzero, only one sheet passes through the point, and it lies in the subsystem V_Z = 0, so it is not admissible.
It remains to exclude D_i = sum +- omega_e V_j on N for i in Z. Fix the D_k with k != i.

The right-hand side does not involve D_i. By Step 1 its finitely many branches are power series in omega near omega = 0, so they do not
change when some omega_e goes once round 0.

On N, D_i is a function of the other D_k and of w. This function has a nonzero part that is odd in w_e for e in C:
- If i is on C, expand along row i, with M' the matrix D + A_w without row and column i. Then D_i = sum w_e w_e' (M'^-1)_{jj'}, and the two cycle edges at i
  give the odd term, a nonzero multiple of prod_{e in C} w_e.
- If i is not on C, let j be its neighbour towards C and K the component of G0 - i that contains C. Then
  D_i = omega_{ij} ((D + A_w)_K^-1)_{jj} + (even terms). Go along the path from i to C. At the vertex r of C the entry is
  det(K_r - r) / det(K_r), where K_r is the part of G0 on the side of C. The numerator is even and nonzero, and the denominator contains
  the odd term +-2 prod_C w times a nonzero factor, so the quotient has a nonzero odd part. Each further step of the path is
  x -> 1/(D_k - omega x - even terms), which keeps the odd part nonzero.

So when omega_e, e in C, goes once round 0, D_i on N changes to another value, while every branch of the right-hand side returns.
By the identity theorem the two do not agree on an open part of N, so they do not agree at a generic point.

*Unbounded sheets.* Let U be the set of vertices where V_i has the highest pole order and V_i ~ y_i^2.
Dividing (1) by V_i gives (D + A_s)[U] y = 0 for some signs s and y without zeros. For generic p in N this forces U = V
and y proportional to u after switching. Put V_i = (u_i + tau eta_i)^2 / tau with eta orthogonal to u. Then
(1), divided by tau, is an analytic system for (eta, T), t = tau T, invertible at tau = 0, and pairing it with u gives

    t = - kappa_0 tau / (u.u) + O(tau^2),     kappa_0 = sum_i (c_i - d_i/2) = sum_i (c_i - 1).

So there is one analytic curve, parametrised by tau. If c is not identically 1 then kappa_0 < 0, tau is analytic in t, and the
sheet is a simple pole without ramification. This proves (b).

*Case c = 1.* Now kappa_0 = 0, so t(tau) has order at least 2 at tau = 0. It is not identically 0: otherwise the preimage of N
would have dimension at least dim N + 1, the dimension of the irreducible total space, and the projection would not be dominant.
Different small tau give different solutions, because V determines tau: the square roots of V_i close to a multiple of u are fixed up to a
common sign, and tau = (u.u)^2 / (sum u_i sqrt(V_i))^2. So the order of t(tau) is at most the number of sheets, L(G0) = 2.
The order is therefore 2, and going round t = 0 exchanges the two sheets {} and C. This proves (a).

The same can be seen explicitly. A leaf k with edge ik gives f = omega V_i / D_k and D_i -> D_i - omega/D_k, so leaves can be eliminated. On the
cycle the two sheets are V_i = +- M_i / sqrt(Delta^2 - 4 prod_C omega), where Delta +- 2 prod_C w are, up to sign, the determinants
det(D + A) for the two sign classes.

## Step 4. (empty set, C) is a transposition in Gamma(G) for every cycle C

Extend C to a connected spanning subgraph G0 whose only cycle is C, and set omega = 0 on T' = E - E(G0).
By Step 2 the sheets split by T1 in T', with constants c_i = 1 - d_{T1}(i) <= 1, and c = (1,...,1) only for T1 empty.
By the lemma the circle around N swaps {} and C and fixes all other sheets. It lifts to small nonzero omega_{T'}.
The circle lies in a z-line, and it persists for all nearby coefficients.

## Step 5. Gamma(G) = Sym(LL(G))

Induction on |E|. If G has at most one cycle, L(G) <= 2 and Step 1 is enough. Let G have cycle rank at least 2.
Write S ~ S' if S = S' or the transposition (S S') is in Gamma(G). This is a Gamma(G)-invariant equivalence
relation, and {} ~ C for every cycle C.

* S misses a non-bridge e. G - e is connected and contains a cycle C. By induction some g in Gamma(G) induces on A_e
  a permutation with {} -> {} and C -> S. So {} ~ S.
* S misses a bridge b. S = (S1, S2) in LL(G1) x LL(G2). If S1 is not empty, G1 has a cycle C1 and an element (g1, 1)
  gives ({},{}) ~ (S1,{}). In the same way ({},{}) ~ ({},S2). An element (h, 1) with h({}) = S1 gives
  (S1,{}) ~ (S1,S2). So {} ~ S.

So the class of {} contains every S except possibly S = E. The classes have equal size because Gamma(G) is transitive,
and L(G) >= 3. So there is one class, and Gamma(G) contains all transpositions.

## Step 6. From (D, omega) to a generic z-line

Over a Zariski open set of lines the projection along the z-direction is a locally trivial fibration, so the group Gamma_z of a generic
z-line is normal in Gamma(G) = Sym(LL(G)). By Step 4 it contains a transposition. So Gamma_z = Sym(LL(G)). QED

## Numerical checks

These are floating point experiments. They support the argument and are not part of the proof.

* Key lemma, random unicyclic graphs with random constants c <= 1: 321 circles around N were followed to the end. All 115 with
  c = (1,...,1) gave the swap and all 206 others were trivial. In 23 more cases the path tracker stopped early.
* The circle around N in full graphs gave a single transposition for the dipole D3, two digons at a vertex, two digons and two triangles joined by a bridge, K4, and three
  digons in a chain and on a star. The tracker stopped early in some of the runs. A first run on the chain once gave another
  cycle type, because the couplings outside G0 were too large for the radius of the circle. With smaller couplings this did not happen again.
* For the prism (50 sheets) the tracker did not finish, so that graph was not checked.
