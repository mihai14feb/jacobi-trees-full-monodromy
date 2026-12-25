#set document(title: "Full symmetric monodromy for periodic Jacobi matrices on trees", author: "Constantin Mihai-Valentin", keywords: ("periodic Jacobi matrices", "spectral curve", "monodromy group", "Gaussian belief propagation", "edge contraction", "formal verification in Lean 4"))
#set page(paper: "a4", margin: (x: 2.3cm, y: 1.9cm), numbering: "1")
#set text(font: "New Computer Modern", size: 10.5pt, lang: "en")
#set par(justify: true, leading: 0.62em)
#set heading(numbering: "1.")
#show heading: set block(above: 1.4em, below: 0.8em)
#show heading: set text(size: 12pt)
#show link: set text(fill: rgb("#1f4e8c"))
#set math.equation(numbering: none)
#let eq(tag, body) = grid(columns: (1fr, auto, 1fr), align: (left, center + horizon, right + horizon), [], $ #body $, [(#tag)])
#let stmt(name, body) = block(width: 100%, above: 1.1em, below: 1.1em)[*#name.* #emph(body)]
#let proof(body) = block(above: 0.8em, below: 1.1em)[_Proof._ #body #h(1fr) $square$]
#let Sym = math.op("Sym")
#let CC = $bb(C)$
#let CmZ(b) = box($CC without Z_#b$)
#let CmF = box($CC without F$)

#align(center)[
  #text(size: 15.5pt, weight: "bold")[Full symmetric monodromy \ for periodic Jacobi matrices on trees]
  #v(0.3em)
  On Conjecture 16.1 of Watanabe, arXiv:2611.29381
  #v(0.3em)
  #text(size: 11.5pt)[Constantin Mihai-Valentin]
  #v(0.2em)
  #text(size: 9.5pt)[Draft of 25 December 2026 #sym.dot.c not refereed #sym.dot.c #link("https://github.com/mihai14feb/jacobi-trees-full-monodromy")[github.com/mihai14feb/jacobi-trees-full-monodromy]]
]
#v(0.6em)
#block(inset: (x: 1.1cm))[
  #set text(size: 9.8pt)
  *Abstract.* The diagonal Green functions of a periodic Jacobi matrix on a tree lie on an algebraic curve over the line of energies. Watanabe showed that for generic coefficients this curve is irreducible and has one sheet for each set of edges of the finite base graph in which no vertex has degree one. He conjectured that its monodromy group is the full symmetric group on the sheets. We prove this for every finite connected multigraph. The proof is by induction on the number of edges. When the coupling of an edge tends to a critical value, more than half of the sheets behave like the sheets of the contracted graph. The result is verified in Lean 4.

  *Keywords.* Periodic Jacobi matrices, spectral curve, monodromy group, Gaussian belief propagation, edge contraction, formal verification in Lean 4.
]

= The result

Let $G = (V, E)$ be a finite connected multigraph. Loops are allowed, and a loop has two ends at its vertex. Let $D in CC^V$ and $w in CC^E$. For an energy $z in CC$ consider the system
#eq(1, $(D_i - z) thin V_i = 1 + sum_(e in.rev i) f_e quad (i in V), quad quad f_e (1 + f_e) = w_e^2 thin V_i V_j quad (e = i j in E),$)
where the sum runs over the edge ends at $i$. A solution $(V, f)$ is _admissible_ if all $V_i$ are nonzero. For real coefficients and $z$ below the spectrum, one of the solutions is given by the diagonal Green functions of the periodic Jacobi matrix with these coefficients on the universal covering tree @watanabe.

A set $S subset.eq E$ is _leafless_ if no vertex has degree one in $S$. Let $L(G)$ be the number of leafless sets. Watanabe proved that for generic $(D, w)$ and all but finitely many $z$ there are exactly $L(G)$ admissible solutions, and that a loop of energies can carry every solution to every other one @watanabe[Theorem 2]. Conjecture 16.1 of @watanabe says that for connected loopless $G$ and generic $(D, w)$ the monodromy group is the full symmetric group. He proved this for several graphs.

#stmt("Theorem 1")[Let $G$ be a finite connected multigraph. There is a nonzero polynomial $P$ in the variables $(D, w)$ such that the following holds whenever $P(D, w) != 0$. There is a finite set $F subset CC$ such that the admissible solutions with $z in.not F$ form a covering of #CmF with $L(G)$ sheets, and every permutation of every fibre comes from a loop in #CmF.]

A nonzero polynomial does not vanish at all real points, so the theorem also holds for generic real coefficients.

= Couplings

For $f in CC^E$ let $n_i (f) = 1 + sum_(e in.rev i) f_e$. If $z$ is different from all $D_i$, then (1) gives $V_i = n_i (f) \/ (D_i - z)$, and the admissible solutions correspond to the $f$ with all $n_i (f) != 0$ and
#eq(2, $C_e (f) := (f_e (1 + f_e))/(n_i (f) thin n_j (f)) = c_e, quad "where" quad c_e = w_e^2/((D_i - z)(D_j - z)) quad (e = i j).$)
We study (2) for arbitrary _couplings_ $c in CC^E$. A solution $f$ is _simple_ if all $n_i (f) != 0$ and the derivative of the map $C$ at $f$ is invertible. Near a simple solution $C$ is a local homeomorphism. We use two facts from @watanabe. They are stated there for loopless graphs, and the formalization @watanabelean proves them for all finite multigraphs.

#block(inset: (left: 0.6cm))[
  (W1) For $c$ outside the zero set of a nonzero polynomial, (2) has exactly $L(G)$ solutions with all $n_i (f) != 0$, and they are simple. \
  (W2) For all $(D, w)$ and all but finitely many $z$, the system (1) has exactly $L(G)$ admissible solutions, and they are simple.
]

Let $U(G)$ be the set of all $c in CC^E$ with at least $L(G)$ simple solutions. Simple solutions persist when $c$ moves a little. So $U(G)$ is open, and by (W1) no $c$ has more than $L(G)$ simple solutions. Hence the simple solutions form a covering of $U(G)$ with $L(G)$ sheets. For $c = 0$ the solutions are $f_e in {0, -1}$. If $S$ is the set where $f_e = -1$, then $n_i = 1 - deg_S (i)$, so the solution is admissible if and only if $S$ is leafless, and then it is simple. So $0 in U(G)$, and the sheets over $0$ are labelled by the leafless sets.

Let $Gamma(G)$ be the group of the permutations of the fibre over $0$ given by the loops in $U(G)$.

#stmt("Lemma 2")[The covering space over $U(G)$ is path connected. So $U(G)$ is path connected and $Gamma(G)$ is transitive.]
#proof[The covering space is an open subset of $CC^E$. By (W1) it contains the complement of the zero set of a nonzero polynomial in $f$; the polynomial is nonzero because $C$ is a local homeomorphism at $f = 0$. Such a complement is dense, and it is path connected because the complex line through two of its points meets the zero set in finitely many points. An open set with a dense path connected subset is path connected.]

By Lemma 2 the choice of the base point does not matter: a path from $c$ to $0$ identifies the groups.

= One vertex

#stmt("Lemma 3")[If $G$ has only one vertex, then $Gamma(G) = Sym$. If $x$ is an edge, then some loop in $U(G)$ that starts at $0$ and moves only $c_x$ exchanges the sheets $emptyset$ and ${x}$ and fixes all others.]
#proof[All edges are loops, so all sets are leafless. Let only $c_x = c$ move, with $c_y = 0$ for $y != x$. Then $f_y in {0, -1}$ is constant. If $f_y = -1$ for exactly $m$ edges $y != x$, then $f = f_x$ satisfies $f (1 + f) = c thin (1 - 2 m + 2 f)^2$. This is a quadratic equation with leading coefficient $1 - 4 c$ and discriminant
$ Delta_m (c) = 1 + 4 c thin (4 m^2 - 1). $
The number $n = 1 - 2m + 2 f$ is never $0$, because $n = 0$ would give $f in {0, -1}$ and then $n$ is odd. So the solutions are simple as long as $1 - 4 c != 0$ and $Delta_m (c) != 0$, and the two solutions are exchanged by a loop if and only if $Delta_m$ goes an odd number of times around $0$. Let $xi = e^(2 pi i s)$, $0 <= s <= 1$.

For $c = (1 - xi)\/4$ we have $1 - 4c = xi$ and $Delta_m = 4 m^2 - (4 m^2 - 1) xi$. This goes once around $0$ for $m = 0$ and not at all for $m >= 1$. So the loop exchanges $emptyset$ and ${x}$ only.

For $c = (xi - 1)\/12$ we have $1 - 4 c = (4 - xi)\/3$ and $Delta_m = 1 - r + r xi$ with $r = (4 m^2 - 1)\/3$. This goes around $0$ once for $m >= 1$, since then $r >= 1$, and not at all for $m = 0$. So the loop exchanges $S$ and $S union {x}$ for all nonempty $S$ without $x$, and it fixes $emptyset$ and ${x}$.

The first loops give the transpositions $(emptyset thin {x})$. Conjugation with the second loops turns $(emptyset thin S)$ into $(emptyset thin S union {x})$. So $Gamma(G)$ contains all transpositions $(emptyset thin S)$, and these generate $Sym$.]

= Contraction of an edge

Let $e$ be an edge with two different ends $i, j$, and let $G\/e$ be the graph in which $e$ is contracted. Its edges are the edges $x != e$ of $G$; let $t(x) in {0, 1, 2}$ be the number of ends of $x$ in ${i, j}$. We say that $x$ _touches_ $e$ if $t(x) > 0$. For $delta in CC$ and $c' in CC^(E without e)$ let $sigma_delta (c') in CC^E$ be the couplings
$ c_e = 1 - delta, quad quad c_x = delta^(t(x)) thin c'_x quad (x != e). $

A set $T subset.eq E without e$ is _fat_ if $deg_T (i) >= 2$, $deg_T (j) >= 2$ and $deg_T (k) != 1$ for all other vertices $k$. Let $phi.alt$ be the number of fat sets.

#stmt("Lemma 4")[$L(G) = L(G\/e) + phi.alt$ and $phi.alt < L(G\/e)$. In particular $L(G) < 2 thin L(G\/e)$.]
#proof[Let $p = deg_T (i)$ and $q = deg_T (j)$ for a set $T subset.eq E without e$ with $deg_T (k) != 1$ at the other vertices. Then $T$ is leafless in $G\/e$ if and only if $p + q != 1$. The set $T$ is leafless in $G$ if and only if $p, q != 1$, and $T union {e}$ is leafless in $G$ if and only if $p, q >= 1$. At least one of these holds if and only if $p + q != 1$, and both hold if and only if $T$ is fat. This gives the first claim. Fat sets are leafless in $G\/e$, and the empty set is not fat.]

We say that $c'$ is _reachable_ if there is a path in $U(G)$ from $0$ to a point $c^0$ with $c^0_x = c'_x$ for all $x$ that do not touch $e$, and along the whole path the couplings of $e$ and of all edges that touch $e$ are $0$.

#stmt("Proposition 5")[Let $gamma_1, ..., gamma_r$ be loops in $U(G\/e)$ at $c'$, and let all their points be reachable. Then for all small $delta != 0$ the loops $sigma_delta (gamma_k)$ lie in $U(G)$, and there is an injective map $phi$ from the solutions over $c'$ to the solutions over $sigma_delta (c')$ such that $sigma_delta (gamma_k)$ acts on the image of $phi$ as $gamma_k$ acts on the solutions over $c'$. If $gamma_k$ moves only couplings of edges that touch $e$, then $sigma_delta (gamma_k)$ fixes all other solutions.]
#proof[_Large solutions._ Let $f$ be a solution of (2) with $f_e != 0$. Put $u = 1\/f_e$, let $f'$ be the restriction of $f$ to $E without e$, and let $A = n_i (f) - f_e$ and $B = n_j (f) - f_e$. Put $M = A + B - 1$; this is the number $n$ of $f'$ at the contracted vertex of $G\/e$. A short computation gives
$ 1 - C_e (f) = u h quad "with" quad h = (A B u + M)/((A u + 1)(B u + 1)). $
So $f$ is a solution over $sigma_delta (c')$, $delta != 0$, if and only if $delta = u h$ and $c'_x = f_x (1 + f_x) \/ (N_k N_l)$ for all edges $x != e$ with ends $k, l$, where $N_k = n_k$ for $k != i, j$ and
$ N_i = delta thin n_i = (A B u + M)/(B u + 1), quad quad N_j = delta thin n_j = (A B u + M)/(A u + 1). $
The right sides define an analytic map $Phi : (u, f') |-> (delta, c')$ also at $u = 0$. There $N_i = N_j = M$, so $Phi(0, f') = (0, C^(G\/e) (f'))$, and the derivative of $delta$ with respect to $u$ is $M$. Hence $Phi$ is a local homeomorphism at $(0, f')$ for every simple solution $f'$ of the system of $G\/e$. So for small $delta != 0$ the $L(G\/e)$ solutions over each point of $gamma_k$ give $L(G\/e)$ different simple solutions over the corresponding point of $sigma_delta (gamma_k)$. They have large $f_e = 1\/u$, and they move like the solutions over $gamma_k$.

_Bounded solutions._ Let $T$ be fat, $p = deg_T (i)$ and $q = deg_T (j)$. Then $T$ is leafless in $G$. Take a point of $gamma_k$, a path to $c^0$ as in the definition of reachable, and follow the solution $-1_T$ along this path. The variables $f_x$ of $e$ and of all edges that touch $e$ stay constant, because $f_x (1 + f_x) = 0$. We end in a simple solution $f$ over $c^0$ with $f_e = 0$ and $n_i = 1 - p$, $n_j = 1 - q$. Now replace $f_e = 0$ by
$ f_e = ((p - 1)(q - 1))/(p + q - 1). $
Then $f_e (1 + f_e) = (1 - p + f_e)(1 - q + f_e)$, and the new values
$ n_i = -(p (p - 1))/(p + q - 1), quad quad n_j = -(q (q - 1))/(p + q - 1) $
are nonzero. So we get a solution over $sigma_0 (c')$. It is again simple. Indeed, the equations of the edges that do not touch $e$ do not contain $f_e$, for the edges $x$ that touch $e$ we have $f_x (1 + f_x) = 0$ and #box($1 + 2 f_x != 0$), and $f_e (1 + f_e) - (1 - p + f_e)(1 - q + f_e)$ is linear in $f_e$ with the nonzero coefficient #box($p + q - 1$). Different $T$ give different solutions. They persist for small $delta$, with bounded $f_e$.

_Conclusion._ For small $delta != 0$ we have found $L(G\/e) + phi.alt = L(G)$ simple solutions over every point of $sigma_delta (gamma_k)$, uniformly by compactness. So these points are in $U(G)$ and there are no other solutions. If only couplings of edges that touch $e$ move along $gamma_k$, then $sigma_0 (gamma_k)$ is constant. So for small $delta$ each bounded solution stays near its starting point and returns to it.]

= One transposition

#stmt("Lemma 6")[Let $x$ be an edge such that $G - x$ is connected. Then some loop in $U(G)$ that moves only the coupling $c_x$ acts as a transposition.]
#proof[We use induction on the number of edges. If all edges are loops, then $G$ has one vertex, and we use Lemma 3. Otherwise $G - x$ is connected with at least two vertices, so at an end of $x$ there is an edge $e != x$ with two different ends. The graph $(G\/e) - x$ is connected, and by induction there is a loop $gamma$ in $U(G\/e)$ at some $c'$ that moves only $c'_x$ and acts as a transposition. This remains true if we translate $gamma$ by a small vector.

We need reachable points. Let $c^0$ be $0$ on $e$ and on the edges that touch $e$, and equal to $c'$ elsewhere. By (W2) with $D = 0$, the set of all $t in CC$ with $t^2 c^0 in.not U(G)$ is finite, and it does not contain $0$. So for some $t$ close to $1$ the point $t^2 c^0$ is in $U(G)$ and can be joined to $0$ by a path of points $s^2 c^0 in U(G)$. We translate $gamma$ so that it starts at $t^2 c'$. Since $x$ touches $e$, all points of the new loop are reachable, and Proposition 5 gives a loop for $G$ that moves only $c_x$ and acts as a transposition.]

= Lines

For $b = (D, w)$ the energies correspond to a line in the space of couplings. In the coordinate $t = 1\/z$ it is
#eq(3, $c_b (t)_e = (w_e^2 thin t^2)/((1 - D_i t)(1 - D_j t)) quad (e = i j), quad quad c_b (0) = 0.$)
By (W2) the set $Z_b$ of all $t$ with $1 - D_i t = 0$ for some $i$ or $c_b (t) in.not U(G)$ is finite, and $0 in.not Z_b$. Let $Gamma_b$ be the group of the permutations of the fibre over $0$ given by the loops $c_b compose gamma$, where $gamma$ is a loop in #CmZ($b$) at $0$.

#stmt("Proposition 7")[There is a nonzero polynomial $R$ with $Gamma_b = Gamma(G)$ for all $b$ with $R(b) != 0$.]
#proof[(a) _For every $b_0$ we have $Gamma_(b_0) subset.eq Gamma_b$ for all $b$ near $b_0$._ Take finitely many loops $gamma$ in #CmZ($b_0$) that give all elements of $Gamma_(b_0)$. Since $U(G)$ is open, $c_b compose gamma$ lies in $U(G)$ for $b$ near $b_0$ and is homotopic to $c_(b_0) compose gamma$ there.

(b) _The group $Gamma_b$ is the same for all $b$ outside the zero set of a nonzero polynomial $R$._ By (W1), after clearing denominators, there is a nonzero polynomial $Q(b, t)$ such that for generic $b$ every $t in Z_b$ is a zero of $Q(b, dot)$. Take such a $Q$ with least degree in $t$. Then $Q$ is not divisible by $t$, since $0 in.not Z_b$, and it has no multiple factor of positive degree in $t$. So there is a nonzero polynomial $R$ such that for $R(b) != 0$ all zeros of $Q(b, dot)$ are simple and nonzero, and their number is constant. Near a point $b_1$ with $R(b_1) != 0$ the zeros are continuous functions of $b$. So for $b$ near $b_1$ there are homeomorphisms $h_s$ of the plane, $0 <= s <= 1$, that depend continuously on $s$, fix $0$ and move the zeros for $b$ to the zeros for $b_s = (1 - s) b + s b_1$, with $h_0 = op("id")$. Let $gamma$ be a loop in #CmZ($b$) at $0$. After a homotopy it avoids the zeros of $Q(b, dot)$. Then the loops $c_(b_s) compose h_s compose gamma$ lie in $U(G)$, and for $s = 1$ this is a loop on the line of $b_1$. This gives $Gamma_b subset.eq Gamma_(b_1)$. Together with (a), $Gamma_b$ is locally constant on ${R != 0}$, which is path connected.

(c) Let $Gamma'$ be the group in (b). By (a) we have $Gamma_(b_0) subset.eq Gamma'$ for every $b_0$, because ${R != 0}$ is dense. It remains to show that every loop $c(s)$, $0 <= s <= 1$, in $U(G)$ at $0$ gives an element of $Gamma'$. For fixed $s$ the points $t^2 c(s)$ form the line of $D = 0$, $w_e = sqrt(c_e (s))$. Choose a path $p_s$ from $0$ to $1$ in the $t$-plane that avoids the bad points of this line. Let $g_s$ be the permutation of the loop that follows $c$ up to the time $s$ and returns to $0$ along $t^2 c(s)$, $t in p_s$. Another choice of $p_s$ changes $g_s$ by an element of the group of this line, which is contained in $Gamma'$. For $s'$ near $s$ we can use the same path, and then $g_(s') = g_s$. So the coset of $g_s$ modulo $Gamma'$ does not depend on $s$. For $s = 0$ it is trivial, and $g_1$ is the permutation given by the loop $c$.]

= Proof of the theorem

#stmt("Lemma 8")[Let $X$ be a finite set and let $H <= Sym(X)$ be transitive and contain a transposition. Let $Y subset.eq X$ with $|X| < 2 |Y|$, and suppose that every permutation of $Y$ is the restriction of an element of $H$. Then $H = Sym(X)$.]
#proof[Write $a tilde.op b$ if $a = b$ or the transposition $(a thin b)$ is in $H$. This is an equivalence relation, and it is invariant under $H$. So all classes have the same size, and this size is at least $2$. If the points of $Y$ were in different classes, there would be $|Y|$ classes with at least two elements, and $|X| >= 2 |Y|$. So two points of $Y$ are equivalent, and then all points of $Y$ are. The class that contains $Y$ has more than half of the elements of $X$, so it is the only one.]

#stmt("Theorem 9")[$Gamma(G) = Sym$ for every finite connected multigraph $G$.]
#proof[We use induction on the number of edges. If $L(G) = 1$, there is nothing to prove. If all edges are loops, we use Lemma 3. Otherwise let $e$ be an edge with two different ends. By induction $Gamma(G\/e) = Sym$, and by Proposition 7 there is a line $c_(b')$ of $G\/e$ with $Gamma_(b') = Sym$. For every permutation $g$ of the solutions over $0$ choose a loop $gamma_g$ on this line that gives $g$.

Let $b$ be the coefficients for $G$ that agree with $b'$, where both ends of $e$ get the value $D$ of the contracted vertex and $w$ is $0$ on $e$ and on the edges that touch $e$. For an edge $x$ that does not touch $e$ the couplings $c_b (t)_x$ and $c_(b') (t)_x$ agree. So $c_(b') (t)$ is reachable for all $t in.not Z_b$. We can choose the loops $gamma_g$ so that they avoid the finite set $Z_b$.

By Proposition 5 and Lemma 4, all permutations of a set of more than half of the sheets of $G$ come from elements of the group of $G$ at a suitable base point. This group is transitive by Lemma 2. Since $L(G) >= 2$, there is a nonempty leafless set, so $G$ is not a tree and there is an edge $x$ such that $G - x$ is connected. By Lemma 6 the group contains a transposition. Now Lemma 8 gives the claim.]

*Proof of Theorem 1.* Let $P = R$ be the polynomial of Proposition 7, and let $P(D, w) != 0$. Then $Gamma_b = Sym$ for $b = (D, w)$. Let $F$ contain $0$, all $z != 0$ with $1\/z in Z_b$, and the finitely many exceptional energies in (W2). For $z in.not F$ the admissible solutions are the solutions of (2) for $c = c_b (1\/z)$, and they are simple. So over #CmF they form the pullback of the covering of $U(G)$ under $z |-> c_b (1\/z)$, which has $L(G)$ sheets. Let $z_0 in.not F$, and let $g$ be a permutation of the fibre over $z_0$. A path from $0$ to $1\/z_0$ in #CmZ($b$) carries $g$ to an element of $Gamma_b$. So $g$ is given by a loop in #CmZ($b$) at $1\/z_0$. By a homotopy in #CmZ($b$) we can move this loop away from $0$ and from the points $1\/z$, $z in F without {0}$. Then $z = 1\/t$ gives the required loop in #CmF. #h(1fr) $square$

= Formal verification

Theorem 1 is verified in Lean 4 with Mathlib, both v4.35.0. The definitions of the system, of admissible solutions and of $L(G)$, and the proofs of (W1) and (W2), are taken from the formalization by Watanabe @watanabelean. The rest of the formal proof follows the steps above. The statement is:

#block(fill: luma(246), inset: 9pt, radius: 3pt, width: 100%, breakable: false)[
  #set text(size: 8.6pt)
  #set par(justify: false)
```lean
def HasFullMonodromy (G : Multigraph V E) (D : V → ℂ) (w : E → ℂ) : Prop :=
  ∃ F : Set ℂ, F.Finite ∧ ∃ h : IsCoveringMap (energy G D w F),
    ∀ z, Nat.card (energy G D w F ⁻¹' {z}) = leaflessCount G ∧
      Function.Surjective (h.monodromyPerm z)

theorem exists_generic_hasFullMonodromy (G : Multigraph V E) (hG : G.Connected) :
    ∃ P : MvPolynomial (E ⊕ V) ℂ, P ≠ 0 ∧
      ∀ (D : V → ℂ) (w : E → ℂ), MvPolynomial.eval (Sum.elim w D) P ≠ 0 →
        HasFullMonodromy G D w
```
]

Here `energy G D w F` is the projection $(z, V, f) |-> z$ from the space of admissible solutions with $z in.not F$ to #CmF, and `monodromyPerm` is the action of the fundamental group on a fibre, as defined in Mathlib. The theorem `conjecture161` is the special case of loopless graphs.

The proofs use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. They were also accepted by `nanoda`, a type checker that is independent of Lean.

#block(breakable: false, width: 100%)[#set par(justify: false)
#align(center, table(columns: 2, align: (left, left), stroke: none, inset: (x: 9pt, y: 3.6pt),
  table.hline(stroke: 0.7pt),
  [*In this note*], [*In Lean* (namespace `JacobiMonodromy`)],
  table.hline(stroke: 0.4pt),
  [Map $C$, simple solutions, $U(G)$], [`coupling`, `simpleSet`, `goodSet`],
  [Covering over $U(G)$, group $Gamma(G)$], [`isCoveringMap_coupling`, `loopGroup`],
  [Lemma 2], [`isPathConnected_solSet`, `exists_mem_loopGroup`],
  [Lemma 3], [`exists_loop_swap`, `exists_loop_flip`, `IsBouquet.loopGroup_eq_top`],
  [Lemma 4 (with $<=$)], [`leaflessCount_le`, `fatCount_lt`],
  [Proposition 5], [`exists_contraction`],
  [Lemma 6], [`oneSwap_of_links`],
  [Proposition 7], [`eventually_lineGroup_le`, `exists_constant_lineGroup`, `loopGroup_le`],
  [Lemma 8], [`eq_top_of_large_part`],
  [Theorem 9], [`loopGroup_eq_top_of_lines`, `exists_generic_full`],
  [Theorem 1], [`exists_generic_hasFullMonodromy`, `conjecture161`],
  table.hline(stroke: 0.7pt)))]

= Remarks

+ The word "generic" cannot be omitted. For uniform coefficients on an edge-transitive graph the component of the Green function has only two sheets @watanabe[Proposition 6.16].
+ For a disconnected graph the group is contained in the product of the groups of the components.
+ The file `EARLIER_PROOF.md` in the repository contains an earlier proof by another route, in which the transpositions come from small circles around the zeros of signed determinants $det(D - z + A)$. That proof is not formalized.
+ On 25 December 2026 we searched arXiv, Zenodo, GitHub and the web for an earlier proof of the conjecture and found none. We may have missed one.
+ The mathematics and the code were developed with AI assistance.

#set text(size: 9.2pt)
#bibliography("refs.yml", title: "References", style: "ieee")
