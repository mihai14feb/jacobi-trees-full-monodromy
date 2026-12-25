# Full symmetric monodromy for periodic Jacobi matrices on trees: the proof

This is the proof of Conjecture 16.1 of Y. Watanabe, [arXiv 2611.29381](https://arxiv.org/abs/2611.29381), for every finite connected multigraph. It is the same proof as in the [paper](paper/jacobi-trees-full-monodromy.pdf), and the Lean 4 proof in [lean/JacobiMonodromy](lean/JacobiMonodromy) follows these steps. The names of the Lean theorems are given at each statement. An earlier proof by a different route is in [EARLIER_PROOF.md](EARLIER_PROOF.md).

25 December 2026. Verified in Lean 4, not refereed.

## 1. The result

Let $`G = (V, E)`$ be a finite connected multigraph. Loops are allowed, and a loop has two ends at its vertex. Let $`D \in \mathbb{C}^V`$ and $`w \in \mathbb{C}^E`$. For an energy $`z \in \mathbb{C}`$ consider the system

```math
(D_i - z)\, V_i = 1 + \sum_{e \ni i} f_e \quad (i \in V), \qquad f_e (1 + f_e) = w_e^2\, V_i V_j \quad (e = ij \in E), \tag{1}
```

where the sum runs over the edge ends at $`i`$. A solution $`(V, f)`$ is **admissible** if all $`V_i`$ are nonzero.

A set $`S \subseteq E`$ is **leafless** if no vertex has degree one in $`S`$. Let $`L(G)`$ be the number of leafless sets. Watanabe proved that for generic $`(D, w)`$ and all but finitely many $`z`$ there are exactly $`L(G)`$ admissible solutions, and that a loop of energies can carry every solution to every other one.

> **Theorem 1.** Let $`G`$ be a finite connected multigraph. There is a nonzero polynomial $`P`$ in the variables $`(D, w)`$ such that the following holds whenever $`P(D, w) \neq 0`$. There is a finite set $`F \subset \mathbb{C}`$ such that the admissible solutions with $`z \notin F`$ form a covering of $`\mathbb{C} \setminus F`$ with $`L(G)`$ sheets, and every permutation of every fibre comes from a loop in $`\mathbb{C} \setminus F`$.
>
> Lean: `exists_generic_hasFullMonodromy`; for loopless graphs `conjecture161`.

A nonzero polynomial does not vanish at all real points, so the theorem also holds for generic real coefficients.

## 2. Couplings

For $`f \in \mathbb{C}^E`$ let $`n_i(f) = 1 + \sum_{e \ni i} f_e`$. If $`z`$ is different from all $`D_i`$, then (1) gives $`V_i = n_i(f) / (D_i - z)`$, and the admissible solutions correspond to the $`f`$ with all $`n_i(f) \neq 0`$ and

```math
C_e(f) := \frac{f_e (1 + f_e)}{n_i(f)\, n_j(f)} = c_e, \quad \text{where} \quad c_e = \frac{w_e^2}{(D_i - z)(D_j - z)} \quad (e = ij). \tag{2}
```

We study (2) for arbitrary **couplings** $`c \in \mathbb{C}^E`$. A solution $`f`$ is **simple** if all $`n_i(f) \neq 0`$ and the derivative of the map $`C`$ at $`f`$ is invertible. Near a simple solution $`C`$ is a local homeomorphism. We use two facts from Watanabe's paper. They are stated there for loopless graphs, and his [formalization](https://github.com/ywatanabex/gaussian-bp-jacobi-lean) proves them for all finite multigraphs.

- **(W1)** For $`c`$ outside the zero set of a nonzero polynomial, (2) has exactly $`L(G)`$ solutions with all $`n_i(f) \neq 0`$, and they are simple.
- **(W2)** For all $`(D, w)`$ and all but finitely many $`z`$, the system (1) has exactly $`L(G)`$ admissible solutions, and they are simple.

Let $`U(G)`$ be the set of all $`c \in \mathbb{C}^E`$ with at least $`L(G)`$ simple solutions. Simple solutions persist when $`c`$ moves a little. So $`U(G)`$ is open, and by (W1) no $`c`$ has more than $`L(G)`$ simple solutions. Hence the simple solutions form a covering of $`U(G)`$ with $`L(G)`$ sheets (Lean: `isCoveringMap_coupling`). For $`c = 0`$ the solutions are $`f_e \in \{0, -1\}`$. If $`S`$ is the set where $`f_e = -1`$, then $`n_i = 1 - \deg_S(i)`$, so the solution is admissible if and only if $`S`$ is leafless, and then it is simple. So $`0 \in U(G)`$, and the sheets over $`0`$ are labelled by the leafless sets.

Let $`\Gamma(G)`$ be the group of the permutations of the fibre over $`0`$ given by the loops in $`U(G)`$ (Lean: `loopGroup`).

> **Lemma 2.** The covering space over $`U(G)`$ is path connected. So $`U(G)`$ is path connected and $`\Gamma(G)`$ is transitive.
>
> Lean: `isPathConnected_solSet`, `exists_mem_loopGroup`.

*Proof.* The covering space is an open subset of $`\mathbb{C}^E`$. By (W1) it contains the complement of the zero set of a nonzero polynomial in $`f`$; the polynomial is nonzero because $`C`$ is a local homeomorphism at $`f = 0`$. Such a complement is dense, and it is path connected because the complex line through two of its points meets the zero set in finitely many points. An open set with a dense path connected subset is path connected. ∎

By Lemma 2 the choice of the base point does not matter: a path from $`c`$ to $`0`$ identifies the groups.

## 3. One vertex

> **Lemma 3.** If $`G`$ has only one vertex, then $`\Gamma(G) = \mathrm{Sym}`$. If $`x`$ is an edge, then some loop in $`U(G)`$ that starts at $`0`$ and moves only $`c_x`$ exchanges the sheets $`\varnothing`$ and $`\{x\}`$ and fixes all others.
>
> Lean: `exists_loop_swap`, `exists_loop_flip`, `IsBouquet.loopGroup_eq_top`.

*Proof.* All edges are loops, so all sets are leafless. Let only $`c_x = c`$ move, with $`c_y = 0`$ for $`y \neq x`$. Then $`f_y \in \{0, -1\}`$ is constant. If $`f_y = -1`$ for exactly $`m`$ edges $`y \neq x`$, then $`f = f_x`$ satisfies $`f (1 + f) = c\,(1 - 2m + 2f)^2`$. This is a quadratic equation with leading coefficient $`1 - 4c`$ and discriminant

```math
\Delta_m(c) = 1 + 4c\,(4m^2 - 1).
```

The number $`n = 1 - 2m + 2f`$ is never $`0`$, because $`n = 0`$ would give $`f \in \{0, -1\}`$ and then $`n`$ is odd. So the solutions are simple as long as $`1 - 4c \neq 0`$ and $`\Delta_m(c) \neq 0`$, and the two solutions are exchanged by a loop if and only if $`\Delta_m`$ goes an odd number of times around $`0`$. Let $`\xi = e^{2\pi i s}`$, $`0 \le s \le 1`$.

For $`c = (1 - \xi)/4`$ we have $`1 - 4c = \xi`$ and $`\Delta_m = 4m^2 - (4m^2 - 1)\,\xi`$. This goes once around $`0`$ for $`m = 0`$ and not at all for $`m \ge 1`$. So the loop exchanges $`\varnothing`$ and $`\{x\}`$ only.

For $`c = (\xi - 1)/12`$ we have $`1 - 4c = (4 - \xi)/3`$ and $`\Delta_m = 1 - r + r\,\xi`$ with $`r = (4m^2 - 1)/3`$. This goes around $`0`$ once for $`m \ge 1`$, since then $`r \ge 1`$, and not at all for $`m = 0`$. So the loop exchanges $`S`$ and $`S \cup \{x\}`$ for all nonempty $`S`$ without $`x`$, and it fixes $`\varnothing`$ and $`\{x\}`$.

The first loops give the transpositions $`(\varnothing\ \{x\})`$. Conjugation with the second loops turns $`(\varnothing\ S)`$ into $`(\varnothing\ S \cup \{x\})`$. So $`\Gamma(G)`$ contains all transpositions $`(\varnothing\ S)`$, and these generate $`\mathrm{Sym}`$. ∎

## 4. Contraction of an edge

Let $`e`$ be an edge with two different ends $`i, j`$, and let $`G/e`$ be the graph in which $`e`$ is contracted. Its edges are the edges $`x \neq e`$ of $`G`$; let $`t(x) \in \{0, 1, 2\}`$ be the number of ends of $`x`$ in $`\{i, j\}`$. We say that $`x`$ **touches** $`e`$ if $`t(x) > 0`$. For $`\delta \in \mathbb{C}`$ and $`c' \in \mathbb{C}^{E \setminus e}`$ let $`\sigma_\delta(c') \in \mathbb{C}^E`$ be the couplings

```math
c_e = 1 - \delta, \qquad c_x = \delta^{t(x)}\, c'_x \quad (x \neq e).
```

A set $`T \subseteq E \setminus e`$ is **fat** if $`\deg_T(i) \ge 2`$, $`\deg_T(j) \ge 2`$ and $`\deg_T(k) \neq 1`$ for all other vertices $`k`$. Let $`\phi`$ be the number of fat sets.

> **Lemma 4.** $`L(G) = L(G/e) + \phi`$ and $`\phi < L(G/e)`$. In particular $`L(G) < 2\,L(G/e)`$.
>
> Lean: `leaflessCount_le` (with $`\le`$ in the first claim), `fatCount_lt`, `leaflessCount_lt`.

*Proof.* Let $`p = \deg_T(i)`$ and $`q = \deg_T(j)`$ for a set $`T \subseteq E \setminus e`$ with $`\deg_T(k) \neq 1`$ at the other vertices. Then $`T`$ is leafless in $`G/e`$ if and only if $`p + q \neq 1`$. The set $`T`$ is leafless in $`G`$ if and only if $`p, q \neq 1`$, and $`T \cup \{e\}`$ is leafless in $`G`$ if and only if $`p, q \ge 1`$. At least one of these holds if and only if $`p + q \neq 1`$, and both hold if and only if $`T`$ is fat. This gives the first claim. Fat sets are leafless in $`G/e`$, and the empty set is not fat. ∎

We say that $`c'`$ is **reachable** if there is a path in $`U(G)`$ from $`0`$ to a point $`c^0`$ with $`c^0_x = c'_x`$ for all $`x`$ that do not touch $`e`$, and along the whole path the couplings of $`e`$ and of all edges that touch $`e`$ are $`0`$.

> **Proposition 5.** Let $`\gamma_1, \dots, \gamma_r`$ be loops in $`U(G/e)`$ at $`c'`$, and let all their points be reachable. Then for all small $`\delta \neq 0`$ the loops $`\sigma_\delta(\gamma_k)`$ lie in $`U(G)`$, and there is an injective map $`\varphi`$ from the solutions over $`c'`$ to the solutions over $`\sigma_\delta(c')`$ such that $`\sigma_\delta(\gamma_k)`$ acts on the image of $`\varphi`$ as $`\gamma_k`$ acts on the solutions over $`c'`$. If $`\gamma_k`$ moves only couplings of edges that touch $`e`$, then $`\sigma_\delta(\gamma_k)`$ fixes all other solutions.
>
> Lean: `exists_contraction`.

*Proof.* **Large solutions.** Let $`f`$ be a solution of (2) with $`f_e \neq 0`$. Put $`u = 1/f_e`$, let $`f'`$ be the restriction of $`f`$ to $`E \setminus e`$, and let $`A = n_i(f) - f_e`$ and $`B = n_j(f) - f_e`$. Put $`M = A + B - 1`$; this is the number $`n`$ of $`f'`$ at the contracted vertex of $`G/e`$. A short computation gives

```math
1 - C_e(f) = u h \quad \text{with} \quad h = \frac{A B u + M}{(A u + 1)(B u + 1)}.
```

So $`f`$ is a solution over $`\sigma_\delta(c')`$, $`\delta \neq 0`$, if and only if $`\delta = u h`$ and $`c'_x = f_x (1 + f_x) / (N_k N_l)`$ for all edges $`x \neq e`$ with ends $`k, l`$, where $`N_k = n_k`$ for $`k \neq i, j`$ and

```math
N_i = \delta\, n_i = \frac{A B u + M}{B u + 1}, \qquad N_j = \delta\, n_j = \frac{A B u + M}{A u + 1}.
```

The right sides define an analytic map $`\Phi : (u, f') \mapsto (\delta, c')`$ also at $`u = 0`$. There $`N_i = N_j = M`$, so $`\Phi(0, f') = (0, C^{G/e}(f'))`$, and the derivative of $`\delta`$ with respect to $`u`$ is $`M`$. Hence $`\Phi`$ is a local homeomorphism at $`(0, f')`$ for every simple solution $`f'`$ of the system of $`G/e`$. So for small $`\delta \neq 0`$ the $`L(G/e)`$ solutions over each point of $`\gamma_k`$ give $`L(G/e)`$ different simple solutions over the corresponding point of $`\sigma_\delta(\gamma_k)`$. They have large $`f_e = 1/u`$, and they move like the solutions over $`\gamma_k`$.

**Bounded solutions.** Let $`T`$ be fat, $`p = \deg_T(i)`$ and $`q = \deg_T(j)`$. Then $`T`$ is leafless in $`G`$. Take a point of $`\gamma_k`$, a path to $`c^0`$ as in the definition of reachable, and follow the solution $`-1_T`$ along this path. The variables $`f_x`$ of $`e`$ and of all edges that touch $`e`$ stay constant, because $`f_x (1 + f_x) = 0`$. We end in a simple solution $`f`$ over $`c^0`$ with $`f_e = 0`$ and $`n_i = 1 - p`$, $`n_j = 1 - q`$. Now replace $`f_e = 0`$ by

```math
f_e = \frac{(p - 1)(q - 1)}{p + q - 1}.
```

Then $`f_e (1 + f_e) = (1 - p + f_e)(1 - q + f_e)`$, and the new values

```math
n_i = -\frac{p (p - 1)}{p + q - 1}, \qquad n_j = -\frac{q (q - 1)}{p + q - 1}
```

are nonzero. So we get a solution over $`\sigma_0(c')`$. It is again simple. Indeed, the equations of the edges that do not touch $`e`$ do not contain $`f_e`$, for the edges $`x`$ that touch $`e`$ we have $`f_x (1 + f_x) = 0`$ and $`1 + 2 f_x \neq 0`$, and $`f_e (1 + f_e) - (1 - p + f_e)(1 - q + f_e)`$ is linear in $`f_e`$ with the nonzero coefficient $`p + q - 1`$. Different $`T`$ give different solutions. They persist for small $`\delta`$, with bounded $`f_e`$.

**Conclusion.** For small $`\delta \neq 0`$ we have found $`L(G/e) + \phi = L(G)`$ simple solutions over every point of $`\sigma_\delta(\gamma_k)`$, uniformly by compactness. So these points are in $`U(G)`$ and there are no other solutions. If only couplings of edges that touch $`e`$ move along $`\gamma_k`$, then $`\sigma_0(\gamma_k)`$ is constant. So for small $`\delta`$ each bounded solution stays near its starting point and returns to it. ∎

## 5. One transposition

> **Lemma 6.** Let $`x`$ be an edge such that $`G - x`$ is connected. Then some loop in $`U(G)`$ that moves only the coupling $`c_x`$ acts as a transposition.
>
> Lean: `oneSwap_of_links`.

*Proof.* We use induction on the number of edges. If all edges are loops, then $`G`$ has one vertex, and we use Lemma 3. Otherwise $`G - x`$ is connected with at least two vertices, so at an end of $`x`$ there is an edge $`e \neq x`$ with two different ends. The graph $`(G/e) - x`$ is connected, and by induction there is a loop $`\gamma`$ in $`U(G/e)`$ at some $`c'`$ that moves only $`c'_x`$ and acts as a transposition. This remains true if we translate $`\gamma`$ by a small vector.

We need reachable points. Let $`c^0`$ be $`0`$ on $`e`$ and on the edges that touch $`e`$, and equal to $`c'`$ elsewhere. By (W2) with $`D = 0`$, the set of all $`t \in \mathbb{C}`$ with $`t^2 c^0 \notin U(G)`$ is finite, and it does not contain $`0`$. So for some $`t`$ close to $`1`$ the point $`t^2 c^0`$ is in $`U(G)`$ and can be joined to $`0`$ by a path of points $`s^2 c^0 \in U(G)`$. We translate $`\gamma`$ so that it starts at $`t^2 c'`$. Since $`x`$ touches $`e`$, all points of the new loop are reachable, and Proposition 5 gives a loop for $`G`$ that moves only $`c_x`$ and acts as a transposition. ∎

## 6. Lines

For $`b = (D, w)`$ the energies correspond to a line in the space of couplings. In the coordinate $`t = 1/z`$ it is

```math
c_b(t)_e = \frac{w_e^2\, t^2}{(1 - D_i t)(1 - D_j t)} \quad (e = ij), \qquad c_b(0) = 0. \tag{3}
```

By (W2) the set $`Z_b`$ of all $`t`$ with $`1 - D_i t = 0`$ for some $`i`$ or $`c_b(t) \notin U(G)`$ is finite, and $`0 \notin Z_b`$. Let $`\Gamma_b`$ be the group of the permutations of the fibre over $`0`$ given by the loops $`c_b \circ \gamma`$, where $`\gamma`$ is a loop in $`\mathbb{C} \setminus Z_b`$ at $`0`$ (Lean: `lineGroup`).

> **Proposition 7.** There is a nonzero polynomial $`R`$ with $`\Gamma_b = \Gamma(G)`$ for all $`b`$ with $`R(b) \neq 0`$.
>
> Lean: `eventually_lineGroup_le` for (a), `exists_constant_lineGroup` for (b), `loopGroup_le` for (c).

*Proof.* **(a) For every $`b_0`$ we have $`\Gamma_{b_0} \subseteq \Gamma_b`$ for all $`b`$ near $`b_0`$.** Take finitely many loops $`\gamma`$ in $`\mathbb{C} \setminus Z_{b_0}`$ that give all elements of $`\Gamma_{b_0}`$. Since $`U(G)`$ is open, $`c_b \circ \gamma`$ lies in $`U(G)`$ for $`b`$ near $`b_0`$ and is homotopic to $`c_{b_0} \circ \gamma`$ there.

**(b) The group $`\Gamma_b`$ is the same for all $`b`$ outside the zero set of a nonzero polynomial $`R`$.** By (W1), after clearing denominators, there is a nonzero polynomial $`Q(b, t)`$ such that for generic $`b`$ every $`t \in Z_b`$ is a zero of $`Q(b, \cdot)`$. Take such a $`Q`$ with least degree in $`t`$. Then $`Q`$ is not divisible by $`t`$, since $`0 \notin Z_b`$, and it has no multiple factor of positive degree in $`t`$. So there is a nonzero polynomial $`R`$ such that for $`R(b) \neq 0`$ all zeros of $`Q(b, \cdot)`$ are simple and nonzero, and their number is constant. Near a point $`b_1`$ with $`R(b_1) \neq 0`$ the zeros are continuous functions of $`b`$. So for $`b`$ near $`b_1`$ there are homeomorphisms $`h_s`$ of the plane, $`0 \le s \le 1`$, that depend continuously on $`s`$, fix $`0`$ and move the zeros for $`b`$ to the zeros for $`b_s = (1 - s) b + s b_1`$, with $`h_0 = \mathrm{id}`$. Let $`\gamma`$ be a loop in $`\mathbb{C} \setminus Z_b`$ at $`0`$. After a homotopy it avoids the zeros of $`Q(b, \cdot)`$. Then the loops $`c_{b_s} \circ h_s \circ \gamma`$ lie in $`U(G)`$, and for $`s = 1`$ this is a loop on the line of $`b_1`$. This gives $`\Gamma_b \subseteq \Gamma_{b_1}`$. Together with (a), $`\Gamma_b`$ is locally constant on $`\{R \neq 0\}`$, which is path connected.

**(c)** Let $`\Gamma'`$ be the group in (b). By (a) we have $`\Gamma_{b_0} \subseteq \Gamma'`$ for every $`b_0`$, because $`\{R \neq 0\}`$ is dense. It remains to show that every loop $`c(s)`$, $`0 \le s \le 1`$, in $`U(G)`$ at $`0`$ gives an element of $`\Gamma'`$. For fixed $`s`$ the points $`t^2 c(s)`$ form the line of $`D = 0`$, $`w_e = \sqrt{c_e(s)}`$. Choose a path $`p_s`$ from $`0`$ to $`1`$ in the $`t`$-plane that avoids the bad points of this line. Let $`g_s`$ be the permutation of the loop that follows $`c`$ up to the time $`s`$ and returns to $`0`$ along $`t^2 c(s)`$, $`t \in p_s`$. Another choice of $`p_s`$ changes $`g_s`$ by an element of the group of this line, which is contained in $`\Gamma'`$. For $`s'`$ near $`s`$ we can use the same path, and then $`g_{s'} = g_s`$. So the coset of $`g_s`$ modulo $`\Gamma'`$ does not depend on $`s`$. For $`s = 0`$ it is trivial, and $`g_1`$ is the permutation given by the loop $`c`$. ∎

## 7. Proof of the theorem

> **Lemma 8.** Let $`X`$ be a finite set and let $`H \le \mathrm{Sym}(X)`$ be transitive and contain a transposition. Let $`Y \subseteq X`$ with $`|X| < 2\,|Y|`$, and suppose that every permutation of $`Y`$ is the restriction of an element of $`H`$. Then $`H = \mathrm{Sym}(X)`$.
>
> Lean: `eq_top_of_large_part`.

*Proof.* Write $`a \sim b`$ if $`a = b`$ or the transposition $`(a\ b)`$ is in $`H`$. This is an equivalence relation, and it is invariant under $`H`$. So all classes have the same size, and this size is at least $`2`$. If the points of $`Y`$ were in different classes, there would be $`|Y|`$ classes with at least two elements, and $`|X| \ge 2\,|Y|`$. So two points of $`Y`$ are equivalent, and then all points of $`Y`$ are. The class that contains $`Y`$ has more than half of the elements of $`X`$, so it is the only one. ∎

> **Theorem 9.** $`\Gamma(G) = \mathrm{Sym}`$ for every finite connected multigraph $`G`$.
>
> Lean: `loopGroup_eq_top_of_lines`, `exists_generic_full`.

*Proof.* We use induction on the number of edges. If $`L(G) = 1`$, there is nothing to prove. If all edges are loops, we use Lemma 3. Otherwise let $`e`$ be an edge with two different ends. By induction $`\Gamma(G/e) = \mathrm{Sym}`$, and by Proposition 7 there is a line $`c_{b'}`$ of $`G/e`$ with $`\Gamma_{b'} = \mathrm{Sym}`$. For every permutation $`g`$ of the solutions over $`0`$ choose a loop $`\gamma_g`$ on this line that gives $`g`$.

Let $`b`$ be the coefficients for $`G`$ that agree with $`b'`$, where both ends of $`e`$ get the value $`D`$ of the contracted vertex and $`w`$ is $`0`$ on $`e`$ and on the edges that touch $`e`$. For an edge $`x`$ that does not touch $`e`$ the couplings $`c_b(t)_x`$ and $`c_{b'}(t)_x`$ agree. So $`c_{b'}(t)`$ is reachable for all $`t \notin Z_b`$. We can choose the loops $`\gamma_g`$ so that they avoid the finite set $`Z_b`$.

By Proposition 5 and Lemma 4, all permutations of a set of more than half of the sheets of $`G`$ come from elements of the group of $`G`$ at a suitable base point. This group is transitive by Lemma 2. Since $`L(G) \ge 2`$, there is a nonempty leafless set, so $`G`$ is not a tree and there is an edge $`x`$ such that $`G - x`$ is connected. By Lemma 6 the group contains a transposition. Now Lemma 8 gives the claim. ∎

**Proof of Theorem 1.** Let $`P = R`$ be the polynomial of Proposition 7, and let $`P(D, w) \neq 0`$. Then $`\Gamma_b = \mathrm{Sym}`$ for $`b = (D, w)`$. Let $`F`$ contain $`0`$, all $`z \neq 0`$ with $`1/z \in Z_b`$, and the finitely many exceptional energies in (W2). For $`z \notin F`$ the admissible solutions are the solutions of (2) for $`c = c_b(1/z)`$, and they are simple. So over $`\mathbb{C} \setminus F`$ they form the pullback of the covering of $`U(G)`$ under $`z \mapsto c_b(1/z)`$, which has $`L(G)`$ sheets.

Let $`z_0 \notin F`$, and let $`g`$ be a permutation of the fibre over $`z_0`$. A path from $`0`$ to $`1/z_0`$ in $`\mathbb{C} \setminus Z_b`$ carries $`g`$ to an element of $`\Gamma_b`$. So $`g`$ is given by a loop in $`\mathbb{C} \setminus Z_b`$ at $`1/z_0`$. By a homotopy in $`\mathbb{C} \setminus Z_b`$ we can move this loop away from $`0`$ and from the points $`1/z`$, $`z \in F \setminus \{0\}`$. Then $`z = 1/t`$ gives the required loop in $`\mathbb{C} \setminus F`$. ∎
