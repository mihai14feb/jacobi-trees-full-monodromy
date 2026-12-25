import BetheGeometry.Graph

/-!
# Scalar Gaussian BP: the covariance fixed-point system and the count `L(G)`

For a finite multigraph `G`, vertex potentials `D`, edge weights `w` and a spectral
parameter `z`, the covariance form of the scalar Gaussian BP fixed-point equations is

  `(D i - z) * v i = 1 + ∑_{e ∋ i} f e`,   `f e * (1 + f e) = w e ^ 2 * v i * v j`  (`e = ij`).

On the physical branch `v i` is the diagonal Green function `((H̃ - z)⁻¹)_{ii}` of the
periodic Jacobi operator `H̃` on the universal cover of `G`.

This file fixes the definitions and proves the zero-coupling classification:
for `w = 0` and `z ∉ {D i}` the solutions are in bijection with edge subsets `S`
(`f = -1_S`), and the admissible ones (`v i ≠ 0` for all `i`) are exactly those with
no vertex of degree one in `S`. Their number is `L(G)`, the number of leafless edge
subsets. This is the combinatorial input of the generic degree theorem in `BetheGeometry/Gaussian/GenericDegree.lean`.

A loop contributes `2 * f e` to the vertex sum, following `Multigraph.endCount`.
The graph representation allows self-loops. Individual results state any looplessness hypothesis.
-/

namespace BetheGeometry

namespace Gaussian

open Multigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- An edge subset with no vertex of degree one. -/
def Leafless (G : Multigraph V E) (S : Finset E) : Prop := ∀ v, G.deg S v ≠ 1

instance (G : Multigraph V E) : DecidablePred (Leafless G) := fun S => by
  unfold Leafless; infer_instance

/-- `L(G)`: the number of leafless edge subsets (sub-coregraphs, generalized loops). -/
def leaflessCount (G : Multigraph V E) : ℕ := (Finset.univ.filter (Leafless G)).card

/-- The sum of an edge variable over the edge ends at `i`. -/
def edgeSum {K : Type*} [Semiring K] (G : Multigraph V E) (f : E → K) (i : V) : K :=
  ∑ e, (G.endCount e i : K) * f e

variable {K : Type*} [Field K]

/-- The covariance fixed-point system of scalar Gaussian BP at spectral parameter `z`. -/
structure IsSolution (G : Multigraph V E) (D : V → K) (w : E → K) (z : K)
    (v : V → K) (f : E → K) : Prop where
  vertex : ∀ i, (D i - z) * v i = 1 + edgeSum G f i
  edge : ∀ e, f e * (1 + f e) = w e ^ 2 * v (G.fst e) * v (G.snd e)

omit [Fintype V] [DecidableEq E] in
/-- Reversing the energy and the vertex variances preserves the equations
when all Jacobi coefficients are negated. -/
theorem IsSolution.negate {G : Multigraph V E} {D : V → K} {w : E → K} {z : K}
    {v : V → K} {f : E → K} (h : IsSolution G D w z v f) :
    IsSolution G (-D) (-w) (-z) (-v) f := by
  constructor
  · intro i
    have he : ((-D) i - (-z)) * (-v) i = (D i - z) * v i := by
      simp only [Pi.neg_apply]
      ring
    exact he.trans (h.vertex i)
  · intro e
    have he : w e ^ 2 * v (G.fst e) * v (G.snd e) =
        (-w) e ^ 2 * (-v) (G.fst e) * (-v) (G.snd e) := by
      simp only [Pi.neg_apply]
      ring
    exact (h.edge e).trans he

/-- Admissible solutions: all vertex variables are nonzero. -/
def IsAdmissible (G : Multigraph V E) (D : V → K) (w : E → K) (z : K)
    (v : V → K) (f : E → K) : Prop :=
  IsSolution G D w z v f ∧ ∀ i, v i ≠ 0

/-- The edge variable `-1_S`. -/
def zeroF (S : Finset E) : E → K := fun e => if e ∈ S then -1 else 0

/-- The vertex variable of the zero-coupling solution attached to `S`. -/
def zeroV (G : Multigraph V E) (D : V → K) (z : K) (S : Finset E) : V → K :=
  fun i => (1 - (G.deg S i : K)) / (D i - z)

omit [Fintype V] in
theorem edgeSum_zeroF (G : Multigraph V E) (S : Finset E) (i : V) :
    edgeSum G (zeroF (K := K) S) i = -(G.deg S i : K) := by
  unfold edgeSum zeroF Multigraph.deg
  simp only [mul_ite, mul_neg, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_neg_distrib]
  push_cast
  rfl

omit [Fintype E] in
theorem zeroF_injective : Function.Injective (zeroF (K := K) (E := E)) := by
  intro S T h
  ext e
  have := congrFun h e
  unfold zeroF at this
  by_cases hS : e ∈ S <;> by_cases hT : e ∈ T <;> simp_all

variable {G : Multigraph V E} {D : V → K} {z : K}

omit [Fintype V] in
/-- At zero coupling every edge subset gives a solution. -/
theorem isSolution_zero (hD : ∀ i, D i ≠ z) (S : Finset E) :
    IsSolution G D 0 z (zeroV G D z S) (zeroF S) where
  vertex i := by
    have h : D i - z ≠ 0 := sub_ne_zero.2 (hD i)
    rw [edgeSum_zeroF]
    unfold zeroV
    field_simp
    ring
  edge e := by
    unfold zeroF
    by_cases h : e ∈ S <;> simp [h]

omit [Fintype V] in
/-- At zero coupling every solution comes from an edge subset. -/
theorem exists_eq_zero_of_isSolution (hD : ∀ i, D i ≠ z) {v : V → K} {f : E → K}
    (h : IsSolution G D 0 z v f) : ∃ S : Finset E, v = zeroV G D z S ∧ f = zeroF S := by
  classical
  have hf : ∀ e, f e = 0 ∨ f e = -1 := fun e => by
    have := h.edge e
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul] at this
    rcases mul_eq_zero.1 this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (eq_neg_of_add_eq_zero_right h1)
  have hfS : f = zeroF (Finset.univ.filter fun e => f e = -1) := by
    funext e
    unfold zeroF
    rcases hf e with h0 | h1
    · simp [h0]
    · simp [h1]
  refine ⟨Finset.univ.filter fun e => f e = -1, ?_, hfS⟩
  funext i
  have hi : D i - z ≠ 0 := sub_ne_zero.2 (hD i)
  have hv := h.vertex i
  rw [hfS, edgeSum_zeroF] at hv
  unfold zeroV
  rw [eq_div_iff hi, mul_comm, hv]
  ring

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The zero-coupling solution of `S` is nonzero at `i` iff `i` is not a leaf of `S`. -/
theorem zeroV_ne_zero_iff [CharZero K] (hD : ∀ i, D i ≠ z) (S : Finset E) (i : V) :
    zeroV G D z S i ≠ 0 ↔ G.deg S i ≠ 1 := by
  have hi : D i - z ≠ 0 := sub_ne_zero.2 (hD i)
  unfold zeroV
  rw [div_ne_zero_iff, sub_ne_zero]
  constructor
  · rintro ⟨h, -⟩ h1
    exact h (by rw [h1]; simp)
  · intro h
    exact ⟨fun h1 => h (by exact_mod_cast h1.symm), hi⟩

omit [Fintype V] in
/-- At zero coupling the solution of `S` is admissible iff `S` is leafless. -/
theorem isAdmissible_zero_iff [CharZero K] (hD : ∀ i, D i ≠ z) (S : Finset E) :
    IsAdmissible G D 0 z (zeroV G D z S) (zeroF S) ↔ Leafless G S := by
  unfold IsAdmissible Leafless
  simp only [isSolution_zero hD S, true_and, zeroV_ne_zero_iff hD S]

/-- **Zero-coupling count.** For `w = 0` and `z ∉ {D i}` the admissible solutions of the
Gaussian BP system are exactly the `L(G)` solutions attached to leafless edge subsets. -/
theorem ncard_admissible_zero [CharZero K] (hD : ∀ i, D i ≠ z) :
    {p : (V → K) × (E → K) | IsAdmissible G D 0 z p.1 p.2}.ncard = leaflessCount G := by
  have hinj : Function.Injective fun S : Finset E => (zeroV G D z S, zeroF (K := K) S) :=
    fun S T h => zeroF_injective (congrArg Prod.snd h)
  have hset : {p : (V → K) × (E → K) | IsAdmissible G D 0 z p.1 p.2} =
      (fun S : Finset E => (zeroV G D z S, zeroF (K := K) S)) ''
        (↑(Finset.univ.filter (Leafless G)) : Set (Finset E)) := by
    ext ⟨v, f⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and,
      Prod.mk.injEq]
    constructor
    · intro h
      obtain ⟨S, rfl, rfl⟩ := exists_eq_zero_of_isSolution hD h.1
      exact ⟨S, (isAdmissible_zero_iff hD S).1 h, rfl, rfl⟩
    · rintro ⟨S, hS, rfl, rfl⟩
      exact (isAdmissible_zero_iff hD S).2 hS
  rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  rfl

end Gaussian

end BetheGeometry
