import JacobiMonodromy.Loops
import JacobiMonodromy.Clear

/-!
# The loops act transitively

The simple admissible solutions over good couplings contain the complement of the zero set of a polynomial in the
edge variables, so they form a path connected space.
-/

set_option linter.unusedSectionVars false

namespace JacobiMonodromy

open BetheGeometry BetheGeometry.Gaussian Set Function Topology MvPolynomial
open scoped unitInterval

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Multigraph V E)

theorem exists_generic_simple : ∃ P : MvPolynomial E ℂ, P ≠ 0 ∧ ∀ f, (∀ i, numerator G f i ≠ 0) →
    eval (coupling G f) P ≠ 0 → f ∈ simpleSet G ∧ coupling G f ∈ goodSet G := by
  obtain ⟨P, hP, h⟩ := exists_generic_weak_degree G
  obtain ⟨P', hP', h'⟩ := exists_generic_encard G
  refine ⟨MvPolynomial.map (algebraMap ℚ ℂ) P * P', mul_ne_zero
    ((MvPolynomial.map_injective _ (algebraMap ℚ ℂ).injective).ne_iff' (map_zero _) |>.mpr hP) hP',
    fun f hf hc => ?_⟩
  rw [map_mul, MvPolynomial.eval_map, ← MvPolynomial.aeval_def] at hc
  refine ⟨⟨hf, (h _ (left_ne_zero_of_mul hc)).2 f ((weakResidual_eq_zero_iff G hf).mpr rfl) hf⟩, ?_⟩
  exact (h' _ (right_ne_zero_of_mul hc)).ge

/-- The numerator as a polynomial. -/
noncomputable def numPoly (i : V) : MvPolynomial E ℂ := 1 + ∑ e, C (G.endCount e i : ℂ) * X e

theorem eval_numPoly (f : E → ℂ) (i : V) : eval f (numPoly G i) = numerator G f i := by
  simp [numPoly, numerator, edgeSum]

theorem exists_good_poly : ∃ Q : MvPolynomial E ℂ, Q ≠ 0 ∧ ∀ f, eval f Q ≠ 0 →
    f ∈ simpleSet G ∧ coupling G f ∈ goodSet G := by
  obtain ⟨P, hP, h⟩ := exists_generic_simple G
  let N : MvPolynomial E ℂ := ∏ i, numPoly G i
  let A (e : E) : MvPolynomial E ℂ := X e * (1 + X e) *
    ((∏ i ∈ Finset.univ.erase (G.fst e), numPoly G i) * ∏ i ∈ Finset.univ.erase (G.snd e), numPoly G i)
  obtain ⟨M, Q, hQ⟩ := exists_clear P A (N ^ 2)
  have hN (f : E → ℂ) : eval f N = ∏ i, numerator G f i := by
    simp only [N, map_prod, eval_numPoly]
  have hA (f : E → ℂ) (hf : ∀ i, numerator G f i ≠ 0) :
      (fun e => eval f (A e) / eval f (N ^ 2)) = coupling G f := by
    funext e
    have h1 : eval f N = numerator G f (G.fst e) * ∏ i ∈ Finset.univ.erase (G.fst e), numerator G f i := by
      rw [hN, Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
    have h2 : eval f N = numerator G f (G.snd e) * ∏ i ∈ Finset.univ.erase (G.snd e), numerator G f i := by
      rw [hN, Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
    have h3 : ∏ i ∈ Finset.univ.erase (G.fst e), numerator G f i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hf i
    have h4 : ∏ i ∈ Finset.univ.erase (G.snd e), numerator G f i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hf i
    have h5 := hf (G.fst e)
    have h6 := hf (G.snd e)
    rw [map_pow, pow_two]
    nth_rewrite 1 [h1]
    rw [h2]
    simp only [A, map_mul, map_add, map_one, eval_X, map_prod, eval_numPoly, coupling]
    field_simp
  have hne (f : E → ℂ) (hf : eval f N ≠ 0) (i : V) : numerator G f i ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (hN f ▸ hf) i (Finset.mem_univ i)
  refine ⟨N * Q, ?_, fun f hf => ?_⟩
  · obtain ⟨P', hP', h'⟩ := exists_generic_encard G
    obtain ⟨c, hc⟩ := exists_eval_ne_zero (mul_ne_zero hP hP')
    rw [map_mul] at hc
    have h1 := h' c (right_ne_zero_of_mul hc)
    have h2 : (couplingMap G ⁻¹' {c}).Nonempty := by
      rw [← Set.encard_ne_zero, h1]
      exact_mod_cast (leaflessCount_pos G).ne'
    obtain ⟨f, hf⟩ := h2
    have hf' : coupling G f = c := hf
    have h3 : eval (f : E → ℂ) N ≠ 0 := by
      rw [hN]; exact Finset.prod_ne_zero_iff.mpr fun i _ => f.2.1 i
    intro h4
    have h5 := congrArg (MvPolynomial.eval (f : E → ℂ)) h4
    rw [map_mul, map_zero, hQ _ (by rw [map_pow]; exact pow_ne_zero 2 h3), hA _ f.2.1, hf'] at h5
    refine mul_ne_zero h3 (mul_ne_zero (pow_ne_zero _ ?_) (left_ne_zero_of_mul hc)) h5
    rw [map_pow]; exact pow_ne_zero 2 h3
  · rw [map_mul] at hf
    have h1 := hne f (left_ne_zero_of_mul hf)
    refine h f h1 ?_
    have h2 := right_ne_zero_of_mul hf
    rw [hQ f (by rw [map_pow]; exact pow_ne_zero 2 (left_ne_zero_of_mul hf)), hA f h1] at h2
    exact right_ne_zero_of_mul h2

theorem joinedIn_eval_ne_zero {ι : Type*} [Finite ι] {Q : MvPolynomial ι ℂ} {x y : ι → ℂ}
    (hx : eval x Q ≠ 0) (hy : eval y Q ≠ 0) : JoinedIn {z | eval z Q ≠ 0} x y := by
  have h0 : lineRestriction Q x y ≠ 0 := by
    intro h
    apply hx
    have := eval_lineRestriction Q x y 0
    rw [h] at this
    simpa using this.symm
  have hZ : {t : ℂ | (lineRestriction Q x y).eval t = 0}.Finite :=
    ((lineRestriction Q x y).roots.toFinset.finite_toSet).subset fun t ht => by
      simpa [h0] using ht
  have h1 := joinedIn_compl_finite hZ (x := 0) (y := 1)
    (by rw [mem_ofPred_eq, eval_lineRestriction]; simpa using hx)
    (by rw [mem_ofPred_eq, eval_lineRestriction]; simpa using hy)
  obtain ⟨γ, hγ⟩ := h1
  have hc : Continuous fun t : ℂ => x + t • (y - x) := by fun_prop
  refine ⟨(γ.map hc).cast (by simp) (by simp), fun s => ?_⟩
  have h2 := hγ s
  rw [mem_compl_iff, mem_ofPred_eq, eval_lineRestriction] at h2
  exact h2

/-- The simple solutions over good couplings. -/
def solSet : Set (E → ℂ) := {f | f ∈ simpleSet G ∧ coupling G f ∈ goodSet G}

theorem isOpen_solSet : IsOpen (solSet G) := by
  have h1 : IsOpen (Subtype.val '' (couplingMap G ⁻¹' goodSet G)) :=
    (isOpen_simpleSet G).isOpenMap_subtype_val _
      ((isOpen_goodSet G).preimage (isLocalHomeomorph_couplingMap G).continuous)
  convert h1 using 1
  ext f
  constructor
  · rintro ⟨h2, h3⟩; exact ⟨⟨f, h2⟩, h3, rfl⟩
  · rintro ⟨f, h3, rfl⟩; exact ⟨f.2, h3⟩

theorem isPathConnected_solSet : IsPathConnected (solSet G) := by
  obtain ⟨Q, hQ, h⟩ := exists_good_poly G
  obtain ⟨w, hw⟩ := exists_eval_ne_zero hQ
  refine ⟨w, h w hw, fun {y} hy => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_solSet G) y hy
  obtain ⟨z, hz, hzQ⟩ := (dense_eval_ne_zero hQ).inter_open_nonempty _ Metric.isOpen_ball
    ⟨y, Metric.mem_ball_self hε⟩
  have h1 : JoinedIn (solSet G) z y := (((convex_ball y ε).isPathConnected ⟨z, hz⟩).joinedIn z hz y
    (Metric.mem_ball_self hε)).mono hball
  exact ((joinedIn_eval_ne_zero hw hzQ).mono fun f hf => h f hf).trans h1

instance : PathConnectedSpace (couplingMap G ⁻¹' goodSet G) := by
  have h1 : PathConnectedSpace (solSet G) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_solSet G)
  let k : solSet G → couplingMap G ⁻¹' goodSet G := fun f => ⟨⟨f, f.2.1⟩, f.2.2⟩
  have hk : Continuous k := (continuous_subtype_val.subtype_mk _).subtype_mk _
  exact Surjective.pathConnectedSpace (f := k) (fun f => ⟨⟨f.1.1, f.1.2, f.2⟩, rfl⟩) hk

variable {G}

/-- Loops carry every solution to every other one. -/
theorem exists_mem_loopGroup {c : goodSet G} (a b : Fiber G c) : ∃ g ∈ loopGroup c, g a = b := by
  obtain ⟨γ, h⟩ := exists_loop_monodromy_eq (isCoveringMap_coupling G) (x := c) a b
  exact ⟨transportEquiv γ, transportEquiv_mem γ, h⟩

instance (c : goodSet G) : Nonempty (Fiber G c) := by
  rw [← Finite.card_pos_iff, Fiber.card_eq]
  exact leaflessCount_pos G

theorem exists_path (c d : goodSet G) : Nonempty (Path c d) := by
  obtain ⟨a⟩ := (inferInstance : Nonempty (Fiber G c))
  obtain ⟨b⟩ := (inferInstance : Nonempty (Fiber G d))
  have γ := PathConnectedSpace.somePath a.1 b.1
  exact ⟨(γ.map (isCoveringMap_coupling G).continuous).cast a.2.symm b.2.symm⟩

end JacobiMonodromy
