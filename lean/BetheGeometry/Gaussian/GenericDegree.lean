import Mathlib.Data.Finsupp.Encodable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Algebra.Polynomial.Cardinal
import Mathlib.Algebra.AlgebraicCard
import BetheGeometry.Gaussian.WeakCoupling
import BetheGeometry.BP.GenericFiberProof

/-! The generic degree in the normalized scalar edge coefficients. -/

namespace BetheGeometry.Gaussian

open Multigraph MvPolynomial Matrix Filter
open scoped Topology

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Multigraph V E)

/-- The vertex numerator as a polynomial in the edge unknowns. -/
noncomputable def numeratorPolynomial {R : Type*} [CommRing R] (i : V) : MvPolynomial E R :=
  1 + ∑ e, C (G.endCount e i : R) * X e

/-- The edge equations, with `c` supplying coefficients in the coefficient ring. -/
noncomputable def weakPolynomial {R : Type*} [CommRing R] (c : E → R) (e : E) : MvPolynomial E R :=
  X e * (1 + X e) - C (c e) * numeratorPolynomial G (G.fst e) * numeratorPolynomial G (G.snd e)

private noncomputable def admissibilityPolynomial {R : Type*} [CommRing R] : MvPolynomial E R :=
  ∏ i, numeratorPolynomial G i

omit [Fintype V] [DecidableEq E] in
private theorem map_numeratorPolynomial {R S : Type*} [CommRing R] [CommRing S]
    (θ : R →+* S) (i : V) : map θ (numeratorPolynomial G i) = numeratorPolynomial G i := by
  simp [numeratorPolynomial, map_sum]

omit [Fintype V] [DecidableEq E] in
private theorem map_weakPolynomial {R S : Type*} [CommRing R] [CommRing S]
    (θ : R →+* S) (c : E → R) (e : E) : map θ (weakPolynomial G c e) = weakPolynomial G (θ ∘ c) e := by
  simp [weakPolynomial, map_numeratorPolynomial]

omit [Fintype V] [DecidableEq E] in
private theorem eval_numeratorPolynomial {K : Type*} [RCLike K] (f : E → K) (i : V) :
    eval f (numeratorPolynomial G i) = numerator G f i := by
  simp [numeratorPolynomial, numerator, edgeSum, map_sum]

omit [Fintype V] [DecidableEq E] in
private theorem eval_weakPolynomial {K : Type*} [RCLike K] (c f : E → K) (e : E) :
    eval f (weakPolynomial G c e) = weakResidual G c f e := by
  simp [weakPolynomial, weakResidual, eval_numeratorPolynomial]

omit [Fintype V] in
private theorem pderiv_numeratorPolynomial {R : Type*} [CommRing R] (i : V) (j : E) :
    pderiv j (numeratorPolynomial G i : MvPolynomial E R) = C (G.endCount j i : R) := by
  classical
  simp [numeratorPolynomial, map_sum, Derivation.leibniz, pderiv_X, Pi.single_apply,
    mul_ite, eq_comm]

/-- The Jacobian of the normalized edge equations with respect to the edge unknowns. -/
noncomputable def weakJacobian (c f : E → ℂ) : Matrix E E ℂ :=
  Matrix.of fun e j => (if e = j then 1 + 2 * f e else 0) -
    c e * ((G.endCount j (G.fst e) : ℂ) * numerator G f (G.snd e) +
      (G.endCount j (G.snd e) : ℂ) * numerator G f (G.fst e))

omit [Fintype V] in
private theorem weakJacobian_eq (c f : E → ℂ) :
    weakJacobian G c f = Matrix.of fun e j => eval f (pderiv j (weakPolynomial G c e)) := by
  ext e j
  by_cases h : e = j <;>
    simp [weakJacobian, weakPolynomial, Derivation.leibniz, pderiv_numeratorPolynomial,
      pderiv_X, Pi.single_apply, h, eval_numeratorPolynomial] <;> ring

omit [Fintype V] in
private theorem continuous_weakJacobian :
    Continuous (fun p : (E → ℂ) × (E → ℂ) => weakJacobian G p.1 p.2) := by
  apply continuous_matrix
  intro e j
  have hc' : Continuous (fun p : (E → ℂ) × (E → ℂ) => p.1 e) :=
    (continuous_apply e).comp continuous_fst
  have hf' (i : E) : Continuous (fun p : (E → ℂ) × (E → ℂ) => p.2 i) :=
    (continuous_apply i).comp continuous_snd
  have hN (i : V) : Continuous (fun p : (E → ℂ) × (E → ℂ) => numerator G p.2 i) := by
    unfold numerator edgeSum
    exact continuous_const.add (continuous_finsetSum _ fun a _ => continuous_const.mul (hf' a))
  have hEdge : Continuous (fun p : (E → ℂ) × (E → ℂ) =>
      p.1 e * ((G.endCount j (G.fst e) : ℂ) * numerator G p.2 (G.snd e) +
        (G.endCount j (G.snd e) : ℂ) * numerator G p.2 (G.fst e))) :=
    hc'.mul ((continuous_const.mul (hN _)).add (continuous_const.mul (hN _)))
  have hDiag : Continuous (fun p : (E → ℂ) × (E → ℂ) => if e = j then 1 + 2 * p.2 e else 0) := by
    split_ifs
    · exact continuous_const.add (continuous_const.mul (hf' e))
    · exact continuous_const
  exact hDiag.sub hEdge

omit [Fintype V] in
private theorem weakJacobian_zero_det_ne_zero (S : Finset E) :
    (weakJacobian G 0 (zeroF S)).det ≠ 0 := by
  have h : weakJacobian G 0 (zeroF S) = Matrix.diagonal (fun e => 1 + 2 * zeroF S e) := by
    ext i j
    by_cases he : i = j <;> simp [weakJacobian, Matrix.diagonal, he]
  rw [h, Matrix.det_diagonal]
  refine Finset.prod_ne_zero_iff.mpr fun e _ => ?_
  by_cases he : e ∈ S <;> simp [zeroF, he]
  norm_num

private theorem eventually_weakJacobian_det_ne_zero {c : ℂ → E → ℂ}
    (hc : AnalyticAt ℂ c 0) (hc₀ : c 0 = 0) :
    ∀ᶠ t in 𝓝 0, ∀ f, weakResidual G (c t) f = 0 → (weakJacobian G (c t) f).det ≠ 0 := by
  obtain ⟨f, hf₀, hfR⟩ := exists_weakCoupling_branches G hc hc₀
  have hS (S : Finset E) : ∀ᶠ t in 𝓝 0, (weakJacobian G (c t) (f S t)).det ≠ 0 := by
    have hd : Continuous (fun p : (E → ℂ) × (E → ℂ) => (weakJacobian G p.1 p.2).det) :=
      (continuous_weakJacobian G).matrix_det
    have ht : ContinuousAt (fun t => (c t, f S t)) 0 :=
      hc.continuousAt.prodMk (hf₀ S).2.continuousAt
    have hn : (weakJacobian G (c 0) (f S 0)).det ≠ 0 := by
      rw [hc₀, (hf₀ S).1]
      exact weakJacobian_zero_det_ne_zero G S
    exact (hd.continuousAt.comp' ht).eventually_ne hn
  filter_upwards [hfR, Filter.eventually_all.mpr hS] with t ht hn
  intro y hy
  obtain ⟨S, rfl⟩ := (ht.2.1 y).mp hy
  exact hn S

omit [DecidableEq E] in
private theorem exists_algebraicIndependent_complex : ∃ c : E → ℂ, AlgebraicIndependent ℚ c := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hC : Cardinal.aleph0 < Cardinal.mk ℂ := by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  have hcard := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' Subtype.val hs
    Cardinal.mk_le_aleph0 hC
  have hsinf : s.Infinite := Cardinal.aleph0_le_mk_set.mp (hcard ▸ hC.le)
  let emb := Set.Infinite.natEmbedding s hsinf
  let k (e : E) : s := emb (Fintype.equivFin E e).val
  have hk : Function.Injective k :=
    emb.injective.comp (Fin.val_injective.comp (Fintype.equivFin E).injective)
  exact ⟨fun e => (k e : ℂ), hs.1.comp k hk⟩

omit [Fintype E] [DecidableEq E] in
private theorem aeval_rational_scale_injective {c : E → ℂ} (hc : AlgebraicIndependent ℚ c)
    {a : ℚ} (ha : a ≠ 0) :
    Function.Injective (aeval (R := ℚ) (fun e => (a : ℂ) * c e)) := by
  let scale (q : ℚ) : MvPolynomial E ℚ →ₐ[ℚ] MvPolynomial E ℚ :=
    aeval (fun e => C q * X e)
  have hscale : Function.Injective (scale a) := by
    have h : (scale a⁻¹).comp (scale a) = AlgHom.id ℚ _ := by
      apply MvPolynomial.algHom_ext
      intro e
      simp only [AlgHom.comp_apply, AlgHom.id_apply, scale, aeval_X, map_mul, aeval_C,
        MvPolynomial.algebraMap_eq]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]
    exact Function.LeftInverse.injective
      (show Function.LeftInverse (scale a⁻¹) (scale a) from fun p => DFunLike.congr_fun h p)
  have hcomp : aeval (R := ℚ) (fun e => (a : ℂ) * c e) =
      (aeval c).comp (scale a) := by
    apply MvPolynomial.algHom_ext
    intro e
    simp [scale, aeval_X]
  rw [hcomp]
  exact (algebraicIndependent_iff_injective_aeval.mp hc).comp hscale

omit [DecidableEq E] in
/-- The empty edge set is leafless. -/
theorem leaflessCount_pos : 0 < leaflessCount G :=
  Finset.card_pos.mpr ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by simp⟩⟩

private theorem exists_generic_weak_fiber :
    ∃ c : E → ℂ, Function.Injective (aeval (R := ℚ) c) ∧
      Nat.card {f : E → ℂ // weakResidual G c f = 0 ∧ ∀ i, numerator G f i ≠ 0} = leaflessCount G ∧
      ∀ f, weakResidual G c f = 0 → (weakJacobian G c f).det ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_algebraicIndependent_complex (E := E)
  let c (t : ℂ) (e : E) := t * a e
  have hc : AnalyticAt ℂ c 0 := analyticAt_pi_iff.mpr fun e => analyticAt_id.mul analyticAt_const
  have hc₀ : c 0 = 0 := by funext e; simp [c]
  have ht := (eventually_card_weakCoupling_admissible G hc hc₀).and
    (eventually_weakJacobian_det_ne_zero G hc hc₀)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp ht
  obtain ⟨q, hq, hqr⟩ := exists_rat_btwn hr
  have hmem : (q : ℂ) ∈ Metric.ball 0 r := by
    simpa [Metric.mem_ball, dist_zero_right, Complex.norm_ratCast, abs_of_pos hq] using hqr
  have hq₀ : q ≠ 0 := by exact_mod_cast hq.ne'
  exact ⟨c q, aeval_rational_scale_injective ha hq₀, hball _ hmem⟩

/-- Outside the zero locus of a nonzero rational polynomial in the normalized
edge coefficients, the scalar Gaussian system has `L(G)` admissible complex
solutions, each with invertible edge Jacobian. -/
theorem exists_generic_weak_degree :
    ∃ P : MvPolynomial E ℚ, P ≠ 0 ∧ ∀ c : E → ℂ, aeval c P ≠ 0 →
      Nat.card {f : E → ℂ // weakResidual G c f = 0 ∧ ∀ i, numerator G f i ≠ 0} = leaflessCount G ∧
      ∀ f, weakResidual G c f = 0 → (∀ i, numerator G f i ≠ 0) →
        (weakJacobian G c f).det ≠ 0 := by
  classical
  let pol := weakPolynomial G (fun e => X e : E → MvPolynomial E ℚ)
  let den : MvPolynomial E (MvPolynomial E ℚ) := admissibilityPolynomial G
  let θ (c : E → ℂ) := (aeval (R := ℚ) c).toRingHom
  have hpol (c : E → ℂ) (e : E) : map (θ c) (pol e) = weakPolynomial G c e := by
    rw [map_weakPolynomial]
    have h : θ c ∘ (fun e => X e) = c := funext fun e => aeval_X c e
    rw [h]
  have heq (c : E → ℂ) (f : E → ℂ) :
      ((∀ e, eval f (map (θ c) (pol e)) = 0) ∧ eval f (map (θ c) den) ≠ 0) ↔
      (weakResidual G c f = 0 ∧ ∀ i, numerator G f i ≠ 0) := by
    simp [hpol, eval_weakPolynomial, den, admissibilityPolynomial, map_prod, map_numeratorPolynomial,
      eval_numeratorPolynomial, Finset.prod_ne_zero_iff, _root_.funext_iff]
  let equiv (c : E → ℂ) := Equiv.subtypeEquivRight (heq c)
  have hsimple (c f : E → ℂ) :
      BP.IsSimpleAt pol (θ c) f ↔ (weakJacobian G c f).det ≠ 0 := by
    rw [BP.IsSimpleAt, weakJacobian_eq]
    simp only [hpol]
  obtain ⟨c₀, hc₀, hcard, hreg⟩ := exists_generic_weak_fiber G
  have hfin : Finite {f : E → ℂ // weakResidual G c₀ f = 0 ∧ ∀ i, numerator G f i ≠ 0} :=
    Nat.finite_of_card_ne_zero (hcard ▸ (leaflessCount_pos G).ne')
  have hf : Finite (BP.SystemSolutions pol den (θ c₀)) := Finite.of_equiv _ (equiv c₀).symm
  obtain ⟨P, hP, hPspec⟩ := BP.generic_fiber_constancy pol den (leaflessCount G) (θ c₀) hc₀ hf
    ((Nat.card_congr (equiv c₀)).trans hcard) (fun y => (hsimple c₀ y.1).mpr (hreg y.1 ((heq _ _).mp y.2).1))
  refine ⟨P, hP, fun c hc => ?_⟩
  obtain ⟨hcount, hs⟩ := hPspec ℂ (θ c) hc
  exact ⟨(Nat.card_congr (equiv c)).symm.trans hcount,
    fun f hf hn => (hsimple c f).mp (hs ⟨f, (heq c f).mpr ⟨hf, hn⟩⟩)⟩

/-- Normalized edge coefficients at spectral parameter zero and diagonal `d`. -/
noncomputable def normalizedCoefficient (d : V → ℂ) (w : E → ℂ) (e : E) : ℂ :=
  w e ^ 2 / (d (G.fst e) * d (G.snd e))

private noncomputable def diagonalProduct : MvPolynomial (E ⊕ V) ℚ := ∏ i : V, X (Sum.inr i)

private noncomputable def edgeCoefficientNumerator (e : E) : MvPolynomial (E ⊕ V) ℚ :=
  X (Sum.inl e) ^ 2 * (∏ i ∈ Finset.univ.erase (G.fst e), X (Sum.inr i)) *
    (∏ i ∈ Finset.univ.erase (G.snd e), X (Sum.inr i))

omit [Fintype E] [DecidableEq E] in
private theorem eval_edgeCoefficientNumerator (d : V → ℂ) (w : E → ℂ)
    (hd : ∀ i, d i ≠ 0) (e : E) :
    aeval (Sum.elim w d) (edgeCoefficientNumerator G e) =
      (aeval (Sum.elim w d) (diagonalProduct (V := V) (E := E))) ^ 2 * normalizedCoefficient G d w e := by
  simp only [edgeCoefficientNumerator, diagonalProduct, normalizedCoefficient, map_mul, map_pow,
    map_prod, aeval_X, Sum.elim_inl, Sum.elim_inr]
  have h (i : V) : (∏ j ∈ Finset.univ.erase i, d j) = (∏ j, d j) / d i :=
    (eq_div_iff (hd i)).mpr (Finset.prod_erase_mul _ _ (Finset.mem_univ i))
  rw [h, h]
  field_simp [hd]

omit [Fintype E] [DecidableEq E] in
private theorem exists_clearNormalizedDenominators (P : MvPolynomial E ℚ) :
    ∃ (n : ℕ) (A : MvPolynomial (E ⊕ V) ℚ), ∀ (d : V → ℂ) (w : E → ℂ), (∀ i, d i ≠ 0) →
      aeval (Sum.elim w d) A =
        (aeval (Sum.elim w d) (diagonalProduct (V := V) (E := E)) ^ 2) ^ n *
          aeval (normalizedCoefficient G d w) P := by
  let D : MvPolynomial (E ⊕ V) ℚ := diagonalProduct ^ 2
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, C a, fun d w _ => ?_⟩
    simp only [pow_zero, one_mul, aeval_C]
  | add P Q hP hQ =>
    obtain ⟨m, A, hA⟩ := hP
    obtain ⟨n, B, hB⟩ := hQ
    refine ⟨m + n, D ^ n * A + D ^ m * B, fun d w hd => ?_⟩
    simp only [map_add, map_mul, map_pow, D, hA d w hd, hB d w hd, pow_add]
    ring
  | mul_X P e hP =>
    obtain ⟨m, A, hA⟩ := hP
    refine ⟨m + 1, A * edgeCoefficientNumerator G e, fun d w hd => ?_⟩
    rw [map_mul, hA d w hd, eval_edgeCoefficientNumerator G d w hd, map_mul, aeval_X, pow_succ]
    ring

omit [Fintype V] [DecidableEq E] in
private theorem normalized_solution_iff (D : V → ℂ) (w : E → ℂ) (z : ℂ)
    (hd : ∀ i, D i - z ≠ 0) (v : V → ℂ) (f : E → ℂ) :
    IsAdmissible G D w z v f ↔
      (v = fun i => numerator G f i / (D i - z)) ∧
        weakResidual G (normalizedCoefficient G (fun i => D i - z) w) f = 0 ∧
        ∀ i, numerator G f i ≠ 0 := by
  have he (e : E) :
      w e ^ 2 * (numerator G f (G.fst e) / (D (G.fst e) - z)) *
        (numerator G f (G.snd e) / (D (G.snd e) - z)) =
      normalizedCoefficient G (fun i => D i - z) w e *
        numerator G f (G.fst e) * numerator G f (G.snd e) := by
    unfold normalizedCoefficient
    field_simp [hd]
  constructor
  · rintro ⟨h, hv⟩
    have hv' : v = fun i => numerator G f i / (D i - z) := by
      funext i
      exact (eq_div_iff (hd i)).mpr (by rw [mul_comm]; exact h.vertex i)
    refine ⟨hv', ?_, fun i => (div_ne_zero_iff.mp (congrFun hv' i ▸ hv i)).1⟩
    funext e
    have h' := h.edge e
    rw [hv'] at h'
    exact sub_eq_zero.mpr (h'.trans (he e))
  · rintro ⟨rfl, hf, hnum⟩
    refine ⟨⟨fun i => mul_div_cancel₀ _ (hd i), fun e => ?_⟩, fun i => div_ne_zero (hnum i) (hd i)⟩
    exact (sub_eq_zero.mp (congrFun hf e)).trans (he e).symm

omit [Fintype V] [DecidableEq E] in
private noncomputable def normalizedCovarianceEquiv (D : V → ℂ) (w : E → ℂ) (z : ℂ)
    (hd : ∀ i, D i - z ≠ 0) :
    {x : (V → ℂ) × (E → ℂ) // IsAdmissible G D w z x.1 x.2} ≃
      {f : E → ℂ // weakResidual G (normalizedCoefficient G (fun i => D i - z) w) f = 0 ∧
        ∀ i, numerator G f i ≠ 0} :=
  { toFun := fun x => ⟨x.1.2, ((normalized_solution_iff G D w z hd _ _).mp x.2).2⟩
    invFun := fun f => ⟨⟨fun i => numerator G f.1 i / (D i - z), f.1⟩,
      (normalized_solution_iff G D w z hd _ _).mpr ⟨rfl, f.2⟩⟩
    left_inv := fun x => Subtype.ext
      (Prod.ext ((normalized_solution_iff G D w z hd _ _).mp x.2).1.symm rfl)
    right_inv := fun _ => rfl }

/-- Generic scalar covariance degree in the vertex potentials and edge weights.
The exceptional polynomial includes the diagonals `D_i - z`, so elimination
of the vertex equations identifies the simple reduced roots with covariance solutions. -/
theorem exists_generic_covariance_degree :
    ∃ P : MvPolynomial (E ⊕ V) ℚ, P ≠ 0 ∧
      ∀ (D : V → ℂ) (w : E → ℂ) (z : ℂ), aeval (Sum.elim w (fun i => D i - z)) P ≠ 0 →
      (∀ i, D i - z ≠ 0) ∧
      Nat.card {x : (V → ℂ) × (E → ℂ) // IsAdmissible G D w z x.1 x.2} = leaflessCount G ∧
      ∀ v f, IsAdmissible G D w z v f →
        (weakJacobian G (normalizedCoefficient G (fun i => D i - z) w) f).det ≠ 0 := by
  classical
  obtain ⟨p, hp, hdegree⟩ := exists_generic_weak_degree G
  obtain ⟨n, A, hA⟩ := exists_clearNormalizedDenominators G p
  let P := diagonalProduct (V := V) (E := E) * A
  have hP : P ≠ 0 := by
    obtain ⟨c, hc⟩ := exists_algebraicIndependent_complex (E := E)
    have hc' : aeval c p ≠ 0 :=
      fun h => hp ((algebraicIndependent_iff_injective_aeval.mp hc) (h.trans (map_zero _).symm))
    choose w hw using fun e => IsAlgClosed.exists_pow_nat_eq (c e) (by decide : 0 < 2)
    have hnorm : normalizedCoefficient G (fun _ => 1) w = c := by
      funext e
      simpa [normalizedCoefficient] using hw e
    intro h
    apply hc'
    have h₀ := congrArg (aeval (Sum.elim w (fun _ : V => (1 : ℂ)))) h
    simpa [P, diagonalProduct, map_prod, aeval_X, hA (fun _ => 1) w (fun _ => one_ne_zero), hnorm] using h₀
  refine ⟨P, hP, fun D w z h => ?_⟩
  let d (i : V) := D i - z
  have hD : aeval (Sum.elim w d) (diagonalProduct (V := V) (E := E)) ≠ 0 := by
    intro hzero
    apply h
    change aeval (Sum.elim w d) P = 0
    simp [P, hzero]
  have hd : ∀ i, d i ≠ 0 := by
    simpa [diagonalProduct, map_prod, aeval_X, Finset.prod_ne_zero_iff] using hD
  have hc : aeval (normalizedCoefficient G d w) p ≠ 0 := by
    intro hz
    apply h
    change aeval (Sum.elim w d) P = 0
    simp [P, hA d w hd, hz]
  obtain ⟨hn, hs⟩ := hdegree _ hc
  let hF := normalizedCovarianceEquiv G D w z hd
  exact ⟨hd, (Nat.card_congr hF).trans hn, fun v f h' =>
    let he := ((normalized_solution_iff G D w z hd v f).mp h').2
    hs f he.1 he.2⟩

omit [Fintype V] in
/-- Invertibility of the reduced Jacobian implies simplicity of the
full covariance solution. The only simultaneous infinitesimal variation
of the vertex and edge equations is zero. -/
theorem covariance_linearization_eq_zero (D : V → ℂ) (w : E → ℂ) (z : ℂ)
    (hd : ∀ i, D i - z ≠ 0) {v : V → ℂ} {f : E → ℂ}
    (h : IsSolution G D w z v f)
    (hdet : (weakJacobian G (normalizedCoefficient G (fun i => D i - z) w) f).det ≠ 0)
    (dv : V → ℂ) (df : E → ℂ)
    (hvertex : ∀ i, (D i - z) * dv i = edgeSum G df i)
    (hedge : ∀ e, (1 + 2 * f e) * df e =
      w e ^ 2 * (dv (G.fst e) * v (G.snd e) + v (G.fst e) * dv (G.snd e))) :
    dv = 0 ∧ df = 0 := by
  let d (i : V) := D i - z
  let c := normalizedCoefficient G d w
  let J := weakJacobian G c f
  have hJ : J *ᵥ df = 0 := by
    funext e
    let i := G.fst e
    let j := G.snd e
    have hrow :
        (J *ᵥ df) e = (1 + 2 * f e) * df e -
          c e * (edgeSum G df i * numerator G f j + edgeSum G df j * numerator G f i) := by
      change (∑ a, J e a * df a) = _
      have hterm (a : E) : J e a * df a =
          (if e = a then (1 + 2 * f e) * df e else 0) -
            c e * (((G.endCount a i : ℂ) * df a) * numerator G f j +
              ((G.endCount a j : ℂ) * df a) * numerator G f i) := by
        by_cases ha : e = a
        · subst a
          simp only [J, weakJacobian, Matrix.of_apply, ↓reduceIte]
          change (1 + 2 * f e - c e * _) * df e = _
          ring
        · simp only [J, weakJacobian, Matrix.of_apply, ha, ↓reduceIte]
          ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul]
      simp [edgeSum]
    have hv (a : V) : numerator G f a = d a * v a := (h.vertex a).symm
    have hvar (a : V) : edgeSum G df a = d a * dv a := (hvertex a).symm
    have he : c e * (edgeSum G df i * numerator G f j + edgeSum G df j * numerator G f i) =
        w e ^ 2 * (dv i * v j + v i * dv j) := by
      rw [hvar, hvar, hv, hv]
      change w e ^ 2 / (d i * d j) * (d i * dv i * (d j * v j) + d j * dv j * (d i * v i)) = _
      field_simp [show d i ≠ 0 from hd i, show d j ≠ 0 from hd j]
    change (J *ᵥ df) e = 0
    rw [hrow, he]
    exact sub_eq_zero.mpr (hedge e)
  have hinj : Function.Injective J.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det J).mpr (isUnit_iff_ne_zero.mpr hdet))
  have hf : df = 0 := hinj (hJ.trans (mulVec_zero J).symm)
  refine ⟨funext fun i => ?_, hf⟩
  have he := hvertex i
  rw [hf, show edgeSum G (0 : E → ℂ) i = 0 by simp [edgeSum]] at he
  exact (mul_eq_zero.mp he).resolve_left (hd i)

/-- The edge equations with polynomial coefficients in the spectral energy. -/
noncomputable def spectralEdgePolynomial {R : Type*} [CommRing R]
    (D : V → R) (w : E → R) (e : E) : MvPolynomial E (Polynomial R) :=
  C ((Polynomial.C (D (G.fst e)) - Polynomial.X) *
      (Polynomial.C (D (G.snd e)) - Polynomial.X)) * X e * (1 + X e) -
    C (Polynomial.C (w e ^ 2)) * numeratorPolynomial G (G.fst e) * numeratorPolynomial G (G.snd e)

omit [Fintype V] [DecidableEq E] in
private theorem map_spectralEdgePolynomial {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (D : V → R) (w : E → R) (e : E) :
    map (Polynomial.mapRingHom φ) (spectralEdgePolynomial G D w e) =
      spectralEdgePolynomial G (φ ∘ D) (φ ∘ w) e := by
  simp [spectralEdgePolynomial, map_numeratorPolynomial, map_pow]

omit [Fintype V] [DecidableEq E] in
private theorem map_spectralEdgePolynomial_eval {R : Type*} [CommRing R]
    (φ : R →+* ℂ) (D : V → R) (w : E → R) (z : ℂ)
    (hD : ∀ i, φ (D i) - z ≠ 0) (e : E) :
    map (Polynomial.eval₂RingHom φ z) (spectralEdgePolynomial G D w e) =
      C ((φ (D (G.fst e)) - z) * (φ (D (G.snd e)) - z)) *
        weakPolynomial G (normalizedCoefficient G (fun i => φ (D i) - z) (φ ∘ w)) e := by
  let a := (φ (D (G.fst e)) - z) * (φ (D (G.snd e)) - z)
  let c := normalizedCoefficient G (fun i => φ (D i) - z) (φ ∘ w)
  have ha : a * c e = φ (w e) ^ 2 := by
    exact mul_div_cancel₀ _ (mul_ne_zero (hD _) (hD _))
  have hA : (C (φ (D (G.fst e))) - C z : MvPolynomial E ℂ) *
      (C (φ (D (G.snd e))) - C z) = C a := by
    simp only [a, map_mul, map_sub]
  simp only [spectralEdgePolynomial, map_mul, map_sub, map_add, map_one, map_C, map_X,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
    map_numeratorPolynomial, map_pow, hA]
  change C a * X e * (1 + X e) - C (φ (w e)) ^ 2 *
    numeratorPolynomial G (G.fst e) * numeratorPolynomial G (G.snd e) =
      C a * weakPolynomial G c e
  have hmul : (C a : MvPolynomial E ℂ) * C (c e) = C (φ (w e)) ^ 2 := by
    rw [← map_mul, ha, map_pow]
  rw [weakPolynomial]
  linear_combination (numeratorPolynomial G (G.fst e) * numeratorPolynomial G (G.snd e)) * hmul

omit [DecidableEq E] in
private noncomputable def spectralEdgeSolutions_equiv {R : Type*} [CommRing R]
    (φ : R →+* ℂ) (D : V → R) (w : E → R) (z : ℂ)
    (hD : ∀ i, φ (D i) - z ≠ 0) :
    BP.SystemSolutions (spectralEdgePolynomial G D w) (admissibilityPolynomial G)
      (Polynomial.eval₂RingHom φ z) ≃
      {f : E → ℂ // weakResidual G
        (normalizedCoefficient G (fun i => φ (D i) - z) (φ ∘ w)) f = 0 ∧
        ∀ i, numerator G f i ≠ 0} := by
  apply Equiv.subtypeEquivRight
  intro f
  have ha (e : E) : (φ (D (G.fst e)) - z) * (φ (D (G.snd e)) - z) ≠ 0 :=
    mul_ne_zero (hD _) (hD _)
  simp [map_spectralEdgePolynomial_eval G φ D w z hD, eval_weakPolynomial, ha, admissibilityPolynomial,
    map_prod, map_numeratorPolynomial, eval_numeratorPolynomial, Finset.prod_ne_zero_iff, funext_iff]

omit [Fintype V] in
private theorem spectralEdgeSimple_iff {R : Type*} [CommRing R]
    (φ : R →+* ℂ) (D : V → R) (w : E → R) (z : ℂ)
    (hD : ∀ i, φ (D i) - z ≠ 0) (f : E → ℂ) :
    BP.IsSimpleAt (spectralEdgePolynomial G D w) (Polynomial.eval₂RingHom φ z) f ↔
      (weakJacobian G (normalizedCoefficient G (fun i => φ (D i) - z) (φ ∘ w)) f).det ≠ 0 := by
  let a (e : E) := (φ (D (G.fst e)) - z) * (φ (D (G.snd e)) - z)
  let c := normalizedCoefficient G (fun i => φ (D i) - z) (φ ∘ w)
  have hJ : (Matrix.of fun e j => eval f (pderiv j
      (map (Polynomial.eval₂RingHom φ z) (spectralEdgePolynomial G D w e)))) =
        Matrix.diagonal a * weakJacobian G c f := by
    ext e j
    rw [diagonal_mul, weakJacobian_eq]
    simp [map_spectralEdgePolynomial_eval G φ D w z hD, Derivation.leibniz, a, c]
  unfold BP.IsSimpleAt
  rw [hJ, det_mul, det_diagonal, mul_ne_zero_iff]
  have ha : (∏ e, a e) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e _ => mul_ne_zero (hD _) (hD _)
  simp [ha, c]

private theorem exists_injective_eval_near_infinity {R : Type*} [CommRing R] [Countable R]
    (φ : R →+* ℂ) (hφ : Function.Injective φ) {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ, 0 < t ∧ t < r ∧ Function.Injective (Polynomial.eval₂RingHom φ ((t : ℂ)⁻¹)) := by
  classical
  let _ : Countable (Polynomial R) := Polynomial.toFinsupp_injective.countable
  let bad : Set ℂ := ⋃ p : {p : Polynomial R // p ≠ 0}, {z | (p.1.map φ).IsRoot z}
  have hbad : bad.Countable := Set.countable_iUnion fun p =>
    (Polynomial.finite_setOfPred_isRoot (p := p.1.map φ)
      (fun h => p.2 (Polynomial.map_injective φ hφ (h.trans (Polynomial.map_zero φ).symm)))).countable
  let k (t : ℝ) : ℂ := (t : ℂ)⁻¹
  have hk : Function.Injective k := inv_injective.comp Complex.ofReal_injective
  have hn : ¬ Set.Ioo (0 : ℝ) r ⊆ k ⁻¹' bad := fun hs =>
    hr.not_ge (Cardinal.Real.Ioo_countable_iff.mp ((hbad.preimage hk).mono hs))
  obtain ⟨t, ht, htBad⟩ := Set.not_subset.mp hn
  refine ⟨t, ht.1, ht.2, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra! hn
  apply htBad
  apply Set.mem_iUnion.mpr
  refine ⟨⟨p, hn⟩, ?_⟩
  change (p.map φ).eval (k t) = 0
  rw [Polynomial.eval_map]
  exact hp

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
private theorem infinityCoefficient_eq_normalized (D : V → ℂ) (w : E → ℂ)
    {t : ℂ} (ht : t ≠ 0) (e : E) :
    infinityCoefficient G D w t e = normalizedCoefficient G (fun i => D i - t⁻¹) w e := by
  have h (i : V) : t * D i - 1 = t * (D i - t⁻¹) := by rw [mul_sub, mul_inv_cancel₀ ht]
  unfold infinityCoefficient normalizedCoefficient
  rw [h, h]
  have hr : (t * (D (G.fst e) - t⁻¹)) * (t * (D (G.snd e) - t⁻¹)) =
      t ^ 2 * ((D (G.fst e) - t⁻¹) * (D (G.snd e) - t⁻¹)) := by ring
  rw [hr, mul_div_mul_left _ _ (pow_ne_zero _ ht)]

private theorem exists_spectral_fiber_over_countable_ring {R : Type*} [CommRing R] [Countable R]
    (φ : R →+* ℂ) (hφ : Function.Injective φ) (D : V → R) (w : E → R) :
    ∃ z : ℂ, ∃ _hθ : Function.Injective (Polynomial.eval₂RingHom φ z),
      let F := BP.SystemSolutions (spectralEdgePolynomial G D w) (admissibilityPolynomial G)
        (Polynomial.eval₂RingHom φ z)
      Finite F ∧ Nat.card F = leaflessCount G ∧ ∀ y : F,
        BP.IsSimpleAt (spectralEdgePolynomial G D w) (Polynomial.eval₂RingHom φ z) y.1 := by
  let d := φ ∘ D
  let ω := φ ∘ w
  let c := infinityCoefficient G d ω
  have hden (i : V) : AnalyticAt ℂ (fun t => t * d i - 1) 0 :=
    (analyticAt_id.mul analyticAt_const).sub analyticAt_const
  have hden₀ (i : V) : (0 : ℂ) * d i - 1 ≠ 0 := by simp
  have hc : AnalyticAt ℂ c 0 := by
    apply analyticAt_pi_iff.mpr
    intro e
    change AnalyticAt ℂ (fun t : ℂ => t ^ 2 * ω e ^ 2 /
      ((t * d (G.fst e) - 1) * (t * d (G.snd e) - 1))) 0
    have hnum : AnalyticAt ℂ (fun t : ℂ => t ^ 2 * ω e ^ 2) 0 :=
      (analyticAt_id.pow 2).mul analyticAt_const
    exact hnum.div
      ((hden (G.fst e)).mul (hden (G.snd e)))
      (mul_ne_zero (hden₀ (G.fst e)) (hden₀ (G.snd e)))
  have hc₀ : c 0 = 0 := by funext e; simp [c, infinityCoefficient]
  have hD : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i, t * d i - 1 ≠ 0 := Filter.eventually_all.mpr fun i =>
    (hden i).continuousAt.eventually_ne (hden₀ i)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hD.and ((eventually_card_weakCoupling_admissible G hc hc₀).and
      (eventually_weakJacobian_det_ne_zero G hc hc₀)))
  obtain ⟨t, ht₀, htr, hθ⟩ := exists_injective_eval_near_infinity φ hφ hr
  have ht : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₀.ne'
  let z := (t : ℂ)⁻¹
  have htBall : (t : ℂ) ∈ Metric.ball 0 r := by
    simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀] using htr
  obtain ⟨hd, hcard, hsimple⟩ := hball (t : ℂ) htBall
  have hd' (i : V) : φ (D i) - z ≠ 0 := by
    intro hi
    apply hd i
    have he : (t : ℂ) * (d i - z) = (t : ℂ) * d i - 1 := by
      rw [mul_sub, show (t : ℂ) * z = 1 from mul_inv_cancel₀ ht]
    exact he.symm.trans (by rw [show d i - z = 0 from hi, mul_zero])
  have hcoeff : c t = normalizedCoefficient G (fun i => φ (D i) - z) (φ ∘ w) :=
    funext fun e => infinityCoefficient_eq_normalized G d ω ht e
  let e := spectralEdgeSolutions_equiv G φ D w z hd'
  change Nat.card {f : E → ℂ // weakResidual G (c (t : ℂ)) f = 0 ∧
    ∀ i, numerator G f i ≠ 0} = leaflessCount G at hcard
  rw [hcoeff] at hcard
  have hcount : Nat.card (BP.SystemSolutions (spectralEdgePolynomial G D w) (admissibilityPolynomial G)
      (Polynomial.eval₂RingHom φ z)) = leaflessCount G := (Nat.card_congr e).trans hcard
  refine ⟨z, hθ, Nat.finite_of_card_ne_zero (hcount ▸ (leaflessCount_pos G).ne'), hcount, fun y => ?_⟩
  apply (spectralEdgeSimple_iff G φ D w z hd' _).mpr
  have hval : (e y).1 = y.1 := rfl
  have h := (e y).2.1
  rw [hval, ← hcoeff] at h
  rw [← hcoeff]
  exact hsimple y.1 h

set_option maxHeartbeats 400000 in
/-- For any fixed coefficients, the admissible solutions on the spectral
line have a monic shape polynomial over the localization of ℂ[z] at a
nonzero polynomial. The exceptional polynomial also removes the energies
where the vertex variables cannot be eliminated. -/
theorem exists_spectral_shapeCert (D : V → ℂ) (w : E → ℂ) :
    ∃ P : Polynomial ℂ, P ≠ 0 ∧
      (∀ z, P.eval z ≠ 0 → ∀ i, D i - z ≠ 0) ∧ Nonempty
      (BP.ShapeCert (fun e => map (algebraMap (Polynomial ℂ) (Localization.Away P))
        (spectralEdgePolynomial G D w e))
        (map (algebraMap (Polynomial ℂ) (Localization.Away P)) (admissibilityPolynomial G))
        (leaflessCount G)) := by
  classical
  let θ : MvPolynomial (V ⊕ E) ℚ →ₐ[ℚ] ℂ := aeval (Sum.elim D w)
  let A := θ.range
  let _ : Countable A := θ.rangeRestrict_surjective.countable
  let φ : A →+* ℂ := A.val.toRingHom
  let d (i : V) : A := ⟨D i, by exact ⟨X (.inl i), aeval_X (Sum.elim D w) _⟩⟩
  let ω (e : E) : A := ⟨w e, by exact ⟨X (.inr e), aeval_X (Sum.elim D w) _⟩⟩
  have hφ : Function.Injective φ := Subtype.val_injective
  obtain ⟨z, hθ, hfinite, hcard, hsimple⟩ := exists_spectral_fiber_over_countable_ring G φ hφ d ω
  obtain ⟨q, hq, ⟨cert⟩⟩ := BP.exists_generic_shapeCert (spectralEdgePolynomial G d ω)
    (admissibilityPolynomial G) (leaflessCount G) (Polynomial.eval₂RingHom φ z) hθ hfinite hcard hsimple
  let qC := q.map φ
  let diag : Polynomial ℂ := ∏ i : V, (Polynomial.X - Polynomial.C (D i))
  let P := qC * diag
  have hqC : qC ≠ 0 := fun h => hq (Polynomial.map_injective φ hφ (h.trans (Polynomial.map_zero φ).symm))
  have hdiag : diag ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero (D i)
  have hP : P ≠ 0 := mul_ne_zero hqC hdiag
  refine ⟨P, hP, ?_, ?_⟩
  · intro z hz i
    have he : (qC.eval z) * diag.eval z ≠ 0 := by simpa only [P, Polynomial.eval_mul] using hz
    have hd := (mul_ne_zero_iff.mp he).2
    have h : ∀ j, z - D j ≠ 0 := by
      simpa only [diag, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies] using hd
    exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp (h i)))
  let B := Localization.Away P
  let base := algebraMap (Polynomial ℂ) B
  let hom := base.comp (Polynomial.mapRingHom φ)
  have hU : IsUnit (hom q) := by
    apply isUnit_of_mul_isUnit_left (y := base diag)
    change IsUnit (base qC * base diag)
    rw [← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit P
  let lift : Localization.Away q →+* B := IsLocalization.Away.lift q hU
  have hlift : lift.comp (algebraMap (Polynomial A) (Localization.Away q)) = hom :=
    IsLocalization.Away.lift_comp q hU
  have hNZ : Submonoid.powers P ≤ nonZeroDivisors (Polynomial ℂ) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hP
  let _ : Nontrivial B := (IsLocalization.injective (S := B) hNZ).nontrivial
  have heq (e : E) :
      map lift (map (algebraMap (Polynomial A) (Localization.Away q)) (spectralEdgePolynomial G d ω e)) =
        map base (spectralEdgePolynomial G D w e) := by
    rw [MvPolynomial.map_map, hlift, ← MvPolynomial.map_map, map_spectralEdgePolynomial]
    rfl
  have hd :
      map lift (map (algebraMap (Polynomial A) (Localization.Away q)) (admissibilityPolynomial G)) =
        map base (admissibilityPolynomial G) := by
    rw [MvPolynomial.map_map, hlift, ← MvPolynomial.map_map]
    simp only [admissibilityPolynomial, map_prod, map_numeratorPolynomial]
  exact ⟨by simpa only [heq, hd] using cert.map lift⟩

/-- Evaluate the localization of the energy polynomials where its
inverted polynomial is nonzero. -/
noncomputable def spectralLocalizationEval (P : Polynomial ℂ) (z : ℂ) (hz : P.eval z ≠ 0) :
    Localization.Away P →+* ℂ :=
  IsLocalization.Away.lift (g := Polynomial.evalRingHom z) P (isUnit_iff_ne_zero.mpr hz)

theorem spectralLocalizationEval_comp (P : Polynomial ℂ) (z : ℂ) (hz : P.eval z ≠ 0) :
    (spectralLocalizationEval P z hz).comp (algebraMap (Polynomial ℂ) (Localization.Away P)) =
      Polynomial.evalRingHom z :=
  IsLocalization.Away.lift_comp (g := Polynomial.evalRingHom z) P (isUnit_iff_ne_zero.mpr hz)

/-- In a fixed scalar model, the exceptional energies for the count and
simplicity of the admissible spectral solutions form a finite set. -/
theorem exists_fixed_spectral_degree (D : V → ℂ) (w : E → ℂ) :
    ∃ P : Polynomial ℂ, P ≠ 0 ∧ ∀ z : ℂ, P.eval z ≠ 0 →
      (∀ i, D i - z ≠ 0) ∧
      Nat.card {x : (V → ℂ) × (E → ℂ) // IsAdmissible G D w z x.1 x.2} = leaflessCount G ∧
      ∀ v f, IsAdmissible G D w z v f →
        (weakJacobian G (normalizedCoefficient G (fun i => D i - z) w) f).det ≠ 0 := by
  classical
  obtain ⟨P, hP, hdiag, ⟨cert⟩⟩ := exists_spectral_shapeCert G D w
  refine ⟨P, hP, fun z hz => ?_⟩
  have hd := hdiag z hz
  let B := Localization.Away P
  let θ := Polynomial.evalRingHom z
  let ev : B →+* ℂ := spectralLocalizationEval P z hz
  have hev : ev.comp (algebraMap (Polynomial ℂ) B) = θ := spectralLocalizationEval_comp P z hz
  have heval : Polynomial.eval₂RingHom (RingHom.id ℂ) z = θ := by
    apply RingHom.ext
    intro p
    exact Polynomial.eval₂_id
  have hm (p : MvPolynomial E (Polynomial ℂ)) :
      map ev (map (algebraMap (Polynomial ℂ) B) p) = map (Polynomial.eval₂RingHom (RingHom.id ℂ) z) p := by
    rw [MvPolynomial.map_map, hev, heval]
  let e := spectralEdgeSolutions_equiv G (RingHom.id ℂ) D w z hd
  have certZ : BP.ShapeCert (fun e => map (Polynomial.eval₂RingHom (RingHom.id ℂ) z)
      (spectralEdgePolynomial G D w e))
      (map (Polynomial.eval₂RingHom (RingHom.id ℂ) z) (admissibilityPolynomial G))
      (leaflessCount G) := by
    have hf : (fun e => map ev (map (algebraMap (Polynomial ℂ) B) (spectralEdgePolynomial G D w e))) =
        fun e => map (Polynomial.eval₂RingHom (RingHom.id ℂ) z) (spectralEdgePolynomial G D w e) :=
      funext fun e => hm (spectralEdgePolynomial G D w e)
    have hc := cert.map ev
    rw [hf, hm (admissibilityPolynomial G)] at hc
    exact hc
  let eF := normalizedCovarianceEquiv G D w z hd
  refine ⟨hd, ((Nat.card_congr eF).trans (Nat.card_congr e).symm).trans certZ.card_eq, fun v f hf => ?_⟩
  let y := e.symm (eF ⟨(v, f), hf⟩)
  exact (spectralEdgeSimple_iff G (RingHom.id ℂ) D w z hd f).mp
    (certZ.det_ne_zero y.2.1 y.2.2)


/-- The edge coordinates satisfy monic equations over the localization
of the energy polynomials. Their coefficients therefore have at most
poles at the exceptional energies. -/
theorem exists_spectral_monic_edge_relations (D : V → ℂ) (w : E → ℂ) :
    ∃ (P : Polynomial ℂ), P ≠ 0 ∧
      ∃ q : E → Polynomial (Localization.Away P), (∀ e, (q e).Monic) ∧
        ∀ (z : ℂ) (hz : P.eval z ≠ 0) (v : V → ℂ) (f : E → ℂ), IsAdmissible G D w z v f →
          (∀ i, D i - z ≠ 0) ∧ ∀ e, (q e).eval₂ (spectralLocalizationEval P z hz) (f e) = 0 := by
  classical
  obtain ⟨P, hP, hD, ⟨cert⟩⟩ := exists_spectral_shapeCert G D w
  choose q hmonic hrel using fun e : E => cert.exists_monic_coordinate_relation (T := ℂ) (some e)
  refine ⟨P, hP, q, hmonic, fun z hz v f hsol => ⟨hD z hz, ?_⟩⟩
  let ev := spectralLocalizationEval P z hz
  let base := algebraMap (Polynomial ℂ) (Localization.Away P)
  let θ := Polynomial.eval₂RingHom (RingHom.id ℂ) z
  have hθ : ev.comp base = θ :=
    (spectralLocalizationEval_comp P z hz).trans (RingHom.ext fun _ => Polynomial.eval₂_id.symm)
  have hm (p : MvPolynomial E (Polynomial ℂ)) : map ev (map base p) = map θ p := by
    rw [MvPolynomial.map_map, hθ]
  let y := (spectralEdgeSolutions_equiv G (RingHom.id ℂ) D w z (hD z hz)).symm
    (normalizedCovarianceEquiv G D w z (hD z hz) ⟨(v, f), hsol⟩)
  let c := cert.map ev
  have hy : y.1 = f := rfl
  have hF (e : E) : eval f (map ev (map base (spectralEdgePolynomial G D w e))) = 0 := by
    rw [hm, ← hy]
    exact y.2.1 e
  let den : MvPolynomial E ℂ := map ev (map base (admissibilityPolynomial G))
  have hDen : eval f den ≠ 0 := by
    dsimp only [den]
    rw [hm, ← hy]
    exact y.2.2
  let root := eval (BP.extPt den f) c.u
  obtain ⟨hRoot, hCoord⟩ := c.root_of_sol hF hDen
  have hroot : cert.χ.eval₂ ev root = 0 := by
    rw [Polynomial.eval₂_eq_eval_map]
    exact hRoot
  intro e
  have he : (cert.w (some e)).eval₂ ev root = f e := by
    rw [Polynomial.eval₂_eq_eval_map]
    exact congrFun hCoord (some e)
  rw [← he]
  exact hrel e ev root hroot

end BetheGeometry.Gaussian
