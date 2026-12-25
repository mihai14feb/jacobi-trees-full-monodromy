import BetheGeometry.Gaussian.GenericDegree
import JacobiMonodromy.Covering
import JacobiMonodromy.Generic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The covering of admissible solutions over the space of couplings

An admissible solution `f` of the reduced system `f_e (1 + f_e) = c_e n_i n_j` determines its couplings `c`.
So the simple admissible solutions form an open subset of `E → ℂ`, and the couplings are a local
homeomorphism on it. Over the open set of couplings with `L(G)` simple admissible solutions this is a covering.
-/

set_option linter.unusedSectionVars false

namespace JacobiMonodromy

open BetheGeometry BetheGeometry.Gaussian Set Function Topology

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Multigraph V E)

/-- The couplings of the solution `f`. -/
noncomputable def coupling (f : E → ℂ) : E → ℂ := fun e =>
  f e * (1 + f e) / (numerator G f (G.fst e) * numerator G f (G.snd e))

/-- Edge variables of simple admissible solutions. -/
def simpleSet : Set (E → ℂ) :=
  {f | (∀ i, numerator G f i ≠ 0) ∧ (weakJacobian G (coupling G f) f).det ≠ 0}

/-- An admissible point solves the system exactly for its own couplings. -/
theorem weakResidual_eq_zero_iff {c f : E → ℂ} (hf : ∀ i, numerator G f i ≠ 0) :
    weakResidual G c f = 0 ↔ coupling G f = c := by
  rw [funext_iff, funext_iff]
  refine forall_congr' fun e => ?_
  rw [weakResidual, coupling, Pi.zero_apply, sub_eq_zero, mul_assoc,
    div_eq_iff (mul_ne_zero (hf _) (hf _))]

theorem contDiff_numerator (i : V) : ContDiff ℂ ⊤ fun f : E → ℂ => numerator G f i := by
  unfold numerator edgeSum
  fun_prop

theorem hasFDerivAt_numerator (f : E → ℂ) (i : V) :
    HasFDerivAt (fun f : E → ℂ => numerator G f i)
      (∑ e, (G.endCount e i : ℂ) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : E => ℂ) e) f := by
  unfold numerator edgeSum
  refine HasFDerivAt.const_add _ (HasFDerivAt.fun_sum fun e _ => ?_)
  exact (hasFDerivAt_apply e f).const_mul _

theorem contDiffAt_coupling {f : E → ℂ} (hf : ∀ i, numerator G f i ≠ 0) :
    ContDiffAt ℂ ⊤ (coupling G) f := by
  rw [contDiffAt_pi]
  intro e
  have h1 : ContDiffAt ℂ ⊤ (fun f : E → ℂ => f e * (1 + f e)) f := by fun_prop
  exact h1.div ((contDiff_numerator G _).contDiffAt.mul (contDiff_numerator G _).contDiffAt)
    (mul_ne_zero (hf _) (hf _))

/-- The Jacobian of the reduced system is the derivative of the couplings, up to nonzero factors. -/
theorem weakJacobian_mulVec {f : E → ℂ} (h : E → ℂ) (hf : ∀ i, numerator G f i ≠ 0) :
    (weakJacobian G (coupling G f) f).mulVec h = fun e =>
      numerator G f (G.fst e) * numerator G f (G.snd e) * fderiv ℂ (coupling G) f h e := by
  funext e
  have hd : HasFDerivAt (coupling G) (fderiv ℂ (coupling G) f) f :=
    ((contDiffAt_coupling G hf).differentiableAt (by simp)).hasFDerivAt
  have hde : HasFDerivAt (fun x => coupling G x e)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : E => ℂ) e).comp (fderiv ℂ (coupling G) f)) f :=
    hasFDerivAt_pi'.mp hd e
  have h1 := (hde.mul (hasFDerivAt_numerator G f (G.fst e))).mul (hasFDerivAt_numerator G f (G.snd e))
  have h2 : HasFDerivAt (fun x : E → ℂ => x e * (1 + x e)) _ f :=
    (hasFDerivAt_apply (𝕜 := ℂ) e f).mul ((hasFDerivAt_apply (𝕜 := ℂ) e f).const_add 1)
  have hev : (fun x : E → ℂ => x e * (1 + x e)) =ᶠ[𝓝 f] fun x =>
      coupling G x e * numerator G x (G.fst e) * numerator G x (G.snd e) := by
    have hn (i : V) : ∀ᶠ x in 𝓝 f, numerator G x i ≠ 0 :=
      (contDiff_numerator G i).continuous.continuousAt.eventually_ne (hf i)
    filter_upwards [hn (G.fst e), hn (G.snd e)] with x hx hy
    rw [coupling, mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hx hy)]
  have h3 := congrArg (fun L : (E → ℂ) →L[ℂ] ℂ => L h) (h2.unique (h1.congr_of_eventuallyEq hev))
  simp only [add_apply, smul_apply, smul_eq_mul, sum_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.comp_apply, Pi.mul_apply] at h3
  simp only [Matrix.mulVec, dotProduct, weakJacobian, Matrix.of_apply, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.zero_apply]
  have h4 : ∑ j, coupling G f e * ((G.endCount j (G.fst e) : ℂ) * numerator G f (G.snd e) +
      (G.endCount j (G.snd e) : ℂ) * numerator G f (G.fst e)) * h j =
      coupling G f e * (numerator G f (G.snd e) * ∑ j, (G.endCount j (G.fst e) : ℂ) * h j +
        numerator G f (G.fst e) * ∑ j, (G.endCount j (G.snd e) : ℂ) * h j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h4]
  linear_combination h3

theorem weakJacobian_mulVec_eq_zero {f h : E → ℂ} (hf : ∀ i, numerator G f i ≠ 0)
    (hh : fderiv ℂ (coupling G) f h = 0) :
    (weakJacobian G (coupling G f) f).mulVec h = 0 := by
  rw [weakJacobian_mulVec G h hf, hh]
  funext e
  simp

/-- Simple means that the derivative of the couplings has no kernel. -/
theorem mem_simpleSet_iff {f : E → ℂ} : f ∈ simpleSet G ↔
    (∀ i, numerator G f i ≠ 0) ∧ ∀ h, fderiv ℂ (coupling G) f h = 0 → h = 0 := by
  refine ⟨fun hf => ⟨hf.1, fun h hh =>
    Matrix.eq_zero_of_mulVec_eq_zero hf.2 (weakJacobian_mulVec_eq_zero G hf.1 hh)⟩,
    fun hf => ⟨hf.1, fun hdet => ?_⟩⟩
  obtain ⟨h, hh0, hh⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine hh0 (hf.2 h (funext fun e => ?_))
  have h1 := congrFun hh e
  rw [weakJacobian_mulVec G h hf.1] at h1
  exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (hf.1 _) (hf.1 _))

/-- Near a simple admissible solution the couplings are a local homeomorphism. -/
theorem exists_openPartialHomeomorph {f : E → ℂ} (hf : f ∈ simpleSet G) :
    ∃ e : OpenPartialHomeomorph (E → ℂ) (E → ℂ), f ∈ e.source ∧ (e : (E → ℂ) → E → ℂ) = coupling G := by
  have hinj : Injective (fderiv ℂ (coupling G) f : (E → ℂ) →ₗ[ℂ] (E → ℂ)) := by
    rw [injective_iff_map_eq_zero]
    intro h hh
    exact Matrix.eq_zero_of_mulVec_eq_zero hf.2 (weakJacobian_mulVec_eq_zero G hf.1 hh)
  let L : (E → ℂ) ≃L[ℂ] (E → ℂ) :=
    (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv
  have hL : HasStrictFDerivAt (coupling G) (L : (E → ℂ) →L[ℂ] (E → ℂ)) f := by
    have h1 := (contDiffAt_coupling G hf.1).hasStrictFDerivAt (by simp)
    have h2 : (L : (E → ℂ) →L[ℂ] (E → ℂ)) = fderiv ℂ (coupling G) f := by ext x : 1; rfl
    rwa [h2]
  exact ⟨hL.toOpenPartialHomeomorph (coupling G), hL.mem_toOpenPartialHomeomorph_source, rfl⟩

theorem isOpen_simpleSet : IsOpen (simpleSet G) := by
  have h1 : IsOpen {f : E → ℂ | ∀ i, numerator G f i ≠ 0} := by
    simp only [ne_eq, ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_ne_fun (contDiff_numerator G i).continuous continuous_const
  have h2 : ContinuousOn (fun f => (weakJacobian G (coupling G f) f).det)
      {f : E → ℂ | ∀ i, numerator G f i ≠ 0} := by
    intro f hf
    refine ContinuousAt.continuousWithinAt ?_
    have hc (e : E) : ContinuousAt (fun f => coupling G f e) f :=
      continuousAt_pi.mp (contDiffAt_coupling G hf).continuousAt e
    have hn (i : V) : ContinuousAt (fun f : E → ℂ => numerator G f i) f :=
      (contDiff_numerator G i).continuous.continuousAt
    refine (Continuous.matrix_det continuous_id).continuousAt.comp ?_
    refine continuousAt_pi.mpr fun e => continuousAt_pi.mpr fun j => ?_
    simp only [weakJacobian, Matrix.of_apply]
    refine ContinuousAt.sub ?_ ((hc e).mul (((hn _).const_mul _).add ((hn _).const_mul _)))
    split_ifs
    · exact (continuous_const.add (continuous_const.mul (continuous_apply e))).continuousAt
    · exact continuousAt_const
  exact h2.isOpen_inter_preimage h1 isOpen_ne

/-- The couplings of the simple admissible solutions. -/
noncomputable def couplingMap : simpleSet G → E → ℂ := fun f => coupling G f

theorem isLocalHomeomorph_couplingMap : IsLocalHomeomorph (couplingMap G) := by
  intro f
  obtain ⟨e, he, hec⟩ := exists_openPartialHomeomorph G f.2
  have : Nonempty (simpleSet G) := ⟨f⟩
  refine ⟨((isOpen_simpleSet G).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans e, ?_, ?_⟩
  · simpa using he
  · funext x
    simp [couplingMap, hec]

/-- Counting simple admissible solutions as points of `E → ℂ`. -/
theorem encard_fiber_eq (c : E → ℂ) :
    (couplingMap G ⁻¹' {c}).encard = {f | f ∈ simpleSet G ∧ coupling G f = c}.encard := by
  rw [← Subtype.val_injective.encard_image]
  congr 1
  ext f
  simp [couplingMap, and_comm]

/-- Couplings with at least `L(G)` simple admissible solutions. -/
def goodSet : Set (E → ℂ) := {c | (leaflessCount G : ℕ∞) ≤ (couplingMap G ⁻¹' {c}).encard}

theorem isOpen_goodSet : IsOpen (goodSet G) :=
  isOpen_le_encard_fiber (isLocalHomeomorph_couplingMap G) _

/-- Generic couplings have exactly `L(G)` simple admissible solutions. -/
theorem exists_generic_encard :
    ∃ P : MvPolynomial E ℂ, P ≠ 0 ∧ ∀ c, MvPolynomial.eval c P ≠ 0 →
      (couplingMap G ⁻¹' {c}).encard = leaflessCount G := by
  obtain ⟨P, hP, h⟩ := exists_generic_weak_degree G
  refine ⟨MvPolynomial.map (algebraMap ℚ ℂ) P,
    (MvPolynomial.map_injective _ (algebraMap ℚ ℂ).injective).ne_iff' (map_zero _) |>.mpr hP,
    fun c hc => ?_⟩
  rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def] at hc
  obtain ⟨hcard, hs⟩ := h c hc
  have hset : {f | f ∈ simpleSet G ∧ coupling G f = c} =
      {f | weakResidual G c f = 0 ∧ ∀ i, numerator G f i ≠ 0} := by
    ext f
    constructor
    · rintro ⟨hf, hc⟩
      exact ⟨(weakResidual_eq_zero_iff G hf.1).mpr hc, hf.1⟩
    · rintro ⟨hf, hn⟩
      have he := (weakResidual_eq_zero_iff G hn).mp hf
      exact ⟨⟨hn, he.symm ▸ hs f hf hn⟩, he⟩
  have hcard' : {f | weakResidual G c f = 0 ∧ ∀ i, numerator G f i ≠ 0}.ncard = leaflessCount G := hcard
  have hfin : {f | weakResidual G c f = 0 ∧ ∀ i, numerator G f i ≠ 0}.Finite :=
    Set.finite_of_ncard_ne_zero (hcard'.trans_ne (leaflessCount_pos G).ne')
  rw [encard_fiber_eq, hset, ← hfin.cast_ncard_eq, hcard']

/-- No couplings have more than `L(G)` simple admissible solutions. -/
theorem encard_fiber_le (c : E → ℂ) : (couplingMap G ⁻¹' {c}).encard ≤ leaflessCount G := by
  obtain ⟨P, hP, h⟩ := exists_generic_encard G
  exact encard_fiber_le_of_dense (isLocalHomeomorph_couplingMap G) _ (dense_eval_ne_zero hP)
    (fun c hc => (h c hc).le) c

theorem encard_fiber_of_mem_goodSet {c : E → ℂ} (hc : c ∈ goodSet G) :
    (couplingMap G ⁻¹' {c}).encard = leaflessCount G := le_antisymm (encard_fiber_le G c) hc

/-- The solution of a leafless set at zero coupling is simple and admissible. -/
theorem zeroF_mem_simpleSet {S : Finset E} (hS : Leafless G S) :
    zeroF (K := ℂ) S ∈ simpleSet G ∧ coupling G (zeroF (K := ℂ) S) = 0 := by
  have h0 : coupling G (zeroF (K := ℂ) S) = 0 := by
    funext e
    by_cases he : e ∈ S <;> simp [coupling, zeroF, he]
  refine ⟨⟨fun i => ?_, ?_⟩, h0⟩
  · rw [numerator, edgeSum_zeroF, ← sub_eq_add_neg, sub_ne_zero]
    exact fun h => hS i (by exact_mod_cast h.symm)
  · have hd : weakJacobian G (coupling G (zeroF (K := ℂ) S)) (zeroF S) =
        Matrix.diagonal fun e => 1 + 2 * zeroF (K := ℂ) S e := by
      ext e j
      simp [h0, weakJacobian, Matrix.diagonal_apply]
    rw [hd, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    intro e _
    by_cases he : e ∈ S <;> simp [zeroF, he]
    norm_num

/-- Zero coupling is a good point. Its solutions are labelled by the leafless sets. -/
theorem zero_mem_goodSet : (0 : E → ℂ) ∈ goodSet G := by
  have h1 : (zeroF (K := ℂ)) '' (↑(Finset.univ.filter (Leafless G)) : Set (Finset E)) ⊆
      {f | f ∈ simpleSet G ∧ coupling G f = 0} := by
    rintro _ ⟨S, hS, rfl⟩
    exact zeroF_mem_simpleSet G (by simpa using hS)
  have h2 := Set.encard_le_encard h1
  rw [zeroF_injective.encard_image, Set.encard_coe_eq_coe_finsetCard, ← encard_fiber_eq] at h2
  exact h2

/-- The covering of admissible solutions over the good couplings. -/
theorem isCoveringMap_coupling : IsCoveringMap ((goodSet G).restrictPreimage (couplingMap G)) :=
  isCoveringMap_restrictPreimage_of_encard (isLocalHomeomorph_couplingMap G) (isOpen_goodSet G)
    (leaflessCount_pos G) fun _ hc => encard_fiber_of_mem_goodSet G hc

end JacobiMonodromy
