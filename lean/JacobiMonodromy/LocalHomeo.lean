import JacobiMonodromy.Covering
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic

/-!
# Local homeomorphisms from the inverse function theorem, and lifts over nearby paths
-/

set_option linter.unusedSectionVars false

namespace JacobiMonodromy

open Set Function Topology Filter
open scoped unitInterval

section Inverse

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- The points of `U` where the derivative of `Φ` is invertible. -/
def regularSet (Φ : F → F) (U : Set F) : Set F := {x | x ∈ U ∧ (fderiv ℂ Φ x).det ≠ 0}

theorem isOpen_regularSet {Φ : F → F} {U : Set F} (hU : IsOpen U) (h : ∀ x ∈ U, ContDiffAt ℂ 1 Φ x) :
    IsOpen (regularSet Φ U) := by
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx, hd⟩
  have h1 : ContinuousAt (fun y => (fderiv ℂ Φ y).det) x :=
    ContinuousLinearMap.continuous_det.continuousAt.comp ((h x hx).continuousAt_fderiv (by simp))
  filter_upwards [hU.mem_nhds hx, h1.eventually_ne hd] with y hy hy2
  exact ⟨hy, hy2⟩

theorem isLocalHomeomorph_regularSet {Φ : F → F} {U : Set F} (hU : IsOpen U)
    (h : ∀ x ∈ U, ContDiffAt ℂ 1 Φ x) : IsLocalHomeomorph fun x : regularSet Φ U => Φ x := by
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  intro x
  have h1 : HasStrictFDerivAt Φ
      (((fderiv ℂ Φ x).toContinuousLinearEquivOfDetNeZero x.2.2 : F ≃L[ℂ] F) : F →L[ℂ] F) (x : F) :=
    (h x x.2.1).hasStrictFDerivAt (by simp)
  have : Nonempty (regularSet Φ U) := ⟨x⟩
  refine ⟨((isOpen_regularSet hU h).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans
    (h1.toOpenPartialHomeomorph Φ), ?_, ?_⟩
  · simpa using h1.mem_toOpenPartialHomeomorph_source
  · funext y; simp

theorem det_ne_zero_of_injective {L : F →L[ℂ] F} (h : ∀ x, L x = 0 → x = 0) : L.det ≠ 0 := by
  rw [ContinuousLinearMap.det, ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot']
  exact h

theorem eq_zero_of_det_ne_zero {L : F →L[ℂ] F} (h : L.det ≠ 0) {x : F} (hx : L x = 0) : x = 0 := by
  rw [ContinuousLinearMap.det, ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot'] at h
  exact h x hx

end Inverse

section Nearby

variable {X P : Type*} [TopologicalSpace X] [TopologicalSpace P] [T2Space X] [T2Space P] {p : X → ℂ × P}

/-- A lift of a path over `δ = 0` moves continuously to all small `δ`. -/
theorem exists_nearby_lifts (hp : IsLocalHomeomorph p) {γ : I → P} (hγ : Continuous γ) {φ : I → X}
    (hφ : Continuous φ) (h : ∀ t, p (φ t) = (0, γ t)) {W : Set X} (hW : IsOpen W) (hφW : ∀ t, φ t ∈ W) :
    ∃ Ψ : ℂ → I → X, (∀ t, Ψ 0 t = φ t) ∧ (∀ t, ContinuousAt (fun δ => Ψ δ t) 0) ∧
      ∀ᶠ δ in 𝓝 (0 : ℂ), Continuous (Ψ δ) ∧ ∀ t, Ψ δ t ∈ W ∧ p (Ψ δ t) = (δ, γ t) := by
  let q : I × X → I × ℂ × P := fun x => (x.1, p x.2)
  have hq : IsLocalHomeomorph q := by
    intro x
    obtain ⟨e, he, hpe⟩ := hp x.2
    exact ⟨(OpenPartialHomeomorph.refl I).prod e, by simp [he], by funext y; simp [q, hpe]⟩
  let K : Set (I × X) := range fun t => (t, φ t)
  have hK : IsCompact K := isCompact_range (by fun_prop)
  have hinj : InjOn q K := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hst
    have : s = t := congrArg Prod.fst hst
    rw [this]
  obtain ⟨N, hN, hNinj⟩ := hinj.exists_mem_nhdsSet hK (fun x _ => hq.continuous.continuousAt)
    (fun x _ => hq.isLocallyInjective x |>.elim fun u hu => ⟨u, hu.1.mem_nhds hu.2.1, hu.2.2⟩)
  obtain ⟨O, hO, hKO, hON⟩ := mem_nhdsSet_iff_exists.mp hN
  let O' := O ∩ Prod.snd ⁻¹' W
  have hO' : IsOpen O' := hO.inter (hW.preimage continuous_snd)
  have hKO' : K ⊆ O' := by
    rintro _ ⟨t, rfl⟩
    exact ⟨hKO ⟨t, rfl⟩, hφW t⟩
  let g : O' → I × ℂ × P := fun x => q x
  have hg : IsOpenEmbedding g := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap (hq.continuous.comp continuous_subtype_val) ?_
      (hq.isOpenMap.comp hO'.isOpenMap_subtype_val)
    intro x y hxy
    exact Subtype.ext (hNinj (hON x.2.1) (hON y.2.1) hxy)
  have : Nonempty O' := ⟨⟨_, hKO' ⟨0, rfl⟩⟩⟩
  let e := hg.toOpenPartialHomeomorph g
  have het : e.target = range g := by simp [e]
  have hmem0 (t : I) : ((t, 0, γ t) : I × ℂ × P) ∈ range g :=
    ⟨⟨(t, φ t), hKO' ⟨t, rfl⟩⟩, by simp [g, q, h]⟩
  have hsymm (y : I × ℂ × P) (hy : y ∈ range g) : q (e.symm y).1 = y := e.right_inv (het ▸ hy)
  have hcont : ContinuousOn e.symm (range g) := het ▸ e.continuousOn_symm
  refine ⟨fun δ t => (e.symm (t, δ, γ t)).1.2, fun t => ?_, fun t => ?_, ?_⟩
  · have h1 : e ⟨(t, φ t), hKO' ⟨t, rfl⟩⟩ = (t, 0, γ t) := by simp [e, g, q, h]
    have h2 : e.symm (t, 0, γ t) = ⟨(t, φ t), hKO' ⟨t, rfl⟩⟩ := by
      rw [← h1]; exact e.left_inv (by simp [e])
    simp [h2]
  · have h1 : ContinuousAt e.symm (t, 0, γ t) := hcont.continuousAt (hg.isOpen_range.mem_nhds (hmem0 t))
    have h2 : ContinuousAt (fun δ : ℂ => ((t, δ, γ t) : I × ℂ × P)) 0 := by fun_prop
    exact (continuous_snd.comp continuous_subtype_val).continuousAt.comp
      (ContinuousAt.comp (f := fun δ : ℂ => ((t, δ, γ t) : I × ℂ × P)) h1 h2)
  · have h1 : ∀ᶠ δ in 𝓝 (0 : ℂ), ∀ t ∈ (univ : Set I), ((t, δ, γ t) : I × ℂ × P) ∈ range g := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
      have h2 : Continuous fun z : ℂ × I => ((z.2, z.1, γ z.2) : I × ℂ × P) := by fun_prop
      exact h2.continuousAt.eventually_mem (hg.isOpen_range.mem_nhds (hmem0 t))
    filter_upwards [h1] with δ hδ
    refine ⟨?_, fun t => ⟨(e.symm (t, δ, γ t)).2.2, congrArg Prod.snd (hsymm _ (hδ t trivial))⟩⟩
    exact continuous_snd.comp (continuous_subtype_val.comp
      (hcont.comp_continuous (by fun_prop) fun t => hδ t trivial))

/-- Two local sections with the same value at a point agree near it. -/
theorem eventually_eq_of_section (hp : IsLocalHomeomorph p) {a b : ℂ → X} (ha : ContinuousAt a 0)
    (hb : ContinuousAt b 0) (hab : a 0 = b 0) (h : ∀ᶠ δ in 𝓝 (0 : ℂ), p (a δ) = p (b δ)) :
    ∀ᶠ δ in 𝓝 (0 : ℂ), a δ = b δ := by
  obtain ⟨u, hu, hau, hinj⟩ := hp.isLocallyInjective (a 0)
  filter_upwards [ha.eventually_mem (hu.mem_nhds hau), hb.eventually_mem (hu.mem_nhds (hab ▸ hau)), h]
    with δ h1 h2 h3
  exact hinj h1 h2 h3

end Nearby

end JacobiMonodromy
