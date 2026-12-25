import JacobiMonodromy.Family
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-! A path in an open set of the plane can be moved off a finite set without changing its homotopy class. -/

set_option linter.unusedSectionVars false

namespace JacobiMonodromy

open Set Topology
open scoped unitInterval

/-- Smooth approximation of a plane path with the same ends. -/
theorem exists_smooth_near (f : ℝ → ℂ) (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℂ, ContDiff ℝ 1 g ∧ g 0 = f 0 ∧ g 1 = f 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1, ‖g s - f s‖ < ε := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun s => (f s).re)
    (Complex.continuous_re.comp hf).continuousOn (ε / 8) (by positivity)
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun s => (f s).im)
    (Complex.continuous_im.comp hf).continuousOn (ε / 8) (by positivity)
  let h : ℝ → ℂ := fun s => ((p.eval s : ℝ) : ℂ) + ((q.eval s : ℝ) : ℂ) * Complex.I
  have hpc : ContDiff ℝ 1 fun s : ℝ => p.eval s := by simpa using p.contDiff_aeval (𝕜 := ℝ) (n := 1)
  have hqc : ContDiff ℝ 1 fun s : ℝ => q.eval s := by simpa using q.contDiff_aeval (𝕜 := ℝ) (n := 1)
  have hh : ContDiff ℝ 1 h :=
    (Complex.ofRealCLM.contDiff.comp hpc).add
      ((Complex.ofRealCLM.contDiff.comp hqc).mul contDiff_const)
  have hnear (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖h s - f s‖ < ε / 4 := by
    have h1 : h s - f s = ((p.eval s - (f s).re : ℝ) : ℂ) + ((q.eval s - (f s).im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [h]
    rw [h1]
    calc _ ≤ ‖((p.eval s - (f s).re : ℝ) : ℂ)‖ + ‖((q.eval s - (f s).im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |p.eval s - (f s).re| + |q.eval s - (f s).im| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
      _ < ε / 4 := by linarith [hp s hs, hq s hs]
  refine ⟨fun s => h s + ((1 - s : ℝ) : ℂ) * (f 0 - h 0) + ((s : ℝ) : ℂ) * (f 1 - h 1), ?_, by simp, by simp, ?_⟩
  · exact (hh.add ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_id)).mul contDiff_const)).add
      (Complex.ofRealCLM.contDiff.mul contDiff_const)
  · intro s hs
    have h0 := hnear 0 (by simp)
    have h1 := hnear 1 (by simp)
    have h2 : ‖((1 - s : ℝ) : ℂ) * (f 0 - h 0)‖ ≤ ε / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2]), norm_sub_rev]
      nlinarith [hs.1, hs.2, norm_nonneg (h 0 - f 0)]
    have h3 : ‖((s : ℝ) : ℂ) * (f 1 - h 1)‖ ≤ ε / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1, norm_sub_rev]
      nlinarith [hs.1, hs.2, norm_nonneg (h 1 - f 1)]
    have h4 : h s + ((1 - s : ℝ) : ℂ) * (f 0 - h 0) + ((s : ℝ) : ℂ) * (f 1 - h 1) - f s =
        (h s - f s) + ((1 - s : ℝ) : ℂ) * (f 0 - h 0) + ((s : ℝ) : ℂ) * (f 1 - h 1) := by ring
    rw [h4]
    have h5 := norm_add₃_le (a := h s - f s) (b := ((1 - s : ℝ) : ℂ) * (f 0 - h 0))
      (c := ((s : ℝ) : ℂ) * (f 1 - h 1))
    linarith [hnear s hs]

/-- Small shifts of a smooth curve that avoid a finite set. -/
theorem exists_shift_avoiding {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g) {Z : Set ℂ} (hZ : Z.Finite) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ a : ℂ, ‖a‖ < ε ∧ ∀ s ∈ Ioo (0 : ℝ) 1, g s + ((s * (1 - s) : ℝ) : ℂ) * a ∉ Z := by
  let k (z : ℂ) (s : ℝ) : ℂ := ((s * (1 - s))⁻¹ : ℝ) • (z - g s)
  have hk (z : ℂ) : ContDiffOn ℝ 1 (k z) (Ioo 0 1) := by
    have h1 : ContDiffOn ℝ 1 (fun s : ℝ => (s * (1 - s))⁻¹) (Ioo 0 1) := by
      refine ContDiffOn.inv (𝕜 := ℝ) ?_ ?_
      · exact (contDiff_id.mul (contDiff_const.sub contDiff_id)).contDiffOn
      · intro s hs
        exact (mul_pos hs.1 (sub_pos.mpr hs.2)).ne'
    have h2 : ContDiffOn ℝ 1 (fun s : ℝ => z - g s) (Ioo 0 1) := (contDiff_const.sub hg).contDiffOn
    exact h1.smul h2
  have hdim : dimH (⋃ z ∈ Z, k z '' Ioo 0 1) < Module.finrank ℝ ℂ := by
    rw [dimH_bUnion hZ.countable, Complex.finrank_real_complex]
    refine lt_of_le_of_lt (iSup₂_le fun z _ => ?_) (show (1 : ENNReal) < ((2 : ℕ) : ENNReal) by norm_num)
    calc dimH (k z '' Ioo 0 1) ≤ dimH (Ioo (0 : ℝ) 1) := ((hk z).differentiableOn (by simp)).dimH_image_le
      _ ≤ dimH (univ : Set ℝ) := dimH_mono (subset_univ _)
      _ = 1 := Real.dimH_univ
  obtain ⟨a, ha, haZ⟩ := (dense_compl_of_dimH_lt_finrank hdim).exists_dist_lt 0 hε
  refine ⟨a, by simpa [dist_eq_norm] using haZ, fun s hs hmem => ha ?_⟩
  have hpos : s * (1 - s) ≠ 0 := (mul_pos hs.1 (sub_pos.mpr hs.2)).ne'
  refine mem_biUnion hmem ⟨s, hs, ?_⟩
  have hposC : ((s * (1 - s) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos
  simp only [k, Complex.real_smul, add_sub_cancel_left]
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos, Complex.ofReal_one, one_mul]

theorem exists_homotopic_avoiding {T : Set ℂ} (hT : IsOpen T) {x y : T} (γ : Path x y) {Z : Set ℂ}
    (hZ : Z.Finite) (hx : (x : ℂ) ∉ Z) (hy : (y : ℂ) ∉ Z) :
    ∃ γ' : Path x y, γ.Homotopic γ' ∧ ∀ s, (γ' s : ℂ) ∉ Z := by
  obtain ⟨ε, hε, htube⟩ := exists_tube hT γ
  obtain ⟨g, hg, hg0, hg1, hgn⟩ := exists_smooth_near (fun s => (γ.extend s : ℂ))
    (continuous_subtype_val.comp γ.continuous_extend) (half_pos hε)
  obtain ⟨a, ha, hav⟩ := exists_shift_avoiding hg hZ (half_pos hε)
  let k : ℝ → ℂ := fun s => g s + ((s * (1 - s) : ℝ) : ℂ) * a
  have hkc : Continuous k :=
    hg.continuous.add ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)
  have hk0 : k 0 = x := by simp [k, hg0]
  have hk1 : k 1 = y := by simp [k, hg1]
  have hball (s : I) : k s ∈ Metric.ball (γ s : ℂ) ε := by
    have h1 := hgn s s.2
    rw [γ.extend_apply s.2] at h1
    have h2 : ‖((s * (1 - s) : ℝ) : ℂ) * a‖ ≤ ‖a‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg s.2.1 (sub_nonneg.mpr s.2.2))]
      exact mul_le_of_le_one_left (norm_nonneg a) (by nlinarith [s.2.1, s.2.2, sq_nonneg (s : ℝ)])
    rw [Metric.mem_ball, dist_eq_norm]
    have h3 : k s - γ s = (g s - γ s) + ((s * (1 - s) : ℝ) : ℂ) * a := by simp only [k]; ring
    rw [h3]
    exact (norm_add_le _ _).trans_lt (by linarith)
  let γ' : Path x y :=
    { toFun := fun s => ⟨k s, htube s (hball s)⟩
      continuous_toFun := (hkc.comp continuous_subtype_val).subtype_mk _
      source' := Subtype.ext (by simpa using hk0)
      target' := Subtype.ext (by simpa using hk1) }
  refine ⟨γ', homotopic_of_tube γ γ' hε htube hball, fun s => ?_⟩
  change k s ∉ Z
  rcases eq_or_lt_of_le s.2.1 with h0 | h0
  · rw [← h0, hk0]; exact hx
  rcases eq_or_lt_of_le s.2.2 with h1 | h1
  · rw [h1, hk1]; exact hy
  exact hav s ⟨h0, h1⟩

end JacobiMonodromy
