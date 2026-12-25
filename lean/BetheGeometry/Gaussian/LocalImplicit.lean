module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Analytic continuation of a solution when the equation at the base parameter is affine. -/

namespace BetheGeometry.Gaussian

public section

open Filter ContinuousLinearMap
open scoped Topology ContDiff

theorem exists_analyticBranch
    {K X Y : Type*} [RCLike K]
    [NormedAddCommGroup X] [NormedSpace K X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace K Y] [CompleteSpace Y]
    {F : K × X → Y} {x₀ : X} (L : X ≃L[K] Y)
    (hF : AnalyticAt K F (0, x₀)) (h₀ : F (0, x₀) = 0)
    (hslice : HasFDerivAt (fun x => F (0, x)) (L : X →L[K] Y) x₀) :
    ∃ branch : K → X, branch 0 = x₀ ∧ AnalyticAt K branch 0 ∧
      (∀ᶠ t in 𝓝 0, F (t, branch t) = 0) ∧
      (∀ᶠ p in 𝓝 (0, x₀), F p = 0 ↔ branch p.1 = p.2) := by
  have h : ContDiffAt K ω F (0, x₀) := hF.contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hsliceDeriv := hF.differentiableAt.hasFDerivAt.comp x₀
    (hasFDerivAt_prodMk_right (0 : K) x₀)
  have hinv : (fderiv K F (0, x₀) ∘L inr K K X).IsInvertible := by
    have he := hsliceDeriv.fderiv
    change fderiv K (fun x => F (0, x)) x₀ = _ at he
    rw [← he, hslice.fderiv]
    exact isInvertible_equiv
  exact ⟨h.implicitFunction hn hinv, h.implicitFunction_apply_self hn hinv,
    (h.contDiffAt_implicitFunction hn hinv).analyticAt,
    by simpa only [h₀] using h.eventually_apply_implicitFunction hn hinv,
    by simpa only [h₀] using h.eventually_apply_eq_iff_implicitFunction hn hinv⟩

theorem exists_analyticBranch_affineSlice
    {K X Y : Type*} [RCLike K]
    [NormedAddCommGroup X] [NormedSpace K X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace K Y] [CompleteSpace Y]
    {F : K × X → Y} {x₀ : X} (L : X ≃L[K] Y) (b : Y)
    (hF : AnalyticAt K F (0, x₀)) (h₀ : F (0, x₀) = 0)
    (hslice : ∀ x, F (0, x) = L x + b) :
    ∃ branch : K → X, branch 0 = x₀ ∧ AnalyticAt K branch 0 ∧
      (∀ᶠ t in 𝓝 0, F (t, branch t) = 0) ∧
      (∀ᶠ p in 𝓝 (0, x₀), F p = 0 ↔ branch p.1 = p.2) := by
  apply exists_analyticBranch L hF h₀
  have he : (fun x => F (0, x)) = fun x => L.toContinuousLinearMap x + b := funext hslice
  rw [he]
  exact L.toContinuousLinearMap.hasFDerivAt.add_const b

end

end BetheGeometry.Gaussian
