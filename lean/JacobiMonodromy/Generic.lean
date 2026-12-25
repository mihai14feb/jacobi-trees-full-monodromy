import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! The complement of the zero set of a nonzero complex polynomial is dense. -/

namespace JacobiMonodromy

open Filter Topology

/-- The restriction of a polynomial to the line through `x` and `y`. -/
noncomputable def lineRestriction {σ : Type*} (P : MvPolynomial σ ℂ) (x y : σ → ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i)) P

theorem eval_lineRestriction {σ : Type*} (P : MvPolynomial σ ℂ) (x y : σ → ℂ) (t : ℂ) :
    (lineRestriction P x y).eval t = MvPolynomial.eval (x + t • (y - x)) P := by
  unfold lineRestriction
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul]
    simp

theorem dense_eval_ne_zero {σ : Type*} [Finite σ] {P : MvPolynomial σ ℂ} (hP : P ≠ 0) :
    Dense {x | MvPolynomial.eval x P ≠ 0} := by
  obtain ⟨d, hd⟩ : ∃ d, MvPolynomial.eval d P ≠ 0 := by
    by_contra! h
    exact hP (MvPolynomial.funext fun x => by rw [h x, map_zero])
  intro x
  have hq : lineRestriction P x d ≠ 0 := by
    intro h
    have h1 := eval_lineRestriction P x d 1
    rw [h, one_smul, add_sub_cancel, Polynomial.eval_zero] at h1
    exact hd h1.symm
  have hfin := Polynomial.finite_setOfPred_isRoot hq
  have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), x + t • (d - x) ∈ {x | MvPolynomial.eval x P ≠ 0} := by
    have h2 : ∀ᶠ t in 𝓝 (0 : ℂ), t ∉ {t | (lineRestriction P x d).IsRoot t} \ {0} :=
      (hfin.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0 h3
    exact ht ⟨by rw [Set.mem_ofPred_eq, Polynomial.IsRoot, eval_lineRestriction]; exact h3, ht0⟩
  have hc : Tendsto (fun t : ℂ => x + t • (d - x)) (𝓝[≠] 0) (𝓝 x) := by
    have h4 : Continuous fun t : ℂ => x + t • (d - x) := by fun_prop
    simpa using (h4.tendsto 0).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto hc h1

end JacobiMonodromy
