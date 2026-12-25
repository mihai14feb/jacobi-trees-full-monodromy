import JacobiMonodromy.Generic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Clearing denominators, and paths that avoid finite sets
-/

namespace JacobiMonodromy

open MvPolynomial

theorem exists_clear {ι τ : Type*} (P : MvPolynomial ι ℂ) (A : ι → MvPolynomial τ ℂ) (d : MvPolynomial τ ℂ) :
    ∃ (M : ℕ) (Q : MvPolynomial τ ℂ), ∀ x : τ → ℂ, eval x d ≠ 0 →
      eval x Q = eval x d ^ M * eval (fun s => eval x (A s) / eval x d) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun x _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨m, P', hP⟩ := hp
    obtain ⟨n, Q', hQ⟩ := hq
    refine ⟨m + n, d ^ n * P' + d ^ m * Q', fun x hx => ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, hP x hx, hQ x hx, map_add]
    ring
  | mul_X p s hp =>
    obtain ⟨m, P', hP⟩ := hp
    refine ⟨m + 1, P' * A s, fun x hx => ?_⟩
    rw [map_mul, hP x hx, map_mul, eval_X, pow_succ]
    field_simp

theorem exists_eval_ne_zero {ι : Type*} {P : MvPolynomial ι ℂ} (hP : P ≠ 0) : ∃ x, eval x P ≠ 0 := by
  by_contra! h
  exact hP (MvPolynomial.funext fun x => by rw [h x, map_zero])

theorem joinedIn_compl_finite {Z : Set ℂ} (hZ : Z.Finite) {x y : ℂ} (hx : x ∉ Z) (hy : y ∉ Z) :
    JoinedIn Zᶜ x y :=
  (hZ.countable.isPathConnected_compl_of_one_lt_rank (by
    rw [Complex.rank_real_complex]; exact_mod_cast one_lt_two)).joinedIn x hx y hy

end JacobiMonodromy
