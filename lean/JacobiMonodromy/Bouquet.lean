import JacobiMonodromy.Loops
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# One vertex with loops

All edges are loops at one vertex and only the coupling of the edge `x` moves. The other edge variables are
`0` or `-1`, and the variable of `x` solves a quadratic equation. With `m` other edges in the set the
discriminant is `1 + 4 c (4 m ^ 2 - 1)`.
-/

set_option linter.unusedSectionVars false

namespace JacobiMonodromy

open BetheGeometry BetheGeometry.Gaussian Set Function Topology Equiv
open scoped unitInterval

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Multigraph V E}

/-- All edges are loops at `v`. -/
def IsBouquet (G : Multigraph V E) (v : V) : Prop := ∀ x, G.fst x = v ∧ G.snd x = v

theorem IsBouquet.endCount {v : V} (hG : IsBouquet G v) (x : E) (i : V) :
    G.endCount x i = if i = v then 2 else 0 := by
  unfold Multigraph.endCount
  rw [(hG x).1, (hG x).2]
  by_cases h : i = v
  · simp [h]
  · simp [h, Ne.symm h]

theorem IsBouquet.leafless {v : V} (hG : IsBouquet G v) (S : Finset E) : Leafless G S := by
  intro i
  unfold Multigraph.deg
  simp only [hG.endCount]
  by_cases h : i = v
  · simp only [h, ite_true, Finset.sum_const, smul_eq_mul]
    omega
  · simp [h]

theorem IsBouquet.leaflessCount {v : V} (hG : IsBouquet G v) :
    BetheGeometry.Gaussian.leaflessCount G = Fintype.card (Finset E) := by
  unfold BetheGeometry.Gaussian.leaflessCount
  rw [Finset.filter_true_of_mem fun S _ => hG.leafless S, Finset.card_univ]

/-- The solution with coupling `c` on `x`, with the set `S` on the other edges, `m` of them. Here `s` is a
square root of the discriminant. -/
noncomputable def loopSol (x : E) (S : Finset E) (c s : ℂ) : E → ℂ := fun y =>
  if y = x then (-(1 - 4 * c * (1 - 2 * ((S.erase x).card : ℂ))) + s) / (2 * (1 - 4 * c))
  else if y ∈ S then -1 else 0

theorem loopSol_self (x : E) (S : Finset E) (c s : ℂ) : loopSol x S c s x =
    (-(1 - 4 * c * (1 - 2 * ((S.erase x).card : ℂ))) + s) / (2 * (1 - 4 * c)) := by simp [loopSol]

theorem loopSol_of_ne {x y : E} (h : y ≠ x) (S : Finset E) (c s : ℂ) :
    loopSol x S c s y = if y ∈ S then -1 else 0 := by simp [loopSol, h]

theorem numerator_bouquet {v : V} (hG : IsBouquet G v) (x : E) (S : Finset E) (c s : ℂ) (i : V) :
    numerator G (loopSol x S c s) i =
      if i = v then 1 - 2 * ((S.erase x).card : ℂ) + 2 * loopSol x S c s x else 1 := by
  unfold numerator edgeSum
  simp only [hG.endCount]
  by_cases h : i = v
  · simp only [h, ite_true]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have h1 : ∑ y ∈ Finset.univ.erase x, ((2 : ℕ) : ℂ) * loopSol x S c s y =
        ∑ y ∈ Finset.univ.erase x, if y ∈ S then (-2 : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [loopSol_of_ne (Finset.ne_of_mem_erase hy)]
      split_ifs <;> norm_num
    have h2 : (Finset.univ.erase x).filter (· ∈ S) = S.erase x := by
      ext y; simp [and_comm]
    rw [h1, ← Finset.sum_filter, h2, Finset.sum_const, nsmul_eq_mul]
    push_cast
    ring
  · simp [h]

/-- The explicit points are simple admissible solutions. -/
theorem loopSol_spec {v : V} (hG : IsBouquet G v) (x : E) (S : Finset E) {c s : ℂ}
    (hc : 1 - 4 * c ≠ 0) (hs : s ≠ 0)
    (hsq : s ^ 2 = 1 + 4 * c * (4 * ((S.erase x).card : ℂ) ^ 2 - 1)) :
    loopSol x S c s ∈ simpleSet G ∧ coupling G (loopSol x S c s) = Pi.single x c := by
  set m : ℂ := ((S.erase x).card : ℂ) with hm
  set f := loopSol x S c s with hf
  have hfx : 2 * (1 - 4 * c) * f x = -(1 - 4 * c * (1 - 2 * m)) + s := by
    rw [hf, loopSol_self, ← hm]
    field_simp
  have hquad : (1 - 4 * c) * f x ^ 2 + (1 - 4 * c * (1 - 2 * m)) * f x - c * (1 - 2 * m) ^ 2 = 0 := by
    have h1 : 4 * (1 - 4 * c) * ((1 - 4 * c) * f x ^ 2 + (1 - 4 * c * (1 - 2 * m)) * f x -
        c * (1 - 2 * m) ^ 2) = 0 := by
      linear_combination (2 * (1 - 4 * c) * f x + (1 - 4 * c * (1 - 2 * m)) + s) * hfx + hsq
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (by norm_num) hc)
  have hnv : ∀ i, numerator G f i = if i = v then 1 - 2 * m + 2 * f x else 1 :=
    numerator_bouquet hG x S c s
  have hn0 : 1 - 2 * m + 2 * f x ≠ 0 := by
    intro h
    have h1 : f x * (1 + f x) = 0 := by
      linear_combination hquad + c * (1 - 2 * m + 2 * f x) * h
    have h2 : (2 * ((S.erase x).card : ℤ) - 1) = 0 ∨ (2 * ((S.erase x).card : ℤ) + 1) = 0 := by
      rcases mul_eq_zero.mp h1 with h3 | h3
      · left
        have h4 : (2 * m - 1 : ℂ) = 0 := by linear_combination -h + 2 * h3
        rw [hm] at h4
        exact_mod_cast h4
      · right
        have h4 : (2 * m + 1 : ℂ) = 0 := by linear_combination -h + 2 * h3
        rw [hm] at h4
        exact_mod_cast h4
    omega
  have hn : ∀ i, numerator G f i ≠ 0 := by
    intro i
    rw [hnv]
    split_ifs
    exacts [hn0, one_ne_zero]
  have hco : coupling G f = Pi.single x c := by
    funext y
    unfold coupling
    rw [(hG y).1, (hG y).2, hnv, ite_eq_left rfl]
    by_cases hy : y = x
    · subst hy
      rw [Pi.single_eq_same, div_eq_iff (mul_ne_zero hn0 hn0)]
      linear_combination hquad
    · rw [Pi.single_eq_of_ne hy, hf, loopSol_of_ne hy]
      split_ifs <;> simp
  refine ⟨⟨hn, fun hdet => ?_⟩, hco⟩
  obtain ⟨h, hh0, hh⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hrow (y : E) : (1 + 2 * f y) * h y -
      ∑ j, coupling G f y * (4 * (1 - 2 * m + 2 * f x)) * h j = 0 := by
    have h1 := congrFun hh y
    simp only [Matrix.mulVec, dotProduct, weakJacobian, Matrix.of_apply, sub_mul, ite_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.zero_apply,
      (hG y).1, (hG y).2, hG.endCount, hnv] at h1
    rw [← h1]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  have hne (y : E) (hy : y ≠ x) : h y = 0 := by
    have h1 := hrow y
    rw [hco, Pi.single_eq_of_ne hy] at h1
    simp only [zero_mul, Finset.sum_const_zero, sub_zero, hf, loopSol_of_ne hy] at h1
    refine (mul_eq_zero.mp h1).resolve_left ?_
    split_ifs <;> norm_num
  have hx : h x = 0 := by
    have h1 := hrow x
    rw [hco, Pi.single_eq_same, Finset.sum_eq_single_of_mem x (Finset.mem_univ _)
      fun y _ hy => by rw [hne y hy, mul_zero]] at h1
    have h2 : s * h x = 0 := by linear_combination h1 - h x * hfx
    exact (mul_eq_zero.mp h2).resolve_left hs
  refine hh0 (funext fun y => ?_)
  by_cases hy : y = x
  · rw [hy, hx]; rfl
  · rw [hne y hy]; rfl

end JacobiMonodromy
