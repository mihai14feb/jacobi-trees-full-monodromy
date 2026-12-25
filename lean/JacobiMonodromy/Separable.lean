import JacobiMonodromy.Clear
import Mathlib.RingTheory.Localization.Integral
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable

/-!
# Replacing a polynomial with parameters by a separable one

`S` is a polynomial in `t` whose coefficients are polynomials in the parameters `b`. If some property holds at all
`(b, t)` with `t ≠ 0` and `S (b, t) ≠ 0`, then `S` can be chosen such that, for generic `b`, it has simple nonzero
roots in `t` and constant degree.
-/

namespace JacobiMonodromy

open Polynomial

variable {ι : Type*}

/-- The value of `S` at the parameter `b` and the point `t`. -/
noncomputable def val (S : (MvPolynomial ι ℂ)[X]) (b : ι → ℂ) (t : ℂ) : ℂ :=
  (S.map (MvPolynomial.eval b)).eval t

theorem val_mul (S T : (MvPolynomial ι ℂ)[X]) (b : ι → ℂ) (t : ℂ) : val (S * T) b t = val S b t * val T b t := by
  simp [val]

theorem val_C (a : MvPolynomial ι ℂ) (b : ι → ℂ) (t : ℂ) : val (C a) b t = MvPolynomial.eval b a := by
  simp [val]

theorem val_add (S T : (MvPolynomial ι ℂ)[X]) (b : ι → ℂ) (t : ℂ) : val (S + T) b t = val S b t + val T b t := by
  simp [val]

theorem val_pow (S : (MvPolynomial ι ℂ)[X]) (n : ℕ) (b : ι → ℂ) (t : ℂ) : val (S ^ n) b t = val S b t ^ n := by
  simp [val]

theorem val_prod {κ : Type*} (s : Finset κ) (S : κ → (MvPolynomial ι ℂ)[X]) (b : ι → ℂ) (t : ℂ) :
    val (∏ k ∈ s, S k) b t = ∏ k ∈ s, val (S k) b t := by
  simp [val, Polynomial.map_prod, Polynomial.eval_prod]

theorem val_X (b : ι → ℂ) (t : ℂ) : val X b t = t := by simp [val]

/-- The property holds for generic `b` at all nonzero `t` where `S` does not vanish. -/
def Controls (Good : (ι → ℂ) → ℂ → Prop) (S : (MvPolynomial ι ℂ)[X]) : Prop :=
  S ≠ 0 ∧ ∃ R : MvPolynomial ι ℂ, R ≠ 0 ∧ ∀ b, MvPolynomial.eval b R ≠ 0 → ∀ t, t ≠ 0 → val S b t ≠ 0 → Good b t

theorem exists_controls_separable {Good : (ι → ℂ) → ℂ → Prop} {Q : (MvPolynomial ι ℂ)[X]}
    (hQ : Controls Good Q) : ∃ S : (MvPolynomial ι ℂ)[X], Controls Good S ∧ S.coeff 0 ≠ 0 ∧
      ∃ (U W : (MvPolynomial ι ℂ)[X]) (r : MvPolynomial ι ℂ), r ≠ 0 ∧ U * S + W * derivative S = C r := by
  classical
  -- a polynomial of least degree
  have hex : ∃ n, ∃ S, Controls Good S ∧ S.natDegree = n := ⟨_, Q, hQ, rfl⟩
  obtain ⟨S, hS, hSn⟩ := Nat.find_spec hex
  have hmin (T : (MvPolynomial ι ℂ)[X]) (hT : Controls Good T) : S.natDegree ≤ T.natDegree :=
    hSn.trans_le (Nat.find_min' hex ⟨T, hT, rfl⟩)
  obtain ⟨hS0, R, hR, hRS⟩ := hS
  refine ⟨S, ⟨hS0, R, hR, hRS⟩, fun h0 => ?_, ?_⟩
  · obtain ⟨T, rfl⟩ := X_dvd_iff.mpr h0
    have hT0 : T ≠ 0 := right_ne_zero_of_mul hS0
    have h1 := hmin T ⟨hT0, R, hR, fun b hb t ht hv => hRS b hb t ht (by
      rw [val_mul, val_X]; exact mul_ne_zero ht hv)⟩
    rw [natDegree_X_mul hT0] at h1
    omega
  let K := FractionRing (MvPolynomial ι ℂ)
  let m : (MvPolynomial ι ℂ)[X] →+* K[X] := mapRingHom (algebraMap (MvPolynomial ι ℂ) K)
  have hinj : Function.Injective (algebraMap (MvPolynomial ι ℂ) K) := IsFractionRing.injective (MvPolynomial ι ℂ) K
  have hm : Function.Injective m := map_injective _ hinj
  have hclear (p : K[X]) : ∃ (P : (MvPolynomial ι ℂ)[X]) (r : (MvPolynomial ι ℂ)), r ≠ 0 ∧ m P = C (algebraMap (MvPolynomial ι ℂ) K r) * p := by
    obtain ⟨r, hrM, hr⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (MvPolynomial ι ℂ)) p
    refine ⟨IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial ι ℂ)) p, r, nonZeroDivisors.ne_zero hrM, ?_⟩
    refine Eq.trans hr ?_
    rw [Algebra.smul_def, Polynomial.algebraMap_apply]
  have hmC (a : (MvPolynomial ι ℂ)) : m (C a) = C (algebraMap (MvPolynomial ι ℂ) K a) := map_C _
  have hsq : Squarefree (m S) := by
    rintro g ⟨h, hgh⟩
    by_contra hg
    have hmS : m S ≠ 0 := (map_ne_zero_iff m hm).mpr hS0
    have hg0 : g ≠ 0 := by rintro rfl; simp at hgh; exact hmS hgh
    have hh0 : h ≠ 0 := by rintro rfl; simp at hgh; exact hmS hgh
    have hgd : 0 < g.natDegree := Nat.pos_of_ne_zero fun h1 => hg (isUnit_iff_degree_eq_zero.mpr
      (by rw [degree_eq_natDegree hg0, h1]; rfl))
    obtain ⟨T, r, hr, hT⟩ := hclear (g * h)
    obtain ⟨H, r', hr', hH⟩ := hclear h
    have hr0 : algebraMap (MvPolynomial ι ℂ) K r ≠ 0 := (map_ne_zero_iff _ hinj).mpr hr
    have hT0 : T ≠ 0 := by
      rintro rfl
      rw [map_zero] at hT
      exact mul_ne_zero (C_ne_zero.mpr hr0) (mul_ne_zero hg0 hh0) hT.symm
    have hrel : C r' * (T * T) = C (r * r) * (S * H) := by
      apply hm
      simp only [map_mul, hmC, hT, hH, hgh]
      ring
    have hdeg : T.natDegree < S.natDegree := by
      have h1 : (m T).natDegree = T.natDegree := natDegree_map_eq_of_injective hinj T
      have h2 : (m S).natDegree = S.natDegree := natDegree_map_eq_of_injective hinj S
      rw [← h1, ← h2, hT, hgh, natDegree_C_mul hr0, natDegree_mul hg0 hh0,
        natDegree_mul (mul_ne_zero hg0 hg0) hh0, natDegree_mul hg0 hg0]
      omega
    refine absurd (hmin T ⟨hT0, R * r', mul_ne_zero hR hr', fun b hb t ht hv => ?_⟩) (not_le.mpr hdeg)
    rw [map_mul] at hb
    refine hRS b (left_ne_zero_of_mul hb) t ht fun hz => ?_
    have h1 := congrArg (fun P => val P b t) hrel
    rw [val_mul, val_mul, val_C, val_mul, val_mul S H, hz, zero_mul, mul_zero] at h1
    exact mul_ne_zero (right_ne_zero_of_mul hb) (mul_ne_zero hv hv) h1
  have hsep : (m S).Separable := PerfectField.separable_iff_squarefree.mpr hsq
  obtain ⟨u, w, huw⟩ := hsep
  obtain ⟨U, r, hr, hU⟩ := hclear u
  obtain ⟨W, r', hr', hW⟩ := hclear w
  refine ⟨C r' * U, C r * W, r * r', mul_ne_zero hr hr', ?_⟩
  apply hm
  have hd : m (derivative S) = derivative (m S) := (derivative_map S _).symm
  simp only [map_add, map_mul, hmC, hU, hW, hd]
  linear_combination C (algebraMap (MvPolynomial ι ℂ) K r) * C (algebraMap (MvPolynomial ι ℂ) K r') * huw

end JacobiMonodromy
