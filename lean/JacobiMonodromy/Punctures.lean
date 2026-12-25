import JacobiMonodromy.Roots
import JacobiMonodromy.Rays
import JacobiMonodromy.Motion
import JacobiMonodromy.Induction

/-!
# The bad points of generic lines

For generic coefficients the bad points of a line are among simple roots of a polynomial, so they move continuously
and never meet. The group of the line is then the same for all generic coefficients.
-/

set_option linter.unusedSectionVars false

namespace JacobiMonodromy

open BetheGeometry BetheGeometry.Gaussian Polynomial Topology Filter Set Equiv
open scoped unitInterval

section Clear

variable {ι κ : Type*}

theorem exists_clear_val (P : MvPolynomial κ ℂ) (A : κ → (MvPolynomial ι ℂ)[X]) (d : (MvPolynomial ι ℂ)[X]) :
    ∃ (M : ℕ) (Q : (MvPolynomial ι ℂ)[X]), ∀ b t, val d b t ≠ 0 →
      val Q b t = val d b t ^ M * MvPolynomial.eval (fun s => val (A s) b t / val d b t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, C (MvPolynomial.C a), fun b t _ => by simp [val_C]⟩
  | add p q hp hq =>
    obtain ⟨m, P', hP⟩ := hp
    obtain ⟨n, Q', hQ⟩ := hq
    refine ⟨m + n, d ^ n * P' + d ^ m * Q', fun b t h => ?_⟩
    rw [val_add, val_mul, val_mul, val_pow, val_pow, hP b t h, hQ b t h, map_add]
    ring
  | mul_X p s hp =>
    obtain ⟨m, P', hP⟩ := hp
    refine ⟨m + 1, P' * A s, fun b t h => ?_⟩
    rw [val_mul, hP b t h, map_mul, MvPolynomial.eval_X, pow_succ]
    field_simp

end Clear

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Multigraph V E)

/-- The factor `1 - D_k t` as a polynomial. -/
noncomputable def denPoly (k : V) : (MvPolynomial (E ⊕ V) ℂ)[X] := 1 - C (MvPolynomial.X (.inr k)) * X

theorem val_denPoly (k : V) (b : E ⊕ V → ℂ) (t : ℂ) : val (denPoly k) b t = 1 - b (.inr k) * t := by
  simp [val, denPoly]

theorem exists_controls :
    ∃ Q : (MvPolynomial (E ⊕ V) ℂ)[X], Controls (fun b t => (b, t) ∈ lineDom G) Q := by
  obtain ⟨P, hP, h⟩ := exists_generic_encard G
  let N : (MvPolynomial (E ⊕ V) ℂ)[X] := ∏ k, denPoly k
  let A (e : E) : (MvPolynomial (E ⊕ V) ℂ)[X] := C (MvPolynomial.X (.inl e)) ^ 2 * X ^ 2 *
    ((∏ k ∈ Finset.univ.erase (G.fst e), denPoly k) * ∏ k ∈ Finset.univ.erase (G.snd e), denPoly k)
  obtain ⟨M, Q, hQ⟩ := exists_clear_val P A (N ^ 2)
  have hN (b : E ⊕ V → ℂ) (t : ℂ) : val N b t = ∏ k, (1 - b (.inr k) * t) := by
    simp only [N, val_prod, val_denPoly]
  have hA (b : E ⊕ V → ℂ) (t : ℂ) (hd : ∀ k, 1 - b (.inr k) * t ≠ 0) :
      (fun e => val (A e) b t / val (N ^ 2) b t) = lineC G b t := by
    funext e
    have h1 : val N b t = (1 - b (.inr (G.fst e)) * t) *
        ∏ k ∈ Finset.univ.erase (G.fst e), (1 - b (.inr k) * t) := by
      rw [hN, Finset.mul_prod_erase _ (fun k => 1 - b (.inr k) * t) (Finset.mem_univ _)]
    have h2 : val N b t = (1 - b (.inr (G.snd e)) * t) *
        ∏ k ∈ Finset.univ.erase (G.snd e), (1 - b (.inr k) * t) := by
      rw [hN, Finset.mul_prod_erase _ (fun k => 1 - b (.inr k) * t) (Finset.mem_univ _)]
    have h3 : ∏ k ∈ Finset.univ.erase (G.fst e), (1 - b (.inr k) * t) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => hd k
    have h4 : ∏ k ∈ Finset.univ.erase (G.snd e), (1 - b (.inr k) * t) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => hd k
    have h5 := hd (G.fst e)
    have h6 := hd (G.snd e)
    rw [val_pow, pow_two]
    nth_rewrite 1 [h1]
    rw [h2]
    simp only [A, val_mul, val_pow, val_C, val_X, val_prod, val_denPoly, MvPolynomial.eval_X, lineC]
    have key (x a₁ a₂ p₁ p₂ : ℂ) (k₁ : a₁ ≠ 0) (k₂ : a₂ ≠ 0) (k₃ : p₁ ≠ 0) (k₄ : p₂ ≠ 0) :
        x * (p₁ * p₂) / (a₁ * p₁ * (a₂ * p₂)) = x / (a₁ * a₂) := by field_simp
    exact key _ _ _ _ _ h5 h6 h3 h4
  have hne (b : E ⊕ V → ℂ) (t : ℂ) (hb : val N b t ≠ 0) (k : V) : 1 - b (.inr k) * t ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (hN b t ▸ hb) k (Finset.mem_univ k)
  refine ⟨N * Q, ?_, 1, one_ne_zero, fun b _ t _ hv => ?_⟩
  · obtain ⟨c, hc⟩ := exists_eval_ne_zero hP
    have hd (k : V) : 1 - (rayCoeff c : E ⊕ V → ℂ) (.inr k) * 1 ≠ 0 := by
      have : (rayCoeff c : E ⊕ V → ℂ) (.inr k) = 0 := rfl
      simp [this]
    have h1 : val N (rayCoeff c) 1 ≠ 0 := by
      rw [hN]; exact Finset.prod_ne_zero_iff.mpr fun k _ => hd k
    have h2 : val (N ^ 2) (rayCoeff c) 1 ≠ 0 := by rw [val_pow]; exact pow_ne_zero 2 h1
    intro h3
    have h4 : val (N * Q) (rayCoeff c) 1 = 0 := by rw [h3]; simp [val]
    rw [val_mul, hQ _ _ h2, hA _ _ hd, lineC_rayCoeff, one_pow, one_smul] at h4
    exact mul_ne_zero h1 (mul_ne_zero (pow_ne_zero _ h2) hc) h4
  · rw [val_mul] at hv
    have h1 := left_ne_zero_of_mul hv
    have h2 := hne b t h1
    refine ⟨h2, ?_⟩
    have h3 := right_ne_zero_of_mul hv
    rw [hQ b t (by rw [val_pow]; exact pow_ne_zero 2 h1), hA b t h2] at h3
    exact (h _ (right_ne_zero_of_mul h3)).ge

/-- The group of a line is the same for all generic coefficients. -/
theorem exists_constant_lineGroup : ∃ R : MvPolynomial (E ⊕ V) ℂ, R ≠ 0 ∧ ∀ b b',
    MvPolynomial.eval b R ≠ 0 → MvPolynomial.eval b' R ≠ 0 → lineGroup G b = lineGroup G b' := by
  obtain ⟨Q, hQ⟩ := exists_controls G
  obtain ⟨S, ⟨hS0, R, hR, hRS⟩, h0, U, W, r, hr, hrel⟩ := exists_controls_separable hQ
  let R' := R * (S.coeff 0 * (S.leadingCoeff * r))
  have hR' : R' ≠ 0 := mul_ne_zero hR (mul_ne_zero h0 (mul_ne_zero (leadingCoeff_ne_zero.mpr hS0) hr))
  have hle (b₁ : E ⊕ V → ℂ) (hb : MvPolynomial.eval b₁ R' ≠ 0) :
      ∀ᶠ b in 𝓝 b₁, lineGroup G b ≤ lineGroup G b₁ := by
    simp only [R', map_mul] at hb
    have h1 := right_ne_zero_of_mul hb
    have h2 := right_ne_zero_of_mul h1
    obtain ⟨n, ρ, k1, k2, k3, k4⟩ := exists_moving_roots hrel (left_ne_zero_of_mul h1) (left_ne_zero_of_mul h2)
      (right_ne_zero_of_mul h2)
    have h3 : ∀ᶠ b in 𝓝 b₁, MvPolynomial.eval b R ≠ 0 :=
      (contDiff_eval R).continuous.continuousAt.eventually_ne (left_ne_zero_of_mul hb)
    refine ((lineFamily G).eventually_loops_subset (zero_mem_goodSet G) ρ b₁ k1 k2 k3 ?_).mono
      fun b hb => lineGroup_mono hb
    filter_upwards [k4, h3] with b h4 h5 z hz
    by_cases hz0 : z = 0
    · rw [hz0]; exact zero_mem_lineDom G b
    · exact hRS b h5 z hz0 (h4 z hz)
  refine ⟨R', hR', fun b b' hb hb' => ?_⟩
  obtain ⟨γ, hγ⟩ := joinedIn_eval_ne_zero hb hb'
  have hloc : IsLocallyConstant fun s : I => lineGroup G (γ s) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun s => ?_
    have h1 := (hle (γ s) (hγ s)).and (eventually_lineGroup_le (G := G) (γ s))
    filter_upwards [γ.continuous.continuousAt.eventually h1] with s' h2
    exact le_antisymm h2.1 h2.2
  have h1 := hloc.apply_eq_of_preconnectedSpace 0 1
  simpa using h1

/-- If the loops of good couplings give all permutations, so do the loops of every generic line. -/
theorem exists_generic_lineGroup (h : loopGroup (origin G) = ⊤) : ∃ R : MvPolynomial (E ⊕ V) ℂ, R ≠ 0 ∧
    ∀ b, MvPolynomial.eval b R ≠ 0 → lineGroup G b = ⊤ := by
  obtain ⟨R, hR, hc⟩ := exists_constant_lineGroup G
  refine ⟨R, hR, fun b hb => ?_⟩
  rw [eq_top_iff, ← h]
  refine loopGroup_le fun b₀ => ?_
  obtain ⟨O, hO, hOo, hb₀⟩ := eventually_nhds_iff.mp (eventually_lineGroup_le (G := G) b₀)
  obtain ⟨b', hb', hb'R⟩ := (dense_eval_ne_zero hR).inter_open_nonempty O hOo ⟨b₀, hb₀⟩
  exact (hO b' hb').trans (hc b' b hb'R hb).le

/-- For a connected graph the loops of generic lines give all permutations. -/
theorem exists_generic_full (hG : Links G fun _ => True) : ∃ R : MvPolynomial (E ⊕ V) ℂ, R ≠ 0 ∧
    ∀ b, MvPolynomial.eval b R ≠ 0 → lineGroup G b = ⊤ := by
  refine exists_generic_lineGroup G (loopGroup_eq_top_of_lines (fun E _ _ G h => ?_) _ E G rfl hG)
  obtain ⟨R, hR, h1⟩ := exists_generic_lineGroup G h
  obtain ⟨b, hb⟩ := exists_eval_ne_zero hR
  exact ⟨b, h1 b hb⟩

end JacobiMonodromy
