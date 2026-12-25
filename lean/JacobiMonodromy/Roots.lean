import JacobiMonodromy.Separable
import JacobiMonodromy.LocalHomeo
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Simple roots move continuously with the parameters
-/

namespace JacobiMonodromy

open Polynomial Topology Filter Set

variable {ι : Type*} [Fintype ι]

theorem contDiff_eval (a : MvPolynomial ι ℂ) : ContDiff ℂ ⊤ fun b : ι → ℂ => MvPolynomial.eval b a := by
  induction a using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
    have h : ContDiff ℂ ⊤ fun b : ι → ℂ => b i := by fun_prop
    simpa using hp.mul h

theorem contDiff_val (S : (MvPolynomial ι ℂ)[X]) : ContDiff ℂ ⊤ fun p : (ι → ℂ) × ℂ => val S p.1 p.2 := by
  induction S using Polynomial.induction_on' with
  | add p q hp hq => simpa only [val_add] using hp.add hq
  | monomial n a =>
    have h : ContDiff ℂ ⊤ fun p : (ι → ℂ) × ℂ => MvPolynomial.eval p.1 a * p.2 ^ n :=
      ((contDiff_eval a).comp contDiff_fst).mul (contDiff_snd.pow n)
    simpa [val] using h

theorem hasDerivAt_val (S : (MvPolynomial ι ℂ)[X]) (b : ι → ℂ) (t : ℂ) :
    HasDerivAt (val S b) (val (derivative S) b t) t := by
  have h := (S.map (MvPolynomial.eval b)).hasDerivAt t
  rw [derivative_map] at h
  exact h

/-- A simple root extends to a continuous root near the parameter. -/
theorem exists_root_function (S : (MvPolynomial ι ℂ)[X]) {b₁ : ι → ℂ} {r : ℂ} (h : val S b₁ r = 0)
    (h' : val (derivative S) b₁ r ≠ 0) :
    ∃ ρ : (ι → ℂ) → ℂ, ρ b₁ = r ∧ ∀ᶠ b in 𝓝 b₁, ContinuousAt ρ b ∧ val S b (ρ b) = 0 := by
  let Ψ : (ι → ℂ) × ℂ → (ι → ℂ) × ℂ := fun p => (p.1, val S p.1 p.2)
  have hΨ : ContDiff ℂ ⊤ Ψ := contDiff_fst.prodMk (contDiff_val S)
  have hx : (b₁, r) ∈ regularSet Ψ univ := by
    refine ⟨trivial, det_ne_zero_of_injective fun v hv => ?_⟩
    have hd : HasFDerivAt Ψ (fderiv ℂ Ψ (b₁, r)) (b₁, r) := (hΨ.differentiable (by simp) _).hasFDerivAt
    have h1 : v.1 = 0 := by
      have h2 := hd.fst.unique (hasFDerivAt_fst (𝕜 := ℂ) (p := (b₁, r)))
      have h3 := congrArg (fun L : (ι → ℂ) × ℂ →L[ℂ] (ι → ℂ) => L v) h2
      simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at h3
      exact h3.symm
    have hinr : HasDerivAt (fun t : ℂ => (b₁, t)) ((0 : ι → ℂ), (1 : ℂ)) r :=
      (hasDerivAt_const r b₁).prodMk (hasDerivAt_id r)
    have h2 := (hd.snd.comp_hasDerivAt r hinr).unique (hasDerivAt_val S b₁ r)
    have h3 : v = v.2 • ((0 : ι → ℂ), (1 : ℂ)) := Prod.ext (by simp [h1]) (by simp)
    have h4 : v.2 * val (derivative S) b₁ r = 0 := by
      rw [← h2, ← smul_eq_mul, ← map_smul, ← h3, ContinuousLinearMap.comp_apply, hv, map_zero]
    exact Prod.ext h1 ((mul_eq_zero.mp h4).resolve_right h')
  obtain ⟨e, he, hpe⟩ := isLocalHomeomorph_regularSet isOpen_univ
    (fun x _ => (hΨ.contDiffAt (x := x)).of_le le_top) ⟨(b₁, r), hx⟩
  have he1 : e ⟨(b₁, r), hx⟩ = (b₁, 0) := by rw [← hpe]; exact Prod.ext rfl h
  have hmem : (b₁, (0 : ℂ)) ∈ e.target := he1 ▸ e.map_source he
  refine ⟨fun b => (e.symm (b, 0)).1.2, ?_, ?_⟩
  · have h1 := e.left_inv he
    rw [he1] at h1
    simp [h1]
  · have hc : Continuous fun b : ι → ℂ => (b, (0 : ℂ)) := by fun_prop
    filter_upwards [hc.continuousAt.eventually_mem (e.open_target.mem_nhds hmem)] with b hb
    refine ⟨?_, ?_⟩
    · exact ContinuousAt.comp (f := fun b : ι → ℂ => e.symm (b, 0)) (g := fun x => x.1.2)
        (by fun_prop) (ContinuousAt.comp (f := fun b : ι → ℂ => (b, (0 : ℂ)))
          (e.continuousAt_symm hb) hc.continuousAt)
    · have h1 := e.right_inv hb
      rw [← hpe] at h1
      have h2 : (e.symm (b, 0)).1.1 = b := congrArg Prod.fst h1
      have h3 : val S (e.symm (b, 0)).1.1 (e.symm (b, 0)).1.2 = 0 := congrArg Prod.snd h1
      rwa [h2] at h3

/-- Near a parameter with simple nonzero roots all roots are given by continuous functions. -/
theorem exists_moving_roots {S U W : (MvPolynomial ι ℂ)[X]} {r : MvPolynomial ι ℂ}
    (hrel : U * S + W * derivative S = C r) {b₁ : ι → ℂ} (h0 : MvPolynomial.eval b₁ (S.coeff 0) ≠ 0)
    (hl : MvPolynomial.eval b₁ S.leadingCoeff ≠ 0) (hr : MvPolynomial.eval b₁ r ≠ 0) :
    ∃ (n : ℕ) (ρ : Fin n → (ι → ℂ) → ℂ), (Function.Injective fun i => ρ i b₁) ∧ (∀ i, ρ i b₁ ≠ 0) ∧
      (∀ᶠ b in 𝓝 b₁, ∀ i, ContinuousAt (ρ i) b) ∧
      ∀ᶠ b in 𝓝 b₁, ∀ z, (∀ i, z ≠ ρ i b) → val S b z ≠ 0 := by
  classical
  have hdeg (b : ι → ℂ) (hb : MvPolynomial.eval b S.leadingCoeff ≠ 0) :
      (S.map (MvPolynomial.eval b)).natDegree = S.natDegree := natDegree_map_of_leadingCoeff_ne_zero _ hb
  have hne (b : ι → ℂ) (hb : MvPolynomial.eval b S.leadingCoeff ≠ 0) : S.map (MvPolynomial.eval b) ≠ 0 := by
    intro h
    apply hb
    have h1 := congrArg (fun p : ℂ[X] => p.coeff S.natDegree) h
    simpa using h1
  have hval (z : ℂ) : val U b₁ z * val S b₁ z + val W b₁ z * val (derivative S) b₁ z =
      MvPolynomial.eval b₁ r := by
    rw [← val_mul, ← val_mul, ← val_add, hrel, val_C]
  set s := S.map (MvPolynomial.eval b₁) with hs
  have hsep : s.Separable := by
    refine ⟨C (MvPolynomial.eval b₁ r)⁻¹ * U.map (MvPolynomial.eval b₁),
      C (MvPolynomial.eval b₁ r)⁻¹ * W.map (MvPolynomial.eval b₁), ?_⟩
    have h1 := congrArg (Polynomial.map (MvPolynomial.eval b₁)) hrel
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, ← derivative_map] at h1
    calc _ = C (MvPolynomial.eval b₁ r)⁻¹ * (U.map (MvPolynomial.eval b₁) * s +
          W.map (MvPolynomial.eval b₁) * derivative s) := by ring
      _ = 1 := by rw [h1, ← C_mul, inv_mul_cancel₀ hr, C_1]
  have hcard : s.roots.toFinset.card = S.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree, hs, hdeg b₁ hl]
  let ε := s.roots.toFinset.equivFin
  have hroot (i : Fin s.roots.toFinset.card) : val S b₁ (ε.symm i) = 0 := by
    have h1 := (ε.symm i).2
    rw [Multiset.mem_toFinset, mem_roots (hne b₁ hl)] at h1
    exact h1
  have hder (i : Fin s.roots.toFinset.card) : val (derivative S) b₁ (ε.symm i) ≠ 0 := by
    intro h1
    have h2 := hval (ε.symm i)
    rw [hroot, h1, mul_zero, mul_zero, add_zero] at h2
    exact hr h2.symm
  choose ρ hρ hρ' using fun i => exists_root_function S (hroot i) (hder i)
  have hinj : Function.Injective fun i => ρ i b₁ := fun i j hij => by
    have hij' : ρ i b₁ = ρ j b₁ := hij
    rw [hρ, hρ] at hij'
    exact ε.symm.injective (Subtype.ext hij')
  refine ⟨_, ρ, hinj, fun i hi => h0 ?_, eventually_all.mpr fun i => (hρ' i).mono fun b h => h.1, ?_⟩
  · have h1 := hroot i
    rw [← hρ, hi] at h1
    simpa [val, coeff_zero_eq_eval_zero] using h1
  · have hdist : ∀ᶠ b in 𝓝 b₁, ∀ i j, i ≠ j → ρ i b ≠ ρ j b := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => (h hij).elim
      · exact (((hρ' i).self_of_nhds.1.prodMk (hρ' j).self_of_nhds.1).eventually_mem
          ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (hinj.ne hij))).mono fun _ h _ => h
    have hl' : ∀ᶠ b in 𝓝 b₁, MvPolynomial.eval b S.leadingCoeff ≠ 0 :=
      (contDiff_eval S.leadingCoeff).continuous.continuousAt.eventually_ne hl
    filter_upwards [hdist, hl', eventually_all.mpr hρ'] with b h1 h2 h3 z hz hv
    let T : Finset ℂ := insert z (Finset.univ.image fun i => ρ i b)
    have hT : T.card = S.natDegree + 1 := by
      rw [Finset.card_insert_of_notMem (by simpa using fun i => (hz i).symm),
        Finset.card_image_of_injective _ (fun i j hij => by_contra fun h => h1 i j h hij),
        Finset.card_univ, Fintype.card_fin, hcard]
    have hsub : T ⊆ (S.map (MvPolynomial.eval b)).roots.toFinset := by
      intro y hy
      rw [Multiset.mem_toFinset, mem_roots (hne b h2)]
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hv
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
        exact (h3 i).2
    have h4 := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
    rw [hT, hdeg b h2] at h4
    omega

end JacobiMonodromy
