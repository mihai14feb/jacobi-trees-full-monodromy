import JacobiMonodromy.Avoid
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# Loops do not change while the punctures move

If the punctures of the line of `b` are finitely many distinct continuous functions of `b` near `b₁`, then
near `b₁` every loop class of the line of `b` comes from the line of `b₁`.
-/

set_option linter.unusedSectionVars false

namespace JacobiMonodromy

open Filter Set Topology
open scoped unitInterval NNReal

/-- A small Lipschitz perturbation of the identity is a homeomorphism. -/
theorem exists_homeomorph_add {g : ℂ → ℂ} (hg : ∀ z w, ‖g z - g w‖ ≤ 1 / 2 * ‖z - w‖) :
    ∃ h : ℂ ≃ₜ ℂ, ∀ z, h z = z + g z := by
  have h1 : ApproximatesLinearOn (fun z => z + g z)
      ((ContinuousLinearEquiv.refl ℂ ℂ : ℂ ≃L[ℂ] ℂ) : ℂ →L[ℂ] ℂ) univ (1 / 2 : ℝ≥0) := by
    rw [ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith, lipschitzOnWith_univ]
    refine LipschitzWith.of_dist_le_mul fun z w => ?_
    simpa [dist_eq_norm] using hg z w
  refine ⟨h1.toHomeomorph _ (Or.inr ?_), fun z => rfl⟩
  have h2 : ‖((ContinuousLinearEquiv.refl ℂ ℂ).symm : ℂ →L[ℂ] ℂ)‖₊ = 1 := by
    apply NNReal.eq
    simp
  rw [h2, inv_one]
  exact NNReal.half_lt_self one_ne_zero

/-- A tent of height one and radius `δ` at `r`. -/
noncomputable def tent (δ : ℝ) (r z : ℂ) : ℝ := max 0 (1 - ‖z - r‖ / δ)

theorem continuous_tent (δ : ℝ) (r : ℂ) : Continuous (tent δ r) := by
  unfold tent
  fun_prop

theorem tent_self (δ : ℝ) (r : ℂ) : tent δ r r = 1 := by simp [tent]

theorem tent_eq_zero {δ : ℝ} (hδ : 0 < δ) {r z : ℂ} (h : δ ≤ ‖z - r‖) : tent δ r z = 0 := by
  rw [tent, max_eq_left]
  linarith [(one_le_div hδ).mpr h]

theorem abs_tent_sub_le {δ : ℝ} (hδ : 0 < δ) (r z w : ℂ) :
    |tent δ r z - tent δ r w| ≤ ‖z - w‖ / δ := by
  unfold tent
  have h1 : |(1 - ‖z - r‖ / δ) - (1 - ‖w - r‖ / δ)| ≤ ‖z - w‖ / δ := by
    have h2 : (1 - ‖z - r‖ / δ) - (1 - ‖w - r‖ / δ) = (‖w - r‖ - ‖z - r‖) / δ := by ring
    rw [h2, abs_div, abs_of_pos hδ]
    refine div_le_div_of_nonneg_right ?_ hδ.le
    calc |‖w - r‖ - ‖z - r‖| ≤ ‖(w - r) - (z - r)‖ := abs_norm_sub_norm_le _ _
      _ = ‖z - w‖ := by rw [← norm_neg]; congr 1; ring
  rw [max_comm 0, max_comm 0]
  exact (abs_max_sub_max_le_abs _ _ _).trans h1

variable {B F : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {U : Set F} {u₀ : F}

/-- Loops avoiding the punctures can be carried from `b` back to `b₁`. -/
theorem LineFamily.eventually_loops_subset (L : LineFamily B U u₀) (hu : u₀ ∈ U) {n : ℕ}
    (ρ : Fin n → B → ℂ) (b₁ : B) (hinj : Function.Injective fun i => ρ i b₁) (h0 : ∀ i, ρ i b₁ ≠ 0)
    (hc : ∀ᶠ b in 𝓝 b₁, ∀ i, ContinuousAt (ρ i) b)
    (hdom : ∀ᶠ b in 𝓝 b₁, ∀ z, (∀ i, z ≠ ρ i b) → (b, z) ∈ L.dom) :
    ∀ᶠ b in 𝓝 b₁, L.loops b hu ⊆ L.loops b₁ hu := by
  obtain ⟨δ, hδ, hδ0, hδr⟩ : ∃ δ > 0, (∀ i, δ ≤ ‖0 - ρ i b₁‖) ∧
      ∀ i j, i ≠ j → δ ≤ ‖ρ j b₁ - ρ i b₁‖ := by
    have hsm (x : ℝ) (hx : 0 < x) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ x :=
      (eventually_le_nhds hx).filter_mono nhdsWithin_le_nhds
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, δ ≤ ‖0 - ρ i b₁‖ :=
      eventually_all.mpr fun i => hsm _ (by simpa using h0 i)
    have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → δ ≤ ‖ρ j b₁ - ρ i b₁‖ := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => (h hij).elim
      · exact (hsm _ (norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hij (hinj h.symm)))).mono
          fun _ h _ => h
    obtain ⟨δ, ⟨hd1, hd2⟩, hd3⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    exact ⟨δ, hd3, hd1, hd2⟩
  let g (b : B) (z : ℂ) : ℂ := ∑ i, (tent δ (ρ i b₁) z : ℂ) * (ρ i b - ρ i b₁)
  have hsum : ∀ᶠ b in 𝓝 b₁, ∑ i, ‖ρ i b - ρ i b₁‖ < δ / 2 := by
    have h1 : ContinuousAt (fun b => ∑ i, ‖ρ i b - ρ i b₁‖) b₁ :=
      tendsto_finsetSum _ fun i _ => ((hc.self_of_nhds i).sub continuousAt_const).norm
    exact h1.eventually_lt continuousAt_const (by simpa using hδ)
  have hg (b : B) (hb : ∑ i, ‖ρ i b - ρ i b₁‖ < δ / 2) (z w : ℂ) :
      ‖g b z - g b w‖ ≤ 1 / 2 * ‖z - w‖ := by
    have h1 : g b z - g b w = ∑ i, ((tent δ (ρ i b₁) z - tent δ (ρ i b₁) w : ℝ) : ℂ) *
        (ρ i b - ρ i b₁) := by
      simp only [g, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [h1]
    calc _ ≤ ∑ i, ‖z - w‖ / δ * ‖ρ i b - ρ i b₁‖ := by
          refine norm_sum_le_of_le _ fun i _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (abs_tent_sub_le hδ _ _ _) (norm_nonneg _)
      _ = ‖z - w‖ / δ * ∑ i, ‖ρ i b - ρ i b₁‖ := by rw [Finset.mul_sum]
      _ ≤ ‖z - w‖ / δ * (δ / 2) := mul_le_mul_of_nonneg_left hb.le (by positivity)
      _ = 1 / 2 * ‖z - w‖ := by field_simp
  have hg0 (b : B) : g b 0 = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [tent_eq_zero hδ (hδ0 i)]; simp
  have hgr (b : B) (j : Fin n) : ρ j b₁ + g b (ρ j b₁) = ρ j b := by
    have h1 : g b (ρ j b₁) = ρ j b - ρ j b₁ := by
      simp only [g]
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _), tent_self]
      · simp
      · intro i _ hij
        rw [tent_eq_zero hδ (hδr i j hij)]
        simp
    rw [h1]
    ring
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hc.and (hdom.and hsum))
  filter_upwards [Metric.ball_mem_nhds b₁ hη] with b hb
  rintro q ⟨γ, hγ, rfl⟩
  obtain ⟨-, -, hbs⟩ := hball b hb
  obtain ⟨h, hh⟩ := exists_homeomorph_add (hg b hbs)
  have hh0 : h 0 = 0 := by rw [hh, hg0, add_zero]
  have hhr (j : Fin n) : h (ρ j b₁) = ρ j b := by rw [hh, hgr]
  -- move the loop off the punctures of `b`
  let T : Set ℂ := {t | (b, t) ∈ L.dom}
  have hT : IsOpen T := L.isOpen_dom.preimage (by fun_prop)
  let γT : Path (⟨0, L.zero_mem b⟩ : T) ⟨0, L.zero_mem b⟩ :=
    { toFun := fun s => ⟨γ s, hγ s⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  have h0Z : (0 : ℂ) ∉ range fun i => ρ i b := by
    rintro ⟨i, hi⟩
    exact h0 i (h.injective ((hhr i).trans (hi.trans hh0.symm)))
  obtain ⟨γ', hhom, hav⟩ := exists_homotopic_avoiding hT γT (finite_range fun i => ρ i b) h0Z h0Z
  let cb : C(T, U) := ⟨fun t => ⟨L.c (b, t), L.mem _ t.2⟩,
    (L.continuousOn.comp_continuous (by fun_prop) fun t => t.2).subtype_mk _⟩
  have hcb : cb ⟨0, L.zero_mem b⟩ = ⟨u₀, hu⟩ := Subtype.ext (L.c_zero b)
  let γ₀ : Path (0 : ℂ) 0 :=
    { toFun := fun s => h.symm (γ' s)
      continuous_toFun := h.symm.continuous.comp (continuous_subtype_val.comp γ'.continuous)
      source' := by simp [Homeomorph.symm_apply_eq, hh0]
      target' := by simp [Homeomorph.symm_apply_eq, hh0] }
  have hγ₀ (s : I) (i : Fin n) : γ₀ s ≠ ρ i b₁ := by
    intro hs
    refine hav s ⟨i, ?_⟩
    change ρ i b = γ' s
    rw [← hhr, ← hs]
    exact h.apply_symm_apply _
  have hseg (s : I) : AffineMap.lineMap b₁ b (s : ℝ) ∈ Metric.ball b₁ η :=
    (convex_ball _ _).lineMap_mem (Metric.mem_ball_self hη) hb s.2
  have hin (b' : B) (hb' : b' ∈ Metric.ball b₁ η) (s : I) :
      (b', γ₀ s + g b' (γ₀ s)) ∈ L.dom := by
    obtain ⟨-, hd, hs'⟩ := hball b' hb'
    obtain ⟨k, hk⟩ := exists_homeomorph_add (hg b' hs')
    refine hd _ fun i hi => hγ₀ s i (k.injective ?_)
    rw [hk, hk, hgr, hi]
  have hin₁ (s : I) : (b₁, γ₀ s) ∈ L.dom := by
    have h1 := hin b₁ (Metric.mem_ball_self hη) s
    have h2 : g b₁ (γ₀ s) = 0 := Finset.sum_eq_zero fun i _ => by simp
    rwa [h2, add_zero] at h1
  refine ⟨γ₀, hin₁, ?_⟩
  have hfirst : L.push b γ hγ (L.c_zero b) (L.c_zero b) =
      ((γT.map cb.continuous).cast hcb.symm hcb.symm : Path (⟨u₀, hu⟩ : U) ⟨u₀, hu⟩) := by
    ext s; rfl
  have hsecond : ((γT.map cb.continuous).cast hcb.symm hcb.symm :
      Path (⟨u₀, hu⟩ : U) ⟨u₀, hu⟩).Homotopic ((γ'.map cb.continuous).cast hcb.symm hcb.symm) := by
    obtain ⟨H⟩ := hhom.map cb
    exact ⟨H.cast (by ext; rfl) (by ext; rfl)⟩
  have hthird : (L.push b₁ γ₀ hin₁ (L.c_zero b₁) (L.c_zero b₁) : Path (⟨u₀, hu⟩ : U) ⟨u₀, hu⟩).Homotopic
      ((γ'.map cb.continuous).cast hcb.symm hcb.symm) := by
    have hcont : Continuous fun p : I × I =>
        L.c (AffineMap.lineMap b₁ b (p.1 : ℝ), γ₀ p.2 + g (AffineMap.lineMap b₁ b (p.1 : ℝ)) (γ₀ p.2)) := by
      refine L.continuousOn.comp_continuous ?_ fun p => hin _ (hseg p.1) p.2
      have h1 : Continuous fun p : I × I => (AffineMap.lineMap b₁ b (p.1 : ℝ) : B) :=
        AffineMap.lineMap_continuous.comp (continuous_subtype_val.comp continuous_fst)
      have h2 : Continuous fun p : I × I => γ₀ p.2 := γ₀.continuous.comp continuous_snd
      refine h1.prodMk (h2.add (continuous_finsetSum _ fun i _ => ?_))
      refine (Complex.continuous_ofReal.comp ((continuous_tent _ _).comp h2)).mul
        (Continuous.sub ?_ continuous_const)
      exact continuous_iff_continuousAt.mpr fun p =>
        ContinuousAt.comp (f := fun p : I × I => (AffineMap.lineMap b₁ b (p.1 : ℝ) : B))
          ((hball _ (hseg p.1)).1 i) h1.continuousAt
    refine ⟨⟨⟨⟨fun p => ⟨_, L.mem _ (hin _ (hseg p.1) p.2)⟩, hcont.subtype_mk _⟩, fun s => ?_, fun s => ?_⟩,
      fun t s hs => ?_⟩⟩
    · refine Subtype.ext ?_
      have h2 : g b₁ (γ₀ s) = 0 := Finset.sum_eq_zero fun i _ => by simp
      simp [LineFamily.push, h2]
    · refine Subtype.ext ?_
      have h2 : γ₀ s + g b (γ₀ s) = γ' s := by
        rw [← hh]
        exact h.apply_symm_apply _
      simp [h2, cb]
    · have hs0 : γ₀ s = 0 := by
        rcases hs with rfl | hs
        · exact γ₀.source
        · rw [mem_singleton_iff] at hs
          rw [hs]; exact γ₀.target
      refine Subtype.ext ?_
      simp [LineFamily.push, hs0, hg0, L.c_zero]
  rw [hfirst]
  exact Path.Homotopic.Quotient.eq.mpr (hsecond.trans hthird.symm)

end JacobiMonodromy
