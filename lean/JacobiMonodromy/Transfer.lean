import JacobiMonodromy.Scale

/-!
# Contraction of an edge: transfer of loops

Loops for the contracted graph give loops for `G` that act in the same way on `L(G / e)` sheets. If only the edges
that touch `e` move, all other sheets are fixed.
-/

set_option linter.unusedSectionVars false

namespace JacobiMonodromy

open BetheGeometry BetheGeometry.Gaussian Set Function Topology Filter
open scoped unitInterval

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Multigraph V E} {e : E}

theorem continuousAt_ofChart {p : ℂ × (Rest e → ℂ)} (hp : p.1 ≠ 0) :
    ContinuousAt (ofChart : ℂ × (Rest e → ℂ) → E → ℂ) p := by
  refine continuousAt_pi.mpr fun x => ?_
  unfold ofChart assemble
  by_cases hx : x = e
  · simp only [hx, dite_true]; exact continuousAt_fst.inv₀ hp
  · simp only [hx, dite_false]; fun_prop

theorem eventually_ne_of_continuousAt {X : Type*} [TopologicalSpace X] [T2Space X] {a b : ℂ → X}
    (ha : ContinuousAt a 0) (hb : ContinuousAt b 0) (h : a 0 ≠ b 0) : ∀ᶠ δ in 𝓝 (0 : ℂ), a δ ≠ b δ :=
  (ha.prodMk hb).eventually_mem ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds h)

theorem exists_contraction (hij : G.fst e ≠ G.snd e) {ι : Type*} [Finite ι] {c : goodSet (contract G e)}
    (hc : Far G e c) (Γ : ι → Path c c) (hΓ : ∀ i t, Far G e (Γ i t)) :
    ∃ (δ : ℂ) (d : goodSet G) (φ : Fiber (contract G e) c → Fiber G d), Injective φ ∧
      ∀ i, ∃ γ : Path d d, (∀ t, (γ t : E → ℂ) = scale G e δ (Γ i t)) ∧
        (∀ a, transport γ (φ a) = φ (transport (Γ i) a)) ∧
        ((∀ t (x : Rest e), touch G e x = 0 → (Γ i t : Rest e → ℂ) x = (c : Rest e → ℂ) x) →
          ∀ b, b ∉ range φ → transport γ b = b) := by
  classical
  have hp := isLocalHomeomorph_chartMap G e
  have hsc := continuous_scale G e
  -- sections of the chart
  have hs (a : Fiber (contract G e) c) : ∃ s : ℂ → ChartSpace G e, s 0 = basePt hij a ∧ ContinuousAt s 0 ∧
      ∀ᶠ δ in 𝓝 (0 : ℂ), s δ ∈ largeSet G e ∧ chartMap G e (s δ) = (δ, (c : Rest e → ℂ)) := by
    obtain ⟨Ψ, h1, h2, h3⟩ := exists_nearby_lifts hp (γ := fun _ => (c : Rest e → ℂ)) continuous_const
      (φ := fun _ => basePt hij a) continuous_const (fun _ => chartMap_basePt hij a) (isOpen_largeSet G e)
      (fun _ => basePt_mem_largeSet hij a)
    exact ⟨fun δ => Ψ δ 0, h1 0, h2 0, h3.mono fun δ h => h.2 0⟩
  choose s hs0 hsc0 hs1 using hs
  have H1 : ∀ᶠ δ in 𝓝 (0 : ℂ), ∀ a, s a δ ∈ largeSet G e ∧ chartMap G e (s a δ) = (δ, (c : Rest e → ℂ)) :=
    eventually_all.mpr hs1
  have H2 : ∀ᶠ δ in 𝓝 (0 : ℂ), ∀ a b, a ≠ b → s a δ ≠ s b δ := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ h => (h hab).elim
    · refine (eventually_ne_of_continuousAt (hsc0 a) (hsc0 b) ?_).mono fun _ h _ => h
      rw [hs0, hs0]
      exact (basePt_injective hij).ne hab
  have H3 : ∀ᶠ δ in 𝓝 (0 : ℂ), ∀ i a, ∃ ψ : I → ChartSpace G e, Continuous ψ ∧
      (∀ t, chartMap G e (ψ t) = (δ, (Γ i t : Rest e → ℂ))) ∧ ψ 0 = s a δ ∧
      ψ 1 = s (transport (Γ i) a) δ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun a => ?_
    obtain ⟨φ, h1, h2, h3, h4, h5⟩ := exists_family (Γ i) a
    let φ' : I → ChartSpace G e := fun t => ⟨((0 : ℂ), φ t), zero_mem_regularSet hij (h2 t)⟩
    have h6 (t : I) : chartMap G e (φ' t) = (0, (Γ i t : Rest e → ℂ)) := by
      rw [chartMap, chart_zero hij, h3]
    obtain ⟨Ψ, k1, k2, k3⟩ := exists_nearby_lifts hp
      (γ := fun t => (Γ i t : Rest e → ℂ)) (continuous_subtype_val.comp (Γ i).continuous) (φ := φ')
      ((continuous_const.prodMk h1).subtype_mk _) h6 isOpen_univ (fun _ => trivial)
    have k4 : ∀ᶠ δ in 𝓝 (0 : ℂ), Ψ δ 0 = s a δ := by
      refine eventually_eq_of_section hp (k2 0) (hsc0 a) ?_ ?_
      · rw [k1, hs0]; exact Subtype.ext (Prod.ext rfl h4)
      · filter_upwards [k3, hs1 a] with δ h7 h8
        rw [(h7.2 0).2, h8.2, (Γ i).source]
    have k5 : ∀ᶠ δ in 𝓝 (0 : ℂ), Ψ δ 1 = s (transport (Γ i) a) δ := by
      refine eventually_eq_of_section hp (k2 1) (hsc0 _) ?_ ?_
      · rw [k1, hs0]; exact Subtype.ext (Prod.ext rfl h5)
      · filter_upwards [k3, hs1 (transport (Γ i) a)] with δ h7 h8
        rw [(h7.2 1).2, h8.2, (Γ i).target]
    filter_upwards [k3, k4, k5] with δ h7 h8 h9
    exact ⟨Ψ δ, h7.1, fun t => (h7.2 t).2, h8, h9⟩
  have H4 : ∀ᶠ δ in 𝓝 (0 : ℂ), ∀ i, ∀ t ∈ (univ : Set I), δ ≠ 0 → scale G e δ (Γ i t) ∈ goodSet G := by
    refine eventually_all.mpr fun i => isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
    have h1 : Continuous fun z : ℂ × I => (z.1, (Γ i z.2 : Rest e → ℂ)) :=
      continuous_fst.prodMk (continuous_subtype_val.comp ((Γ i).continuous.comp continuous_snd))
    exact (h1.tendsto' (0, t) (0, (Γ i t : Rest e → ℂ)) rfl).eventually
      (eventually_scale_mem hij (Γ i t).2 (hΓ i t))
  have H4' : ∀ᶠ δ in 𝓝 (0 : ℂ), δ ≠ 0 → scale G e δ c ∈ goodSet G := by
    have h1 : Continuous fun δ : ℂ => (δ, (c : Rest e → ℂ)) := by fun_prop
    exact (h1.tendsto' 0 (0, (c : Rest e → ℂ)) rfl).eventually (eventually_scale_mem hij c.2 hc)
  -- sections near the finite sheets
  obtain ⟨f, hf, hfs⟩ := hc.exists_fin hij
  have hq := isLocalHomeomorph_couplingMap G
  have hg (S : {S : Finset (Rest e) // Fat G e S}) : ∃ (N : Set (E → ℂ)) (g : (E → ℂ) → simpleSet G),
      IsOpen N ∧ scale G e 0 c ∈ N ∧ ContinuousOn g N ∧ (∀ y ∈ N, couplingMap G (g y) = y) ∧
      g (scale G e 0 c) = ⟨f S, (hfs S).1⟩ := by
    obtain ⟨k, hk, hk'⟩ := hq ⟨f S, (hfs S).1⟩
    have h1 : k ⟨f S, (hfs S).1⟩ = scale G e 0 c := by rw [← hk']; exact (hfs S).2.1
    refine ⟨k.target, k.symm, k.open_target, h1 ▸ k.map_source hk, k.continuousOn_symm, fun y hy => ?_, ?_⟩
    · rw [hk']; exact k.right_inv hy
    · have h2 := k.left_inv hk
      rwa [h1] at h2
  choose N g hN hN0 hgc hgq hg0 using hg
  have hscc : Continuous fun δ : ℂ => scale G e δ c := hsc.comp (by fun_prop : Continuous fun δ : ℂ => (δ, (c : Rest e → ℂ)))
  have hr (S : {S : Finset (Rest e) // Fat G e S}) : ContinuousAt (fun δ : ℂ => g S (scale G e δ c)) 0 :=
    ContinuousAt.comp (f := fun δ : ℂ => scale G e δ c) ((hgc S).continuousAt ((hN S).mem_nhds (hN0 S)))
      hscc.continuousAt
  have H5 : ∀ᶠ δ in 𝓝 (0 : ℂ), ∀ S, scale G e δ c ∈ N S ∧
      ‖(g S (scale G e δ c) : E → ℂ) e‖ < finBound G e := by
    refine eventually_all.mpr fun S => (hscc.continuousAt.eventually_mem ((hN S).mem_nhds (hN0 S))).and ?_
    have h1 : Continuous fun f : simpleSet G => ‖(f : E → ℂ) e‖ :=
      ((continuous_apply e).comp continuous_subtype_val).norm
    have h2 : ContinuousAt (fun δ : ℂ => ‖(g S (scale G e δ c) : E → ℂ) e‖) 0 :=
      ContinuousAt.comp (f := fun δ : ℂ => g S (scale G e δ c)) h1.continuousAt (hr S)
    refine h2.eventually_lt continuousAt_const ?_
    rw [hg0]; exact (hfs S).2.2
  have H6 : ∀ᶠ δ in 𝓝 (0 : ℂ), ∀ S T, S ≠ T → g S (scale G e δ c) ≠ g T (scale G e δ c) := by
    refine eventually_all.mpr fun S => eventually_all.mpr fun T => ?_
    by_cases hab : S = T
    · exact Eventually.of_forall fun _ h => (h hab).elim
    · refine (eventually_ne_of_continuousAt (hr S) (hr T) ?_).mono fun _ h _ => h
      rw [hg0, hg0]
      exact fun h => hab (hf (congrArg Subtype.val h))
  have H7 : ∀ᶠ δ in 𝓝 (0 : ℂ), ∀ i,
      (∀ t (x : Rest e), touch G e x = 0 → (Γ i t : Rest e → ℂ) x = (c : Rest e → ℂ) x) →
      ∀ S, ∀ t ∈ (univ : Set I), scale G e δ (Γ i t) ∈ N S := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : ∀ t (x : Rest e), touch G e x = 0 → (Γ i t : Rest e → ℂ) x = (c : Rest e → ℂ) x
    swap
    · exact Eventually.of_forall fun _ h => (hi h).elim
    refine Eventually.mono (eventually_all.mpr fun S =>
      isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_) fun _ h _ => h
    have h1 : Continuous fun z : ℂ × I => scale G e z.1 (Γ i z.2) :=
      hsc.comp (continuous_fst.prodMk (continuous_subtype_val.comp ((Γ i).continuous.comp continuous_snd)))
    refine h1.continuousAt.eventually_mem ((hN S).mem_nhds ?_)
    show scale G e 0 (Γ i t) ∈ N S
    rw [scale_zero_congr (hi t)]
    exact hN0 S
  -- choice of `δ`
  obtain ⟨δ, ⟨h1, h2, h3, h4, h4', h5, h6, h7⟩, hδ⟩ := ((H1.and (H2.and (H3.and (H4.and (H4'.and
    (H5.and (H6.and H7))))))).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin : ∀ᶠ δ : ℂ in 𝓝[≠] 0, δ ∈ ({0}ᶜ : Set ℂ))).exists
  have hδ0 : δ ≠ 0 := hδ
  let d : goodSet G := ⟨scale G e δ c, h4' hδ0⟩
  let φ : Fiber (contract G e) c → Fiber G d := fun a => Fiber.of (ofChart (s a δ).1)
    (ofChart_spec hij (h1 a).2 hδ0).1 (ofChart_spec hij (h1 a).2 hδ0).2
  let ρ : {S : Finset (Rest e) // Fat G e S} → Fiber G d := fun S =>
    Fiber.of (g S (scale G e δ c)) (g S (scale G e δ c)).2 (hgq S _ (h5 S).1)
  have hφ : Injective φ := fun a b hab => by
    by_contra hne
    exact h2 a b hne (Subtype.ext (ofChart_injective (congrArg Fiber.sol hab)))
  have hρ : Injective ρ := fun S T hST => by
    by_contra hne
    exact h6 S T hne (Subtype.ext (congrArg Fiber.sol hST))
  have hsum : Bijective (Sum.elim φ ρ) := by
    refine Injective.bijective_of_nat_card_le (hφ.sumElim hρ fun a S h => ?_) ?_
    · exact ofChart_ne (h1 a).1 (fst_ne_zero (h1 a).2 hδ0) (h5 S).2 (congrArg Fiber.sol h)
    · rw [Fiber.card_eq, Nat.card_sum, Fiber.card_eq, natCard_fat]
      exact leaflessCount_le hij
  refine ⟨δ, d, φ, hφ, fun i => ?_⟩
  let γ : Path d d :=
    { toFun := fun t => ⟨scale G e δ (Γ i t), h4 i t trivial hδ0⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact hsc.comp (continuous_const.prodMk (continuous_subtype_val.comp (Γ i).continuous))
      source' := Subtype.ext (by simp [d])
      target' := Subtype.ext (by simp [d]) }
  refine ⟨γ, fun t => rfl, fun a => ?_, fun hi b hb => ?_⟩
  · obtain ⟨ψ, k1, k2, k3, k4⟩ := h3 i a
    refine transport_eq (fun t => ofChart (ψ t).1) ?_ (fun t => (ofChart_spec hij (k2 t) hδ0).1)
      (fun t => (ofChart_spec hij (k2 t) hδ0).2) (by rw [k3]; rfl) (by rw [k4]; rfl)
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact ContinuousAt.comp (f := fun t => (ψ t).1) (continuousAt_ofChart (fst_ne_zero (k2 t) hδ0))
      (continuous_subtype_val.comp k1).continuousAt
  · obtain ⟨S | S, rfl⟩ := hsum.2 b
    · exact (hb ⟨S, rfl⟩).elim
    · refine transport_eq (fun t => (g S (scale G e δ (Γ i t)) : E → ℂ)) ?_ (fun t => Subtype.prop _)
        (fun t => hgq S _ (h7 i hi S t trivial)) (by rw [(Γ i).source]; rfl) (by rw [(Γ i).target]; rfl)
      exact continuous_subtype_val.comp ((hgc S).comp_continuous
        (hsc.comp (continuous_const.prodMk (continuous_subtype_val.comp (Γ i).continuous)))
        fun t => h7 i hi S t trivial)

end JacobiMonodromy
