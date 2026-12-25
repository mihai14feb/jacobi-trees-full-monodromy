import JacobiMonodromy.Chart

/-!
# Contraction of an edge: from the chart to solutions of the graph

A regular point `(u, g)` of the chart with `u ≠ 0` is a simple admissible solution of `G`, with `f_e = 1 / u`.
-/

set_option linter.unusedSectionVars false

namespace JacobiMonodromy

open BetheGeometry BetheGeometry.Gaussian Set Function Topology

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Multigraph V E} {e : E}

theorem gap_ne_zero {p : ℂ × (Rest e → ℂ)} (hp : p ∈ chartDom G e) (hu : p.1 ≠ 0) : gap G e p ≠ 0 :=
  mul_ne_zero hu (div_ne_zero hp.1 (mul_ne_zero hp.2.1 hp.2.2.1))

/-- The solution of `G` that belongs to a point of the chart. -/
noncomputable def ofChart (p : ℂ × (Rest e → ℂ)) : E → ℂ := assemble e p.1⁻¹ p.2

theorem numerator_ofChart (hij : G.fst e ≠ G.snd e) {p : ℂ × (Rest e → ℂ)} (hp : p ∈ chartDom G e)
    (hu : p.1 ≠ 0) (k : V) :
    gap G e p ^ endWt G e k * numerator G (ofChart p) k = scaledNum G e p k := by
  have h0 : numerator G (ofChart p) k = restNum G e p.2 k + (G.endCount e k : ℂ) * p.1⁻¹ := by
    rw [numerator_eq G e]; simp [ofChart]
  obtain ⟨h1, h2, h3, h4⟩ := hp
  rw [h0]
  by_cases hk : k = G.fst e
  · subst hk
    rw [endCount_self_fst hij, scaledNum, ite_eq_left rfl, endWt, ite_eq_left (Or.inl rfl), gap]
    have h5 : restNum G e p.2 (G.fst e) + ((1 : ℕ) : ℂ) * p.1⁻¹ = linNum G e p (G.fst e) / p.1 := by
      rw [linNum]; field_simp; push_cast; ring
    rw [h5]
    field_simp
  · by_cases hk' : k = G.snd e
    · subst hk'
      rw [endCount_self_snd hij, scaledNum, ite_eq_right hk, ite_eq_left rfl, endWt,
        ite_eq_left (Or.inr rfl), gap]
      have h5 : restNum G e p.2 (G.snd e) + ((1 : ℕ) : ℂ) * p.1⁻¹ = linNum G e p (G.snd e) / p.1 := by
        rw [linNum]; field_simp; push_cast; ring
      rw [h5]
      field_simp
    · rw [endCount_self_of_ne hk hk', scaledNum, ite_eq_right hk, ite_eq_right hk', endWt,
        ite_eq_right (not_or.mpr ⟨hk, hk'⟩)]
      simp

theorem numerator_ofChart_ne_zero (hij : G.fst e ≠ G.snd e) {p : ℂ × (Rest e → ℂ)}
    (hp : p ∈ chartDom G e) (hu : p.1 ≠ 0) (k : V) : numerator G (ofChart p) k ≠ 0 := by
  intro h
  have h1 := numerator_ofChart hij hp hu k
  rw [h, mul_zero] at h1
  exact scaledNum_ne_zero hp k h1.symm

theorem coupling_ofChart (hij : G.fst e ≠ G.snd e) {p : ℂ × (Rest e → ℂ)} (hp : p ∈ chartDom G e)
    (hu : p.1 ≠ 0) : coupling G (ofChart p) = scale G e (chart G e p).1 (chart G e p).2 := by
  have hg := gap_ne_zero hp hu
  funext y
  by_cases hy : y = e
  · subst hy
    have h1 := numerator_ofChart_ne_zero hij hp hu (G.fst y)
    have h2 := numerator_ofChart_ne_zero hij hp hu (G.snd y)
    have h3 : numerator G (ofChart p) (G.fst y) = linNum G y p (G.fst y) / p.1 := by
      rw [numerator_eq G y, endCount_self_fst hij, linNum]
      simp only [ofChart, assemble_self, assemble_rest]
      field_simp; push_cast; ring
    have h4 : numerator G (ofChart p) (G.snd y) = linNum G y p (G.snd y) / p.1 := by
      rw [numerator_eq G y, endCount_self_snd hij, linNum]
      simp only [ofChart, assemble_self, assemble_rest]
      field_simp; push_cast; ring
    have h5 := hp.2.1
    have h6 := hp.2.2.1
    rw [coupling, h3, h4, scale, assemble_self]
    simp only [chart, gap, ofChart, assemble_self]
    field_simp
    simp only [bigNum, linNum]
    ring
  · have h1 := numerator_ofChart hij hp hu (G.fst y)
    have h2 := numerator_ofChart hij hp hu (G.snd y)
    have h3 := numerator_ofChart_ne_zero hij hp hu (G.fst y)
    have h4 := numerator_ofChart_ne_zero hij hp hu (G.snd y)
    have h5 : ofChart p y = p.2 ⟨y, hy⟩ := by simp [ofChart, assemble, hy]
    have h6 (c : Rest e → ℂ) (δ : ℂ) : scale G e δ c y = δ ^ touch G e y * c ⟨y, hy⟩ := by
      simp [scale, assemble, hy]
    rw [h6, coupling, h5]
    simp only [chart]
    rw [← h1, ← h2, touch, pow_add]
    field_simp

/-- The parameters `(δ, c)` recovered from the couplings. -/
noncomputable def unscale (G : Multigraph V E) (e : E) (c : E → ℂ) : ℂ × (Rest e → ℂ) :=
  (1 - c e, fun x => c x / (1 - c e) ^ touch G e x)

theorem unscale_scale {δ : ℂ} (hδ : δ ≠ 0) (c : Rest e → ℂ) : unscale G e (scale G e δ c) = (δ, c) := by
  refine Prod.ext (by simp [unscale, scale]) (funext fun x => ?_)
  simp only [unscale, scale, assemble_self, assemble_rest, sub_sub_cancel]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ hδ)

/-- The coordinates at infinity of a solution. -/
noncomputable def toChart (e : E) (f : E → ℂ) : ℂ × (Rest e → ℂ) := ((f e)⁻¹, fun x => f x)

theorem ofChart_toChart (f : E → ℂ) : ofChart (toChart e f) = f := by
  funext y
  by_cases hy : y = e
  · subst hy; simp [ofChart, toChart]
  · simp [ofChart, toChart, assemble, hy]

theorem toChart_ofChart (p : ℂ × (Rest e → ℂ)) : toChart e (ofChart p) = p :=
  Prod.ext (by simp [ofChart, toChart]) (funext fun x => by simp [ofChart, toChart])

/-- Regular points of the chart with `u ≠ 0` are simple admissible solutions of `G`. -/
theorem ofChart_mem_simpleSet (hij : G.fst e ≠ G.snd e) {p : ℂ × (Rest e → ℂ)}
    (hp : p ∈ regularSet (chart G e) (chartDom G e)) (hu : p.1 ≠ 0) : ofChart p ∈ simpleSet G := by
  obtain ⟨hpd, hdet⟩ := hp
  have hn := numerator_ofChart_ne_zero hij hpd hu
  refine (mem_simpleSet_iff G).mpr ⟨hn, fun h hh => ?_⟩
  set f := ofChart p with hf
  have hfe : f e = p.1⁻¹ := by simp [hf, ofChart]
  have hfe0 : f e ≠ 0 := by rw [hfe]; exact inv_ne_zero hu
  have ht : toChart e f = p := toChart_ofChart p
  let T : (E → ℂ) →L[ℂ] ℂ × (Rest e → ℂ) :=
    (((-((f e) ^ 2)⁻¹ : ℂ) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : E => ℂ) e)).prod
      (ContinuousLinearMap.pi fun x : Rest e => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : E => ℂ) x)
  have hT : HasFDerivAt (toChart e) T f :=
    ((hasDerivAt_inv hfe0).comp_hasFDerivAt f (hasFDerivAt_apply e f)).prodMk
      (hasFDerivAt_pi.mpr fun x : Rest e => hasFDerivAt_apply (x : E) f)
  have hd1 : HasFDerivAt (chart G e) (fderiv ℂ (chart G e) p) (toChart e f) := by
    rw [ht]; exact ((contDiffAt_chart hpd).differentiableAt (by simp)).hasFDerivAt
  have hd2 : HasFDerivAt (coupling G) (fderiv ℂ (coupling G) f) f :=
    ((contDiffAt_coupling G hn).differentiableAt (by simp)).hasFDerivAt
  have hce : 1 - coupling G f e ≠ 0 := by
    have h1 := congrFun (coupling_ofChart hij hpd hu) e
    rw [scale, assemble_self] at h1
    rw [hf, h1, sub_sub_cancel]
    exact gap_ne_zero hpd hu
  have hd3 : DifferentiableAt ℂ (unscale G e) (coupling G f) := by
    refine DifferentiableAt.prodMk (by fun_prop) (differentiableAt_pi.mpr fun x => ?_)
    have h1 : ContDiffAt ℂ 1 (fun c : E → ℂ => c x) (coupling G f) := by fun_prop
    have h2 : ContDiffAt ℂ 1 (fun c : E → ℂ => (1 - c e) ^ touch G e x) (coupling G f) := by fun_prop
    exact (h1.div h2 (pow_ne_zero _ hce)).differentiableAt (by simp)
  have hev : (fun f' => chart G e (toChart e f')) =ᶠ[𝓝 f] fun f' => unscale G e (coupling G f') := by
    have h1 : ∀ᶠ f' in 𝓝 f, toChart e f' ∈ chartDom G e :=
      hT.continuousAt.eventually_mem (isOpen_chartDom.mem_nhds (ht.symm ▸ hpd))
    have h2 : ∀ᶠ f' in 𝓝 f, f' e ≠ 0 := (continuous_apply e).continuousAt.eventually_ne hfe0
    filter_upwards [h1, h2] with f' h3 h4
    have h5 : (toChart e f').1 ≠ 0 := inv_ne_zero h4
    have h6 := coupling_ofChart hij h3 h5
    rw [ofChart_toChart] at h6
    rw [h6]
    exact (unscale_scale (δ := (chart G e (toChart e f')).1) (gap_ne_zero h3 h5) _).symm
  have h1 := (HasFDerivAt.comp f hd1 hT).unique
    ((HasFDerivAt.comp f hd3.hasFDerivAt hd2).congr_of_eventuallyEq hev)
  have h2 : fderiv ℂ (chart G e) p (T h) = 0 := by
    have h3 := congrArg (fun L : (E → ℂ) →L[ℂ] ℂ × (Rest e → ℂ) => L h) h1
    simp only [ContinuousLinearMap.comp_apply, hh, map_zero] at h3
    exact h3
  have h3 : T h = 0 := eq_zero_of_det_ne_zero hdet h2
  funext y
  by_cases hy : y = e
  · subst hy
    have h4 : -((f y) ^ 2)⁻¹ * h y = 0 := congrArg Prod.fst h3
    exact (mul_eq_zero.mp h4).resolve_left (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hfe0)))
  · exact congrFun (congrArg Prod.snd h3) ⟨y, hy⟩

end JacobiMonodromy
