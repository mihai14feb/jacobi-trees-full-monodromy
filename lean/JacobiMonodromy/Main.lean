import JacobiMonodromy.Punctures
import JacobiMonodromy.Statement

/-!
# Conjecture 16.1

The curve of admissible solutions over the energies is the pullback of the covering of good couplings along the line
of the coefficients. Its loops give all permutations of every fibre.
-/

set_option linter.unusedSectionVars false

namespace JacobiMonodromy

open BetheGeometry BetheGeometry.Gaussian Set Function Topology Filter Equiv
open scoped unitInterval

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Multigraph V E}

/-- Every permutation over every point of the line comes from a loop of the line that avoids a finite set. -/
theorem exists_loop_of_line {b : E ⊕ V → ℂ} (hb : lineGroup G b = ⊤) {Z : Set ℂ} (hZ : Z.Finite)
    (t : lineSet G b) (ht : (t : ℂ) ∉ Z) (g : Perm (Fiber G (lineMap G b t))) :
    ∃ γ : Path t t, (∀ s, (γ s : ℂ) ∉ Z) ∧ transportEquiv (γ.map (lineMap G b).continuous) = g := by
  obtain ⟨p, hp⟩ := exists_line_path (zero_mem_lineDom G b) t.2
  let P : Path (origin G) (lineMap G b t) := linePath b p hp rfl
  obtain ⟨γ₀, h₀, hg⟩ : ((transportEquiv P).trans g).trans (transportEquiv P).symm ∈ lineGroup G b :=
    hb ▸ Subgroup.mem_top _
  have hc (s : I) : ((p.symm.trans γ₀).trans p) s ∈ lineSet G b := by
    simp only [Path.trans_apply]
    split_ifs
    exacts [hp _, h₀ _, hp _]
  let c : Path t t :=
    { toFun := fun s => ⟨((p.symm.trans γ₀).trans p) s, hc s⟩
      continuous_toFun := ((p.symm.trans γ₀).trans p).continuous.subtype_mk _
      source' := Subtype.ext ((p.symm.trans γ₀).trans p).source
      target' := Subtype.ext ((p.symm.trans γ₀).trans p).target }
  have h1 : c.map (lineMap G b).continuous = (P.symm.trans (linePath b γ₀ h₀ (lineC_origin b))).trans P := by
    refine Path.ext (funext fun s => Subtype.ext ?_)
    show lineC G b (((p.symm.trans γ₀).trans p) s) = _
    simp only [Path.trans_apply]
    split_ifs <;> rfl
  have h2 : transportEquiv (c.map (lineMap G b).continuous) = g := by
    rw [h1]
    refine Equiv.ext fun a => ?_
    rw [transportEquiv_apply, transport_trans, transport_trans, ← transportEquiv_apply (linePath b γ₀ h₀ _), hg]
    show transportEquiv P ((transportEquiv P).symm (g (transportEquiv P ((transportEquiv P).symm a)))) = g a
    simp only [apply_symm_apply]
  obtain ⟨γ, hγ, hav⟩ := exists_homotopic_avoiding (isOpen_lineSet b) c hZ ht ht
  exact ⟨γ, hav, (transportEquiv_congr (hγ.map (lineMap G b))).symm.trans h2⟩

section Curve

variable {D : V → ℂ} {w : E → ℂ} {F : Set ℂ}

/-- The energies outside `F` are good points of the line, and all admissible solutions there are simple. -/
structure IsRegular (G : Multigraph V E) (D : V → ℂ) (w : E → ℂ) (F : Set ℂ) : Prop where
  finite : F.Finite
  zero_mem : (0 : ℂ) ∈ F
  good : ∀ z, z ∉ F → (Sum.elim w D, z⁻¹) ∈ lineDom G
  simple : ∀ z, z ∉ F → ∀ v f, IsAdmissible G D w z v f →
    (weakJacobian G (normalizedCoefficient G (fun i => D i - z) w) f).det ≠ 0

theorem exists_isRegular (G : Multigraph V E) (D : V → ℂ) (w : E → ℂ) : ∃ F, IsRegular G D w F := by
  obtain ⟨P, hP, h⟩ := exists_fixed_spectral_degree G D w
  refine ⟨insert 0 ({z | (Sum.elim w D, z⁻¹) ∉ lineDom G} ∪ {z | P.eval z = 0}), ?_, mem_insert _ _,
    fun z hz => ?_, fun z hz => ?_⟩
  · refine (Set.Finite.union ?_ ?_).insert 0
    · exact (finite_line G (Sum.elim w D)).preimage inv_injective.injOn
    · exact (P.roots.toFinset.finite_toSet).subset fun z hz => by simpa [hP] using hz
  · by_contra h1
    exact hz (Or.inr (Or.inl h1))
  · exact (h z fun h1 => hz (Or.inr (Or.inr h1))).2.2

variable (hF : IsRegular G D w F)
include hF

theorem IsRegular.ne_zero {z : ℂ} (hz : z ∉ F) : z ≠ 0 := by rintro rfl; exact hz hF.zero_mem

theorem IsRegular.sub_ne_zero {z : ℂ} (hz : z ∉ F) (i : V) : D i - z ≠ 0 := by
  have h1 : 1 - D i * z⁻¹ ≠ 0 := (hF.good z hz).1 i
  intro h2
  apply h1
  rw [sub_eq_zero.mp h2, mul_inv_cancel₀ (hF.ne_zero hz), sub_self]

theorem IsRegular.lineC_eq {z : ℂ} (hz : z ∉ F) :
    lineC G (Sum.elim w D) z⁻¹ = normalizedCoefficient G (fun i => D i - z) w := lineC_inv G (hF.ne_zero hz)

/-- The good couplings of an energy. -/
noncomputable def IsRegular.base : C({z : ℂ // z ∉ F}, goodSet G) where
  toFun z := lineMap G (Sum.elim w D) ⟨(z : ℂ)⁻¹, hF.good z z.2⟩
  continuous_toFun := by
    refine (lineMap G (Sum.elim w D)).continuous.comp (Continuous.subtype_mk ?_ _)
    exact continuous_subtype_val.inv₀ fun z => hF.ne_zero z.2

theorem IsRegular.base_val (z : {z : ℂ // z ∉ F}) :
    (hF.base z : E → ℂ) = normalizedCoefficient G (fun i => D i - z) w := hF.lineC_eq z.2

theorem IsRegular.mem_simpleSet {z : ℂ} (hz : z ∉ F) {v : V → ℂ} {f : E → ℂ} (h : IsAdmissible G D w z v f) :
    f ∈ simpleSet G := by
  obtain ⟨h1, h2⟩ := coupling_of_isAdmissible G (hF.sub_ne_zero hz) h
  exact ⟨h1, h2 ▸ hF.simple z hz v f h⟩

/-- The edge variables of a point of the curve, as a point over the good couplings. -/
noncomputable def IsRegular.edge : C(SpectralCurve G D w F, couplingMap G ⁻¹' goodSet G) where
  toFun p := ⟨⟨p.1.2.2, hF.mem_simpleSet p.2.2 p.2.1⟩, by
    have h1 := (coupling_of_isAdmissible G (hF.sub_ne_zero p.2.2) p.2.1).2
    show coupling G p.1.2.2 ∈ goodSet G
    rw [h1, ← hF.lineC_eq p.2.2]
    exact (hF.good _ p.2.2).2⟩
  continuous_toFun := by
    refine (Continuous.subtype_mk ?_ _).subtype_mk _
    exact (continuous_snd.comp continuous_snd).comp continuous_subtype_val

theorem IsRegular.edge_spec (p : SpectralCurve G D w F) :
    (goodSet G).restrictPreimage (couplingMap G) (hF.edge p) = hF.base (energy G D w F p) := by
  refine Subtype.ext ?_
  rw [hF.base_val]
  exact (coupling_of_isAdmissible G (hF.sub_ne_zero p.2.2) p.2.1).2

theorem IsRegular.isAdmissible (z : {z : ℂ // z ∉ F}) (x : couplingMap G ⁻¹' goodSet G)
    (h : (goodSet G).restrictPreimage (couplingMap G) x = hF.base z) :
    IsAdmissible G D w z (fun i => numerator G x.1.1 i / (D i - z)) x.1.1 := by
  have hd := hF.sub_ne_zero z.2
  have hn := x.1.2.1
  have hc : coupling G x.1.1 = normalizedCoefficient G (fun i => D i - z) w :=
    (congrArg Subtype.val h).trans (hF.base_val z)
  refine ⟨⟨fun i => mul_div_cancel₀ _ (hd i), fun e => ?_⟩, fun i => div_ne_zero (hn i) (hd i)⟩
  have h1 := congrFun hc e
  rw [coupling, normalizedCoefficient, div_eq_div_iff (mul_ne_zero (hn _) (hn _)) (mul_ne_zero (hd _) (hd _))] at h1
  have h2 := hd (G.fst e)
  have h3 := hd (G.snd e)
  field_simp
  linear_combination h1

theorem IsRegular.vertex_eq (p : SpectralCurve G D w F) :
    p.1.2.1 = fun i => numerator G p.1.2.2 i / (D i - p.1.1) := by
  funext i
  rw [numerator_of_isAdmissible G p.2.1, mul_div_cancel_left₀ _ (hF.sub_ne_zero p.2.2 i)]

theorem IsRegular.ext_curve {p q : SpectralCurve G D w F} (h1 : energy G D w F p = energy G D w F q)
    (h2 : hF.edge p = hF.edge q) : p = q := by
  have h3 : p.1.1 = q.1.1 := congrArg Subtype.val h1
  have h4 : p.1.2.2 = q.1.2.2 := congrArg (fun x : couplingMap G ⁻¹' goodSet G => (x.1.1 : E → ℂ)) h2
  refine Subtype.ext (Prod.ext h3 (Prod.ext ?_ h4))
  rw [hF.vertex_eq p, hF.vertex_eq q, h3, h4]

/-- The product of the energies with the covering of good couplings. -/
noncomputable def prodCov (G : Multigraph V E) (F : Set ℂ) :
    {z : ℂ // z ∉ F} × (couplingMap G ⁻¹' goodSet G) → {z : ℂ // z ∉ F} × goodSet G :=
  fun x => (x.1, (goodSet G).restrictPreimage (couplingMap G) x.2)

omit hF in
theorem isCoveringMap_prodCov : IsCoveringMap (prodCov G F) := by
  refine isCoveringMap_of_finite_constant_fibers ?_ (leaflessCount G) (leaflessCount_pos G) ?_
  · intro x
    obtain ⟨e, he, h⟩ := (isCoveringMap_coupling G).isLocalHomeomorph x.2
    exact ⟨(OpenPartialHomeomorph.refl _).prod e, by simp [he], by funext y; simp [prodCov, h]⟩
  · rintro ⟨z, c⟩
    rw [← Fiber.card_eq c]
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.2, congrArg Prod.snd x.2⟩
        invFun := fun a => ⟨(z, a.1), Prod.ext rfl a.2⟩
        left_inv := fun x => Subtype.ext (Prod.ext (congrArg Prod.fst x.2).symm rfl)
        right_inv := fun a => rfl }

/-- The graph of the map from energies to couplings. -/
def IsRegular.graph : Set ({z : ℂ // z ∉ F} × goodSet G) := {y | y.2 = hF.base y.1}

/-- The graph is a copy of the energies. -/
noncomputable def IsRegular.graphHomeo : hF.graph ≃ₜ {z : ℂ // z ∉ F} where
  toFun y := y.1.1
  invFun z := ⟨(z, hF.base z), rfl⟩
  left_inv y := Subtype.ext (Prod.ext rfl y.2.symm)
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The curve is the pullback of the covering of good couplings. -/
noncomputable def IsRegular.curveHomeo : SpectralCurve G D w F ≃ₜ prodCov G F ⁻¹' hF.graph where
  toFun p := ⟨(energy G D w F p, hF.edge p), hF.edge_spec p⟩
  invFun x := ⟨(x.1.1, fun i => numerator G x.1.2.1.1 i / (D i - x.1.1), x.1.2.1.1),
    hF.isAdmissible x.1.1 x.1.2 x.2, x.1.1.2⟩
  left_inv p := Subtype.ext (Prod.ext rfl (Prod.ext (hF.vertex_eq p).symm rfl))
  right_inv x := rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ hF.edge.continuous) _
    exact (continuous_fst.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    have h1 : Continuous fun x : prodCov G F ⁻¹' hF.graph => (x.1.1 : ℂ) := by fun_prop
    have h2 : Continuous fun x : prodCov G F ⁻¹' hF.graph => (x.1.2.1.1 : E → ℂ) := by fun_prop
    refine Continuous.subtype_mk (h1.prodMk (Continuous.prodMk (continuous_pi fun i => ?_) h2)) _
    exact ((contDiff_numerator G i).continuous.comp h2).div (continuous_const.sub h1)
      fun x => hF.sub_ne_zero x.1.1.2 i

theorem IsRegular.isCoveringMap : IsCoveringMap (energy G D w F) :=
  ((isCoveringMap_prodCov.restrictPreimage hF.graph).homeomorph_comp hF.graphHomeo).comp_homeomorph hF.curveHomeo

/-- The fibre of the curve over an energy is the fibre over its couplings. -/
noncomputable def IsRegular.fiberEquiv (z : {z : ℂ // z ∉ F}) :
    energy G D w F ⁻¹' {z} ≃ Fiber G (hF.base z) where
  toFun p := ⟨hF.edge p, (hF.edge_spec p).trans (congrArg _ p.2)⟩
  invFun a := ⟨hF.curveHomeo.symm ⟨(z, a.1), a.2⟩, rfl⟩
  left_inv p := by
    refine Subtype.ext (hF.ext_curve ?_ rfl)
    exact (p.2 : energy G D w F p = z).symm
  right_inv a := rfl

theorem IsRegular.surjective (hb : lineGroup G (Sum.elim w D) = ⊤) (z : {z : ℂ // z ∉ F}) :
    Surjective (hF.isCoveringMap.monodromyPerm z) := by
  intro g
  let ε := hF.fiberEquiv z
  have hZ : {t : ℂ | t⁻¹ ∈ F}.Finite := hF.finite.preimage inv_injective.injOn
  obtain ⟨γ, hγ, hg⟩ := exists_loop_of_line hb hZ ⟨(z : ℂ)⁻¹, hF.good z z.2⟩
    (by rw [mem_ofPred_eq, inv_inv]; exact z.2) ((ε.symm.trans g).trans ε)
  have hγ0 (s : I) : (γ s : ℂ) ≠ 0 := fun h => hγ s (by rw [mem_ofPred_eq, h, inv_zero]; exact hF.zero_mem)
  let δ : Path z z :=
    { toFun := fun s => ⟨(γ s : ℂ)⁻¹, hγ s⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_subtype_val.comp γ.continuous).inv₀ hγ0
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  have h1 : δ.map hF.base.continuous = γ.map (lineMap G (Sum.elim w D)).continuous := by
    refine Path.ext (funext fun s => Subtype.ext ?_)
    show lineC G _ ((γ s : ℂ)⁻¹)⁻¹ = lineC G _ (γ s : ℂ)
    rw [inv_inv]
  refine ⟨.of (.mk δ), Equiv.ext fun a => ε.injective ?_⟩
  have h2 := monodromy_comm hF.isCoveringMap (isCoveringMap_coupling G) hF.edge hF.base hF.edge_spec δ a (ε a) rfl
  have h3 : transport (δ.map hF.base.continuous) (ε a) = ε (g a) := by
    have h4 := Equiv.congr_fun hg (ε a)
    have h5 : ((ε.symm.trans g).trans ε) (ε a) = ε (g a) := by
      rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [h1]
    exact h4.trans h5
  exact (Subtype.ext h2 : transport (δ.map hF.base.continuous) (ε a) = ε _).symm.trans h3

end Curve

/-- Full symmetric monodromy for generic coefficients, for graphs with loops allowed. -/
theorem exists_generic_hasFullMonodromy (G : Multigraph V E) (hG : G.Connected) :
    ∃ P : MvPolynomial (E ⊕ V) ℂ, P ≠ 0 ∧
      ∀ (D : V → ℂ) (w : E → ℂ), MvPolynomial.eval (Sum.elim w D) P ≠ 0 → HasFullMonodromy G D w := by
  obtain ⟨R, hR, h⟩ := exists_generic_full G (links_of_connected hG)
  refine ⟨R, hR, fun D w hb => ?_⟩
  obtain ⟨F, hF⟩ := exists_isRegular G D w
  exact ⟨F, hF.finite, hF.isCoveringMap, fun z =>
    ⟨(Nat.card_congr (hF.fiberEquiv z)).trans (Fiber.card_eq _), hF.surjective (h _ hb) z⟩⟩

/-- Conjecture 16.1 of arXiv:2611.29381. -/
theorem conjecture161 : Conjecture161 := fun _ _ _ _ _ _ G _ hG => exists_generic_hasFullMonodromy G hG

end JacobiMonodromy
