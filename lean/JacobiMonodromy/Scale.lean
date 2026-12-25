import JacobiMonodromy.ChartSheets
import JacobiMonodromy.FiniteSheets

/-!
# Contraction of an edge: good couplings near the contraction

If `c` is good for the contracted graph, then the couplings `scale δ c` are good for `G` when `δ ≠ 0` is small.
-/

set_option linter.unusedSectionVars false

namespace JacobiMonodromy

open BetheGeometry BetheGeometry.Gaussian Set Function Topology Filter
open scoped unitInterval

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Multigraph V E) (e : E)

/-- The regular points of the chart. -/
abbrev ChartSpace := regularSet (chart G e) (chartDom G e)

/-- The chart on its regular points. -/
noncomputable def chartMap : ChartSpace G e → ℂ × (Rest e → ℂ) := fun x => chart G e x

theorem isLocalHomeomorph_chartMap : IsLocalHomeomorph (chartMap G e) :=
  isLocalHomeomorph_regularSet isOpen_chartDom fun _ hx => (contDiffAt_chart hx).of_le le_top

/-- The points of the chart with a large value on `e`. -/
def largeSet : Set (ChartSpace G e) := {x | ‖x.1.1‖ * finBound G e < 1}

theorem isOpen_largeSet : IsOpen (largeSet G e) := by
  have h : Continuous fun x : ChartSpace G e => ‖x.1.1‖ * finBound G e := by fun_prop
  exact isOpen_lt h continuous_const

theorem continuous_scale : Continuous fun y : ℂ × (Rest e → ℂ) => scale G e y.1 y.2 := by
  refine continuous_pi fun x => ?_
  unfold scale assemble
  by_cases hx : x = e
  · simp only [hx, dite_true]; fun_prop
  · simp only [hx, dite_false]; fun_prop

variable {G e}

/-- The couplings `c` outside the neighbourhood of `e` can be reached from zero while `e` and its neighbours
have zero coupling. -/
def Far (G : Multigraph V E) (e : E) (c : Rest e → ℂ) : Prop :=
  ∃ (d : goodSet G) (γ : Path (origin G) d), (∀ s, IsFar G e (γ s)) ∧
    ∀ x : Rest e, touch G e x = 0 → (d : E → ℂ) x = c x

theorem scale_zero_congr {c d : Rest e → ℂ} (h : ∀ x : Rest e, touch G e x = 0 → c x = d x) :
    scale G e 0 c = scale G e 0 d := by
  unfold scale
  congr 1
  funext x
  by_cases hx : touch G e x = 0
  · rw [h x hx]
  · rw [zero_pow hx, zero_mul, zero_mul]

theorem Far.exists_fin (hij : G.fst e ≠ G.snd e) {c : Rest e → ℂ} (h : Far G e c) :
    ∃ f : {S : Finset (Rest e) // Fat G e S} → E → ℂ, Injective f ∧ ∀ S, f S ∈ simpleSet G ∧
      coupling G (f S) = scale G e 0 c ∧ ‖f S e‖ < finBound G e := by
  obtain ⟨d, γ, h1, h2⟩ := h
  obtain ⟨f, h3, h4⟩ := exists_fin_solutions hij γ h1
  exact ⟨f, h3, fun S => ⟨(h4 S).1, (h4 S).2.1.trans (scale_zero_congr h2), (h4 S).2.2⟩⟩

/-- The point of the chart given by a solution of the contracted graph. -/
noncomputable def basePt (hij : G.fst e ≠ G.snd e) {c : goodSet (contract G e)} (a : Fiber (contract G e) c) :
    ChartSpace G e := ⟨((0 : ℂ), a.sol), zero_mem_regularSet hij a.sol_mem⟩

theorem chartMap_basePt (hij : G.fst e ≠ G.snd e) {c : goodSet (contract G e)}
    (a : Fiber (contract G e) c) : chartMap G e (basePt hij a) = (0, (c : Rest e → ℂ)) := by
  rw [chartMap, basePt, chart_zero hij, a.coupling_sol]

theorem basePt_mem_largeSet (hij : G.fst e ≠ G.snd e) {c : goodSet (contract G e)}
    (a : Fiber (contract G e) c) : basePt hij a ∈ largeSet G e := by simp [largeSet, basePt]

theorem basePt_injective (hij : G.fst e ≠ G.snd e) {c : goodSet (contract G e)} :
    Injective (basePt hij : Fiber (contract G e) c → ChartSpace G e) := fun a b h =>
  Fiber.ext_sol (congrArg (fun x : ChartSpace G e => x.1.2) h)

/-- The first coordinate does not vanish over `δ ≠ 0`. -/
theorem fst_ne_zero {x : ChartSpace G e} {y : ℂ × (Rest e → ℂ)} (h : chartMap G e x = y) (hy : y.1 ≠ 0) :
    x.1.1 ≠ 0 := by
  intro h0
  apply hy
  rw [← h, chartMap, chart, gap, h0, zero_mul]

/-- A point of the chart over `(δ, c)` with `δ ≠ 0` is a simple solution over `scale δ c`. -/
theorem ofChart_spec (hij : G.fst e ≠ G.snd e) {x : ChartSpace G e} {y : ℂ × (Rest e → ℂ)}
    (h : chartMap G e x = y) (hy : y.1 ≠ 0) :
    ofChart x.1 ∈ simpleSet G ∧ coupling G (ofChart x.1) = scale G e y.1 y.2 := by
  have h0 := fst_ne_zero h hy
  refine ⟨ofChart_mem_simpleSet hij x.2 h0, ?_⟩
  rw [coupling_ofChart hij x.2.1 h0, ← h]
  rfl

theorem ofChart_injective : Injective (ofChart : ℂ × (Rest e → ℂ) → E → ℂ) :=
  LeftInverse.injective (g := toChart e) toChart_ofChart

/-- Large points and bounded solutions are different. -/
theorem ofChart_ne {x : ChartSpace G e} (hx : x ∈ largeSet G e) (h0 : x.1.1 ≠ 0) {f : E → ℂ}
    (hf : ‖f e‖ < finBound G e) : ofChart x.1 ≠ f := by
  intro h
  have h1 : f e = x.1.1⁻¹ := by rw [← h, ofChart, assemble_self]
  rw [h1, norm_inv] at hf
  have h2 : 0 < ‖x.1.1‖ := norm_pos_iff.mpr h0
  have h3 : ‖x.1.1‖ * finBound G e < 1 := hx
  have h4 := mul_lt_mul_of_pos_left hf h2
  rw [mul_inv_cancel₀ h2.ne'] at h4
  linarith

theorem natCard_fat : Nat.card {S : Finset (Rest e) // Fat G e S} = fatCount G e := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, fatCount]

/-- Couplings near the contraction are good. -/
theorem eventually_scale_mem (hij : G.fst e ≠ G.snd e) {c : Rest e → ℂ} (hc : c ∈ goodSet (contract G e))
    (hfar : Far G e c) :
    ∀ᶠ y : ℂ × (Rest e → ℂ) in 𝓝 (0, c), y.1 ≠ 0 → scale G e y.1 y.2 ∈ goodSet G := by
  classical
  let p : largeSet G e → ℂ × (Rest e → ℂ) := fun x => chartMap G e x
  have hp : IsLocalHomeomorph p :=
    (isLocalHomeomorph_chartMap G e).comp (isOpen_largeSet G e).isOpenEmbedding_subtypeVal.isLocalHomeomorph
  let B : Set (simpleSet G) := {f | ‖(f : E → ℂ) e‖ < finBound G e}
  have hB : IsOpen B := by
    have h : Continuous fun f : simpleSet G => ‖(f : E → ℂ) e‖ :=
      ((continuous_apply e).comp continuous_subtype_val).norm
    exact isOpen_lt h continuous_const
  let q : B → E → ℂ := fun f => couplingMap G f
  have hq : IsLocalHomeomorph q :=
    (isLocalHomeomorph_couplingMap G).comp hB.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have h1 : ((0 : ℂ), c) ∈ {y | (leaflessCount (contract G e) : ℕ∞) ≤ (p ⁻¹' {y}).encard} := by
    let k : Fiber (contract G e) ⟨c, hc⟩ → p ⁻¹' {((0 : ℂ), c)} := fun a =>
      ⟨⟨basePt hij a, basePt_mem_largeSet hij a⟩, chartMap_basePt hij a⟩
    have hk : Injective k := fun a b h =>
      basePt_injective hij (congrArg (fun x : p ⁻¹' {((0 : ℂ), c)} => (x.1.1 : ChartSpace G e)) h)
    have h2 := ENat.card_le_card_of_injective hk
    rwa [Fiber.encard_eq, ENat.card_coe_set_eq] at h2
  have h2 : scale G e 0 c ∈ {y | (fatCount G e : ℕ∞) ≤ (q ⁻¹' {y}).encard} := by
    obtain ⟨f, hf, hfs⟩ := hfar.exists_fin hij
    let k : {S : Finset (Rest e) // Fat G e S} → q ⁻¹' {scale G e 0 c} := fun S =>
      ⟨⟨⟨f S, (hfs S).1⟩, (hfs S).2.2⟩, (hfs S).2.1⟩
    have hk : Injective k := fun S T h =>
      hf (congrArg (fun x : q ⁻¹' {scale G e 0 c} => (x.1.1.1 : E → ℂ)) h)
    have h3 := ENat.card_le_card_of_injective hk
    rwa [ENat.card_eq_coe_natCard, natCard_fat, ENat.card_coe_set_eq] at h3
  have h3 := (isOpen_le_encard_fiber hp _).mem_nhds h1
  have h4 := (continuous_scale G e).continuousAt.eventually_mem
    (x := ((0 : ℂ), c)) ((isOpen_le_encard_fiber hq _).mem_nhds h2)
  filter_upwards [h3, h4] with y h5 h6 hy
  let A' : Set (E → ℂ) := (fun x : largeSet G e => ofChart x.1.1) '' (p ⁻¹' {y})
  let B' : Set (E → ℂ) := (fun f : B => (f.1.1 : E → ℂ)) '' (q ⁻¹' {scale G e y.1 y.2})
  have hA : A'.encard = (p ⁻¹' {y}).encard := Injective.encard_image
    (fun a b h => Subtype.ext (Subtype.ext (ofChart_injective h))) _
  have hB' : B'.encard = (q ⁻¹' {scale G e y.1 y.2}).encard := Injective.encard_image
    (fun a b h => Subtype.ext (Subtype.ext h)) _
  have hdis : Disjoint A' B' := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨f, -, hf⟩
    exact ofChart_ne x.2 (fst_ne_zero hx hy) f.2 hf.symm
  have hsub : A' ∪ B' ⊆ {f | f ∈ simpleSet G ∧ coupling G f = scale G e y.1 y.2} := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨f, hf, rfl⟩)
    · exact ofChart_spec hij hx hy
    · exact ⟨f.1.2, hf⟩
  show (leaflessCount G : ℕ∞) ≤ _
  rw [encard_fiber_eq]
  refine le_trans ?_ (Set.encard_le_encard hsub)
  rw [Set.encard_union_eq hdis, hA, hB']
  refine le_trans ?_ (add_le_add h5 h6)
  exact_mod_cast leaflessCount_le hij

end JacobiMonodromy
