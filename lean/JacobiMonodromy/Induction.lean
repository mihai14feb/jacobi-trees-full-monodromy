import JacobiMonodromy.OneSwap
import JacobiMonodromy.Transitive
import JacobiMonodromy.SwapCriterion
import JacobiMonodromy.Avoid

/-!
# The loops of good couplings give all permutations

Induction on the number of edges. For an edge `e` that is not a loop, the lines of `G / e` give all permutations of
more than half of the sheets of `G`.
-/

set_option linter.unusedSectionVars false

namespace JacobiMonodromy

open BetheGeometry BetheGeometry.Gaussian Set Function Topology Filter Equiv
open scoped unitInterval

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Multigraph V E} {e : E}

/-- The good points of the line of `b`. -/
def lineSet (G : Multigraph V E) (b : E ⊕ V → ℂ) : Set ℂ := {t | (b, t) ∈ lineDom G}

theorem isOpen_lineSet (b : E ⊕ V → ℂ) : IsOpen (lineSet G b) := by
  have h : Continuous fun t : ℂ => (b, t) := by fun_prop
  exact (lineFamily G).isOpen_dom.preimage h

/-- The line of `b` as a map to the good couplings. -/
noncomputable def lineMap (G : Multigraph V E) (b : E ⊕ V → ℂ) : C(lineSet G b, goodSet G) where
  toFun t := ⟨lineC G b t, t.2.2⟩
  continuous_toFun := by
    have h : Continuous fun t : lineSet G b => (b, (t : ℂ)) := by fun_prop
    have h2 : Continuous fun t : lineSet G b => lineC G (b, (t : ℂ)).1 (b, (t : ℂ)).2 :=
      ContinuousOn.comp_continuous (f := fun t : lineSet G b => (b, (t : ℂ))) (continuousOn_lineC G) h
        fun t => t.2.1
    exact h2.subtype_mk _

theorem linePath_homotopic {b : E ⊕ V → ℂ} (h0 : (0 : ℂ) ∈ lineSet G b)
    {γ γ' : Path (⟨0, h0⟩ : lineSet G b) ⟨0, h0⟩} (h : γ.Homotopic γ') {p p' : Path (origin G) (origin G)}
    (hp : ∀ s, p s = lineMap G b (γ s)) (hp' : ∀ s, p' s = lineMap G b (γ' s)) : p.Homotopic p' := by
  obtain ⟨F⟩ := h.map (lineMap G b)
  exact ⟨{
    toFun := F
    continuous_toFun := F.continuous
    map_zero_left := fun s => (F.apply_zero s).trans (hp s).symm
    map_one_left := fun s => (F.apply_one s).trans (hp' s).symm
    prop' := fun t s hs => (F.prop' t s hs).trans (hp s).symm }⟩

/-- A loop of a line can avoid a finite set. -/
theorem exists_line_loop_avoiding {b : E ⊕ V → ℂ} {g : Perm (Fiber G (origin G))} (hg : g ∈ lineGroup G b)
    {Z : Set ℂ} (hZ : Z.Finite) (h0 : (0 : ℂ) ∉ Z) :
    ∃ Γ : Path (origin G) (origin G), transportEquiv Γ = g ∧
      ∀ s, ∃ t, t ∉ Z ∧ (Γ s : E → ℂ) = lineC G b t := by
  obtain ⟨γ, h, rfl⟩ := hg
  have h1 : (0 : ℂ) ∈ lineSet G b := zero_mem_lineDom G b
  let γT : Path (⟨0, h1⟩ : lineSet G b) ⟨0, h1⟩ :=
    { toFun := fun s => ⟨γ s, h s⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  obtain ⟨γ', hhom, hav⟩ := exists_homotopic_avoiding (isOpen_lineSet b) γT hZ h0 h0
  let p' : Path (origin G) (origin G) :=
    { toFun := fun s => lineMap G b (γ' s)
      continuous_toFun := (lineMap G b).continuous.comp γ'.continuous
      source' := by rw [γ'.source]; exact Subtype.ext (lineC_origin b)
      target' := by rw [γ'.target]; exact Subtype.ext (lineC_origin b) }
  exact ⟨p', transportEquiv_congr (linePath_homotopic h1 hhom (fun s => rfl) fun s => rfl).symm,
    fun s => ⟨γ' s, hav s, rfl⟩⟩

theorem loopGroup_eq_top_of_contract (hij : G.fst e ≠ G.snd e) (hG : Links G fun _ => True)
    (hL : 2 ≤ leaflessCount G) {b' : Rest e ⊕ V → ℂ} (hb' : lineGroup (contract G e) b' = ⊤) :
    loopGroup (origin G) = ⊤ := by
  let b : E ⊕ V → ℂ := Sum.elim
    (fun y => if h : y = e then 0 else if touch G e y = 0 then b' (.inl ⟨y, h⟩) else 0) fun i => b' (.inr i)
  have hb (y : E) (hy : y = e ∨ touch G e y ≠ 0) : b (.inl y) = 0 := by
    rcases hy with rfl | hy
    · simp [b]
    · simp [b, hy]
  have hbt (t : ℂ) (y : Rest e) (hy : touch G e y = 0) : lineC G b t y = lineC (contract G e) b' t y := by
    have h3 : b (.inl (y : E)) = b' (.inl y) := by simp [b, y.2, hy]
    have h4 (k : V) : b (.inr k) = b' (.inr k) := rfl
    obtain ⟨⟨-, h5⟩, -, h6⟩ := ends_of_touch_eq_zero hy
    have h7 : (contract G e).fst y = G.fst y := ite_eq_right h5
    have h8 : (contract G e).snd y = G.snd y := ite_eq_right h6
    rw [lineC, lineC, h3, h4, h4, h7, h8]
  have hfar (t : ℂ) (ht : (b, t) ∈ lineDom G) : Far G e (lineC (contract G e) b' t) :=
    (far_of_line hb ht).congr fun y hy => hbt t y hy
  have hloop (g : Perm (Fiber (contract G e) (origin _))) := exists_line_loop_avoiding
    (hb'.symm ▸ Subgroup.mem_top g : g ∈ lineGroup (contract G e) b') (finite_line G b)
    fun h => h (zero_mem_lineDom G b)
  choose Γ hΓ hΓZ using hloop
  have hfar0 : Far G e (origin (contract G e)) := by
    have := hfar 0 (zero_mem_lineDom G b)
    rwa [lineC_origin] at this
  obtain ⟨δ, d, φ, hφ, h⟩ := exists_contraction hij hfar0 Γ fun g s => by
    obtain ⟨t, ht, h1⟩ := hΓZ g s
    rw [h1]
    exact hfar t (not_not.mp ht)
  obtain ⟨x, hx⟩ := exists_links_ne _ E G rfl hG hL
  obtain ⟨c, γ, -, hswap⟩ := oneSwap_of_links _ E G x rfl hx
  have h1 : ∃ g ∈ loopGroup d, g.IsSwap :=
    exists_isSwap_of_path (exists_path c d).some ⟨_, transportEquiv_mem γ, hswap⟩
  have h2 : loopGroup d = ⊤ := by
    refine eq_top_of_large_part exists_mem_loopGroup h1 hφ (fun g => ?_) ?_
    · obtain ⟨Γ', -, h3, -⟩ := h g
      refine ⟨_, transportEquiv_mem Γ', fun a => ?_⟩
      rw [transportEquiv_apply, h3, ← transportEquiv_apply, hΓ g]
    · rw [Fiber.card_eq, Fiber.card_eq]
      exact leaflessCount_lt hij
  exact loopGroup_eq_top_of_path (exists_path d (origin G)).some h2

/-- The main induction. The hypothesis `hline` is proved in `Punctures.lean`. -/
theorem loopGroup_eq_top_of_lines
    (hline : ∀ (E : Type v) [Fintype E] [DecidableEq E] (G : Multigraph V E), loopGroup (origin G) = ⊤ →
      ∃ b, lineGroup G b = ⊤) (n : ℕ) : ∀ (E : Type v) [Fintype E] [DecidableEq E] (G : Multigraph V E),
    Fintype.card E = n → Links G (fun _ => True) → loopGroup (origin G) = ⊤ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E _ _ G hn hG
    by_cases hL : leaflessCount G < 2
    · have h1 : Subsingleton (Fiber G (origin G)) := by
        rw [← Finite.card_le_one_iff_subsingleton, Fiber.card_eq]
        omega
      rw [eq_top_iff]
      intro g _
      rw [show g = 1 from Subsingleton.elim _ _]
      exact Subgroup.one_mem _
    rw [not_lt] at hL
    obtain ⟨x, hx⟩ := exists_links_ne _ E G rfl hG hL
    by_cases hl : ∀ y, G.fst y = G.snd y
    · exact (hG.isBouquet hl x).loopGroup_eq_top
    · push Not at hl
      obtain ⟨e, he⟩ := hl
      obtain ⟨b, hb⟩ := hline _ _ (ih _ (hn ▸ card_rest_lt e) (Rest e) (contract G e) rfl
        (hG.contract.mono fun _ _ => trivial))
      exact loopGroup_eq_top_of_contract he hG hL hb

end JacobiMonodromy
