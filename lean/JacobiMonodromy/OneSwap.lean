import JacobiMonodromy.Transfer
import JacobiMonodromy.Lines
import JacobiMonodromy.Cuts
import JacobiMonodromy.BouquetLoops

/-!
# A loop that exchanges exactly two solutions

If the edges other than `x` connect the graph, some loop that moves only the coupling of `x` exchanges two solutions
and fixes all others.
-/

set_option linter.unusedSectionVars false

namespace JacobiMonodromy

open BetheGeometry BetheGeometry.Gaussian Set Function Topology Filter Equiv
open scoped unitInterval

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Multigraph V E} {e : E}

theorem isSwap_conj {α β : Type*} [DecidableEq α] [DecidableEq β] (A : α ≃ β) {g : Perm β}
    (h : Perm.IsSwap ((A.trans g).trans A.symm)) : g.IsSwap := by
  obtain ⟨a, b, hab, h⟩ := h
  refine ⟨A a, A b, A.injective.ne hab, ?_⟩
  rw [← Equiv.symm_trans_swap_trans a b A, ← h]
  ext x
  simp

/-- A loop with a swap can be moved to all nearby base points. -/
theorem eventually_swap {c : goodSet G} (γ : Path c c) (h : Perm.IsSwap (transportEquiv γ)) :
    ∀ᶠ c' in 𝓝 (c : E → ℂ), ∃ (hc' : c' ∈ goodSet G) (γ' : Path (⟨c', hc'⟩ : goodSet G) ⟨c', hc'⟩),
      (∀ t, (γ' t : E → ℂ) = γ t + (c' - c)) ∧ Perm.IsSwap (transportEquiv γ') := by
  let P : Path c c := ((Path.refl c).trans γ).trans (Path.refl c)
  obtain ⟨ε, hε, htube⟩ := exists_tube (isOpen_goodSet G) P
  obtain ⟨ε', hε', htube'⟩ := exists_tube (isOpen_goodSet G) γ
  filter_upwards [Metric.ball_mem_nhds _ hε, Metric.ball_mem_nhds _ hε'] with c' h1 h2
  rw [Metric.mem_ball, dist_eq_norm] at h1 h2
  have hmem (t : I) : (γ t : E → ℂ) + (c' - c) ∈ goodSet G :=
    htube' t (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact h2)
  have hc' : c' ∈ goodSet G := by simpa using hmem 0
  have hline (s : I) : (c : E → ℂ) + ((s : ℝ) : ℂ) • (c' - c) ∈ goodSet G := by
    have h3 := htube' 0
    rw [γ.source] at h3
    refine h3 ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg s.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) s.2.2).trans_lt h2
  let γ' : Path (⟨c', hc'⟩ : goodSet G) ⟨c', hc'⟩ :=
    { toFun := fun t => ⟨_, hmem t⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_subtype_val.comp γ.continuous).add continuous_const
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  let β : Path c (⟨c', hc'⟩ : goodSet G) :=
    { toFun := fun s => ⟨_, hline s⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        fun_prop
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  refine ⟨hc', γ', fun t => rfl, ?_⟩
  have hβ (s : I) : ‖(β s : E → ℂ) - c‖ < ε := by
    show ‖(c : E → ℂ) + ((s : ℝ) : ℂ) • (c' - c) - c‖ < ε
    rw [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg s.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) s.2.2).trans_lt h1
  have hγ' (s : I) : ‖(γ' s : E → ℂ) - γ s‖ < ε := by
    show ‖(γ s : E → ℂ) + (c' - c) - γ s‖ < ε
    rwa [add_sub_cancel_left]
  have hhom : P.Homotopic ((β.trans γ').trans β.symm) := by
    refine homotopic_of_tube _ _ hε htube fun s => ?_
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [P, Path.trans_apply]
    split_ifs
    · exact hβ _
    · exact hγ' _
    · exact hβ _
  have h3 : transportEquiv P = transportEquiv γ := by
    refine Equiv.ext fun a => ?_
    simp only [P, transportEquiv_apply, transport_trans, transport_refl]
  have h4 : transportEquiv ((β.trans γ').trans β.symm) =
      ((transportEquiv β).trans (transportEquiv γ')).trans (transportEquiv β).symm := by
    refine Equiv.ext fun a => ?_
    simp only [transportEquiv_apply, transport_trans, Equiv.trans_apply]
    rfl
  rw [← h3, transportEquiv_congr hhom, h4] at h
  exact isSwap_conj _ h

/-- Some loop that moves only the coupling of `x` exchanges two solutions and fixes the others. -/
def OneSwap (G : Multigraph V E) (x : E) : Prop :=
  ∃ (c : goodSet G) (γ : Path c c), (∀ t y, y ≠ x → (γ t : E → ℂ) y = (c : E → ℂ) y) ∧
    Perm.IsSwap (transportEquiv γ)

theorem Far.congr {c c' : Rest e → ℂ} (h : Far G e c) (hc : ∀ x : Rest e, touch G e x = 0 → c x = c' x) :
    Far G e c' := by
  obtain ⟨d, γ, h1, h2⟩ := h
  exact ⟨d, γ, h1, fun x hx => (h2 x hx).trans (hc x hx)⟩

/-- Points of a line on which `e` and its neighbours have zero coupling are far. -/
theorem far_of_line {b : E ⊕ V → ℂ} (hb : ∀ x, x = e ∨ touch G e x ≠ 0 → b (.inl x) = 0) {t : ℂ}
    (ht : (b, t) ∈ lineDom G) : Far G e fun x => lineC G b t x := by
  obtain ⟨p, hp⟩ := exists_line_path (zero_mem_lineDom G b) ht
  refine ⟨⟨lineC G b t, ht.2⟩, linePath b p hp rfl, fun s => ⟨?_, fun x hx => ?_⟩, fun x _ => rfl⟩
  · rw [linePath_apply, lineC, hb e (Or.inl rfl)]; simp
  · rw [linePath_apply, lineC, hb x (Or.inr hx)]; simp

theorem OneSwap.of_contract (hij : G.fst e ≠ G.snd e) {x : Rest e} (hx : touch G e x ≠ 0)
    (h : OneSwap (contract G e) x) : OneSwap G x := by
  obtain ⟨c, γ, h1, h2⟩ := h
  choose r hr using fun y : Rest e => IsAlgClosed.exists_pow_nat_eq ((c : Rest e → ℂ) y) (by decide : 0 < 2)
  let b : E ⊕ V → ℂ := Sum.elim (fun y => if h : y = e then 0 else if touch G e y = 0 then r ⟨y, h⟩ else 0) 0
  have hb (y : E) (hy : y = e ∨ touch G e y ≠ 0) : b (.inl y) = 0 := by
    rcases hy with rfl | hy
    · simp [b]
    · simp [b, hy]
  have hbt (t : ℂ) (y : Rest e) (hy : touch G e y = 0) : lineC G b t y = t ^ 2 * (c : Rest e → ℂ) y := by
    have h3 : b (.inl (y : E)) = r y := by simp [b, y.2, hy]
    have h4 (k : V) : b (.inr k) = 0 := rfl
    rw [lineC, h3, hr, h4, h4]
    ring
  -- a good point of the line near one
  obtain ⟨t, ⟨hc', γ', h3, h4⟩, ht⟩ : ∃ t : ℂ, (∃ (hc' : t ^ 2 • (c : Rest e → ℂ) ∈ goodSet (contract G e))
      (γ' : Path (⟨_, hc'⟩ : goodSet (contract G e)) ⟨_, hc'⟩),
      (∀ s, (γ' s : Rest e → ℂ) = γ s + (t ^ 2 • (c : Rest e → ℂ) - c)) ∧ Perm.IsSwap (transportEquiv γ')) ∧
      (b, t) ∈ lineDom G := by
    have h5 : Tendsto (fun t : ℂ => t ^ 2 • (c : Rest e → ℂ)) (𝓝[≠] 1) (𝓝 (c : Rest e → ℂ)) := by
      have : Continuous fun t : ℂ => t ^ 2 • (c : Rest e → ℂ) := by fun_prop
      exact (this.tendsto' 1 _ (by simp)).mono_left nhdsWithin_le_nhds
    have h6 : ∀ᶠ t in 𝓝[≠] (1 : ℂ), (b, t) ∈ lineDom G := by
      have h7 : ({t : ℂ | (b, t) ∉ lineDom G} \ {1}).Finite := (finite_line G b).subset Set.sdiff_subset
      have h8 : ∀ᶠ t in 𝓝 (1 : ℂ), t ∉ {t : ℂ | (b, t) ∉ lineDom G} \ {1} :=
        h7.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
      filter_upwards [h8.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h9 h10
      by_contra h11
      exact h9 ⟨h11, h10⟩
    exact ((h5.eventually (eventually_swap γ h2)).and h6).exists
  have hfar : Far G e (t ^ 2 • (c : Rest e → ℂ)) := (far_of_line hb ht).congr fun y hy => hbt t y hy
  have hne {y : Rest e} (hy : touch G e y = 0) : y ≠ x := by
    rintro rfl
    exact hx hy
  have hγ' (s : I) (y : Rest e) (hy : y ≠ x) :
      (γ' s : Rest e → ℂ) y = (t ^ 2 • (c : Rest e → ℂ)) y := by
    rw [h3, Pi.add_apply, Pi.sub_apply, h1 s y hy]; ring
  obtain ⟨δ, d, φ, hφ, h5⟩ := exists_contraction hij hfar (fun _ : Unit => γ')
    fun _ s => hfar.congr fun y hy => (hγ' s y (hne hy)).symm
  obtain ⟨Γ, h6, h7, h8⟩ := h5 ()
  refine ⟨d, Γ, fun s y hy => ?_, ?_⟩
  · have h9 : (d : E → ℂ) = scale G e δ (γ' 0) := by rw [← h6 0, Γ.source]
    rw [h6, h9]
    by_cases hye : y = e
    · subst hye; simp [scale]
    · lift y to Rest e using hye
      have hyx : y ≠ x := fun h => hy (congrArg Subtype.val h)
      rw [scale, scale, assemble_rest, assemble_rest, hγ' s y hyx, hγ' 0 y hyx]
  · obtain ⟨a, a', haa, h9⟩ := h4
    refine ⟨φ a, φ a', hφ.ne haa, Equiv.ext fun z => ?_⟩
    rw [transportEquiv_apply]
    by_cases hz : z ∈ range φ
    · obtain ⟨z, rfl⟩ := hz
      rw [h7, ← transportEquiv_apply, h9, hφ.swap_apply]
    · rw [h8 (fun s y hy => hγ' s y (hne hy)) z hz, swap_apply_of_ne_of_ne]
      · rintro rfl; exact hz ⟨a, rfl⟩
      · rintro rfl; exact hz ⟨a', rfl⟩

theorem card_rest_lt (e : E) : Fintype.card (Rest e) < Fintype.card E :=
  Fintype.card_subtype_lt (x := e) (by simp)

/-- The swap exists for every edge that is not needed for connectivity. -/
theorem oneSwap_of_links (n : ℕ) : ∀ (E : Type v) [Fintype E] [DecidableEq E] (G : Multigraph V E) (x : E),
    Fintype.card E = n → Links G (fun y => y ≠ x) → OneSwap G x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E _ _ G x hn h
    by_cases hl : ∀ y, G.fst y = G.snd y
    · obtain ⟨γ, h1, h2⟩ := exists_loop_swap (h.isBouquet hl x) x
      refine ⟨origin G, γ, fun t y hy => (h1 t y hy).trans rfl, _, _, ?_, h2⟩
      exact (lab_bijective _).1.ne (Finset.singleton_ne_empty x).symm
    · obtain ⟨e, he, hij, ht⟩ := h.exists_touch hl
      refine OneSwap.of_contract (x := ⟨x, he.symm⟩) hij ?_
        (ih _ (hn ▸ card_rest_lt e) (Rest e) (contract G e) ⟨x, he.symm⟩ rfl ?_)
      · unfold touch endWt
        rw [ite_eq_left ht]
        exact Nat.succ_ne_zero _ ∘ (Nat.add_comm _ _).symm.trans
      · exact h.contract.mono fun y hy h => hy (congrArg Subtype.val h)

theorem leaflessCount_lt (hij : G.fst e ≠ G.snd e) : leaflessCount G < 2 * leaflessCount (contract G e) := by
  have h1 := leaflessCount_le hij
  have h2 := fatCount_lt hij
  omega

/-- A graph with a nonempty leafless set has an edge that is not needed for connectivity. -/
theorem exists_links_ne (n : ℕ) : ∀ (E : Type v) [Fintype E] [DecidableEq E] (G : Multigraph V E),
    Fintype.card E = n → Links G (fun _ => True) → 2 ≤ leaflessCount G → ∃ x, Links G fun y => y ≠ x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E _ _ G hn h hL
    by_cases hl : ∀ y, G.fst y = G.snd y
    · have hE : Nonempty E := by
        by_contra hE
        rw [not_nonempty_iff] at hE
        have h1 : leaflessCount G ≤ 1 := by
          unfold leaflessCount
          exact Finset.card_le_one.mpr fun a _ b _ => Subsingleton.elim a b
        omega
      obtain ⟨x⟩ := hE
      have h1 := h.isBouquet hl x
      refine ⟨x, fun A _ y z => ?_⟩
      rw [(h1 y).1, (h1 y).2, (h1 z).1]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · push Not at hl
      obtain ⟨e, he⟩ := hl
      have h1 := leaflessCount_lt he
      obtain ⟨x, hx⟩ := ih _ (hn ▸ card_rest_lt e) (Rest e) (contract G e) rfl
        (h.contract.mono fun _ _ => trivial) (by omega)
      exact ⟨x, h.of_contract (F := fun y => y ≠ (x : E)) x.2.symm (hx.mono fun y hy h => hy (Subtype.ext h))⟩

end JacobiMonodromy
