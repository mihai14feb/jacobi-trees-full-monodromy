import JacobiMonodromy.Contract
import JacobiMonodromy.Bouquet

/-!
# Connectivity by cuts

A set `F` of edges connects the edges of `G` when every set of vertices that no edge of `F` leaves contains all
ends of edges or none. This is stable under contraction.
-/

set_option linter.unusedSectionVars false

namespace JacobiMonodromy

open BetheGeometry BetheGeometry.Gaussian

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Multigraph V E} {e : E}

/-- The edges in `F` connect all ends of edges of `G`. -/
def Links (G : Multigraph V E) (F : E → Prop) : Prop :=
  ∀ A : V → Prop, (∀ y, F y → (A (G.fst y) ↔ A (G.snd y))) →
    ∀ y z, (A (G.fst y) ↔ A (G.fst z)) ∧ (A (G.fst y) ↔ A (G.snd y))

theorem Links.mono {F F' : E → Prop} (h : Links G F) (hF : ∀ y, F y → F' y) : Links G F' :=
  fun A hA => h A fun y hy => hA y (hF y hy)

theorem Links.contract {F : E → Prop} (h : Links G F) : Links (JacobiMonodromy.contract G e) fun y => F y := by
  intro A hA y z
  refine h (fun v => A (merge (G.fst e) (G.snd e) v)) (fun y hy => ?_) y z
  by_cases hye : y = e
  · subst hye
    simp [merge]
  · exact hA ⟨y, hye⟩ hy

theorem Links.of_contract {F : E → Prop} (hG : Links G fun _ => True) (he : F e)
    (h : Links (JacobiMonodromy.contract G e) fun y => F y) : Links G F := by
  intro A hA
  have h1 : A (G.fst e) ↔ A (G.snd e) := hA e he
  have h2 (v : V) : A (merge (G.fst e) (G.snd e) v) ↔ A v := by
    unfold merge
    split_ifs with hv
    · rw [hv]; exact h1
    · rfl
  have h3 := h A fun y hy => by
    show A (merge _ _ _) ↔ A (merge _ _ _)
    rw [h2, h2]
    exact hA y hy
  refine hG A fun y _ => ?_
  by_cases hye : y = e
  · rw [hye]; exact h1
  · have h4 : A (merge (G.fst e) (G.snd e) (G.fst y)) ↔ A (merge (G.fst e) (G.snd e) (G.snd y)) :=
      (h3 ⟨y, hye⟩ ⟨y, hye⟩).2
    rwa [h2, h2] at h4

theorem Links.isBouquet {F : E → Prop} (h : Links G F) (hl : ∀ y, G.fst y = G.snd y) (x : E) :
    IsBouquet G (G.fst x) := by
  have h1 := h (fun v => v = G.fst x) fun y _ => by rw [hl y]
  intro y
  have h2 : G.fst y = G.fst x := (h1 y x).1.mpr rfl
  exact ⟨h2, (hl y).symm.trans h2⟩

/-- An edge next to `x` that can be contracted. -/
theorem Links.exists_touch {x : E} (h : Links G fun y => y ≠ x) (hl : ¬ ∀ y, G.fst y = G.snd y) :
    ∃ e, e ≠ x ∧ G.fst e ≠ G.snd e ∧ (G.fst x = G.fst e ∨ G.fst x = G.snd e) := by
  by_contra! hno
  apply hl
  have h1 := h (fun v => v = G.fst x) fun y hy => by
    by_cases hy' : G.fst y = G.snd y
    · rw [hy']
    · have := hno y hy hy'
      exact iff_of_false (fun h => this.1 h.symm) fun h => this.2 h.symm
  intro y
  have h2 : G.fst y = G.fst x := (h1 y x).1.mpr rfl
  have h3 : G.snd y = G.fst x := (h1 y x).2.mp h2
  rw [h2, h3]

theorem links_of_connected (h : G.Connected) : Links G fun _ => True := by
  intro A hA
  have h1 (a b : V) : A a ↔ A b := by
    have h2 := h.2.2 a (Finset.mem_univ _) b (Finset.mem_univ _)
    induction h2 with
    | refl => rfl
    | tail _ hbc ih =>
      refine ih.trans ?_
      obtain ⟨y, -, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := hbc
      · rw [← h3, ← h4]; exact hA y trivial
      · rw [← h3, ← h4]; exact (hA y trivial).symm
  exact fun y z => ⟨h1 _ _, h1 _ _⟩

end JacobiMonodromy
