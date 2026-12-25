import Mathlib.GroupTheory.Perm.Sign

/-!
# The group theoretic end of the proof

A transitive permutation group on at least three points that contains the swap of a fixed point `o`
with every point except possibly one is the full symmetric group.
-/

namespace JacobiMonodromy

open Equiv

variable {α : Type*} [DecidableEq α]

/-- Swaps with a common point generate the swap of the two other points. -/
theorem swap_mem_of_common {H : Subgroup (Perm α)} {a b o : α}
    (ha : swap o a ∈ H) (hb : swap o b ∈ H) : swap a b ∈ H := by
  by_cases hab : a = b
  · subst hab; rw [swap_self]; exact H.one_mem
  by_cases hbo : b = o
  · subst hbo; rwa [swap_comm]
  have h : swap a b = swap o a * swap o b * (swap o a)⁻¹ := by
    rw [← swap_apply_apply, swap_apply_left, swap_apply_of_ne_of_ne hbo (Ne.symm hab)]
  rw [h]
  exact H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)

/-- If all swaps with `o` lie in `H`, then `H` is everything. -/
theorem eq_top_of_forall_swap_mem [Finite α] {H : Subgroup (Perm α)} (o : α)
    (h : ∀ s, swap o s ∈ H) : H = ⊤ := by
  rw [eq_top_iff, ← Perm.closure_isSwap, Subgroup.closure_le]
  rintro _ ⟨a, b, -, rfl⟩
  exact swap_mem_of_common (h a) (h b)

/-- One missing swap is supplied by transitivity. -/
theorem eq_top_of_swaps_of_transitive [Fintype α] {H : Subgroup (Perm α)}
    (htrans : ∀ a b, ∃ g ∈ H, g a = b) (h3 : 3 ≤ Fintype.card α) (o x : α)
    (h : ∀ s, s ≠ x → swap o s ∈ H) : H = ⊤ := by
  refine eq_top_of_forall_swap_mem o fun s => ?_
  by_cases hs : s = x
  swap
  · exact h s hs
  subst hs
  obtain ⟨y, hy⟩ : ∃ y, y ∉ ({o, s} : Finset α) := by
    by_contra hcon
    push Not at hcon
    have h1 : Fintype.card α ≤ ({o, s} : Finset α).card :=
      Finset.card_le_card fun a _ => hcon a
    have h2 : ({o, s} : Finset α).card ≤ 2 := Finset.card_le_two
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  obtain ⟨g, hg, hgo⟩ := htrans o s
  have h1 : swap s (g y) ∈ H := by
    have h2 := H.mul_mem (H.mul_mem hg (h y hy.2)) (H.inv_mem hg)
    rwa [← swap_apply_apply, hgo] at h2
  have hne : g y ≠ s := fun h2 => hy.1 (g.injective (h2.trans hgo.symm))
  have h2 : swap (g y) o ∈ H := by rw [swap_comm]; exact h _ hne
  rw [swap_comm] at h1
  exact swap_mem_of_common h2 h1

end JacobiMonodromy
