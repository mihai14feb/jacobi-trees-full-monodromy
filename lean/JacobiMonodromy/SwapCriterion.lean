import JacobiMonodromy.Swaps
import Mathlib.SetTheory.Cardinal.Finite

/-!
# A criterion for the full symmetric group

A transitive group of permutations that contains a swap and induces all permutations on more than half of the
points is the full symmetric group.
-/

namespace JacobiMonodromy

open Equiv Function

variable {α β : Type*} [DecidableEq α]

theorem eq_top_of_large_part [Finite α] [Finite β] {H : Subgroup (Perm α)} (htrans : ∀ a b, ∃ g ∈ H, g a = b)
    (hswap : ∃ g ∈ H, g.IsSwap) {φ : β → α} (hφ : Injective φ)
    (hfull : ∀ g : Perm β, ∃ h ∈ H, ∀ a, h (φ a) = φ (g a)) (hcard : Nat.card α < 2 * Nat.card β) : H = ⊤ := by
  classical
  have hconj {g : Perm α} (hg : g ∈ H) {a b : α} (h : swap a b ∈ H) : swap (g a) (g b) ∈ H := by
    rw [swap_apply_apply]
    exact H.mul_mem (H.mul_mem hg h) (H.inv_mem hg)
  have hsymm {a b : α} (h : swap a b ∈ H) : swap b a ∈ H := by rwa [swap_comm]
  -- every point has a partner
  have hpart (a : α) : ∃ b, b ≠ a ∧ swap a b ∈ H := by
    obtain ⟨g, hg, x, y, hxy, rfl⟩ := hswap
    obtain ⟨h, hh, rfl⟩ := htrans x a
    exact ⟨h y, h.injective.ne hxy.symm, hconj hh hg⟩
  -- two related points of the large part
  obtain ⟨p, q, hpq, hr⟩ : ∃ p q : β, p ≠ q ∧ swap (φ p) (φ q) ∈ H := by
    by_contra! hno
    choose k hk1 hk2 using hpart
    have hk3 (p : β) : k (φ p) ∉ Set.range φ := by
      rintro ⟨q, hq⟩
      refine hno p q ?_ (hq ▸ hk2 (φ p))
      rintro rfl
      exact hk1 _ hq.symm
    have hinj : Injective (Sum.elim φ fun p => k (φ p)) := by
      refine hφ.sumElim (fun p q hpq => ?_) fun p q h => hk3 q ⟨p, h⟩
      by_contra hne
      refine hno p q hne ?_
      have h1 := hk2 (φ p)
      have h2 := hk2 (φ q)
      rw [← hpq] at h2
      exact swap_mem_of_common (hsymm h1) (hsymm h2)
    have h1 := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_sum] at h1
    omega
  -- all points of the large part are related
  have hall (a b : β) : swap (φ a) (φ b) ∈ H := by
    by_cases hab : a = b
    · rw [hab, swap_self]; exact H.one_mem
    obtain ⟨g, hg1, hg2⟩ : ∃ g : Perm β, g p = a ∧ g q = b := by
      refine ⟨(swap p a).trans (swap (swap p a q) b), ?_, ?_⟩
      · rw [trans_apply, swap_apply_left]
        refine swap_apply_of_ne_of_ne ?_ hab
        intro h
        have h1 : swap p a p = swap p a q := by rw [swap_apply_left]; exact h
        exact hpq ((swap p a).injective h1)
      · rw [trans_apply, swap_apply_left]
    obtain ⟨h, hh, h1⟩ := hfull g
    have h2 := hconj hh hr
    rwa [h1, h1, hg1, hg2] at h2
  refine eq_top_of_forall_swap_mem (φ p) fun a => ?_
  obtain ⟨h, hh, ha⟩ := htrans (φ p) a
  obtain ⟨b, b', hb⟩ : ∃ b b', h (φ b) = φ b' := by
    by_contra! hno
    have hinj : Injective (Sum.elim φ fun b => h (φ b)) :=
      hφ.sumElim (h.injective.comp hφ) fun b' b hb => hno b b' hb.symm
    have h1 := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_sum] at h1
    omega
  have h1 := hconj hh (hall p b)
  rw [ha, hb] at h1
  exact swap_mem_of_common (hall b' p) (hsymm h1)

end JacobiMonodromy
