import JacobiMonodromy.Loops

/-!
# Contraction of an edge: graphs and counting

The edge `e` from `i` to `j` is removed and all other ends at `j` are moved to `i`. The vertex `j` stays as
an isolated vertex.
-/

set_option linter.unusedSectionVars false

namespace JacobiMonodromy

open BetheGeometry BetheGeometry.Gaussian Set Function

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Multigraph V E) (e : E)

/-- The edges other than `e`. -/
abbrev Rest (e : E) := {x : E // x ≠ e}

/-- Move `j` to `i`. -/
def merge (i j v : V) : V := if v = j then i else v

/-- The contracted graph. -/
def contract : Multigraph V (Rest e) where
  fst x := merge (G.fst e) (G.snd e) (G.fst x)
  snd x := merge (G.fst e) (G.snd e) (G.snd x)

variable {G e}

theorem merge_eq_iff {i j v k : V} (hij : i ≠ j) : merge i j v = k ↔ (k = i ∧ (v = i ∨ v = j)) ∨
    (k ≠ i ∧ k ≠ j ∧ v = k) := by
  unfold merge
  split_ifs with h
  · subst h
    constructor
    · rintro rfl; exact Or.inl ⟨rfl, Or.inr rfl⟩
    · rintro (⟨rfl, -⟩ | ⟨-, h2, h3⟩)
      · rfl
      · exact (h2 h3.symm).elim
  · constructor
    · rintro rfl
      by_cases h2 : v = i
      · exact Or.inl ⟨h2, Or.inl h2⟩
      · exact Or.inr ⟨h2, h, rfl⟩
    · rintro (⟨rfl, h2 | h2⟩ | ⟨-, -, h3⟩)
      exacts [h2, (h h2).elim, h3]

theorem endCount_contract_fst (hij : G.fst e ≠ G.snd e) (x : Rest e) :
    (contract G e).endCount x (G.fst e) = G.endCount x (G.fst e) + G.endCount x (G.snd e) := by
  unfold Multigraph.endCount contract
  simp only [merge_eq_iff hij, true_and, ne_eq, not_true_eq_false, false_and, or_false]
  have h1 (v : V) : (if v = G.fst e ∨ v = G.snd e then 1 else 0) =
      (if v = G.fst e then 1 else 0) + if v = G.snd e then 1 else 0 := by
    by_cases h : v = G.fst e
    · simp [h, hij]
    · simp [h]
  rw [h1, h1]
  ring

theorem endCount_contract_snd (hij : G.fst e ≠ G.snd e) (x : Rest e) :
    (contract G e).endCount x (G.snd e) = 0 := by
  unfold Multigraph.endCount contract
  simp only [merge_eq_iff hij]
  simp [hij.symm]

theorem endCount_contract_of_ne (hij : G.fst e ≠ G.snd e) (x : Rest e) {k : V} (h1 : k ≠ G.fst e)
    (h2 : k ≠ G.snd e) : (contract G e).endCount x k = G.endCount x k := by
  unfold Multigraph.endCount contract
  simp only [merge_eq_iff hij]
  simp [h1, h2]

/-- The degree without the edge `e`. -/
def degRest (G : Multigraph V E) (e : E) (S : Finset (Rest e)) (k : V) : ℕ := ∑ x ∈ S, G.endCount x k

/-- The part of a set outside `e`. -/
def restrictSet (e : E) (S : Finset E) : Finset (Rest e) := S.subtype (· ≠ e)

theorem deg_eq (S : Finset E) (k : V) :
    G.deg S k = (if e ∈ S then G.endCount e k else 0) + degRest G e (restrictSet e S) k := by
  unfold Multigraph.deg degRest restrictSet
  have h1 : ∑ x ∈ S.subtype (· ≠ e), G.endCount (x : E) k = ∑ x ∈ S.filter (· ≠ e), G.endCount x k :=
    Finset.sum_subtype_eq_sum_filter fun x => G.endCount x k
  rw [h1, Finset.filter_ne']
  by_cases h : e ∈ S
  · rw [ite_eq_left h]
    exact (Finset.add_sum_erase S (fun x => G.endCount x k) h).symm
  · rw [ite_eq_right h, zero_add, Finset.erase_eq_of_notMem h]

theorem endCount_self_fst (hij : G.fst e ≠ G.snd e) : G.endCount e (G.fst e) = 1 := by
  simp [Multigraph.endCount, hij.symm]

theorem endCount_self_snd (hij : G.fst e ≠ G.snd e) : G.endCount e (G.snd e) = 1 := by
  simp [Multigraph.endCount, hij]

theorem endCount_self_of_ne {k : V} (h1 : k ≠ G.fst e) (h2 : k ≠ G.snd e) : G.endCount e k = 0 := by
  simp [Multigraph.endCount, h1.symm, h2.symm]

/-- Sets without `e` that have degree at least two at both ends of `e` and are leafless elsewhere. -/
def Fat (G : Multigraph V E) (e : E) (S : Finset (Rest e)) : Prop :=
  2 ≤ degRest G e S (G.fst e) ∧ 2 ≤ degRest G e S (G.snd e) ∧
    ∀ k, k ≠ G.fst e → k ≠ G.snd e → degRest G e S k ≠ 1

theorem leafless_contract_iff (hij : G.fst e ≠ G.snd e) (S : Finset (Rest e)) :
    Leafless (contract G e) S ↔ degRest G e S (G.fst e) + degRest G e S (G.snd e) ≠ 1 ∧
      ∀ k, k ≠ G.fst e → k ≠ G.snd e → degRest G e S k ≠ 1 := by
  have h1 : (contract G e).deg S (G.fst e) = degRest G e S (G.fst e) + degRest G e S (G.snd e) := by
    unfold Multigraph.deg degRest
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => endCount_contract_fst hij x
  have h2 : (contract G e).deg S (G.snd e) = 0 :=
    Finset.sum_eq_zero fun x _ => endCount_contract_snd hij x
  have h3 (k : V) (hk : k ≠ G.fst e) (hk' : k ≠ G.snd e) : (contract G e).deg S k = degRest G e S k :=
    Finset.sum_congr rfl fun x _ => endCount_contract_of_ne hij x hk hk'
  constructor
  · intro h
    exact ⟨h1 ▸ h (G.fst e), fun k hk hk' => h3 k hk hk' ▸ h k⟩
  · rintro ⟨h4, h5⟩ k
    by_cases hk : k = G.fst e
    · rw [hk, h1]; exact h4
    by_cases hk' : k = G.snd e
    · rw [hk', h2]; norm_num
    · rw [h3 k hk hk']; exact h5 k hk hk'

open Classical in
/-- The number of fat sets. -/
noncomputable def fatCount (G : Multigraph V E) (e : E) : ℕ := (Finset.univ.filter (Fat G e)).card

theorem leaflessCount_le (hij : G.fst e ≠ G.snd e) :
    leaflessCount G ≤ leaflessCount (contract G e) + fatCount G e := by
  classical
  unfold leaflessCount fatCount
  rw [← Finset.card_disjSum]
  let f (S : Finset E) : Finset (Rest e) ⊕ Finset (Rest e) :=
    if e ∉ S ∧ Fat G e (restrictSet e S) then Sum.inr (restrictSet e S) else Sum.inl (restrictSet e S)
  have hrec (S T : Finset E) (h : restrictSet e S = restrictSet e T) (he : e ∈ S ↔ e ∈ T) : S = T := by
    ext x
    by_cases hx : x = e
    · rw [hx]; exact he
    · have := congrArg (fun R => (⟨x, hx⟩ : Rest e) ∈ R) h
      simpa [restrictSet] using this
  have hd (S : Finset E) (hS : Leafless G S) :
      (if e ∈ S then 1 else 0) + degRest G e (restrictSet e S) (G.fst e) ≠ 1 ∧
      (if e ∈ S then 1 else 0) + degRest G e (restrictSet e S) (G.snd e) ≠ 1 ∧
      ∀ k, k ≠ G.fst e → k ≠ G.snd e → degRest G e (restrictSet e S) k ≠ 1 := by
    refine ⟨?_, ?_, fun k hk hk' => ?_⟩
    · have := hS (G.fst e); rwa [deg_eq (e := e), endCount_self_fst hij] at this
    · have := hS (G.snd e); rwa [deg_eq (e := e), endCount_self_snd hij] at this
    · have := hS k; rwa [deg_eq (e := e), endCount_self_of_ne hk hk', ite_self, zero_add] at this
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro S hS
    have hS' : Leafless G S := by simpa using hS
    obtain ⟨h1, h2, h3⟩ := hd S hS'
    by_cases h : e ∉ S ∧ Fat G e (restrictSet e S)
    · simp only [f, ite_eq_left h]
      simpa using h.2
    · simp only [f, ite_eq_right h]
      have h4 : Leafless (contract G e) (restrictSet e S) := by
        rw [leafless_contract_iff hij]
        refine ⟨?_, h3⟩
        split_ifs at h1 h2 <;> omega
      simpa using h4
  · intro S hS T hT hST
    have hS' : Leafless G S := by simpa using hS
    have hT' : Leafless G T := by simpa using hT
    obtain ⟨h1, h2, h3⟩ := hd S hS'
    obtain ⟨h1', h2', h3'⟩ := hd T hT'
    have key (S T : Finset E) (h : restrictSet e S = restrictSet e T) (heS : e ∈ S) (heT : e ∉ T)
        (hS : Leafless G S) (hT : Leafless G T) : Fat G e (restrictSet e T) := by
      obtain ⟨a1, a2, -⟩ := hd S hS
      obtain ⟨b1, b2, b3⟩ := hd T hT
      rw [ite_eq_left heS, h] at a1 a2
      rw [ite_eq_right heT] at b1 b2
      exact ⟨by omega, by omega, b3⟩
    by_cases h : e ∉ S ∧ Fat G e (restrictSet e S) <;> by_cases h' : e ∉ T ∧ Fat G e (restrictSet e T)
    · simp only [f, ite_eq_left h, ite_eq_left h', Sum.inr.injEq] at hST
      exact hrec S T hST (iff_of_false h.1 h'.1)
    · simp only [f, ite_eq_left h, ite_eq_right h', reduceCtorEq] at hST
    · simp only [f, ite_eq_right h, ite_eq_left h', reduceCtorEq] at hST
    · simp only [f, ite_eq_right h, ite_eq_right h', Sum.inl.injEq] at hST
      refine hrec S T hST ?_
      by_cases heS : e ∈ S <;> by_cases heT : e ∈ T
      · exact iff_of_true heS heT
      · exact (h' ⟨heT, key S T hST heS heT hS' hT'⟩).elim
      · exact (h ⟨heS, key T S hST.symm heT heS hT' hS'⟩).elim
      · exact iff_of_false heS heT

theorem fatCount_lt (hij : G.fst e ≠ G.snd e) : fatCount G e < leaflessCount (contract G e) := by
  classical
  unfold leaflessCount fatCount
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun S hS => ?_, fun h => ?_⟩)
  · have hS' : Fat G e S := by simpa using hS
    have : Leafless (contract G e) S :=
      (leafless_contract_iff hij S).mpr ⟨by have := hS'.1; have := hS'.2.1; omega, hS'.2.2⟩
    simpa using this
  · have h1 : (∅ : Finset (Rest e)) ∈ Finset.univ.filter (Leafless (contract G e)) := by
      simp [Leafless]
    rw [← h] at h1
    have h2 : Fat G e ∅ := by simpa using h1
    have h3 := h2.1
    simp [degRest] at h3

end JacobiMonodromy
