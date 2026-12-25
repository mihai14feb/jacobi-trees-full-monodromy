import JacobiMonodromy.Chart

/-!
# Contraction of an edge: the sheets that stay finite

At `c_e = 1` with zero coupling on the edges that touch `e` there is one finite simple solution for every fat set.
It comes from a solution with `c_e = 0`.
-/

set_option linter.unusedSectionVars false

namespace JacobiMonodromy

open BetheGeometry BetheGeometry.Gaussian Set Function Topology
open scoped unitInterval

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Multigraph V E} {e : E}

theorem eq_of_mul_one_add_eq_zero {φ : I → ℂ} (hφ : Continuous φ) (h : ∀ s, φ s * (1 + φ s) = 0) (s : I) :
    φ s = φ 0 := by
  have h1 : MapsTo φ univ ({0, -1} : Set ℂ) := by
    intro t _
    rcases mul_eq_zero.mp (h t) with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Set.mem_singleton_iff.mpr (by linear_combination h2))
  exact isPreconnected_univ.constant_of_mapsTo (T := ({0, -1} : Set ℂ))
    (Set.Finite.isDiscrete (by simp)) hφ.continuousOn h1 trivial trivial

/-- The couplings with `c_e = 0` and zero on the edges that touch `e`. -/
def IsFar (G : Multigraph V E) (e : E) (c : E → ℂ) : Prop :=
  c e = 0 ∧ ∀ x : E, touch G e x ≠ 0 → c x = 0

/-- The set of edges of `G` given by a set of edges other than `e`. -/
def liftSet (S : Finset (Rest e)) : Finset E := S.map (Embedding.subtype _)

theorem mem_liftSet (S : Finset (Rest e)) (x : Rest e) : (x : E) ∈ liftSet S ↔ x ∈ S := by
  simp [liftSet, x.2]

theorem not_mem_liftSet (S : Finset (Rest e)) : e ∉ liftSet S := by simp [liftSet]

theorem deg_liftSet (S : Finset (Rest e)) (k : V) : G.deg (liftSet S) k = degRest G e S k := by
  unfold Multigraph.deg liftSet degRest
  rw [Finset.sum_map]; rfl

theorem Fat.leafless {S : Finset (Rest e)} (hS : Fat G e S) : Leafless G (liftSet S) := by
  intro k
  rw [deg_liftSet]
  obtain ⟨h1, h2, h3⟩ := hS
  by_cases hk : k = G.fst e
  · rw [hk]; omega
  by_cases hk' : k = G.snd e
  · rw [hk']; omega
  exact h3 k hk hk'

theorem touch_ne_zero_of_endCount {x : E} {k : V} (hk : k = G.fst e ∨ k = G.snd e)
    (h : G.endCount x k ≠ 0) : touch G e x ≠ 0 := by
  unfold Multigraph.endCount at h
  unfold touch endWt
  by_cases h1 : G.fst x = k
  · rw [h1, ite_eq_left hk]; omega
  · by_cases h2 : G.snd x = k
    · rw [h2, ite_eq_left hk]; omega
    · simp [h1, h2] at h

theorem ends_of_touch_eq_zero {x : E} (h : touch G e x = 0) :
    (G.fst x ≠ G.fst e ∧ G.fst x ≠ G.snd e) ∧ G.snd x ≠ G.fst e ∧ G.snd x ≠ G.snd e := by
  unfold touch endWt at h
  constructor <;> · rw [← not_or]; intro h1; simp [h1] at h

/-- The value on `e` that replaces zero. -/
noncomputable def finVal (p q : ℕ) : ℂ := (1 - p : ℂ) * (1 - q) / (1 - (1 - p) - (1 - q))

theorem finVal_spec {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (1 - (1 - p : ℂ) - (1 - q)) ≠ 0 ∧ (1 - p + finVal p q : ℂ) ≠ 0 ∧ (1 - q + finVal p q : ℂ) ≠ 0 ∧
      finVal p q * (1 + finVal p q) = (1 - p + finVal p q) * (1 - q + finVal p q) ∧
      ‖finVal p q‖ < p := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hq
  have h0 : (a + b + 3 : ℂ) ≠ 0 := by exact_mod_cast (by omega : a + b + 3 ≠ 0)
  have h1 : (1 - (1 - (2 + a : ℕ) : ℂ) - (1 - (2 + b : ℕ))) = a + b + 3 := by push_cast; ring
  have h2 : finVal (2 + a) (2 + b) = (1 + a) * (1 + b) / (a + b + 3) := by
    rw [finVal, h1]; push_cast; ring
  have ha : (1 + a : ℂ) ≠ 0 := by exact_mod_cast (by omega : 1 + a ≠ 0)
  have hb : (1 + b : ℂ) ≠ 0 := by exact_mod_cast (by omega : 1 + b ≠ 0)
  have ha' : (2 + a : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 + a ≠ 0)
  have hb' : (2 + b : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 + b ≠ 0)
  refine ⟨h1 ▸ h0, ?_, ?_, ?_, ?_⟩
  · have : (1 - (2 + a : ℕ) + finVal (2 + a) (2 + b) : ℂ) = -((1 + a) * (2 + a) / (a + b + 3)) := by
      rw [h2]; push_cast; field_simp; ring
    rw [this]
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero ha ha') h0)
  · have : (1 - (2 + b : ℕ) + finVal (2 + a) (2 + b) : ℂ) = -((1 + b) * (2 + b) / (a + b + 3)) := by
      rw [h2]; push_cast; field_simp; ring
    rw [this]
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hb hb') h0)
  · rw [h2]; push_cast; field_simp; ring
  · have h3 : finVal (2 + a) (2 + b) = (((1 + a) * (1 + b) / (a + b + 3) : ℝ) : ℂ) := by
      rw [h2]; push_cast; ring
    rw [h3, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
    push_cast
    nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg b : (0 : ℝ) ≤ b),
      mul_nonneg (Nat.cast_nonneg a : (0 : ℝ) ≤ a) (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]

/-- A solution with `c_e = 0` gives a finite solution at `c_e = 1`. -/
theorem fin_spec (hij : G.fst e ≠ G.snd e) {S : Finset (Rest e)} (hS : Fat G e S) {g : E → ℂ}
    (hg : g ∈ simpleSet G) (hc : IsFar G e (coupling G g)) (hge : g e = 0)
    (hgt : ∀ x : E, touch G e x ≠ 0 → g x = zeroF (liftSet S) x) :
    let f := assemble e (finVal (degRest G e S (G.fst e)) (degRest G e S (G.snd e))) (fun x => g x)
    f ∈ simpleSet G ∧ coupling G f = scale G e 0 (fun x => coupling G g x) := by
  intro f
  set p := degRest G e S (G.fst e) with hp
  set q := degRest G e S (G.snd e) with hq
  obtain ⟨v1, v2, v3, v4, -⟩ := finVal_spec (p := p) (q := q) hS.1 hS.2.1
  have hfe : f e = finVal p q := assemble_self e _ _
  have hfx (x : Rest e) : f x = g x := by simp [f]
  have hrest (k : V) (hk : k = G.fst e ∨ k = G.snd e) :
      restNum G e (fun x => g x) k = 1 - (degRest G e S k : ℂ) := by
    have h1 : ∑ x : Rest e, (G.endCount x k : ℂ) * g x =
        ∑ x : Rest e, if x ∈ S then -(G.endCount x k : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h0 : G.endCount x k = 0
      · simp [h0]
      · rw [hgt x (touch_ne_zero_of_endCount hk h0), zeroF]
        simp only [mem_liftSet]
        split_ifs <;> simp
    rw [restNum, h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_neg_distrib, degRest]
    push_cast
    ring
  have hnf (k : V) : numerator G f k = restNum G e (fun x => g x) k + (G.endCount e k : ℂ) * finVal p q := by
    rw [numerator_eq G e, hfe]
    congr 2
    funext x
    exact hfx x
  have hng (k : V) : numerator G g k = restNum G e (fun x => g x) k := by
    rw [numerator_eq G e, hge, mul_zero, add_zero]
  have hi : numerator G f (G.fst e) = 1 - p + finVal p q := by
    rw [hnf, hrest _ (Or.inl rfl), endCount_self_fst hij]; push_cast; ring
  have hj : numerator G f (G.snd e) = 1 - q + finVal p q := by
    rw [hnf, hrest _ (Or.inr rfl), endCount_self_snd hij]; push_cast; ring
  have hk (k : V) (h1 : k ≠ G.fst e) (h2 : k ≠ G.snd e) : numerator G f k = numerator G g k := by
    rw [hnf, hng, endCount_self_of_ne h1 h2]; simp
  have hn (k : V) : numerator G f k ≠ 0 := by
    by_cases h1 : k = G.fst e
    · rw [h1, hi]; exact v2
    by_cases h2 : k = G.snd e
    · rw [h2, hj]; exact v3
    · rw [hk k h1 h2]; exact hg.1 k
  have hce : coupling G f e = 1 := by
    rw [coupling, hi, hj, hfe, v4, div_self (mul_ne_zero v2 v3)]
  have hroot (x : E) (hx : touch G e x ≠ 0) : g x = 0 ∨ g x = -1 := by
    rw [hgt x hx, zeroF]; split_ifs <;> simp
  have hct (x : Rest e) (hx : touch G e x ≠ 0) : coupling G f x = 0 := by
    rw [coupling, hfx]
    rcases hroot x hx with h | h <;> simp [h]
  have hcn (x : Rest e) (hx : touch G e x = 0) : coupling G f x = coupling G g x := by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ends_of_touch_eq_zero hx
    rw [coupling, coupling, hfx, hk _ h1 h2, hk _ h3 h4]
  have hco : coupling G f = scale G e 0 (fun x => coupling G g x) := by
    funext y
    by_cases hy : y = e
    · subst hy; rw [hce]; simp [scale]
    · lift y to Rest e using hy
      rw [scale, assemble_rest]
      by_cases hx : touch G e y = 0
      · rw [hcn y hx, hx]; simp
      · rw [hct y hx, zero_pow hx, zero_mul]
  refine ⟨⟨hn, fun hdet => ?_⟩, hco⟩
  obtain ⟨h, hh0, hh⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hrow (f h : E → ℂ) (y : E) : (weakJacobian G (coupling G f) f).mulVec h y = (1 + 2 * f y) * h y -
      coupling G f y * ((∑ j, (G.endCount j (G.fst y) : ℂ) * h j) * numerator G f (G.snd y) +
        (∑ j, (G.endCount j (G.snd y) : ℂ) * h j) * numerator G f (G.fst y)) := by
    simp only [Matrix.mulVec, dotProduct, weakJacobian, Matrix.of_apply, sub_mul, ite_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hht (x : Rest e) (hx : touch G e x ≠ 0) : h x = 0 := by
    have h1 := congrFun hh x
    rw [hrow, hct x hx, zero_mul, sub_zero, hfx] at h1
    refine (mul_eq_zero.mp h1).resolve_left ?_
    rcases hroot x hx with h2 | h2 <;> rw [h2] <;> norm_num
  let h' := update h e 0
  have hh' : h' = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero hg.2 (funext fun y => ?_)
    rw [hrow]
    by_cases hy : y = e
    · subst hy; rw [hc.1]; simp [h']
    · lift y to Rest e using hy
      have h1 : h' y = h y := update_of_ne y.2 _ _
      by_cases hx : touch G e y = 0
      · obtain ⟨⟨h2, h3⟩, h4, h5⟩ := ends_of_touch_eq_zero hx
        have hsum (k : V) (hk1 : k ≠ G.fst e) (hk2 : k ≠ G.snd e) :
            ∑ j, (G.endCount j k : ℂ) * h' j = ∑ j, (G.endCount j k : ℂ) * h j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j = e
          · rw [hj, endCount_self_of_ne hk1 hk2]; simp
          · rw [show h' j = h j from update_of_ne hj _ _]
        have h6 := congrFun hh y
        rw [hrow, hcn y hx, hfx, hk _ h2 h3, hk _ h4 h5] at h6
        rw [h1, hsum _ h2 h3, hsum _ h4 h5]
        exact h6
      · rw [h1, hht y hx, hc.2 y hx]; simp
  have hx0 (x : Rest e) : h x = 0 := by
    have h1 : h' x = h x := update_of_ne x.2 _ _
    rw [← h1, hh']; rfl
  have he0 : h e = 0 := by
    have h1 := congrFun hh e
    have hsum (k : V) : ∑ j, (G.endCount j k : ℂ) * h j = (G.endCount e k : ℂ) * h e := by
      rw [Fintype.sum_eq_add_sum_subtype_ne _ e]
      simp [hx0]
    rw [hrow, hce, hfe, hsum, hsum, endCount_self_fst hij, endCount_self_snd hij, hi, hj] at h1
    have h2 : (1 - (1 - p : ℂ) - (1 - q)) * h e = 0 := by
      have h3 : (1 + 2 * finVal p q) * h e - 1 * (((1 : ℕ) : ℂ) * h e * (1 - q + finVal p q) +
        ((1 : ℕ) : ℂ) * h e * (1 - p + finVal p q)) = 0 := h1
      push_cast at h3
      linear_combination h3
    exact (mul_eq_zero.mp h2).resolve_left v1
  refine hh0 (funext fun y => ?_)
  by_cases hy : y = e
  · rw [hy]; exact he0
  · exact hx0 ⟨y, hy⟩

/-- A bound for the values of the finite solutions on `e`. -/
noncomputable def finBound (G : Multigraph V E) (e : E) : ℝ := (degRest G e Finset.univ (G.fst e) : ℝ)

/-- The finite solutions at `c_e = 1`, one for every fat set. -/
theorem exists_fin_solutions (hij : G.fst e ≠ G.snd e) {c : goodSet G} (γ : Path (origin G) c)
    (hγ : ∀ s, IsFar G e (γ s)) :
    ∃ f : {S : Finset (Rest e) // Fat G e S} → E → ℂ, Injective f ∧ ∀ S, f S ∈ simpleSet G ∧
      coupling G (f S) = scale G e 0 (fun x => (c : E → ℂ) x) ∧ ‖f S e‖ < finBound G e := by
  have key (S : {S : Finset (Rest e) // Fat G e S}) :
      let g := (transport γ (label G ⟨liftSet S.1, S.2.leafless⟩)).sol
      g e = 0 ∧ ∀ x : E, touch G e x ≠ 0 → g x = zeroF (liftSet S.1) x := by
    obtain ⟨φ, h1, h2, h3, h4, h5⟩ := exists_family γ (label G ⟨liftSet S.1, S.2.leafless⟩)
    have h6 (x : E) (hx : ∀ s, (γ s : E → ℂ) x = 0) :
        (transport γ (label G ⟨liftSet S.1, S.2.leafless⟩)).sol x = zeroF (liftSet S.1) x := by
      have h7 (s : I) : φ s x * (1 + φ s x) = 0 := by
        have h8 := congrFun (h3 s) x
        rw [hx, coupling, div_eq_zero_iff] at h8
        exact h8.resolve_right (mul_ne_zero ((h2 s).1 _) ((h2 s).1 _))
      have h9 := eq_of_mul_one_add_eq_zero ((continuous_apply x).comp h1) h7 1
      simp only [comp_apply, h4, h5] at h9
      exact h9
    refine ⟨?_, fun x hx => h6 x fun s => (hγ s).2 x hx⟩
    rw [h6 e fun s => (hγ s).1, zeroF, ite_eq_right (not_mem_liftSet _)]
  have hc : IsFar G e c := by simpa using hγ 1
  refine ⟨fun S => assemble e (finVal (degRest G e S.1 (G.fst e)) (degRest G e S.1 (G.snd e)))
    (fun x => (transport γ (label G ⟨liftSet S.1, S.2.leafless⟩)).sol x), fun S T hST => ?_, fun S => ?_⟩
  · have h1 : (transport γ (label G ⟨liftSet S.1, S.2.leafless⟩)) =
        transport γ (label G ⟨liftSet T.1, T.2.leafless⟩) := by
      refine Fiber.ext_sol (funext fun x => ?_)
      by_cases hx : x = e
      · rw [hx, (key S).1, (key T).1]
      · have := congrFun hST x
        simpa [assemble, hx] using this
    have h2 := congrArg Subtype.val ((label_bijective G).1 ((transportEquiv γ).injective h1))
    exact Subtype.ext (Finset.map_injective _ h2)
  · obtain ⟨h1, h2⟩ := fin_spec hij S.2 (Fiber.sol_mem _) (by rw [Fiber.coupling_sol]; exact hc) (key S).1
      (key S).2
    refine ⟨h1, by rw [h2, Fiber.coupling_sol], ?_⟩
    dsimp only
    rw [assemble_self]
    refine (finVal_spec S.2.1 S.2.2.1).2.2.2.2.trans_le ?_
    unfold finBound degRest
    exact_mod_cast Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end JacobiMonodromy
