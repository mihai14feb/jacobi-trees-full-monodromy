import JacobiMonodromy.Bouquet

/-!
# Explicit loops for one vertex

The loop `c = (1 - e) / 4` with `e = exp (2 π i θ)` exchanges `∅` and `{x}` only. The loop `c = (e - 1) / 12`
exchanges `S` and `S ∪ {x}` for all nonempty `S` without `x`.
-/

set_option linter.unusedSectionVars false

namespace JacobiMonodromy

open BetheGeometry BetheGeometry.Gaussian Set Function Topology Equiv
open scoped unitInterval

/-- The unit circle, once around. -/
noncomputable def circ (t : I) : ℂ := Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I)

theorem continuous_circ : Continuous circ := by unfold circ; fun_prop

theorem circ_zero : circ 0 = 1 := by simp [circ]

theorem circ_one : circ 1 = 1 := by simp [circ, Complex.exp_two_pi_mul_I]

theorem circ_ne_zero (t : I) : circ t ≠ 0 := Complex.exp_ne_zero _

theorem norm_circ (t : I) : ‖circ t‖ = 1 := by
  have h : circ t = Complex.exp ((2 * Real.pi * (t : ℝ) : ℝ) * Complex.I) := by unfold circ; push_cast; rfl
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- A continuous root of a path with positive real part, equal to one where the path is one. -/
theorem exists_root_of_re_pos {d : I → ℂ} (hd : Continuous d) (hre : ∀ t, 0 < (d t).re) :
    ∃ s : I → ℂ, Continuous s ∧ (∀ t, s t ≠ 0) ∧ (∀ t, s t ^ 2 = d t) ∧ ∀ t, d t = 1 → s t = 1 := by
  refine ⟨fun t => Complex.exp (Complex.log (d t) / 2), ?_, fun t => Complex.exp_ne_zero _, fun t => ?_,
    fun t ht => by simp [ht]⟩
  · exact Complex.continuous_exp.comp ((hd.clog fun t => Or.inl (hre t)).div_const 2)
  · rw [← Complex.exp_nat_mul]
    have h : ((2 : ℕ) : ℂ) * (Complex.log (d t) / 2) = Complex.log (d t) := by push_cast; ring
    rw [h, Complex.exp_log]
    intro h0
    have := hre t
    simp [h0] at this

theorem re_bounds (t : I) : -1 ≤ (circ t).re ∧ (circ t).re ≤ 1 :=
  abs_le.mp ((Complex.abs_re_le_norm _).trans (norm_circ t).le)

/-- The circle `1 - r + r e` does not go around zero for `r < 1 / 2`. -/
theorem exists_root_closed {r : ℝ} (hr : r < 1 / 2) :
    ∃ s : I → ℂ, Continuous s ∧ (∀ t, s t ≠ 0) ∧ (∀ t, s t ^ 2 = 1 - r + r * circ t) ∧ s 0 = 1 ∧ s 1 = 1 := by
  obtain ⟨s, h1, h5, h2, h3⟩ := exists_root_of_re_pos (d := fun t => 1 - r + r * circ t)
    (continuous_const.add (continuous_const.mul continuous_circ)) (by
      intro t
      obtain ⟨h1, h2⟩ := re_bounds t
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rcases le_or_gt r 0 with h | h <;> nlinarith)
  exact ⟨s, h1, h5, h2, h3 0 (by simp [circ_zero]), h3 1 (by simp [circ_one])⟩

/-- The circle `1 - r + r e` goes once around zero for `r > 1 / 2`. -/
theorem exists_root_open {r : ℝ} (hr : 1 / 2 < r) :
    ∃ s : I → ℂ, Continuous s ∧ (∀ t, s t ≠ 0) ∧ (∀ t, s t ^ 2 = 1 - r + r * circ t) ∧ s 0 = 1 ∧ s 1 = -1 := by
  have hinv (t : I) : (circ t)⁻¹ = (starRingEnd ℂ) (circ t) := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, norm_circ]; simp
  obtain ⟨s, h1, h5, h2, h3⟩ := exists_root_of_re_pos (d := fun t => r + (1 - r) * (circ t)⁻¹)
    (continuous_const.add (continuous_const.mul (continuous_circ.inv₀ circ_ne_zero))) (by
      intro t
      obtain ⟨h1, h2⟩ := re_bounds t
      have h3 : (r + (1 - r) * (circ t)⁻¹ : ℂ).re = r + (1 - r) * (circ t).re := by
        rw [hinv]
        simp [Complex.mul_re]
      rw [h3]
      rcases le_or_gt r 1 with h | h <;> nlinarith)
  refine ⟨fun t => Complex.exp (Real.pi * (t : ℝ) * Complex.I) * s t, ?_,
    fun t => mul_ne_zero (Complex.exp_ne_zero _) (h5 t), fun t => ?_, ?_, ?_⟩
  · exact (by fun_prop : Continuous fun t : I => Complex.exp (Real.pi * (t : ℝ) * Complex.I)).mul h1
  · have h4 : Complex.exp (Real.pi * (t : ℝ) * Complex.I) ^ 2 = circ t := by
      rw [← Complex.exp_nat_mul, circ]
      congr 1
      push_cast
      ring
    rw [mul_pow, h2, h4]
    field_simp [circ_ne_zero t]
    ring
  · dsimp only
    rw [h3 0 (by simp [circ_zero])]; simp
  · dsimp only
    rw [h3 1 (by simp [circ_one])]; simp [Complex.exp_pi_mul_I]

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Multigraph V E}

/-- Put `x` into the set, or take it out. -/
def flip (x : E) (S : Finset E) : Finset E := if x ∈ S then S.erase x else insert x S

/-- The sign of the root on the sheet `S`. -/
noncomputable def sg (x : E) (S : Finset E) : ℂ := if x ∈ S then -1 else 1

theorem sg_sq (x : E) (S : Finset E) : sg x S ^ 2 = 1 := by unfold sg; split_ifs <;> norm_num

theorem sg_ne_zero (x : E) (S : Finset E) : sg x S ≠ 0 := by unfold sg; split_ifs <;> norm_num

theorem loopSol_injective {x : E} {c : ℂ} (hc : 1 - 4 * c ≠ 0) {s : ℕ → ℂ} (hs : ∀ m, s m ≠ 0) :
    Injective fun S : Finset E => loopSol x S c (sg x S * s (S.erase x).card) := by
  intro S T h
  have h1 (y : E) (hy : y ≠ x) : y ∈ S ↔ y ∈ T := by
    have h2 := congrFun h y
    simp only [loopSol_of_ne hy] at h2
    by_cases hS : y ∈ S <;> by_cases hT : y ∈ T
    · exact iff_of_true hS hT
    · simp [hS, hT] at h2
    · simp [hS, hT] at h2
    · exact iff_of_false hS hT
  have h2 : S.erase x = T.erase x := by
    ext y
    simp only [Finset.mem_erase]
    exact and_congr_right fun hy => h1 y hy
  have h3 := congrFun h x
  simp only [loopSol_self, h2] at h3
  have h4 : sg x S = sg x T := by
    have h5 : sg x S * s (T.erase x).card = sg x T * s (T.erase x).card := by
      field_simp at h3
      linear_combination h3
    exact mul_right_cancel₀ (hs _) h5
  ext y
  by_cases hy : y = x
  · subst hy
    unfold sg at h4
    by_cases hS : y ∈ S <;> by_cases hT : y ∈ T
    · exact iff_of_true hS hT
    · rw [ite_eq_left hS, ite_eq_right hT] at h4; norm_num at h4
    · rw [ite_eq_right hS, ite_eq_left hT] at h4; norm_num at h4
    · exact iff_of_false hS hT
  · exact h1 y hy

theorem loopSol_start (x : E) (S : Finset E) : loopSol x S 0 (sg x S) = zeroF S := by
  funext y
  by_cases hy : y = x
  · subst hy
    rw [loopSol_self]
    unfold sg zeroF
    split_ifs <;> norm_num
  · rw [loopSol_of_ne hy]; rfl

theorem loopSol_end (x : E) (S : Finset E) : loopSol x S 0 (-sg x S) = zeroF (flip x S) := by
  funext y
  by_cases hy : y = x
  · subst hy
    rw [loopSol_self]
    unfold sg zeroF flip
    split_ifs <;> simp_all
  · rw [loopSol_of_ne hy]
    unfold zeroF flip
    split_ifs <;> simp_all

/-- The sheets of one vertex. -/
noncomputable def lab {v : V} (hG : IsBouquet G v) (S : Finset E) : Fiber G (origin G) :=
  label G ⟨S, hG.leafless S⟩

theorem lab_bijective {v : V} (hG : IsBouquet G v) : Bijective (lab hG) := by
  refine ⟨fun S T h => congrArg Subtype.val ((label_bijective G).1 h), fun a => ?_⟩
  obtain ⟨S, rfl⟩ := (label_bijective G).2 a
  exact ⟨S.1, rfl⟩

/-- A loop of the coupling of `x` with continuous roots of the discriminants acts by the signs of the roots. -/
theorem exists_bouquet_loop {v : V} (hG : IsBouquet G v) (x : E) {u : I → ℂ} (hu : Continuous u)
    (h0 : u 0 = 0) (h1 : u 1 = 0) (h4 : ∀ t, 1 - 4 * u t ≠ 0) {s : ℕ → I → ℂ} (hsc : ∀ m, Continuous (s m))
    (hsq : ∀ (m : ℕ) t, s m t ^ 2 = 1 + 4 * u t * (4 * (m : ℂ) ^ 2 - 1)) (hs : ∀ m t, s m t ≠ 0)
    (hs0 : ∀ m, s m 0 = 1) :
    ∃ γ : Path (origin G) (origin G), (∀ t y, y ≠ x → (γ t : E → ℂ) y = 0) ∧
      ∀ S : Finset E, (s (S.erase x).card 1 = 1 → transport γ (lab hG S) = lab hG S) ∧
        (s (S.erase x).card 1 = -1 → transport γ (lab hG S) = lab hG (flip x S)) := by
  have hspec (t : I) (S : Finset E) := loopSol_spec hG x S (h4 t)
    (mul_ne_zero (sg_ne_zero x S) (hs (S.erase x).card t))
    (by rw [mul_pow, sg_sq, one_mul, hsq])
  have hgood (t : I) : (Pi.single x (u t) : E → ℂ) ∈ goodSet G := by
    have h2 : range (fun S : Finset E => loopSol x S (u t) (sg x S * s (S.erase x).card t)) ⊆
        {f | f ∈ simpleSet G ∧ coupling G f = Pi.single x (u t)} := by
      rintro _ ⟨S, rfl⟩
      exact hspec t S
    have h3 := Set.encard_le_encard h2
    rw [← encard_fiber_eq, ← Set.image_univ, (loopSol_injective (h4 t) fun m => hs m t).encard_image,
      Set.encard_univ, ENat.card_eq_coe_fintype_card, ← hG.leaflessCount] at h3
    exact h3
  let γ : Path (origin G) (origin G) :=
    { toFun := fun t => ⟨Pi.single x (u t), hgood t⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_single x).comp hu
      source' := Subtype.ext (by simp [h0, origin])
      target' := Subtype.ext (by simp [h1, origin]) }
  refine ⟨γ, fun t y hy => Pi.single_eq_of_ne hy _, fun S => ?_⟩
  have hcont : Continuous fun t => loopSol x S (u t) (sg x S * s (S.erase x).card t) := by
    refine continuous_pi fun y => ?_
    by_cases hy : y = x
    · subst hy
      simp only [loopSol_self]
      refine Continuous.div ?_ ?_ fun t => mul_ne_zero two_ne_zero (h4 t)
      · have := hsc (S.erase y).card
        fun_prop
      · fun_prop
    · simp only [loopSol_of_ne hy]
      exact continuous_const
  have hstart : loopSol x S (u 0) (sg x S * s (S.erase x).card 0) = (lab hG S).sol := by
    rw [h0, hs0, mul_one, loopSol_start]; rfl
  constructor
  · intro h
    refine transport_eq _ hcont (fun t => (hspec t S).1) (fun t => (hspec t S).2) hstart ?_
    simp only [h1, h, mul_one, loopSol_start]
    rfl
  · intro h
    refine transport_eq _ hcont (fun t => (hspec t S).1) (fun t => (hspec t S).2) hstart ?_
    simp only [h1, h, mul_neg, mul_one, loopSol_end]
    rfl

/-- The first loop: only `∅` and `{x}` are exchanged. -/
theorem exists_loop_swap {v : V} (hG : IsBouquet G v) (x : E) :
    ∃ γ : Path (origin G) (origin G), (∀ t y, y ≠ x → (γ t : E → ℂ) y = 0) ∧
      transportEquiv γ = swap (lab hG ∅) (lab hG {x}) := by
  have hroot (m : ℕ) : ∃ s : I → ℂ, Continuous s ∧ (∀ t, s t ≠ 0) ∧
      (∀ t, s t ^ 2 = 1 + 4 * ((1 - circ t) / 4) * (4 * (m : ℂ) ^ 2 - 1)) ∧ s 0 = 1 ∧
      s 1 = if m = 0 then -1 else 1 := by
    by_cases hm : m = 0
    · obtain ⟨s, h1, h2, h3, h4, h5⟩ := exists_root_open (r := 1) (by norm_num)
      refine ⟨s, h1, h2, fun t => ?_, h4, by rw [h5, ite_eq_left hm]⟩
      rw [h3, hm]; push_cast; ring
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
      obtain ⟨s, h1, h2, h3, h4, h5⟩ := exists_root_closed (r := 1 - 4 * (m : ℝ) ^ 2) (by nlinarith)
      refine ⟨s, h1, h2, fun t => ?_, h4, by rw [h5, ite_eq_right hm]⟩
      rw [h3]; push_cast; ring
  choose s h1 h2 h3 h4 h5 using hroot
  obtain ⟨γ, hγ, hT⟩ := exists_bouquet_loop hG x (u := fun t => (1 - circ t) / 4)
    ((continuous_const.sub continuous_circ).div_const 4) (by simp [circ_zero]) (by simp [circ_one])
    (fun t => by
      have : 1 - 4 * ((1 - circ t) / 4) = circ t := by ring
      rw [this]; exact circ_ne_zero t) h1 h3 h2 h4
  refine ⟨γ, hγ, Equiv.ext fun a => ?_⟩
  obtain ⟨S, rfl⟩ := (lab_bijective hG).2 a
  rw [transportEquiv_apply]
  by_cases hS : S.erase x = ∅
  · rw [(hT S).2 (by rw [h5, hS]; simp)]
    rcases (Finset.erase_eq_empty_iff S x).mp hS with rfl | rfl
    · rw [swap_apply_left]; simp [flip]
    · rw [swap_apply_right]; simp [flip]
  · rw [(hT S).1 (by rw [h5, ite_eq_right (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS))]),
      swap_apply_of_ne_of_ne]
    · intro h
      exact hS (by rw [(lab_bijective hG).1 h]; simp)
    · intro h
      exact hS (by rw [(lab_bijective hG).1 h]; simp)

/-- The second loop: `x` is put into all nonempty sets without `x`, and `∅` is fixed. -/
theorem exists_loop_flip {v : V} (hG : IsBouquet G v) (x : E) :
    ∃ g ∈ loopGroup (origin G), g (lab hG ∅) = lab hG ∅ ∧
      ∀ S : Finset E, x ∉ S → S.Nonempty → g (lab hG S) = lab hG (insert x S) := by
  have hroot (m : ℕ) : ∃ s : I → ℂ, Continuous s ∧ (∀ t, s t ≠ 0) ∧
      (∀ t, s t ^ 2 = 1 + 4 * ((circ t - 1) / 12) * (4 * (m : ℂ) ^ 2 - 1)) ∧ s 0 = 1 ∧
      s 1 = if m = 0 then 1 else -1 := by
    by_cases hm : m = 0
    · obtain ⟨s, h1, h2, h3, h4, h5⟩ := exists_root_closed (r := -1 / 3) (by norm_num)
      refine ⟨s, h1, h2, fun t => ?_, h4, by rw [h5, ite_eq_left hm]⟩
      rw [h3, hm]; push_cast; ring
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
      obtain ⟨s, h1, h2, h3, h4, h5⟩ := exists_root_open (r := (4 * (m : ℝ) ^ 2 - 1) / 3) (by nlinarith)
      refine ⟨s, h1, h2, fun t => ?_, h4, by rw [h5, ite_eq_right hm]⟩
      rw [h3]; push_cast; ring
  choose s h1 h2 h3 h4 h5 using hroot
  obtain ⟨γ, -, hT⟩ := exists_bouquet_loop hG x (u := fun t => (circ t - 1) / 12)
    ((continuous_circ.sub continuous_const).div_const 12) (by simp [circ_zero]) (by simp [circ_one])
    (fun t h => by
      have h6 : circ t = 4 := by linear_combination -3 * h
      have h7 := norm_circ t
      rw [h6] at h7
      norm_num at h7) h1 h3 h2 h4
  refine ⟨transportEquiv γ, transportEquiv_mem γ, (hT ∅).1 (by rw [h5]; simp), fun S hx hS => ?_⟩
  rw [transportEquiv_apply, (hT S).2 (by
    rw [h5, Finset.erase_eq_of_notMem hx, ite_eq_right (Finset.card_ne_zero.mpr hS)])]
  simp [flip, hx]

/-- For one vertex the loops give all permutations. -/
theorem IsBouquet.loopGroup_eq_top {v : V} (hG : IsBouquet G v) : loopGroup (origin G) = ⊤ := by
  refine eq_top_of_forall_swap_mem (lab hG ∅) fun a => ?_
  obtain ⟨S, rfl⟩ := (lab_bijective hG).2 a
  induction S using Finset.induction_on with
  | empty => rw [swap_self]; exact Subgroup.one_mem _
  | insert x S hx ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · obtain ⟨γ, -, h⟩ := exists_loop_swap hG x
      rw [insert_empty_eq, ← h]
      exact transportEquiv_mem γ
    · obtain ⟨g, hg, h0, h1⟩ := exists_loop_flip hG x
      have h2 := Subgroup.mul_mem _ (Subgroup.mul_mem _ hg ih) (Subgroup.inv_mem _ hg)
      rwa [← swap_apply_apply, h0, h1 S hx hS] at h2

end JacobiMonodromy
