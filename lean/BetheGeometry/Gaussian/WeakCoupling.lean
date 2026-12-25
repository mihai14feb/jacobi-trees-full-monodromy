import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import BetheGeometry.Gaussian.Basic
import BetheGeometry.Gaussian.LocalImplicit

/-! Analytic branches of the edge equations at zero coupling. -/

namespace BetheGeometry.Gaussian

open Multigraph Filter
open scoped Topology

variable {V E K : Type*} [Fintype E] [DecidableEq V] [RCLike K]
variable (G : Multigraph V E)

/-- The numerator of the vertex covariance after the vertex equations are eliminated. -/
def numerator (f : E → K) (i : V) : K := 1 + edgeSum G f i

/-- Edge residual in the coefficients `c_e = w_e² / ((D_i-z)(D_j-z))`. -/
def weakResidual (c f : E → K) (e : E) : K :=
  f e * (1 + f e) - c e * numerator G f (G.fst e) * numerator G f (G.snd e)

private theorem analyticAt_weakResidual {c : K → E → K} (hc : AnalyticAt K c 0)
    (f₀ : E → K) :
    AnalyticAt K (fun p : K × (E → K) => weakResidual G (c p.1) p.2) (0, f₀) := by
  apply analyticAt_pi_iff.mpr
  intro e
  have hc' : AnalyticAt K (fun p : K × (E → K) => c p.1 e) (0, f₀) :=
    (analyticAt_pi_iff.mp hc e).comp_of_eq analyticAt_fst rfl
  have hcoord (j : E) : AnalyticAt K (fun p : K × (E → K) => p.2 j) (0, f₀) :=
    ((ContinuousLinearMap.proj (R := K) (φ := fun _ : E => K) j).analyticAt f₀).comp_of_eq
      analyticAt_snd rfl
  have hnum (i : V) : AnalyticAt K (fun p : K × (E → K) => numerator G p.2 i) (0, f₀) :=
    analyticAt_const.add (Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (hcoord j))
  exact ((hcoord e).mul (analyticAt_const.add (hcoord e))).sub
    ((hc'.mul (hnum _)).mul (hnum _))

variable [DecidableEq E]

omit [Fintype E] in
private theorem zeroF_one_add_mul (S : Finset E) (e : E) :
    zeroF (K := K) S e * (1 + zeroF S e) = 0 := by
  by_cases he : e ∈ S <;> simp [zeroF, he]

omit [Fintype E] in
private theorem zeroF_slope_sq (S : Finset E) (e : E) :
    (1 + 2 * zeroF (K := K) S e) ^ 2 = 1 := by
  by_cases he : e ∈ S <;> simp [zeroF, he]
  ring

/-- Each zero-coupling edge label continues to a locally unique analytic branch for
any analytic path of coefficients through zero. -/
theorem exists_weakCoupling_branch {c : K → E → K} (hc : AnalyticAt K c 0) (hc₀ : c 0 = 0)
    (S : Finset E) :
    ∃ f : K → E → K, f 0 = zeroF S ∧ AnalyticAt K f 0 ∧
      (∀ᶠ t in 𝓝 0, weakResidual G (c t) (f t) = 0) ∧
      (∀ᶠ p in 𝓝 (0, zeroF S), weakResidual G (c p.1) p.2 = 0 ↔ f p.1 = p.2) := by
  let F (p : K × (E → K)) := weakResidual G (c p.1) p.2
  let a (e : E) := 1 + 2 * zeroF (K := K) S e
  let L : (E → K) →ₗ[K] (E → K) :=
    { toFun := fun x e => a e * x e
      map_add' := fun x y => funext fun e => mul_add _ _ _
      map_smul' := fun s x => funext fun e => mul_left_comm _ _ _ }
  have hL : Function.Injective L := LinearMap.ker_eq_bot.mp (by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    funext e
    have he : a e * x e = 0 := congrFun hx e
    have ha : a e ≠ 0 := by
      intro h
      have hs : a e ^ 2 = 1 := zeroF_slope_sq S e
      simp [h] at hs
    exact (mul_eq_zero.mp he).resolve_left ha)
  have hF : AnalyticAt K F (0, zeroF S) := analyticAt_weakResidual G hc _
  have h₀ : F (0, zeroF S) = 0 := by
    funext e
    simpa [F, weakResidual, hc₀] using zeroF_one_add_mul (K := K) S e
  let L' := (LinearEquiv.ofInjectiveEndo L hL).toContinuousLinearEquiv
  have hD : HasFDerivAt (fun f : E → K => F (0, f)) (L' : _ →L[K] _) (zeroF S) := by
    apply hasFDerivAt_pi'.mpr
    intro e
    have hEval := hasFDerivAt_apply (𝕜 := K) e (zeroF (K := K) S)
    have hp := hEval.mul (hEval.const_add 1)
    convert hp using 1
    · funext f
      simp [F, weakResidual, hc₀]
    · ext x
      change a e * x e = _
      simp [a]
      ring
  exact exists_analyticBranch L' hF h₀ hD

private theorem eventually_eq_zeroF_of_incident {c : K → E → K} {f : K → E → K}
    {S : Finset E} {i : V} (hf₀ : f 0 = zeroF S) (hf : ContinuousAt f 0)
    (hF : ∀ᶠ t in 𝓝 0, weakResidual G (c t) (f t) = 0)
    (hc : ∀ t e, G.Incident e i → c t e = 0) :
    ∀ᶠ t in 𝓝 0, ∀ e, G.Incident e i → f t e = zeroF S e := by
  rw [Filter.eventually_all]
  intro e
  by_cases hi : G.Incident e i
  · have he : ContinuousAt (fun t => f t e) 0 := (continuous_apply e).continuousAt.comp hf
    have hroot : ∀ᶠ t in 𝓝 0, f t e * (1 + f t e) = 0 := by
      filter_upwards [hF] with t ht
      simpa [weakResidual, hc t e hi] using congrFun ht e
    by_cases hS : e ∈ S
    · have hn : f 0 e ≠ 0 := by simp [hf₀, zeroF, hS]
      filter_upwards [hroot, he.eventually_ne hn] with t h ht _
      have heq : 1 + f t e = 0 := (mul_eq_zero.mp h).resolve_left ht
      simp only [zeroF, hS, ↓reduceIte]
      linear_combination heq
    · have hn : f 0 e ≠ -1 := by simp [hf₀, zeroF, hS]
      filter_upwards [hroot, he.eventually_ne hn] with t h ht _
      have hne : 1 + f t e ≠ 0 := by
        intro hz
        apply ht
        linear_combination hz
      simpa [zeroF, hS] using (mul_eq_zero.mp h).resolve_right hne
  · exact Eventually.of_forall fun _ h => (hi h).elim

variable [Fintype V]

/-- Admissibility of the analytic branch is determined by its edge label.
For a leaf, masking its incident couplings fixes its incident edge coordinates
and forces its vertex numerator to vanish identically near zero. -/
theorem exists_weakCoupling_branch_leafless_iff {c : K → E → K}
    (hc : AnalyticAt K c 0) (hc₀ : c 0 = 0) (S : Finset E) :
    ∃ f : K → E → K, f 0 = zeroF S ∧ AnalyticAt K f 0 ∧
      (∀ᶠ t in 𝓝 0, weakResidual G (c t) (f t) = 0 ∧
        ((∀ i, numerator G (f t) i ≠ 0) ↔ Leafless G S)) ∧
      (∀ᶠ p in 𝓝 (0, zeroF S), weakResidual G (c p.1) p.2 = 0 ↔ f p.1 = p.2) := by
  obtain ⟨f, hf₀, hfA, hfR, hfU⟩ := exists_weakCoupling_branch G hc hc₀ S
  refine ⟨f, hf₀, hfA, hfR.and ?_, hfU⟩
  have hnum₀ (i : V) : numerator G (zeroF S) i = 1 - (G.deg S i : K) := by
    rw [numerator, edgeSum_zeroF, sub_eq_add_neg]
  by_cases hS : Leafless G S
  · have he (i : V) : ContinuousAt (fun t => numerator G (f t) i) 0 := by
      have ha : AnalyticAt K (fun t => numerator G (f t) i) 0 :=
        analyticAt_const.add (Finset.analyticAt_fun_sum _ fun e _ =>
          analyticAt_const.mul (analyticAt_pi_iff.mp hfA e))
      exact ha.continuousAt
    have hn : ∀ᶠ t in 𝓝 0, ∀ i, numerator G (f t) i ≠ 0 := by
      rw [Filter.eventually_all]
      intro i
      apply (he i).eventually_ne
      rw [hf₀, hnum₀]
      intro hz
      exact hS i (by exact_mod_cast (sub_eq_zero.mp hz).symm)
    exact hn.mono fun _ ht => iff_of_true ht hS
  · unfold Leafless at hS
    push Not at hS
    obtain ⟨i, hi⟩ := hS
    let c' (t : K) (e : E) := if G.Incident e i then 0 else c t e
    have hc' : AnalyticAt K c' 0 := by
      apply analyticAt_pi_iff.mpr
      intro e
      by_cases he : G.Incident e i
      · simpa [c', he] using (analyticAt_const : AnalyticAt K (fun _ : K => (0 : K)) 0)
      · simpa [c', he] using analyticAt_pi_iff.mp hc e
    have hc'₀ : c' 0 = 0 := by
      funext e
      by_cases he : G.Incident e i <;> simp [c', he, hc₀]
    obtain ⟨g, hg₀, hgA, hgR, _⟩ := exists_weakCoupling_branch G hc' hc'₀ S
    have hIncident := eventually_eq_zeroF_of_incident G (i := i) hg₀ hgA.continuousAt hgR
      (fun t e he => by simp [c', he])
    have hgNum : ∀ᶠ t in 𝓝 0, numerator G (g t) i = 0 := by
      filter_upwards [hIncident] with t ht
      have he : edgeSum G (g t) i = edgeSum G (zeroF S) i := by
        unfold edgeSum
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases h : G.Incident e i
        · rw [ht e h]
        · simp [G.endCount_of_not_incident h]
      change 1 + edgeSum G (g t) i = 0
      rw [he, ← numerator, hnum₀, hi]
      simp
    have hgF : ∀ᶠ t in 𝓝 0, weakResidual G (c t) (g t) = 0 := by
      filter_upwards [hgR, hgNum] with t ht hz
      funext e
      have he := congrFun ht e
      by_cases h : G.Incident e i
      · simp [weakResidual, c', h] at he
        rcases h with h | h <;> simp [weakResidual, h, hz, he]
      · simpa [weakResidual, c', h] using he
    have hgNear : Tendsto (fun t => (t, g t)) (𝓝 0) (𝓝 (0, zeroF S)) := by
      rw [← hg₀]
      exact continuousAt_id.prodMk hgA.continuousAt
    filter_upwards [hgNear.eventually hfU, hgF, hgNum] with t huniq ht hz
    have he := huniq.mp ht
    exact iff_of_false (fun hn => hn i (he ▸ hz)) (fun h => h i hi)

omit [Fintype V] in
private theorem weakResidual_zero_label {f : E → K}
    (hf : weakResidual G 0 f = 0) : ∃ S, f = zeroF S := by
  classical
  let S := Finset.univ.filter (fun e => f e = -1)
  refine ⟨S, funext fun e => ?_⟩
  have he : f e * (1 + f e) = 0 := by simpa [weakResidual] using congrFun hf e
  rcases mul_eq_zero.mp he with h | h
  · simp [S, zeroF, h]
  · have h' : f e = -1 := by linear_combination h
    simp [S, zeroF, h']

omit [Fintype V] [DecidableEq E] in
private theorem norm_numerator_le (f : E → K) (i : V) :
    ‖numerator G f i‖ ≤ 1 + (2 * Fintype.card E : ℝ) * ‖f‖ := by
  unfold numerator edgeSum
  refine (norm_add_le _ _).trans ?_
  rw [norm_one]
  gcongr
  calc
    ‖∑ e, (G.endCount e i : K) * f e‖ ≤
        ∑ e, ‖(G.endCount e i : K) * f e‖ := norm_sum_le _ _
    _ ≤ ∑ _ : E, 2 * ‖f‖ := by
      refine Finset.sum_le_sum fun e _ => ?_
      rw [norm_mul, RCLike.norm_natCast]
      exact mul_le_mul (by exact_mod_cast G.endCount_le_two e i) (norm_le_pi_norm f e)
        (norm_nonneg _) (by norm_num)
    _ = _ := by simp; ring

omit [Fintype V] [DecidableEq E] in
private theorem norm_lt_two_of_weakResidual {c f : E → K}
    (hc : ‖c‖ ≤ 1 / (4 * (1 + 2 * Fintype.card E : ℝ) ^ 2))
    (hf : weakResidual G c f = 0) : ‖f‖ < 2 := by
  by_contra! h
  let A : ℝ := 1 + 2 * Fintype.card E
  have hA : 0 < A := by dsimp [A]; positivity
  have hn (i : V) : ‖numerator G f i‖ ≤ A * ‖f‖ := by
    refine (norm_numerator_le G f i).trans ?_
    dsimp [A]
    linarith
  have hmax : 0 < ‖f‖ := by linarith
  have hcontra : ‖f‖ < ‖f‖ := (pi_norm_lt_iff hmax).2 fun e => by
    have he : f e ^ 2 = c e * numerator G f (G.fst e) * numerator G f (G.snd e) - f e := by
      have hz : weakResidual G c f e = 0 := congrFun hf e
      unfold weakResidual at hz
      linear_combination hz
    have hb : ‖c e‖ ≤ 1 / (4 * A ^ 2) := (norm_le_pi_norm c e).trans hc
    have hsq : ‖f e‖ ^ 2 ≤ ‖f‖ ^ 2 / 4 + ‖f‖ := by
      calc
        ‖f e‖ ^ 2 = ‖f e ^ 2‖ := (norm_pow _ _).symm
        _ ≤ ‖c e‖ * ‖numerator G f (G.fst e)‖ * ‖numerator G f (G.snd e)‖ + ‖f e‖ := by
          rw [he]
          simpa only [norm_mul] using
            norm_sub_le (c e * numerator G f (G.fst e) * numerator G f (G.snd e)) (f e)
        _ ≤ (1 / (4 * A ^ 2)) * (A * ‖f‖) * (A * ‖f‖) + ‖f‖ := by
          exact add_le_add
            (mul_le_mul (mul_le_mul hb (hn _) (norm_nonneg _) (by positivity)) (hn _)
              (norm_nonneg _) (by positivity))
            (norm_le_pi_norm _ _)
        _ = _ := by field_simp
    have hs : ‖f‖ ≤ ‖f‖ ^ 2 / 2 := by nlinarith
    by_contra! hle
    nlinarith [sq_nonneg ‖f‖, mul_le_mul hle hle (norm_nonneg f) (norm_nonneg (f e))]
  exact (lt_irrefl _ hcontra)

/-- Every sufficiently weak fiber is exhausted by its branches at zero.
The uniform norm bound rules out roots arriving from infinity. -/
theorem exists_weakCoupling_branches {c : K → E → K}
    (hc : AnalyticAt K c 0) (hc₀ : c 0 = 0) :
    ∃ f : Finset E → K → E → K,
      (∀ S, f S 0 = zeroF S ∧ AnalyticAt K (f S) 0) ∧
      ∀ᶠ t in 𝓝 0, Function.Injective (fun S => f S t) ∧
        (∀ y, weakResidual G (c t) y = 0 ↔ ∃ S, f S t = y) ∧
        ∀ S, (∀ i, numerator G (f S t) i ≠ 0) ↔ Leafless G S := by
  choose f hf₀ hfA hfR hfU using fun S => exists_weakCoupling_branch_leafless_iff G hc hc₀ S
  refine ⟨f, fun S => ⟨hf₀ S, hfA S⟩, ?_⟩
  have hdistinct (S T : Finset E) : ∀ᶠ t in 𝓝 0, S ≠ T → f S t ≠ f T t := by
    by_cases he : S = T
    · exact Eventually.of_forall fun _ h => (h he).elim
    · have h₀ : f S 0 ≠ f T 0 := by
        rw [hf₀ S, hf₀ T]
        exact fun h => he (zeroF_injective h)
      refine ((hfA S).continuousAt.ne_iff_eventually_ne (hfA T).continuousAt).mp h₀ |>.mono ?_
      exact fun _ h _ => h
  have hInj : ∀ᶠ t in 𝓝 0, Function.Injective (fun S => f S t) := by
    have h : ∀ᶠ t in 𝓝 0, ∀ S T, S ≠ T → f S t ≠ f T t := by
      simpa only [Filter.eventually_all] using hdistinct
    exact h.mono fun t ht S T he => by by_contra hne; exact ht S T hne he
  have hloc (y : E → K) : ∀ᶠ p : K × (E → K) in 𝓝 (0, y),
      weakResidual G (c p.1) p.2 = 0 → ∃ S, f S p.1 = p.2 := by
    by_cases h : weakResidual G (c 0) y = 0
    · rw [hc₀] at h
      obtain ⟨S, rfl⟩ := weakResidual_zero_label G h
      exact (hfU S).mono fun p hp hz => ⟨S, hp.mp hz⟩
    · exact ((analyticAt_weakResidual G hc y).continuousAt.eventually_ne h).mono
        fun _ hp hz => (hp hz).elim
  have hcompact := (isCompact_closedBall (0 : E → K) 2).eventually_forall_of_forall_eventually
    (P := fun t y => weakResidual G (c t) y = 0 → ∃ S, f S t = y) (fun y _ => hloc y)
  have hsmall : ∀ᶠ t in 𝓝 0, ‖c t‖ ≤ 1 / (4 * (1 + 2 * Fintype.card E : ℝ) ^ 2) := by
    have h : ‖c 0‖ < 1 / (4 * (1 + 2 * Fintype.card E : ℝ) ^ 2) := by rw [hc₀, norm_zero]; positivity
    have hh : ∀ᶠ t in 𝓝 0, ‖c t‖ < 1 / (4 * (1 + 2 * Fintype.card E : ℝ) ^ 2) :=
      hc.continuousAt.norm.eventually (gt_mem_nhds h)
    exact hh.mono fun _ ht => ht.le
  have hbranches : ∀ᶠ t in 𝓝 0, ∀ S, weakResidual G (c t) (f S t) = 0 ∧
      ((∀ i, numerator G (f S t) i ≠ 0) ↔ Leafless G S) := Filter.eventually_all.mpr hfR
  filter_upwards [hInj, hcompact, hsmall, hbranches] with t hi hcover hs hb
  refine ⟨hi, fun y => ⟨fun hy => ?_, ?_⟩, fun S => (hb S).2⟩
  · exact hcover y (by simpa using (norm_lt_two_of_weakResidual G hs hy).le) hy
  · rintro ⟨S, rfl⟩
    exact (hb S).1

/-- The exact weak-coupling count of admissible edge solutions along an analytic path. -/
theorem eventually_card_weakCoupling_admissible {c : K → E → K}
    (hc : AnalyticAt K c 0) (hc₀ : c 0 = 0) :
    ∀ᶠ t in 𝓝 0,
      Nat.card {f : E → K // weakResidual G (c t) f = 0 ∧ ∀ i, numerator G f i ≠ 0} =
        leaflessCount G := by
  classical
  obtain ⟨f, _, ht⟩ := exists_weakCoupling_branches G hc hc₀
  filter_upwards [ht] with t ⟨hinj, hroots, hleaf⟩
  let F : {S : Finset E // Leafless G S} →
      {f : E → K // weakResidual G (c t) f = 0 ∧ ∀ i, numerator G f i ≠ 0} :=
    fun S => ⟨f S.1 t, (hroots _).mpr ⟨S.1, rfl⟩, (hleaf S.1).mpr S.2⟩
  have hF : Function.Bijective F := by
    refine ⟨fun S T h => Subtype.ext (hinj (congrArg Subtype.val h)), ?_⟩
    rintro ⟨y, hy, hn⟩
    obtain ⟨S, rfl⟩ := (hroots y).mp hy
    exact ⟨⟨S, (hleaf S).mp hn⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- Edge coefficient on the spectral line in the parameter `t = 1/z`. -/
def infinityCoefficient (D : V → K) (w : E → K) (t : K) (e : E) : K :=
  t ^ 2 * w e ^ 2 / ((t * D (G.fst e) - 1) * (t * D (G.snd e) - 1))

/-- The rescaled covariance `V/t` on the chart `t = 1/z`. -/
def infinityVariance (D : V → K) (t : K) (f : E → K) (i : V) : K :=
  numerator G f i / (t * D i - 1)

omit [Fintype V] [DecidableEq E] in
/-- The reciprocal-energy coordinates satisfy the covariance equations exactly when they satisfy the edge residual equations. -/
theorem infinity_isSolution (D : V → K) (w : E → K) {t : K} (ht : t ≠ 0)
    (hD : ∀ i, t * D i - 1 ≠ 0) (f : E → K) :
    IsSolution G D w t⁻¹ (t • infinityVariance G D t f) f ↔
      weakResidual G (infinityCoefficient G D w t) f = 0 := by
  have hvertex (i : V) : (D i - t⁻¹) * (t • infinityVariance G D t f) i =
      1 + edgeSum G f i := by
    have h : (D i - t⁻¹) * t = t * D i - 1 := by
      rw [sub_mul, inv_mul_cancel₀ ht, mul_comm (D i)]
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, h]
    exact mul_div_cancel₀ _ (hD i)
  have hedge (e : E) : w e ^ 2 * (t • infinityVariance G D t f) (G.fst e) *
      (t • infinityVariance G D t f) (G.snd e) =
      infinityCoefficient G D w t e * numerator G f (G.fst e) * numerator G f (G.snd e) := by
    simp only [Pi.smul_apply, smul_eq_mul, infinityCoefficient, infinityVariance]
    field_simp [hD]
  constructor
  · intro h
    funext e
    exact sub_eq_zero.mpr ((h.edge e).trans (hedge e))
  · intro h
    exact ⟨hvertex, fun e => (sub_eq_zero.mp (congrFun h e)).trans (hedge e).symm⟩

/-- Each label gives an analytic branch in reciprocal spectral parameter. Its
covariance is admissible near infinity exactly when the label is leafless.
The final clause records local uniqueness of the edge coordinates. -/
theorem exists_infinity_branch (D : V → K) (w : E → K) (S : Finset E) :
    ∃ f : K → E → K, f 0 = zeroF S ∧ AnalyticAt K f 0 ∧
      AnalyticAt K (fun t => infinityVariance G D t (f t)) 0 ∧
      (∀ᶠ t in 𝓝[≠] 0, IsSolution G D w t⁻¹ (t • infinityVariance G D t (f t)) (f t) ∧
        (IsAdmissible G D w t⁻¹ (t • infinityVariance G D t (f t)) (f t) ↔ Leafless G S)) ∧
      (∀ᶠ p in 𝓝 (0, zeroF S),
        weakResidual G (infinityCoefficient G D w p.1) p.2 = 0 ↔ f p.1 = p.2) := by
  have hD (i : V) : AnalyticAt K (fun t => t * D i - 1) 0 :=
    (analyticAt_id.mul analyticAt_const).sub analyticAt_const
  have hD₀ (i : V) : (0 : K) * D i - 1 ≠ 0 := by simp
  have hc : AnalyticAt K (infinityCoefficient G D w) 0 := by
    apply analyticAt_pi_iff.mpr
    intro e
    exact ((analyticAt_id.pow 2).mul analyticAt_const).div
      ((hD _).mul (hD _)) (mul_ne_zero (hD₀ _) (hD₀ _))
  have hc₀ : infinityCoefficient G D w 0 = 0 := by
    funext e
    simp [infinityCoefficient]
  obtain ⟨f, hf₀, hfA, hfR, hfU⟩ := exists_weakCoupling_branch_leafless_iff G hc hc₀ S
  refine ⟨f, hf₀, hfA, analyticAt_pi_iff.mpr (fun i => ?_), ?_, hfU⟩
  · have ha : AnalyticAt K (fun t => numerator G (f t) i) 0 :=
      analyticAt_const.add (Finset.analyticAt_fun_sum _ fun e _ =>
        analyticAt_const.mul (analyticAt_pi_iff.mp hfA e))
    exact ha.div (hD i) (hD₀ i)
  have hDNear : ∀ᶠ t in 𝓝 (0 : K), ∀ i, t * D i - 1 ≠ 0 := by
    rw [Filter.eventually_all]
    exact fun i => (hD i).continuousAt.eventually_ne (hD₀ i)
  have hpunctured : ∀ᶠ t in 𝓝[≠] (0 : K), t ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hfR.filter_mono nhdsWithin_le_nhds, hDNear.filter_mono nhdsWithin_le_nhds,
    hpunctured] with t hr hd ht
  have h := (infinity_isSolution G D w ht hd (f t)).mpr hr.1
  refine ⟨h, ?_⟩
  rw [IsAdmissible, and_iff_right h, ← hr.2]
  simp only [Pi.smul_apply, smul_eq_mul, infinityVariance]
  exact ⟨fun h i => (div_ne_zero_iff.mp ((mul_ne_zero_iff.mp (h i)).2)).1,
    fun h i => mul_ne_zero ht (div_ne_zero (h i) (hd i))⟩

end BetheGeometry.Gaussian
