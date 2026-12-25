import JacobiMonodromy.Contract
import JacobiMonodromy.LocalHomeo

/-!
# Contraction of an edge: the chart at infinity

Near `c_e = 1` some solutions have a large `f_e`. In the coordinates `u = 1 / f_e` and `g = f` on the other edges
the coupling map extends to `u = 0`, and there it is the coupling map of the contracted graph.
-/

set_option linter.unusedSectionVars false

namespace JacobiMonodromy

open BetheGeometry BetheGeometry.Gaussian Set Function Topology

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Multigraph V E) (e : E)

/-- The numerator without the edge `e`. -/
noncomputable def restNum (g : Rest e → ℂ) (k : V) : ℂ := 1 + ∑ x : Rest e, (G.endCount x k : ℂ) * g x

/-- Edge variables from the value on `e` and the values on the other edges. -/
def assemble (a : ℂ) (g : Rest e → ℂ) : E → ℂ := fun x => if h : x = e then a else g ⟨x, h⟩

@[simp] theorem assemble_self (a : ℂ) (g : Rest e → ℂ) : assemble e a g e = a := by simp [assemble]

@[simp] theorem assemble_rest (a : ℂ) (g : Rest e → ℂ) (x : Rest e) : assemble e a g x = g x := by
  simp [assemble, x.2]

theorem numerator_eq (f : E → ℂ) (k : V) :
    numerator G f k = restNum G e (fun x => f x) k + (G.endCount e k : ℂ) * f e := by
  unfold numerator edgeSum restNum
  rw [Fintype.sum_eq_add_sum_subtype_ne _ e]
  ring

variable {G e}

theorem numerator_contract (hij : G.fst e ≠ G.snd e) (g : Rest e → ℂ) (k : V) :
    numerator (contract G e) g k = if k = G.fst e then restNum G e g (G.fst e) + restNum G e g (G.snd e) - 1
      else if k = G.snd e then 1 else restNum G e g k := by
  unfold numerator edgeSum restNum
  split_ifs with h1 h2
  · subst h1
    simp only [endCount_contract_fst hij, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    ring
  · subst h2
    simp [endCount_contract_snd hij]
  · simp only [endCount_contract_of_ne hij _ h1 h2]

variable (G e)

/-- The common numerator `A B u + A + B - 1`. -/
noncomputable def bigNum (p : ℂ × (Rest e → ℂ)) : ℂ :=
  restNum G e p.2 (G.fst e) * restNum G e p.2 (G.snd e) * p.1 +
    (restNum G e p.2 (G.fst e) + restNum G e p.2 (G.snd e) - 1)

/-- The factor `A u + 1` at the vertex `k`. -/
noncomputable def linNum (p : ℂ × (Rest e → ℂ)) (k : V) : ℂ := restNum G e p.2 k * p.1 + 1

/-- The numerators after rescaling. -/
noncomputable def scaledNum (p : ℂ × (Rest e → ℂ)) (k : V) : ℂ :=
  if k = G.fst e then bigNum G e p / linNum G e p (G.snd e)
  else if k = G.snd e then bigNum G e p / linNum G e p (G.fst e) else restNum G e p.2 k

/-- The distance of `c_e` from one. -/
noncomputable def gap (p : ℂ × (Rest e → ℂ)) : ℂ :=
  p.1 * (bigNum G e p / (linNum G e p (G.fst e) * linNum G e p (G.snd e)))

/-- The coupling map in the coordinates at infinity. -/
noncomputable def chart (p : ℂ × (Rest e → ℂ)) : ℂ × (Rest e → ℂ) :=
  (gap G e p, fun x => p.2 x * (1 + p.2 x) / (scaledNum G e p (G.fst x) * scaledNum G e p (G.snd x)))

/-- The domain of the chart. -/
def chartDom : Set (ℂ × (Rest e → ℂ)) :=
  {p | bigNum G e p ≠ 0 ∧ linNum G e p (G.fst e) ≠ 0 ∧ linNum G e p (G.snd e) ≠ 0 ∧ ∀ k, k ≠ G.fst e →
    k ≠ G.snd e → restNum G e p.2 k ≠ 0}

/-- One for the two ends of `e`, zero for the other vertices. -/
def endWt (k : V) : ℕ := if k = G.fst e ∨ k = G.snd e then 1 else 0

/-- The number of ends of `x` at `e`. -/
def touch (x : E) : ℕ := endWt G e (G.fst x) + endWt G e (G.snd x)

/-- The couplings of `G` that correspond to the point `(δ, c)` near the contraction. -/
noncomputable def scale (δ : ℂ) (c : Rest e → ℂ) : E → ℂ :=
  assemble e (1 - δ) fun x => δ ^ touch G e x * c x

variable {G e}

theorem contDiff_restNum (k : V) : ContDiff ℂ ⊤ fun p : ℂ × (Rest e → ℂ) => restNum G e p.2 k := by
  unfold restNum; fun_prop

theorem contDiff_bigNum : ContDiff ℂ ⊤ (bigNum G e) :=
  (((contDiff_restNum _).mul (contDiff_restNum _)).mul contDiff_fst).add
    (((contDiff_restNum _).add (contDiff_restNum _)).sub contDiff_const)

theorem contDiff_linNum (k : V) : ContDiff ℂ ⊤ fun p => linNum G e p k :=
  ((contDiff_restNum _).mul contDiff_fst).add contDiff_const

theorem isOpen_chartDom : IsOpen (chartDom G e) := by
  have h (f : ℂ × (Rest e → ℂ) → ℂ) (hf : Continuous f) : IsOpen {p | f p ≠ 0} :=
    isOpen_ne_fun hf continuous_const
  have h1 : chartDom G e = {p | bigNum G e p ≠ 0} ∩ ({p | linNum G e p (G.fst e) ≠ 0} ∩
      ({p | linNum G e p (G.snd e) ≠ 0} ∩ ⋂ k : {k : V // k ≠ G.fst e ∧ k ≠ G.snd e},
        {p : ℂ × (Rest e → ℂ) | restNum G e p.2 k ≠ 0})) := by
    ext p
    simp only [chartDom, mem_inter_iff, mem_iInter, mem_ofPred_eq, Subtype.forall, and_imp]
  rw [h1]
  exact (h _ contDiff_bigNum.continuous).inter ((h _ (contDiff_linNum _).continuous).inter
    ((h _ (contDiff_linNum _).continuous).inter
      (isOpen_iInter_of_finite fun k => h _ (contDiff_restNum _).continuous)))

theorem scaledNum_ne_zero {p : ℂ × (Rest e → ℂ)} (hp : p ∈ chartDom G e) (k : V) :
    scaledNum G e p k ≠ 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  unfold scaledNum
  split_ifs with h h'
  exacts [div_ne_zero h1 h3, div_ne_zero h1 h2, h4 k h h']

theorem contDiffAt_scaledNum {p : ℂ × (Rest e → ℂ)} (hp : p ∈ chartDom G e) (k : V) :
    ContDiffAt ℂ ⊤ (fun p => scaledNum G e p k) p := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  unfold scaledNum
  split_ifs
  exacts [contDiff_bigNum.contDiffAt.div (contDiff_linNum _).contDiffAt h3,
    contDiff_bigNum.contDiffAt.div (contDiff_linNum _).contDiffAt h2, (contDiff_restNum k).contDiffAt]

theorem contDiffAt_ratio {p : ℂ × (Rest e → ℂ)} (hp : p ∈ chartDom G e) :
    ContDiffAt ℂ ⊤ (fun p => bigNum G e p / (linNum G e p (G.fst e) * linNum G e p (G.snd e))) p :=
  contDiff_bigNum.contDiffAt.div ((contDiff_linNum _).contDiffAt.mul (contDiff_linNum _).contDiffAt)
    (mul_ne_zero hp.2.1 hp.2.2.1)

theorem contDiffAt_chart {p : ℂ × (Rest e → ℂ)} (hp : p ∈ chartDom G e) : ContDiffAt ℂ ⊤ (chart G e) p := by
  refine ContDiffAt.prodMk (contDiffAt_fst.mul (contDiffAt_ratio hp)) (contDiffAt_pi.mpr fun x => ?_)
  have h1 : ContDiffAt ℂ ⊤ (fun p : ℂ × (Rest e → ℂ) => p.2 x * (1 + p.2 x)) p := by fun_prop
  exact h1.div ((contDiffAt_scaledNum hp _).mul (contDiffAt_scaledNum hp _))
    (mul_ne_zero (scaledNum_ne_zero hp _) (scaledNum_ne_zero hp _))

theorem scaledNum_zero (hij : G.fst e ≠ G.snd e) (g : Rest e → ℂ) (k : V) :
    scaledNum G e (0, g) k = numerator (contract G e) g (merge (G.fst e) (G.snd e) k) := by
  rw [numerator_contract hij]
  unfold scaledNum bigNum linNum merge
  by_cases h1 : k = G.fst e
  · simp [h1, hij]
  · by_cases h2 : k = G.snd e
    · simp [h2, hij.symm]
    · simp [h1, h2]

/-- At `u = 0` the chart is the coupling map of the contracted graph. -/
theorem chart_zero (hij : G.fst e ≠ G.snd e) (g : Rest e → ℂ) :
    chart G e (0, g) = (0, coupling (contract G e) g) := by
  refine Prod.ext (by simp [chart, gap]) (funext fun x => ?_)
  simp only [chart, scaledNum_zero hij]
  rfl

theorem zero_mem_chartDom (hij : G.fst e ≠ G.snd e) {g : Rest e → ℂ}
    (hg : ∀ k, numerator (contract G e) g k ≠ 0) : ((0 : ℂ), g) ∈ chartDom G e := by
  refine ⟨?_, by simp [linNum], by simp [linNum], fun k h1 h2 => ?_⟩
  · have := hg (G.fst e)
    rw [numerator_contract hij, ite_eq_left rfl] at this
    simpa [bigNum] using this
  · have := hg k
    rwa [numerator_contract hij, ite_eq_right h1, ite_eq_right h2] at this

/-- Simple solutions of the contracted graph are regular points of the chart. -/
theorem zero_mem_regularSet (hij : G.fst e ≠ G.snd e) {g : Rest e → ℂ} (hg : g ∈ simpleSet (contract G e)) :
    ((0 : ℂ), g) ∈ regularSet (chart G e) (chartDom G e) := by
  obtain ⟨hn, hk⟩ := (mem_simpleSet_iff _).mp hg
  have hp := zero_mem_chartDom hij hn
  refine ⟨hp, det_ne_zero_of_injective fun v hv => ?_⟩
  have hd : HasFDerivAt (chart G e) (fderiv ℂ (chart G e) (0, g)) (0, g) :=
    ((contDiffAt_chart hp).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasFDerivAt (gap G e) ((ContinuousLinearMap.fst ℂ ℂ (Rest e → ℂ)).comp
      (fderiv ℂ (chart G e) (0, g))) (0, g) := hd.fst
  have h2 := (hasFDerivAt_fst (𝕜 := ℂ) (p := ((0 : ℂ), g))).mul
    ((contDiffAt_ratio hp).differentiableAt (by simp)).hasFDerivAt
  have h3 : (fderiv ℂ (chart G e) (0, g) v).1 = (0 : ℂ) * fderiv ℂ (fun p => bigNum G e p /
      (linNum G e p (G.fst e) * linNum G e p (G.snd e))) (0, g) v + bigNum G e (0, g) /
      (linNum G e (0, g) (G.fst e) * linNum G e (0, g) (G.snd e)) * v.1 :=
    congrArg (fun L : (ℂ × (Rest e → ℂ)) →L[ℂ] ℂ => L v) (h1.unique h2)
  have h4 : v.1 = 0 := by
    rw [hv, zero_mul, zero_add] at h3
    exact (mul_eq_zero.mp h3.symm).resolve_left (div_ne_zero hp.1 (mul_ne_zero hp.2.1 hp.2.2.1))
  have hinr : HasFDerivAt (fun g' : Rest e → ℂ => ((0 : ℂ), g')) (ContinuousLinearMap.inr ℂ ℂ (Rest e → ℂ)) g :=
    (hasFDerivAt_const (0 : ℂ) g).prodMk (hasFDerivAt_id g)
  have h5 : HasFDerivAt (fun g' => (chart G e ((0 : ℂ), g')).2) ((ContinuousLinearMap.snd ℂ ℂ (Rest e → ℂ)).comp
      ((fderiv ℂ (chart G e) (0, g)).comp (ContinuousLinearMap.inr ℂ ℂ (Rest e → ℂ)))) g :=
    (HasFDerivAt.comp g (f := fun g' : Rest e → ℂ => ((0 : ℂ), g')) hd hinr).snd
  have h6 : (fun g' => (chart G e ((0 : ℂ), g')).2) = coupling (contract G e) :=
    funext fun g' => by rw [chart_zero hij]
  rw [h6] at h5
  have h7 : v.2 = 0 := by
    refine hk v.2 ?_
    rw [h5.fderiv]
    have h8 : ContinuousLinearMap.inr ℂ ℂ (Rest e → ℂ) v.2 = v := Prod.ext h4.symm rfl
    simp only [ContinuousLinearMap.comp_apply, h8, hv, map_zero]
  exact Prod.ext h4 h7

end JacobiMonodromy
