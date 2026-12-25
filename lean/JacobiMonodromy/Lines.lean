import JacobiMonodromy.Family
import JacobiMonodromy.Loops
import JacobiMonodromy.Clear

/-!
# Lines of energies

For coefficients `b = (w, D)` the couplings at the energy `z = 1 / t` are
`w_e ^ 2 t ^ 2 / ((1 - D_i t) (1 - D_j t))`. All lines start at zero coupling for `t = 0`.
-/

set_option linter.unusedSectionVars false

namespace JacobiMonodromy

open BetheGeometry BetheGeometry.Gaussian Set Function Topology Filter Equiv
open scoped unitInterval

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Multigraph V E)

/-- The couplings of `b` at the energy `1 / t`. -/
noncomputable def lineC (b : E ⊕ V → ℂ) (t : ℂ) : E → ℂ := fun e =>
  b (.inl e) ^ 2 * t ^ 2 / ((1 - b (.inr (G.fst e)) * t) * (1 - b (.inr (G.snd e)) * t))

/-- The points of the lines with good couplings. -/
def lineDom : Set ((E ⊕ V → ℂ) × ℂ) :=
  {p | (∀ i : V, 1 - p.1 (.inr i) * p.2 ≠ 0) ∧ lineC G p.1 p.2 ∈ goodSet G}

theorem lineC_zero (b : E ⊕ V → ℂ) : lineC G b 0 = 0 := by funext e; simp [lineC]

theorem zero_mem_lineDom (b : E ⊕ V → ℂ) : (b, (0 : ℂ)) ∈ lineDom G :=
  ⟨fun i => by simp, by rw [lineC_zero]; exact zero_mem_goodSet G⟩

theorem isOpen_lineDen : IsOpen {p : (E ⊕ V → ℂ) × ℂ | ∀ i : V, 1 - p.1 (.inr i) * p.2 ≠ 0} := by
  simp only [ne_eq, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (by fun_prop) continuous_const

theorem continuousOn_lineC : ContinuousOn (fun p : (E ⊕ V → ℂ) × ℂ => lineC G p.1 p.2)
    {p | ∀ i : V, 1 - p.1 (.inr i) * p.2 ≠ 0} := by
  refine continuousOn_pi.mpr fun e => ?_
  unfold lineC
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => mul_ne_zero (hp _) (hp _)

/-- The family of all lines. -/
noncomputable def lineFamily : LineFamily (E ⊕ V → ℂ) (goodSet G) 0 where
  dom := lineDom G
  c p := lineC G p.1 p.2
  isOpen_dom := (continuousOn_lineC G).isOpen_inter_preimage (isOpen_lineDen (V := V) (E := E)) (isOpen_goodSet G)
  continuousOn := (continuousOn_lineC G).mono fun _ hp => hp.1
  mem _ hp := hp.2
  zero_mem := zero_mem_lineDom G
  c_zero := lineC_zero G

theorem numerator_of_isAdmissible {D : V → ℂ} {w : E → ℂ} {z : ℂ} {v : V → ℂ} {f : E → ℂ}
    (h : IsAdmissible G D w z v f) (i : V) : numerator G f i = (D i - z) * v i := (h.1.vertex i).symm

theorem coupling_of_isAdmissible {D : V → ℂ} {w : E → ℂ} {z : ℂ} {v : V → ℂ} {f : E → ℂ}
    (hd : ∀ i, D i - z ≠ 0) (h : IsAdmissible G D w z v f) :
    (∀ i, numerator G f i ≠ 0) ∧ coupling G f = normalizedCoefficient G (fun i => D i - z) w := by
  refine ⟨fun i => by rw [numerator_of_isAdmissible G h]; exact mul_ne_zero (hd i) (h.2 i), ?_⟩
  funext e
  rw [coupling, numerator_of_isAdmissible G h, numerator_of_isAdmissible G h, h.1.edge, normalizedCoefficient]
  have h1 := h.2 (G.fst e)
  have h2 := h.2 (G.snd e)
  have h3 := hd (G.fst e)
  have h4 := hd (G.snd e)
  field_simp

theorem lineC_inv {b : E ⊕ V → ℂ} {z : ℂ} (hz : z ≠ 0) :
    lineC G b z⁻¹ = normalizedCoefficient G (fun i => b (.inr i) - z) fun e => b (.inl e) := by
  funext e
  have h1 (i : V) : 1 - b (.inr i) * z⁻¹ = -(b (.inr i) - z) * z⁻¹ := by field_simp; ring
  rw [lineC, normalizedCoefficient, h1, h1]
  have h2 : (-(b (.inr (G.fst e)) - z) * z⁻¹) * (-(b (.inr (G.snd e)) - z) * z⁻¹) =
      ((b (.inr (G.fst e)) - z) * (b (.inr (G.snd e)) - z)) * z⁻¹ ^ 2 := by ring
  rw [h2, mul_div_mul_right _ _ (pow_ne_zero 2 (inv_ne_zero hz))]

/-- Every line has only finitely many bad points. -/
theorem finite_line (b : E ⊕ V → ℂ) : {t : ℂ | (b, t) ∉ lineDom G}.Finite := by
  obtain ⟨P, hP, h⟩ := exists_fixed_spectral_degree G (fun i => b (.inr i)) fun e => b (.inl e)
  have h1 : {z : ℂ | P.eval z = 0}.Finite :=
    (P.roots.toFinset.finite_toSet).subset fun z hz => by simpa [hP] using hz
  refine (h1.image (·⁻¹)).subset fun t ht => ?_
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact ht (zero_mem_lineDom G b)
  refine ⟨t⁻¹, ?_, inv_inv t⟩
  by_contra hz
  obtain ⟨hd, hcard, hs⟩ := h t⁻¹ hz
  apply ht
  refine ⟨fun i h0 => hd i ?_, ?_⟩
  · have h0' : 1 - b (.inr i) * t = 0 := h0
    field_simp
    linear_combination -h0'
  · have hc := lineC_inv G (b := b) (inv_ne_zero ht0)
    rw [inv_inv] at hc
    show (leaflessCount G : ℕ∞) ≤ _
    rw [encard_fiber_eq]
    let T := {x : (V → ℂ) × (E → ℂ) // IsAdmissible G (fun i => b (.inr i)) (fun e => b (.inl e)) t⁻¹ x.1 x.2}
    have : Finite T := Nat.finite_of_card_ne_zero (hcard.trans_ne (leaflessCount_pos G).ne')
    let k : T → {f | f ∈ simpleSet G ∧ coupling G f = lineC G b t} := fun x =>
      ⟨x.1.2, ⟨(coupling_of_isAdmissible G hd x.2).1, by
        rw [(coupling_of_isAdmissible G hd x.2).2]; exact hs _ _ x.2⟩,
        by rw [(coupling_of_isAdmissible G hd x.2).2, hc]⟩
    have hk : Injective k := by
      rintro ⟨⟨v, f⟩, hx⟩ ⟨⟨v', f'⟩, hx'⟩ hxy
      have h2 : f = f' := congrArg Subtype.val hxy
      subst h2
      have h3 : v = v' := funext fun i => by
        have h4 := (numerator_of_isAdmissible G hx i).symm.trans (numerator_of_isAdmissible G hx' i)
        exact mul_left_cancel₀ (hd i) h4
      subst h3
      rfl
    have h2 := ENat.card_le_card_of_injective hk
    rwa [ENat.card_eq_coe_natCard, hcard, ENat.card_coe_set_eq] at h2

variable {G}

theorem transport_congr {c d : goodSet G} {γ γ' : Path c d} (h : γ.Homotopic γ') :
    transport γ = transport γ' := by
  unfold transport
  rw [Path.Homotopic.Quotient.eq.mpr h]

theorem transportEquiv_congr {c d : goodSet G} {γ γ' : Path c d} (h : γ.Homotopic γ') :
    transportEquiv γ = transportEquiv γ' :=
  Equiv.ext fun a => congrFun (transport_congr h) a

/-- The path of good couplings given by a path of a line. -/
noncomputable def linePath (b : E ⊕ V → ℂ) {t : ℂ} (γ : Path (0 : ℂ) t) (h : ∀ s, (b, γ s) ∈ lineDom G)
    {d : goodSet G} (hd : lineC G b t = d) : Path (origin G) d :=
  (lineFamily G).push b γ h (lineC_zero G b) hd

@[simp] theorem linePath_apply (b : E ⊕ V → ℂ) {t : ℂ} (γ : Path (0 : ℂ) t) (h : ∀ s, (b, γ s) ∈ lineDom G)
    {d : goodSet G} (hd : lineC G b t = d) (s : I) :
    (linePath b γ h hd s : E → ℂ) = lineC G b (γ s) := rfl

theorem lineC_origin (b : E ⊕ V → ℂ) : lineC G b 0 = (origin G : E → ℂ) := lineC_zero G b

variable (G) in
/-- The permutations given by the loops of the line of `b`. -/
noncomputable def lineGroup (b : E ⊕ V → ℂ) : Subgroup (Perm (Fiber G (origin G))) where
  carrier := {g | ∃ (γ : Path (0 : ℂ) 0) (h : ∀ s, (b, γ s) ∈ lineDom G),
    transportEquiv (linePath b γ h (lineC_origin b) : Path (origin G) (origin G)) = g}
  one_mem' := ⟨Path.refl 0, fun s => zero_mem_lineDom G b, by
    have : (linePath b (Path.refl 0) (fun s => zero_mem_lineDom G b) (lineC_origin b) :
        Path (origin G) (origin G)) = Path.refl _ := by
      refine Path.ext (funext fun s => Subtype.ext ?_)
      exact lineC_origin b
    rw [this]
    exact Equiv.ext transport_refl⟩
  mul_mem' := by
    rintro _ _ ⟨γ, h, rfl⟩ ⟨γ', h', rfl⟩
    have h1 : ∀ s, (b, γ'.trans γ s) ∈ lineDom G := fun s => by
      rw [Path.trans_apply]
      split_ifs
      exacts [h' _, h _]
    refine ⟨γ'.trans γ, h1, ?_⟩
    have : (linePath b (γ'.trans γ) h1 (lineC_origin b) : Path (origin G) (origin G)) =
        (linePath b γ' h' (lineC_origin b) : Path (origin G) (origin G)).trans
          (linePath b γ h (lineC_origin b)) := by
      refine Path.ext (funext fun s => Subtype.ext ?_)
      show lineC G b ((γ'.trans γ) s) = _
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs <;> rfl
    rw [this]
    exact Equiv.ext fun a => transport_trans _ _ a
  inv_mem' := by
    rintro _ ⟨γ, h, rfl⟩
    exact ⟨γ.symm, fun s => h _, Equiv.ext fun a => rfl⟩

theorem mem_lineGroup_of_mem_loops {b : E ⊕ V → ℂ} {γ : Path (origin G) (origin G)}
    (h : (Path.Homotopic.Quotient.mk γ : Path.Homotopic.Quotient (origin G) (origin G)) ∈
      (lineFamily G).loops b (zero_mem_goodSet G)) : transportEquiv γ ∈ lineGroup G b := by
  obtain ⟨δ, h1, h2⟩ := h
  exact ⟨δ, h1, (transportEquiv_congr (Path.Homotopic.Quotient.eq.mp h2)).symm⟩

theorem lineGroup_mono {b b' : E ⊕ V → ℂ} (h : (lineFamily G).loops b (zero_mem_goodSet G) ⊆
    (lineFamily G).loops b' (zero_mem_goodSet G)) : lineGroup G b ≤ lineGroup G b' := by
  rintro _ ⟨γ, h1, rfl⟩
  exact mem_lineGroup_of_mem_loops (h ⟨γ, h1, rfl⟩)

/-- The group of a line is contained in the groups of all nearby lines. -/
theorem eventually_lineGroup_le (b₀ : E ⊕ V → ℂ) : ∀ᶠ b in 𝓝 b₀, lineGroup G b₀ ≤ lineGroup G b := by
  have h1 : ∀ᶠ b in 𝓝 b₀, ∀ g : Perm (Fiber G (origin G)), g ∈ lineGroup G b₀ → g ∈ lineGroup G b := by
    refine eventually_all.mpr fun g => ?_
    by_cases hg : g ∈ lineGroup G b₀
    · obtain ⟨γ, h, rfl⟩ := hg
      filter_upwards [(lineFamily G).eventually_mem_loops (isOpen_goodSet G) (zero_mem_goodSet G) b₀
        ⟨γ, h, rfl⟩] with b hb _
      exact mem_lineGroup_of_mem_loops hb
    · exact Eventually.of_forall fun _ h => (hg h).elim
  exact h1

/-- Two good points of a line are joined by good points. -/
theorem exists_line_path {b : E ⊕ V → ℂ} {x y : ℂ} (hx : (b, x) ∈ lineDom G) (hy : (b, y) ∈ lineDom G) :
    ∃ γ : Path x y, ∀ s, (b, γ s) ∈ lineDom G := by
  obtain ⟨γ, h⟩ := joinedIn_compl_finite (finite_line G b) (x := x) (y := y) (fun h => h hx) fun h => h hy
  exact ⟨γ, fun s => not_not.mp (h s)⟩

end JacobiMonodromy
