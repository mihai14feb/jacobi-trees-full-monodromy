import JacobiMonodromy.Lines

/-!
# All loops of good couplings come from lines

If a group contains the groups of all lines, it contains the permutations of all loops at zero coupling. The proof
compares the loop up to the time `s` with the ray `t ^ 2 c(s)`.
-/

set_option linter.unusedSectionVars false

namespace JacobiMonodromy

open BetheGeometry BetheGeometry.Gaussian Set Function Topology Filter Equiv
open scoped unitInterval

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Multigraph V E}

/-- Coefficients whose line is the ray through `c`. -/
noncomputable def rayCoeff (c : E → ℂ) : E ⊕ V → ℂ :=
  Sum.elim (fun e => (IsAlgClosed.exists_pow_nat_eq (c e) (by decide : 0 < 2)).choose) 0

theorem lineC_rayCoeff (c : E → ℂ) (t : ℂ) : lineC G (rayCoeff c) t = t ^ 2 • c := by
  funext e
  have h1 : (rayCoeff c : E ⊕ V → ℂ) (.inl e) ^ 2 = c e :=
    (IsAlgClosed.exists_pow_nat_eq (c e) (by decide : 0 < 2)).choose_spec
  have h2 (i : V) : (rayCoeff c : E ⊕ V → ℂ) (.inr i) = 0 := rfl
  rw [lineC, h1, h2, h2, Pi.smul_apply, smul_eq_mul]
  ring

theorem rayCoeff_mem {c : E → ℂ} {t : ℂ} : ((rayCoeff c : E ⊕ V → ℂ), t) ∈ lineDom G ↔ t ^ 2 • c ∈ goodSet G := by
  have h : (∀ i : V, 1 - (rayCoeff c : E ⊕ V → ℂ) (.inr i) * t ≠ 0) := fun i => by
    have h2 : (rayCoeff c : E ⊕ V → ℂ) (.inr i) = 0 := rfl
    simp [h2]
  unfold lineDom
  rw [mem_ofPred_eq, lineC_rayCoeff]
  exact and_iff_right h

/-- The part of a path up to the time `s`. -/
def initial {d : goodSet G} (γ : Path (origin G) d) (s : I) : Path (origin G) (γ s) where
  toFun u := γ (s * u)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- A ray of good couplings. -/
noncomputable def ray (d : goodSet G) (p : Path (0 : ℂ) 1) (h : ∀ u, p u ^ 2 • (d : E → ℂ) ∈ goodSet G) :
    Path (origin G) d where
  toFun u := ⟨p u ^ 2 • (d : E → ℂ), h u⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  source' := Subtype.ext (by simp [origin])
  target' := Subtype.ext (by simp)

theorem exists_ray (d : goodSet G) : ∃ p : Path (0 : ℂ) 1, ∀ u, p u ^ 2 • (d : E → ℂ) ∈ goodSet G := by
  obtain ⟨p, hp⟩ := exists_line_path (zero_mem_lineDom G (rayCoeff (d : E → ℂ))) (y := 1)
    (rayCoeff_mem.mpr (by simp))
  exact ⟨p, fun u => rayCoeff_mem.mp (hp u)⟩

/-- Two rays to the same point differ by a loop of a line. -/
theorem ray_trans_symm_mem (d : goodSet G) (p q : Path (0 : ℂ) 1)
    (hp : ∀ u, p u ^ 2 • (d : E → ℂ) ∈ goodSet G) (hq : ∀ u, q u ^ 2 • (d : E → ℂ) ∈ goodSet G) :
    transportEquiv ((ray d p hp).trans (ray d q hq).symm) ∈ lineGroup G (rayCoeff (d : E → ℂ)) := by
  have h : ∀ u, ((rayCoeff (d : E → ℂ) : E ⊕ V → ℂ), (p.trans q.symm) u) ∈ lineDom G := fun u => by
    rw [rayCoeff_mem, Path.trans_apply]
    split_ifs
    exacts [hp _, hq _]
  refine ⟨p.trans q.symm, h, ?_⟩
  congr 1
  refine Path.ext (funext fun u => Subtype.ext ?_)
  show lineC G _ ((p.trans q.symm) u) = _
  rw [lineC_rayCoeff, Path.trans_apply, Path.trans_apply]
  split_ifs <;> rfl

/-- The loop that follows `γ` up to the time `s` and returns along a ray. -/
noncomputable def comparison (γ : Path (origin G) (origin G)) (s : I) (p : Path (0 : ℂ) 1)
    (h : ∀ u, p u ^ 2 • (γ s : E → ℂ) ∈ goodSet G) : Path (origin G) (origin G) :=
  (initial γ s).trans (ray (γ s) p h).symm

theorem comparison_mem {γ : Path (origin G) (origin G)} {Γ : Subgroup (Perm (Fiber G (origin G)))}
    (hΓ : ∀ b, lineGroup G b ≤ Γ) {s : I} {p q : Path (0 : ℂ) 1}
    (hp : ∀ u, p u ^ 2 • (γ s : E → ℂ) ∈ goodSet G) (hq : ∀ u, q u ^ 2 • (γ s : E → ℂ) ∈ goodSet G)
    (h : transportEquiv (comparison γ s p hp) ∈ Γ) : transportEquiv (comparison γ s q hq) ∈ Γ := by
  have h1 := Γ.mul_mem (hΓ _ (ray_trans_symm_mem (γ s) p q hp hq)) h
  convert h1 using 1
  refine Equiv.ext fun a => ?_
  rw [Perm.mul_apply]
  simp only [transportEquiv_apply, comparison, transport_trans]
  congr 1
  have h2 := transport_symm_transport (ray (γ s) p hp).symm (transport (initial γ s) a)
  rw [Path.symm_symm] at h2
  exact h2.symm

theorem eventually_dist_lt {X : Type*} [PseudoMetricSpace X] {F : I × I → X} (hF : Continuous F) (s₀ : I)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in 𝓝 s₀, ∀ u ∈ (univ : Set I), dist (F (s, u)) (F (s₀, u)) < ε := by
  refine isCompact_univ.eventually_forall_of_forall_eventually fun u _ => ?_
  have h1 : Continuous fun z : I × I => dist (F z) (F (s₀, z.2)) := by fun_prop
  exact h1.continuousAt.eventually_lt continuousAt_const (by simpa using hε)

theorem eventually_comparison (γ : Path (origin G) (origin G)) (s₀ : I) (p : Path (0 : ℂ) 1)
    (h₀ : ∀ u, p u ^ 2 • (γ s₀ : E → ℂ) ∈ goodSet G) :
    ∀ᶠ s in 𝓝 s₀, ∃ h : ∀ u, p u ^ 2 • (γ s : E → ℂ) ∈ goodSet G,
      transportEquiv (comparison γ s p h) = transportEquiv (comparison γ s₀ p h₀) := by
  obtain ⟨ε, hε, htube⟩ := exists_tube (isOpen_goodSet G) (comparison γ s₀ p h₀)
  obtain ⟨ε', hε', htube'⟩ := exists_tube (isOpen_goodSet G) (ray (γ s₀) p h₀)
  have hγ : Continuous fun s => (γ s : E → ℂ) := continuous_subtype_val.comp γ.continuous
  have h1 := eventually_dist_lt (F := fun z : I × I => (γ (z.1 * z.2) : E → ℂ))
    (hγ.comp (by fun_prop)) s₀ hε
  have h2 := eventually_dist_lt (F := fun z : I × I => p z.2 ^ 2 • (γ z.1 : E → ℂ))
    (((p.continuous.comp continuous_snd).pow 2).smul (hγ.comp continuous_fst)) s₀ (lt_min hε hε')
  filter_upwards [h1, h2] with s h3 h4
  have h : ∀ u, p u ^ 2 • (γ s : E → ℂ) ∈ goodSet G := fun u =>
    htube' u ((h4 u trivial).trans_le (min_le_right _ _))
  refine ⟨h, transportEquiv_congr (homotopic_of_tube _ _ hε htube fun u => ?_).symm⟩
  rw [Metric.mem_ball]
  simp only [comparison, Path.trans_apply]
  split_ifs
  · exact h3 _ trivial
  · exact (h4 _ trivial).trans_le (min_le_left _ _)

theorem loopGroup_le {Γ : Subgroup (Perm (Fiber G (origin G)))} (hΓ : ∀ b, lineGroup G b ≤ Γ) :
    loopGroup (origin G) ≤ Γ := by
  rintro _ ⟨γ, rfl⟩
  let A : Set I := {s | ∀ p h, transportEquiv (comparison γ s p h) ∈ Γ}
  have hA : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    obtain ⟨p, hp⟩ := exists_ray (γ s)
    filter_upwards [eventually_comparison γ s p hp] with s' ⟨h1, h2⟩ q hq
    exact comparison_mem hΓ h1 hq (h2 ▸ hs p hp)
  have hA' : IsOpen Aᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    obtain ⟨p, hp⟩ := exists_ray (γ s)
    filter_upwards [eventually_comparison γ s p hp] with s' ⟨h1, h2⟩ hs'
    exact hs fun q hq => comparison_mem hΓ hp hq (h2 ▸ hs' p h1)
  have h0 : (0 : I) ∈ A := by
    intro p h
    have h1 : comparison γ 0 p h = Path.refl _ := by
      refine Path.ext (funext fun u => ?_)
      rw [comparison, Path.trans_apply]
      split_ifs
      · show γ (0 * _) = origin G
        simp
      · refine Subtype.ext ?_
        show p _ ^ 2 • (γ 0 : E → ℂ) = 0
        rw [γ.source]
        exact smul_zero _
    rw [h1, show transportEquiv (Path.refl (origin G)) = 1 from Equiv.ext transport_refl]
    exact Γ.one_mem
  have h1 : (1 : I) ∈ A := by
    rw [IsClopen.eq_univ ⟨isOpen_compl_iff.mp hA', hA⟩ ⟨0, h0⟩]
    trivial
  obtain ⟨p, hp⟩ := exists_ray (γ 1)
  have h2 : comparison γ 1 p hp = γ.trans (Path.refl _) := by
    refine Path.ext (funext fun u => ?_)
    rw [comparison, Path.trans_apply, Path.trans_apply]
    split_ifs
    · show γ (1 * _) = γ _
      rw [one_mul]
    · refine Subtype.ext ?_
      show p _ ^ 2 • (γ 1 : E → ℂ) = 0
      rw [γ.target]
      exact smul_zero _
  have h3 := h1 p hp
  rw [h2] at h3
  convert h3 using 1
  exact Equiv.ext fun a => by simp only [transportEquiv_apply, transport_trans, transport_refl]

end JacobiMonodromy
