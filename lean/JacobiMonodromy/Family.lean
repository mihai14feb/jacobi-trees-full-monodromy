import Mathlib.Topology.Homotopy.Path
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

/-!
# Families of punctured lines

A family assigns to a parameter `b` and a number `t` a point `c (b, t)` of an open set `U` of a normed space,
with `c (b, 0) = u₀`. A loop of the line of `b₀` at `0` gives a homotopy class of loops of `U` at `u₀`.
This class also comes from the line of every `b` close to `b₀`.
-/

set_option linter.unusedSectionVars false

namespace JacobiMonodromy

open Filter Topology Set
open scoped unitInterval

section Close

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set F}

/-- A path in an open set has a uniform tube inside the set. -/
theorem exists_tube (hU : IsOpen U) {x y : U} (γ : Path x y) :
    ∃ ε > 0, ∀ s, Metric.ball (γ s : F) ε ⊆ U := by
  have hK : IsCompact (range fun s => (γ s : F)) :=
    isCompact_range (continuous_subtype_val.comp γ.continuous)
  obtain ⟨ε, hε, h⟩ := hK.exists_thickening_subset_open hU (by rintro _ ⟨s, rfl⟩; exact (γ s).2)
  exact ⟨ε, hε, fun s => (Metric.ball_subset_thickening (mem_range_self s) ε).trans h⟩

/-- Two paths with the same ends are homotopic if one runs in a tube of the other. -/
theorem homotopic_of_tube {x y : U} (γ γ' : Path x y) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ s, Metric.ball (γ s : F) ε ⊆ U) (h' : ∀ s, (γ' s : F) ∈ Metric.ball (γ s : F) ε) :
    γ.Homotopic γ' := by
  have hmem (p : I × I) : AffineMap.lineMap (γ p.2 : F) (γ' p.2 : F) (p.1 : ℝ) ∈ U :=
    h p.2 ((convex_ball _ _).lineMap_mem (Metric.mem_ball_self hε) (h' p.2) p.1.2)
  have hc : Continuous fun p : I × I => AffineMap.lineMap (γ p.2 : F) (γ' p.2 : F) (p.1 : ℝ) := by
    simp only [AffineMap.lineMap_apply_module]
    have h1 : Continuous fun p : I × I => (γ p.2 : F) :=
      continuous_subtype_val.comp (γ.continuous.comp continuous_snd)
    have h2 : Continuous fun p : I × I => (γ' p.2 : F) :=
      continuous_subtype_val.comp (γ'.continuous.comp continuous_snd)
    have h3 : Continuous fun p : I × I => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub h3).smul h1).add (h3.smul h2)
  refine ⟨⟨⟨⟨fun p => ⟨_, hmem p⟩, hc.subtype_mk hmem⟩, fun s => ?_, fun s => ?_⟩, fun t s hs => ?_⟩⟩
  · exact Subtype.ext (by simp)
  · exact Subtype.ext (by simp)
  · rcases hs with rfl | hs
    · exact Subtype.ext (by simp)
    · rw [mem_singleton_iff] at hs
      subst hs
      exact Subtype.ext (by simp)

end Close

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A family of punctured lines in the open set `U`, all through `u₀` at `t = 0`. -/
structure LineFamily (B : Type*) [TopologicalSpace B] (U : Set F) (u₀ : F) where
  /-- The points of the lines that lie in `U`. -/
  dom : Set (B × ℂ)
  /-- The map to `U`. -/
  c : B × ℂ → F
  isOpen_dom : IsOpen dom
  continuousOn : ContinuousOn c dom
  mem : ∀ p ∈ dom, c p ∈ U
  zero_mem : ∀ b, (b, 0) ∈ dom
  c_zero : ∀ b, c (b, 0) = u₀

namespace LineFamily

variable {U : Set F} {u₀ : F} (L : LineFamily B U u₀)

include L in
theorem base_mem [Nonempty B] : u₀ ∈ U := by
  obtain ⟨b⟩ := ‹Nonempty B›
  exact L.c_zero b ▸ L.mem _ (L.zero_mem b)

/-- The path of `U` given by a path of a line. -/
def push (b : B) {t₀ t₁ : ℂ} (γ : Path t₀ t₁) (h : ∀ s, (b, γ s) ∈ L.dom) {x y : U}
    (hx : L.c (b, t₀) = x) (hy : L.c (b, t₁) = y) : Path x y where
  toFun s := ⟨L.c (b, γ s), L.mem _ (h s)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact L.continuousOn.comp_continuous (by fun_prop) h
  source' := Subtype.ext (by simpa using hx)
  target' := Subtype.ext (by simpa using hy)

/-- Homotopy classes of loops of `U` at the base point that come from the line of `b`. -/
def loops (b : B) (hu : u₀ ∈ U) :
    Set (Path.Homotopic.Quotient (⟨u₀, hu⟩ : U) ⟨u₀, hu⟩) :=
  {q | ∃ (γ : Path (0 : ℂ) 0) (h : ∀ s, (b, γ s) ∈ L.dom),
    q = .mk (L.push b γ h (L.c_zero b) (L.c_zero b))}

/-- Every loop class of the line of `b₀` also comes from the lines of all `b` near `b₀`. -/
theorem eventually_mem_loops (hU : IsOpen U) (hu : u₀ ∈ U) (b₀ : B)
    {q : Path.Homotopic.Quotient (⟨u₀, hu⟩ : U) ⟨u₀, hu⟩} (hq : q ∈ L.loops b₀ hu) :
    ∀ᶠ b in 𝓝 b₀, q ∈ L.loops b hu := by
  obtain ⟨γ, h, rfl⟩ := hq
  obtain ⟨ε, hε, htube⟩ := exists_tube hU
    (L.push b₀ γ h (L.c_zero b₀) (L.c_zero b₀) : Path (⟨u₀, hu⟩ : U) ⟨u₀, hu⟩)
  have hev : ∀ᶠ b in 𝓝 b₀, ∀ s ∈ (univ : Set I),
      (b, γ s) ∈ L.dom ∧ L.c (b, γ s) ∈ Metric.ball (L.c (b₀, γ s)) ε := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun s _ => ?_
    have hg : Continuous fun p : B × I => (p.1, γ p.2) := by fun_prop
    have h1 : ∀ᶠ p : B × I in 𝓝 (b₀, s), (p.1, γ p.2) ∈ L.dom :=
      hg.continuousAt.eventually_mem (L.isOpen_dom.mem_nhds (h s))
    have h2 : ContinuousAt (fun p : B × I => L.c (p.1, γ p.2)) (b₀, s) :=
      ContinuousAt.comp (f := fun p : B × I => (p.1, γ p.2))
        (L.continuousOn.continuousAt (L.isOpen_dom.mem_nhds (h s))) hg.continuousAt
    have h3 : Continuous fun p : B × I => L.c (b₀, γ p.2) :=
      L.continuousOn.comp_continuous (by fun_prop) fun p => h p.2
    have h4 : ∀ᶠ p : B × I in 𝓝 (b₀, s), dist (L.c (p.1, γ p.2)) (L.c (b₀, γ p.2)) < ε :=
      (h2.dist h3.continuousAt).eventually_lt continuousAt_const (by simpa using hε)
    exact h1.and h4
  filter_upwards [hev] with b hb
  refine ⟨γ, fun s => (hb s trivial).1, ?_⟩
  exact Path.Homotopic.Quotient.eq.mpr (homotopic_of_tube _ _ hε htube fun s => (hb s trivial).2)

end LineFamily

end JacobiMonodromy
