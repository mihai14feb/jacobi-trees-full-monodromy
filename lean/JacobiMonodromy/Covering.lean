import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Tools for coverings and their monodromy

The first two theorems are adapted from `BetheGeometry/Gaussian/SpectralCovering.lean` of
github.com/ywatanabex/gaussian-bp-jacobi-lean, Copyright (c) 2026 Yusuke Watanabe, MIT License.
-/

namespace JacobiMonodromy

open Set Function Topology
open scoped unitInterval

section Constant

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] {f : X → Y}

/-- A local homeomorphism whose fibres have the same finite number of points is closed. -/
theorem isClosedMap_of_finite_constant_fibers (h : IsLocalHomeomorph f) (n : ℕ) (hn : 0 < n)
    (hcard : ∀ y : Y, Nat.card (f ⁻¹' {y}) = n) : IsClosedMap f := by
  classical
  have hfin (y : Y) : (f ⁻¹' {y}).Finite :=
    Nat.finite_of_card_ne_zero ((hcard y).trans_ne hn.ne')
  intro C hC
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  let T := f ⁻¹' {y}
  have hT : T.Finite := hfin y
  let _ : Finite T := hT
  obtain ⟨V, hV, hdis⟩ := hT.t2_separation
  choose U hU using fun p : T => h p.1
  let N (p : T) := (U p).source ∩ V p ∩ Cᶜ
  have hN (p : T) : IsOpen (N p) :=
    ((U p).open_source.inter (hV p).2).inter hC.isOpen_compl
  have hpN (p : T) : p.1 ∈ N p :=
    ⟨⟨(hU p).1, (hV p).1⟩, fun hp => hy ⟨p.1, hp, p.2⟩⟩
  have hNsource (p : T) : N p ⊆ (U p).source := fun _ hp => hp.1.1
  let W := ⋂ p : T, f '' N p
  have hW : IsOpen W := isOpen_iInter_of_finite fun p => by
    rw [(hU p).2]
    exact (U p).isOpen_image_of_subset_source (hN p) (hNsource p)
  have hyW : y ∈ W := mem_iInter.mpr fun p => ⟨p.1, hpN p, p.2⟩
  refine Filter.mem_of_superset (hW.mem_nhds hyW) fun a ha haC => ?_
  choose inv hinvN hinv using fun p => mem_iInter.mp ha p
  let i (p : T) : f ⁻¹' {a} := ⟨inv p, hinv p⟩
  have hi : Injective i := by
    intro p q hpq
    by_contra hne
    have he : inv p = inv q := congrArg Subtype.val hpq
    exact Set.disjoint_left.mp (hdis p.2 q.2 (show p.1 ≠ q.1 from fun h => hne (Subtype.ext h)))
      (hinvN p).1.2 (he.symm ▸ (hinvN q).1.2)
  let _ : Finite (f ⁻¹' {a}) := hfin a
  have his : Surjective i := ((Nat.bijective_iff_injective_and_card i).mpr
    ⟨hi, (hcard y).trans (hcard a).symm⟩).2
  obtain ⟨q, hq, hea⟩ := haC
  obtain ⟨p, hp⟩ := his ⟨q, hea⟩
  have hh : inv p = q := congrArg Subtype.val hp
  exact (hinvN p).2 (hh.symm ▸ hq)

/-- A local homeomorphism whose fibres have the same finite number of points is a covering. -/
theorem isCoveringMap_of_finite_constant_fibers (h : IsLocalHomeomorph f) (n : ℕ) (hn : 0 < n)
    (hcard : ∀ y : Y, Nat.card (f ⁻¹' {y}) = n) : IsCoveringMap f :=
  isCoveringMap_iff_isCoveringMapOn_univ.mpr
    ((isClosedMap_of_finite_constant_fibers h n hn hcard).isCoveringMapOn_of_isLocalHomeomorphOn
      (fun a _ => Nat.finite_of_card_ne_zero ((hcard a).trans_ne hn.ne')) h.isLocalHomeomorphOn)

/-- For a local homeomorphism, having at least `n` points in the fibre is an open condition. -/
theorem isOpen_le_encard_fiber (h : IsLocalHomeomorph f) (n : ℕ) :
    IsOpen {y | (n : ℕ∞) ≤ (f ⁻¹' {y}).encard} := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨T, hTs, hTn⟩ := Set.exists_subset_encard_eq hy
  have hT : T.Finite := Set.finite_of_encard_eq_coe hTn
  let _ : Finite T := hT
  obtain ⟨V, hV, hdis⟩ := hT.t2_separation
  choose U hU using fun p : T => h p.1
  let N (p : T) := (U p).source ∩ V p
  have hN (p : T) : IsOpen (N p) := (U p).open_source.inter (hV p).2
  let W := ⋂ p : T, f '' N p
  have hW : IsOpen W := isOpen_iInter_of_finite fun p => by
    rw [(hU p).2]
    exact (U p).isOpen_image_of_subset_source (hN p) fun _ hp => hp.1
  have hyW : y ∈ W := mem_iInter.mpr fun p => ⟨p.1, ⟨(hU p).1, (hV p).1⟩, hTs p.2⟩
  refine Filter.mem_of_superset (hW.mem_nhds hyW) fun a ha => ?_
  choose inv hinvN hinv using fun p => mem_iInter.mp ha p
  have hi : Injective inv := by
    intro p q hpq
    by_contra hne
    exact Set.disjoint_left.mp (hdis p.2 q.2 (show p.1 ≠ q.1 from fun h => hne (Subtype.ext h)))
      (hinvN p).2 (hpq.symm ▸ (hinvN q).2)
  have hsub : range inv ⊆ f ⁻¹' {a} := by
    rintro _ ⟨p, rfl⟩
    exact hinv p
  calc (n : ℕ∞) = T.encard := hTn.symm
    _ = (range inv).encard := by rw [← Set.image_univ, hi.encard_image, Set.encard_univ, ENat.card_coe_set_eq]
    _ ≤ _ := Set.encard_le_encard hsub

/-- A bound for the number of points in the fibres over a dense set holds for all fibres. -/
theorem encard_fiber_le_of_dense (h : IsLocalHomeomorph f) (n : ℕ) {D : Set Y} (hD : Dense D)
    (hle : ∀ y ∈ D, (f ⁻¹' {y}).encard ≤ n) (y : Y) : (f ⁻¹' {y}).encard ≤ n := by
  by_contra hlt
  have hy : ((n + 1 : ℕ) : ℕ∞) ≤ (f ⁻¹' {y}).encard := by
    push_cast
    exact Order.add_one_le_of_lt (not_le.mp hlt)
  obtain ⟨z, hz, hzD⟩ := hD.inter_open_nonempty _ (isOpen_le_encard_fiber h (n + 1)) ⟨y, hy⟩
  have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := le_trans hz (hle z hzD)
  have h2 : n + 1 ≤ n := by exact_mod_cast h1
  omega

theorem isLocalHomeomorph_restrictPreimage (h : IsLocalHomeomorph f) {s : Set Y} (hs : IsOpen s) :
    IsLocalHomeomorph (s.restrictPreimage f) := by
  have h1 : IsLocalHomeomorph ((Subtype.val : s → Y) ∘ s.restrictPreimage f) :=
    h.comp (hs.preimage h.continuous).isOpenEmbedding_subtypeVal.isLocalHomeomorph
  exact h1.of_comp hs.isOpenEmbedding_subtypeVal.isLocalHomeomorph h.continuous.restrictPreimage

/-- A local homeomorphism is a covering over an open set where all fibres have `n` points. -/
theorem isCoveringMap_restrictPreimage_of_encard (h : IsLocalHomeomorph f) {s : Set Y}
    (hs : IsOpen s) {n : ℕ} (hn : 0 < n) (hcard : ∀ y ∈ s, (f ⁻¹' {y}).encard = n) :
    IsCoveringMap (s.restrictPreimage f) := by
  refine isCoveringMap_of_finite_constant_fibers (isLocalHomeomorph_restrictPreimage h hs) n hn ?_
  rintro ⟨y, hy⟩
  have h1 : Subtype.val '' (s.restrictPreimage f ⁻¹' {⟨y, hy⟩}) = f ⁻¹' {y} := by
    ext x
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact congrArg Subtype.val hx
    · intro hx
      exact ⟨⟨x, show f x ∈ s from hx ▸ hy⟩, Subtype.ext hx, rfl⟩
  have h2 : (s.restrictPreimage f ⁻¹' {⟨y, hy⟩}).encard = n := by
    rw [← Subtype.val_injective.encard_image, h1, hcard y hy]
  change Set.ncard _ = n
  rw [Set.ncard_def, h2, ENat.toNat_natCast]

end Constant

variable {E X E' X' : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace E']
  [TopologicalSpace X'] {p : E → X} {q : E' → X'}

/-- Monodromy commutes with maps of coverings. -/
theorem monodromy_comm (hp : IsCoveringMap p) (hq : IsCoveringMap q) (φ : C(E, E')) (ψ : C(X, X'))
    (h : ∀ e, q (φ e) = ψ (p e)) {x y : X} (γ : Path x y) (e : p ⁻¹' {x})
    (e' : q ⁻¹' {ψ x}) (he : (e' : E') = φ e) :
    (hq.monodromy (.mk (γ.map ψ.continuous)) e' : E') = φ (hp.monodromy (.mk γ) e) := by
  have h0 : γ 0 = p e := γ.source.trans e.2.symm
  have h1 : p ∘ hp.liftPath γ e h0 = γ := hp.liftPath_lifts _ _ _
  have h2 : hp.liftPath γ e h0 0 = e := hp.liftPath_zero _ _ _
  rw [hp.coe_monodromy_mk]
  refine hq.monodromy_eq_apply_one (Γ := φ.comp (hp.liftPath γ e h0)) ?_ ?_
  · funext t
    exact (h _).trans (congrArg ψ (congrFun h1 t))
  · rw [he]
    exact congrArg φ h2

/-- If the total space is path connected, every two points of a fibre are joined by a loop of the base. -/
theorem exists_loop_monodromy_eq [PathConnectedSpace E] (hp : IsCoveringMap p) {x : X}
    (a b : p ⁻¹' {x}) : ∃ γ : Path x x, hp.monodromy (.mk γ) a = b := by
  let Γ : Path (a : E) (b : E) := PathConnectedSpace.somePath _ _
  refine ⟨(Γ.map hp.continuous).cast a.2.symm b.2.symm, Subtype.ext ?_⟩
  rw [hp.monodromy_eq_apply_one (Γ := Γ.toContinuousMap) rfl Γ.source]
  exact Γ.target

end JacobiMonodromy
