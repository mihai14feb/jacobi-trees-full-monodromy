import JacobiMonodromy.Coupling
import JacobiMonodromy.Swaps

/-!
# The monodromy group of the good couplings

The fibre over a good coupling consists of `L(G)` simple admissible solutions. Over zero coupling they are
labelled by the leafless edge sets.
-/

set_option linter.unusedSectionVars false

namespace JacobiMonodromy

open BetheGeometry BetheGeometry.Gaussian Set Function Topology Equiv
open scoped unitInterval

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Multigraph V E)

/-- Zero coupling. -/
noncomputable def origin : goodSet G := ⟨0, zero_mem_goodSet G⟩

/-- The solutions over a good coupling. -/
def Fiber (c : goodSet G) : Type _ :=
  {a : couplingMap G ⁻¹' goodSet G // a ∈ (goodSet G).restrictPreimage (couplingMap G) ⁻¹' {c}}

variable {G}

/-- The edge variables of a point of the fibre. -/
def Fiber.sol {c : goodSet G} (a : Fiber G c) : E → ℂ := a.1.1.1

theorem Fiber.sol_mem {c : goodSet G} (a : Fiber G c) : a.sol ∈ simpleSet G := a.1.1.2

theorem Fiber.coupling_sol {c : goodSet G} (a : Fiber G c) : coupling G a.sol = c :=
  congrArg Subtype.val a.2

theorem Fiber.ext_sol {c : goodSet G} {a b : Fiber G c} (h : a.sol = b.sol) : a = b :=
  Subtype.ext (Subtype.ext (Subtype.ext h))

/-- A point of the fibre from its edge variables. -/
def Fiber.of {c : goodSet G} (f : E → ℂ) (hf : f ∈ simpleSet G) (hc : coupling G f = c) : Fiber G c :=
  ⟨⟨⟨f, hf⟩, show coupling G f ∈ goodSet G from hc ▸ c.2⟩, Subtype.ext hc⟩

@[simp] theorem Fiber.sol_of {c : goodSet G} (f : E → ℂ) (hf : f ∈ simpleSet G)
    (hc : coupling G f = c) : (Fiber.of f hf hc).sol = f := rfl

theorem Fiber.encard_eq (c : goodSet G) : ENat.card (Fiber G c) = leaflessCount G := by
  have h1 : Set.range (Fiber.sol : Fiber G c → E → ℂ) = {f | f ∈ simpleSet G ∧ coupling G f = c} := by
    ext f
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.sol_mem, a.coupling_sol⟩
    · rintro ⟨hf, hc⟩
      exact ⟨Fiber.of f hf hc, rfl⟩
  have h2 : Injective (Fiber.sol : Fiber G c → E → ℂ) := fun _ _ => Fiber.ext_sol
  rw [← encard_fiber_of_mem_goodSet G c.2, encard_fiber_eq, ← h1, ← Set.image_univ, h2.encard_image,
    Set.encard_univ]

instance (c : goodSet G) : Finite (Fiber G c) := by
  rw [← ENat.card_lt_top, Fiber.encard_eq]
  exact ENat.natCast_lt_top _

noncomputable instance (c : goodSet G) : DecidableEq (Fiber G c) := Classical.decEq _

theorem Fiber.card_eq (c : goodSet G) : Nat.card (Fiber G c) = leaflessCount G := by
  rw [Nat.card, Cardinal.toNat]
  exact (congrArg ENat.toNat (Fiber.encard_eq c)).trans (ENat.toNat_natCast _)

/-- The transport of solutions along a path of good couplings. -/
noncomputable def transport {c d : goodSet G} (γ : Path c d) : Fiber G c → Fiber G d :=
  (isCoveringMap_coupling G).monodromy (.mk γ)

/-- A continuous family of solutions over a path computes the transport. -/
theorem transport_eq {c d : goodSet G} {γ : Path c d} {a : Fiber G c} {b : Fiber G d} (φ : I → E → ℂ)
    (hφ : Continuous φ) (hs : ∀ s, φ s ∈ simpleSet G) (hc : ∀ s, coupling G (φ s) = γ s)
    (h0 : φ 0 = a.sol) (h1 : φ 1 = b.sol) : transport γ a = b := by
  let Γ : C(I, couplingMap G ⁻¹' goodSet G) :=
    ⟨fun s => ⟨⟨φ s, hs s⟩, show coupling G (φ s) ∈ goodSet G from (hc s).symm ▸ (γ s).2⟩,
      (hφ.subtype_mk _).subtype_mk _⟩
  have h2 := (isCoveringMap_coupling G).monodromy_eq_apply_one (γ := γ) (e := a) (Γ := Γ)
    (funext fun s => Subtype.ext (hc s)) (Subtype.ext (Subtype.ext h0))
  exact Subtype.ext (h2.trans (Subtype.ext (Subtype.ext h1)))

/-- Every solution moves continuously along a path. -/
theorem exists_family {c d : goodSet G} (γ : Path c d) (a : Fiber G c) :
    ∃ φ : I → E → ℂ, Continuous φ ∧ (∀ s, φ s ∈ simpleSet G) ∧ (∀ s, coupling G (φ s) = γ s) ∧
      φ 0 = a.sol ∧ φ 1 = (transport γ a).sol := by
  have h0 : γ 0 = (goodSet G).restrictPreimage (couplingMap G) a.1 := γ.source.trans a.2.symm
  let Γ := (isCoveringMap_coupling G).liftPath γ a.1 h0
  have h1 : (goodSet G).restrictPreimage (couplingMap G) ∘ Γ = γ :=
    (isCoveringMap_coupling G).liftPath_lifts _ _ _
  refine ⟨fun s => (Γ s).1.1, continuous_subtype_val.comp (continuous_subtype_val.comp Γ.continuous),
    fun s => (Γ s).1.2, fun s => congrArg Subtype.val (congrFun h1 s), ?_, ?_⟩
  · exact congrArg (fun x => x.1.1) ((isCoveringMap_coupling G).liftPath_zero _ _ _)
  · exact congrArg (fun x : couplingMap G ⁻¹' goodSet G => x.1.1)
      ((isCoveringMap_coupling G).coe_monodromy_mk ..).symm

theorem transport_trans {c d e : goodSet G} (γ : Path c d) (γ' : Path d e) (a : Fiber G c) :
    transport (γ.trans γ') a = transport γ' (transport γ a) :=
  (isCoveringMap_coupling G).monodromy_trans_apply (.mk γ) (.mk γ') a

theorem transport_refl {c : goodSet G} (a : Fiber G c) : transport (Path.refl c) a = a :=
  congrFun ((isCoveringMap_coupling G).monodromy_refl) a

theorem transport_symm_transport {c d : goodSet G} (γ : Path c d) (a : Fiber G c) :
    transport γ.symm (transport γ a) = a := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := exists_family γ a
  exact transport_eq (fun s => φ (unitInterval.symm s)) (h1.comp unitInterval.continuous_symm)
    (fun s => h2 _) (fun s => h3 _) (by simpa using h5) (by simpa using h4)

/-- The transport as a bijection of fibres. -/
noncomputable def transportEquiv {c d : goodSet G} (γ : Path c d) : Fiber G c ≃ Fiber G d where
  toFun := transport γ
  invFun := transport γ.symm
  left_inv := transport_symm_transport γ
  right_inv a := by simpa using transport_symm_transport γ.symm a

@[simp] theorem transportEquiv_apply {c d : goodSet G} (γ : Path c d) (a : Fiber G c) :
    transportEquiv γ a = transport γ a := rfl

/-- The permutations of the fibre over `c` that come from loops of good couplings. -/
noncomputable def loopGroup (c : goodSet G) : Subgroup (Perm (Fiber G c)) where
  carrier := range fun γ : Path c c => transportEquiv γ
  one_mem' := ⟨Path.refl c, Equiv.ext transport_refl⟩
  mul_mem' := by
    rintro _ _ ⟨γ, rfl⟩ ⟨γ', rfl⟩
    exact ⟨γ'.trans γ, Equiv.ext fun a => transport_trans _ _ a⟩
  inv_mem' := by
    rintro _ ⟨γ, rfl⟩
    exact ⟨γ.symm, Equiv.ext fun a => rfl⟩

theorem transportEquiv_mem {c : goodSet G} (γ : Path c c) : transportEquiv γ ∈ loopGroup c := ⟨γ, rfl⟩

/-- Conjugation by a path carries one loop group into the other. -/
theorem conj_mem_loopGroup {c d : goodSet G} (γ : Path c d) {g : Perm (Fiber G c)}
    (hg : g ∈ loopGroup c) : ((transportEquiv γ).symm.trans g).trans (transportEquiv γ) ∈ loopGroup d := by
  obtain ⟨δ, rfl⟩ := hg
  refine ⟨(γ.symm.trans δ).trans γ, Equiv.ext fun a => ?_⟩
  simp only [transportEquiv_apply, transport_trans, Equiv.trans_apply]
  rfl

theorem loopGroup_eq_top_of_path {c d : goodSet G} (γ : Path c d) (h : loopGroup c = ⊤) :
    loopGroup d = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have h1 : ((transportEquiv γ).trans g).trans (transportEquiv γ).symm ∈ loopGroup c := h ▸ Subgroup.mem_top _
  have h2 := conj_mem_loopGroup γ h1
  convert h2 using 1
  ext a
  simp

theorem exists_isSwap_of_path {c d : goodSet G} (γ : Path c d) (h : ∃ g ∈ loopGroup c, g.IsSwap) :
    ∃ g ∈ loopGroup d, g.IsSwap := by
  obtain ⟨g, hg, a, b, hab, rfl⟩ := h
  refine ⟨_, conj_mem_loopGroup γ hg, transportEquiv γ a, transportEquiv γ b,
    (transportEquiv γ).injective.ne hab, ?_⟩
  exact Equiv.symm_trans_swap_trans a b (transportEquiv γ)

variable (G)

/-- The solution over zero coupling with label `S`. -/
noncomputable def label (S : {S : Finset E // Leafless G S}) : Fiber G (origin G) :=
  Fiber.of (zeroF S.1) (zeroF_mem_simpleSet G S.2).1 (zeroF_mem_simpleSet G S.2).2

theorem label_bijective : Bijective (label G) := by
  have h1 : Injective (label G) := fun S T h =>
    Subtype.ext (zeroF_injective (K := ℂ) (congrArg Fiber.sol h))
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨h1, ?_⟩
  rw [Fiber.card_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

end JacobiMonodromy
