import BetheGeometry.Gaussian.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# The statement of Conjecture 16.1 of arXiv:2611.29381

The curve of admissible solutions is projected to the energy `z`. Away from finitely many energies it is
a covering with `L(G)` sheets, and its monodromy group is the image of the fundamental group in the
permutations of a fibre. The conjecture says that for generic coefficients this is the full symmetric group.
-/

namespace JacobiMonodromy

open BetheGeometry BetheGeometry.Gaussian

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Admissible solutions `(z, v, f)` of the covariance system whose energy is not in `F`. -/
def SpectralCurve (G : Multigraph V E) (D : V → ℂ) (w : E → ℂ) (F : Set ℂ) : Type _ :=
  {p : ℂ × (V → ℂ) × (E → ℂ) // IsAdmissible G D w p.1 p.2.1 p.2.2 ∧ p.1 ∉ F}

noncomputable instance (G : Multigraph V E) (D : V → ℂ) (w : E → ℂ) (F : Set ℂ) :
    TopologicalSpace (SpectralCurve G D w F) := instTopologicalSpaceSubtype

/-- The projection of the spectral curve to the energy. -/
noncomputable def energy (G : Multigraph V E) (D : V → ℂ) (w : E → ℂ) (F : Set ℂ) :
    SpectralCurve G D w F → {z : ℂ // z ∉ F} := fun p => ⟨p.1.1, p.2.2⟩

/-- Away from a finite set of energies the curve is a covering with `L(G)` sheets, and every permutation of
every fibre comes from a loop of energies. -/
def HasFullMonodromy (G : Multigraph V E) (D : V → ℂ) (w : E → ℂ) : Prop :=
  ∃ F : Set ℂ, F.Finite ∧ ∃ h : IsCoveringMap (energy G D w F),
    ∀ z, Nat.card (energy G D w F ⁻¹' {z}) = leaflessCount G ∧
      Function.Surjective (h.monodromyPerm z)

/-- Conjecture 16.1: full symmetric monodromy outside the zero set of a nonzero polynomial in `(w, D)`. -/
def Conjecture161 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : Multigraph V E),
    G.Loopless → G.Connected → ∃ P : MvPolynomial (E ⊕ V) ℂ, P ≠ 0 ∧
      ∀ (D : V → ℂ) (w : E → ℂ), MvPolynomial.eval (Sum.elim w D) P ≠ 0 → HasFullMonodromy G D w

end JacobiMonodromy
