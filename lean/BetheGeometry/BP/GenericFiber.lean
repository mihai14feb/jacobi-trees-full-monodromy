import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Polynomial solutions and simplicity over specialized coefficient fields

Fix a square polynomial system f:ι→R[X_ι] and denominator D over a
commutative ring R. For θ:R→κ into a field, `SystemSolutions f D θ`
means zeros of the specialized system with D≠0, and `IsSimpleAt`
means a nonzero Jacobian determinant.
The proved `generic_fiber_constancy` in `BP/GenericFiberProof.lean` says:
if an embedding θ₀ into a characteristic-zero algebraically closed field
has finitely many solutions, exactly Q, all simple, then some nonzero g∈R
ensures exactly Q simple roots over every algebraically closed specialization
θ with θ(g)≠0.
-/

namespace BetheGeometry.BP

open MvPolynomial

universe u v w x

/-- Solutions of f over κ after coefficient specialization by θ, with denominator D nonzero. -/
abbrev SystemSolutions {R : Type u} [CommRing R] {ι : Type v} (f : ι → MvPolynomial ι R)
    (D : MvPolynomial ι R) {κ : Type w} [CommRing κ] (θ : R →+* κ) : Type (max v w) :=
  {y : ι → κ // (∀ i, eval y (map θ (f i)) = 0) ∧ eval y (map θ D) ≠ 0}

/-- Simplicity at y: the Jacobian determinant is nonzero. -/
def IsSimpleAt {R : Type u} [CommRing R] {ι : Type v} [Fintype ι] [DecidableEq ι]
    (f : ι → MvPolynomial ι R) {κ : Type w} [CommRing κ] (θ : R →+* κ) (y : ι → κ) : Prop :=
  (Matrix.of fun i j => eval y (pderiv j (map θ (f i)))).det ≠ 0

end BetheGeometry.BP
