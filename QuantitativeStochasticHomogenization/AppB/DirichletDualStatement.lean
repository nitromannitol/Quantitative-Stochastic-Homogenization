import QuantitativeStochasticHomogenization.AppB.SobolevSpaces

/-!
# Zero-boundary Dirichlet estimates with vector data

The weak equation for the Laplacian tests the gradient against a smooth,
compactly supported test function. The same estimate and uniqueness
interface applies for the conjugate exponents in Proposition B.16.
-/

open MeasureTheory
open scoped ENNReal

namespace QSH.Dirichlet

/-- Solvability, the uniform Sobolev estimate, and uniqueness for the
zero-boundary Dirichlet problem with vector data in `L^p(U)`. -/
def VectorEstimate {d : ℕ} (U : Set (Vec d)) (p : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ F : Vec d → Vec d, MemLp F (ENNReal.ofReal p) (volume.restrict U) →
    ∃ (u : Vec d → ℝ) (g : Vec d → Vec d),
      IsW01p U (ENNReal.ofReal p) u g ∧
      (∀ φ : PDE.WeakTestFunction U,
        (∫ x in U, dot (g x) (gradient φ.toFun x)) =
          ∫ x in U, dot (F x) (gradient φ.toFun x)) ∧
      w1pNorm U (ENNReal.ofReal p) u g ≤
        ENNReal.ofReal C * eLpNorm (fun x => euclideanNorm (F x))
          (ENNReal.ofReal p) (volume.restrict U) ∧
      ∀ (v : Vec d → ℝ) (G : Vec d → Vec d),
        IsW01p U (ENNReal.ofReal p) v G →
        (∀ φ : PDE.WeakTestFunction U,
          (∫ x in U, dot (G x) (gradient φ.toFun x)) =
            ∫ x in U, dot (F x) (gradient φ.toFun x)) →
        (v =ᵐ[volume.restrict U] u) ∧ (G =ᵐ[volume.restrict U] g)

end QSH.Dirichlet
