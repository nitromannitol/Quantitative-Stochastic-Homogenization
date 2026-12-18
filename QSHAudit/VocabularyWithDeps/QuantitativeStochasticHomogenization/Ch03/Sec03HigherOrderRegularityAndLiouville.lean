import Mathlib
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch03.Sec03HigherOrderRegularityAndLiouville`

The declarations of the module
`QuantitativeStochasticHomogenization.Ch03.Sec03HigherOrderRegularityAndLiouville` that the
challenge statements use, copied from the library source with their context. This file imports
Mathlib, modules of the dependencies CoarseGraining and EllipticRegularityLean, and other files of
this folder.
-/

open MeasureTheory Filter

open scoped Topology

noncomputable section

namespace QSH

/-- **The class `A₁`**, (3.38): whole-space `a`-harmonic functions with subquadratic growth. -/
structure HarmonicA1 {d : ℕ} {Λ : ℝ} (a : CoefficientField d Λ) where
  potential : Vec d → ℝ
  grad : Vec d → Vec d
  weak_gradient : HasWeakGradient Set.univ potential grad
  local_energy : ∀ R : ℝ, 0 < R →
    MemLp potential 2 (volume.restrict (ball 0 R)) ∧
    MemLp (fun x => euclideanNorm (grad x)) 2 (volume.restrict (ball 0 R))
  harmonic : HasWeakDivergence Set.univ (fun x => (a x).mulVec (grad x)) (fun _ => 0)
  growth : Tendsto
    (fun R : ℝ => R ^ (-2 : ℤ) * Real.sqrt (⨍ x in ball 0 R, |potential x| ^ 2))
    atTop (𝓝 0)

end QSH
