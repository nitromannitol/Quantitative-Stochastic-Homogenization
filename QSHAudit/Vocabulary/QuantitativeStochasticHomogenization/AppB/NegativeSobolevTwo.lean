import Mathlib
import QSHAudit.Vocabulary.PDEFoundation.Ambient.Basic
import QSHAudit.Vocabulary.PDEFoundation.Ambient.Basis
import QSHAudit.Vocabulary.PDEFoundation.Geometry.ConvexDomain
import QSHAudit.Vocabulary.PDEFoundation.Geometry.Domain
import QSHAudit.Vocabulary.PDEFoundation.Measure.NormalizedLp
import QSHAudit.Vocabulary.PDEFoundation.Measure.RestrictedVolume
import QSHAudit.Vocabulary.PDEFoundation.Sobolev.H1.Basic
import QSHAudit.Vocabulary.PDEFoundation.Sobolev.W1p.Basic
import QSHAudit.Vocabulary.PDEFoundation.Sobolev.WeakDerivative
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppC.NegativeSobolevPairing
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.AppB.NegativeSobolevTwo`

The declarations of the module `QuantitativeStochasticHomogenization.AppB.NegativeSobolevTwo` that
the challenge statements use, copied from the library source with their context. This file imports
only Mathlib and other vocabulary files.
-/

open MeasureTheory Filter

open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The normalized `W^{2,p}(U)` norm (B.1) of a test function. -/
def sobolevTwoTestNorm (p : ℝ≥0∞) (U : Set (Vec d)) (ψ : Vec d → ℝ) : ℝ :=
  (volume U).toReal ^ (-(2 : ℝ) / d) * (PDE.eLpMeanNormOn U p ψ).toReal +
    (volume U).toReal ^ (-(1 : ℝ) / d) *
      ∑ i : Fin d, (PDE.eLpMeanNormOn U p (coordinateDerivative i ψ)).toReal +
    ∑ i : Fin d, ∑ j ∈ Finset.Ici i,
      (PDE.eLpMeanNormOn U p (coordinateDerivative j (coordinateDerivative i ψ))).toReal

/-- **The normalized `W^{-2,q}(U)` norm**, Definition B.4 and (0.29), with `q'` the Hölder
conjugate of `q`. -/
def negativeSobolevTwoNorm (q : ℝ≥0∞) (U : Set (Vec d)) (f : Vec d → ℝ) : ℝ≥0∞ :=
  ⨆ ψ : {ψ : Vec d → ℝ // IsSpatialTest U ψ ∧ sobolevTwoTestNorm q.conjExponent U ψ ≤ 1},
    ENNReal.ofReal |⨍ x in U, f x * ψ.1 x ∂volume|

/-- The sum of the normalized `W^{-1,p}(U)` norms of the components of a vector field. -/
def vectorNegativeSobolevOneNorm (p : ℝ) (U : Set (Vec d)) (G : Vec d → Vec d) : ℝ≥0∞ :=
  ∑ i : Fin d, negativeSobolevOneNorm p U (fun x => G x i) 0

end QSH
