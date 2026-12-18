import Mathlib
import QSHAudit.Vocabulary.Homogenization.Ambient.Basic
import QSHAudit.Vocabulary.Homogenization.Ambient.BlockMatrix
import QSHAudit.Vocabulary.Homogenization.Geometry.ConvexDomain
import QSHAudit.Vocabulary.Homogenization.Geometry.Domain
import QSHAudit.Vocabulary.Homogenization.Sobolev.H1.Definitions
import QSHAudit.Vocabulary.Homogenization.Sobolev.L2Ambient
import QSHAudit.Vocabulary.Homogenization.Sobolev.WeakDerivatives
import QSHAudit.Vocabulary.PDEFoundation.Ambient.Basic
import QSHAudit.Vocabulary.PDEFoundation.Ambient.Basis
import QSHAudit.Vocabulary.PDEFoundation.Geometry.ConvexDomain
import QSHAudit.Vocabulary.PDEFoundation.Geometry.Domain
import QSHAudit.Vocabulary.PDEFoundation.Measure.NormalizedLp
import QSHAudit.Vocabulary.PDEFoundation.Measure.RestrictedVolume
import QSHAudit.Vocabulary.PDEFoundation.Sobolev.H1.Basic
import QSHAudit.Vocabulary.PDEFoundation.Sobolev.W1p.Basic
import QSHAudit.Vocabulary.PDEFoundation.Sobolev.WeakDerivative
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppA.OsNotation
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec02SubadditiveQuantity
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec04.FrobeniusNorm
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec04.HeatKernelConvolution
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec04FirstOrderCorrectors
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch04.Opening
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximation`

The declarations of the module
`QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximation` that the challenge
statements use, copied from the library source with their context. This file imports only Mathlib
and other vocabulary files.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `h` belongs to `H¹(U)` and is weakly `B`-harmonic in `U`. -/
def IsL2HarmonicOn (B : Mat d) (U : Set (Vec d)) (h : Vec d → ℝ) : Prop :=
  MemLp h 2 (volume.restrict U) ∧ ∃ gh : Vec d → Vec d,
    (∀ i, MemLp (fun x => gh x i) 2 (volume.restrict U)) ∧ HasWeakGradient U h gh ∧
    HasWeakDivergence U (fun x => B.mulVec (gh x)) (fun _ => 0)

end QSH
