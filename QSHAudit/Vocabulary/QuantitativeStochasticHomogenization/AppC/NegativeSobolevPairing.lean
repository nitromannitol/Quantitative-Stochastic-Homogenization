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
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.AppC.NegativeSobolevPairing`

The declarations of the module `QuantitativeStochasticHomogenization.AppC.NegativeSobolevPairing`
that the challenge statements use, copied from the library source with their context. This file
imports only Mathlib and other vocabulary files.
-/

open MeasureTheory Filter

open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The normalized `W^{1,q}(U)` norm `|U|^{-1/d} ‖ψ‖_{L̲^q(U)} + ∑_i ‖∂_i ψ‖_{L̲^q(U)}` of (B.1). -/
def sobolevOneTestNorm (q : ℝ≥0∞) (U : Set (Vec d)) (ψ : Vec d → ℝ) : ℝ :=
  (volume U).toReal ^ (-(1 : ℝ) / d) * (PDE.eLpMeanNormOn U q ψ).toReal +
    ∑ i : Fin d, (PDE.eLpMeanNormOn U q (coordinateDerivative i ψ)).toReal

/-- The normalized pairing `⨍_U h ψ = ⨍_U (f ψ - F · ∇ψ)` of `h = f + ∇·F` with a test `ψ`. -/
def distributionPairing (U : Set (Vec d)) (f : Vec d → ℝ) (F : Vec d → Vec d)
    (ψ : Vec d → ℝ) : ℝ :=
  ⨍ x in U, (f x * ψ x - dot (F x) (gradient ψ x)) ∂volume

/-- The normalized `W^{-1,p}(U)` norm of `h = f + ∇·F`, Definition B.4 and (0.29):
the supremum of `|⨍_U h ψ|` over `ψ ∈ C_c^∞(U)` with `‖ψ‖_{W̲^{1,p/(p-1)}(U)} ≤ 1`. For `p = 2`
this is the normalized `H^{-1}(U)` norm. -/
def negativeSobolevOneNorm (p : ℝ) (U : Set (Vec d)) (f : Vec d → ℝ) (F : Vec d → Vec d) :
    ℝ≥0∞ :=
  ⨆ ψ : {ψ : Vec d → ℝ // IsSpatialTest U ψ ∧
      sobolevOneTestNorm (ENNReal.ofReal (p / (p - 1))) U ψ ≤ 1},
    ENNReal.ofReal |distributionPairing U f F ψ.1|

end QSH
