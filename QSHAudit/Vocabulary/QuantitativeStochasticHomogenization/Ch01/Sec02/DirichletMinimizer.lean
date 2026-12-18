import Mathlib
import QSHAudit.Vocabulary.Homogenization.Ambient.Basic
import QSHAudit.Vocabulary.Homogenization.Ambient.BlockMatrix
import QSHAudit.Vocabulary.Homogenization.Geometry.ConvexDomain
import QSHAudit.Vocabulary.Homogenization.Geometry.Domain
import QSHAudit.Vocabulary.Homogenization.Probability.RandomField
import QSHAudit.Vocabulary.Homogenization.Sobolev.H1.Definitions
import QSHAudit.Vocabulary.Homogenization.Sobolev.L2Ambient
import QSHAudit.Vocabulary.Homogenization.Sobolev.WeakDerivatives
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyTests
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec02SubadditiveQuantity
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch04.Opening
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletMinimizer`

The declarations of the module `QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletMinimizer`
that the challenge statements use, copied from the library source with their context. This file
imports only Mathlib and other vocabulary files.
-/

open MeasureTheory Filter Set

open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- `(u, g)` is a minimizer of (1.7): `u ∈ H¹₀(U)` has weak gradient `g` and
`⨍_U ½ (p + g)·a(p + g) = μ(U, p)`. The minimizer of (1.8) is `v(·, U, p) = ℓ_p + u`. -/
def IsDirichletMinimizer (a : CoefficientField d Λ) (U : Set (Vec d)) (e : Vec d)
    (u : Vec d → ℝ) (g : Vec d → Vec d) : Prop :=
  H01 U u g ∧ trialEnergy a U e g = dirichletEnergy a U e

end QSH
