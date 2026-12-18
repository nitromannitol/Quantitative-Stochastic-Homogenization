import Mathlib
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec02SubadditiveQuantity
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch04.Opening
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyTests`

The declarations of the module
`QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyTests` that the challenge statements
use, copied from the library source with their context. This file imports only Mathlib and other
vocabulary files.
-/

open MeasureTheory Filter Set

open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- The energy `⨍_U ½ (e + G)·a(e + G)` of a trial gradient `G` in (1.7). -/
def trialEnergy (a : CoefficientField d Λ) (U : Set (Vec d)) (e : Vec d) (G : Vec d → Vec d) :
    ℝ :=
  ⨍ x in U, (1 / 2 : ℝ) * dot (e + G x) ((a x).mulVec (e + G x)) ∂volume

end QSH
