import Mathlib
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec02SubadditiveQuantity
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec04FirstOrderCorrectors
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch03.Sec04.StationaryFields`

The declarations of the module `QuantitativeStochasticHomogenization.Ch03.Sec04.StationaryFields`
that the challenge statements use, copied from the library source with their context. This file
imports only Mathlib and other vocabulary files.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- **Definition 3.14 (Stationary random field)**: for a measurable space `S`, an `S`-valued
`ℤ^d`-stationary random field is a jointly measurable map `F`, written `F a x` for `F(x, a)`,
such that, for every `z ∈ ℤ^d`, `F(x + z, a) = F(x, T_z a)` for almost every `x ∈ ℝ^d` and
`P`-almost surely in `a`. -/
def IsStationaryRandomField {S : Type*} [MeasurableSpace S] (P : Measure (CoefficientField d Λ))
    (F : CoefficientField d Λ → Vec d → S) : Prop :=
  Measurable (fun p : CoefficientField d Λ × Vec d => F p.1 p.2) ∧
    ∀ z : LatticeIndex d, ∀ᵐ a ∂P, ∀ᵐ x ∂(volume : Measure (Vec d)),
      F a (x + latticeShift z) = F (translate (latticeShift z) a) x

end QSH
