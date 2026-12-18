import Mathlib
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.AppA.OsNotation`

The declarations of the module `QuantitativeStochasticHomogenization.AppA.OsNotation` that the
challenge statements use, copied from the library source with their context. This file imports only
Mathlib and other vocabulary files.
-/

open MeasureTheory

noncomputable section

namespace QSH

/-- **`X ≤ O_s(θ)`**, (A.1): `E[exp((θ⁻¹ X₊)^s)] ≤ 2`. -/
def OsBound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (s θ : ℝ) : Prop :=
  Measurable X ∧ 0 < s ∧ 0 < θ ∧
    (∫⁻ ω, ENNReal.ofReal (Real.exp ((θ⁻¹ * max (X ω) 0) ^ s)) ∂P) ≤ 2

/-- **`X ≤ O_s(θ)` for an almost surely measurable `X`**: (A.1) for a random variable that is
measurable for the completion of `P`. This is the convention of Remark 5.17 for random variables
whose measurability the book does not discuss: the exceptional sets lie in measurable null sets,
equivalently the σ-algebra is enlarged to contain them. -/
def AEOsBound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (s θ : ℝ) : Prop :=
  AEMeasurable X P ∧ 0 < s ∧ 0 < θ ∧
    (∫⁻ ω, ENNReal.ofReal (Real.exp ((θ⁻¹ * max (X ω) 0) ^ s)) ∂P) ≤ 2

open ProbabilityTheory

open scoped ENNReal

universe u

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

end QSH
