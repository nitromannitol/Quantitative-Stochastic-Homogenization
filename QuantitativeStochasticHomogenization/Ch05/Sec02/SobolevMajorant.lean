import QuantitativeStochasticHomogenization.Ch05.Sec02.Existence
import QuantitativeStochasticHomogenization.AppD.PropositionD2Fractional
import QuantitativeStochasticHomogenization.AppA.OsNotation

/-!
# The unit-ball Sobolev majorant of scalar white noise

The constant in the corrected estimate (5.20) depends on the dimension and the
Sobolev order. The formulation here concerns compactly supported smooth tests.
-/

open MeasureTheory
open scoped Distributions ENNReal NNReal

noncomputable section

namespace QSH.WhiteNoise

/-- The unnormalized `W^{α,1}` norm of a smooth compactly supported test, using the
multi-indices of (B.3). At integral orders the norm consists of the derivative terms. -/
def smoothSobolevOneNorm {d : ℕ} (α : ℝ≥0) (f : NoiseTest d) : ℝ≥0∞ :=
  let m := Nat.floor (α : ℝ)
  let β := (α : ℝ) - m
  (∑ w : Fin d → Fin (m + 1),
    if (∑ j, (w j).val) ≤ m then eLpNorm (multiIndexDerivative w f) 1 volume else 0) +
  if β = 0 then 0 else
    ∑ w : Fin d → Fin (m + 1),
      if (∑ j, (w j).val) = m then fractionalSeminorm β 1 (multiIndexDerivative w f) else 0

/-- The corrected estimate (5.20) on smooth tests. The law includes the real-valued
majorant as its second coordinate, and the first marginal is scalar white noise.
The majorant bounds all unit-norm tests supported in the unit ball on one event. -/
def SmoothUnitBallSobolevMajorant : Prop :=
  ∀ (d : ℕ) (α : ℝ) (hα : (d : ℝ) / 2 < α),
    ∃ C : ℝ, 0 < C ∧
      ∃ P : Measure (NoiseSample d × ℝ), IsWhiteNoiseLaw (P.map Prod.fst) ∧
        OsBound P Prod.snd 2 C ∧
        ∀ᵐ w ∂P, ∀ f : NoiseTest d, tsupport (f : Vec d → ℝ) ⊆ ball 0 1 →
          smoothSobolevOneNorm ⟨α, (by positivity : 0 ≤ (d : ℝ) / 2).trans hα.le⟩ f ≤ 1 → |w.1 f| ≤ w.2

end QSH.WhiteNoise
