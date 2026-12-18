import Mathlib
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch03.Sec03HigherOrderRegularityAndLiouville
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch04.Opening
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch04.Sec01EnergyQuantityJ1`

The declarations of the module `QuantitativeStochasticHomogenization.Ch04.Sec01EnergyQuantityJ1`
that the challenge statements use, copied from the library source with their context. This file
imports Mathlib, modules of the dependencies CoarseGraining and EllipticRegularityLean, and other
files of this folder.
-/

open MeasureTheory

noncomputable section

namespace QSH

/-- **`J₁(Ψ, p, q)`**, (4.8), a supremum over `A₁`. -/
def J1 {d : ℕ} {Λ : ℝ} (a : CoefficientField d Λ) (mask : Vec d → ℝ) (p q : Vec d) : ℝ :=
  sSup {e : ℝ | ∃ w : HarmonicA1 a,
    e = ∫ x, mask x * (-(1 / 2 : ℝ) * dot (w.grad x) ((a x).mulVec (w.grad x)) -
      dot p ((a x).mulVec (w.grad x)) + dot q (w.grad x))}

/-- `J₁(Φ_{z,r}, p, q)`. -/
def J1Heat {d : ℕ} {Λ : ℝ} (a : CoefficientField d Λ) (z : Vec d) (r : ℝ) (p q : Vec d) : ℝ :=
  J1 a (heatKernel z r) p q

end QSH
