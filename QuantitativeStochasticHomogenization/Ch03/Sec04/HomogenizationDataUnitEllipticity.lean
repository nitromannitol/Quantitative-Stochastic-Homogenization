import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma316Corrector
import QuantitativeStochasticHomogenization.Ch03.Sec04.ZeroCorrectorOne
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUnitHomogenized

/-!
# Homogenization data including unit ellipticity

The unit coefficient field has the zero corrector in every direction and the identity
homogenized matrix. The variational limit follows from the constant triadic-cube energy.
-/

open MeasureTheory Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- Homogenization data with the pointwise zero corrector and identity matrix. -/
def unitHomogenizationData (P : Measure (CoefficientField d 1)) (hP : LawHypotheses P) :
    HomogenizationData P where
  corrector := zeroCorrectorOne P
  homogenized := 1
  symmetric := Matrix.transpose_one
  variational_limit := fun e => by
    have := hP.1
    simpa only [integral_dirichletEnergy_triadicCube_eq_of_unit_ellipticity,
      Matrix.one_mulVec, euclideanSq] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 / 2 : ℝ) * dot e e)
        atTop (𝓝 ((1 / 2 : ℝ) * dot e e)))

/-- **Lemma 3.16 and (1.22)**, including unit ellipticity. At `Λ = 1` the zero corrector and
identity homogenized matrix give the data for each slope. -/
theorem homogenizationDataExists_of_one_le (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    (P : Measure (CoefficientField d Λ)) (hP : LawHypotheses P) :
    Nonempty (HomogenizationData P) := by
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    exact ⟨unitHomogenizationData P hP⟩
  · exact homogenizationDataExists d hd Λ hΛ P hP

end QSH
