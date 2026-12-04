import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorLinearizedWeakData
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorEnergyRateScale

/-!
# Integrability of the corrector energy deviation

The energy density of every linearized corrector is locally integrable on one
common almost-sure event.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

/-- Corrector energy deviations are integrable on every ball, simultaneously for all slopes. -/
theorem HomogenizationData.linearize_energy_integrable {d : ℕ} {Λ : ℝ}
    {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P) :
    ∀ᵐ a ∂P, ∀ e : Vec d, ∀ r : ℝ, 0 < r →
      IntegrableOn (fun x => (1 / 2 : ℝ) *
        dot (e + (S.linearize.corrector e).grad a x)
          ((a x).mulVec (e + (S.linearize.corrector e).grad a x)) -
        (1 / 2 : ℝ) * dot e ((homogenizedMatrix P).mulVec e)) (ball 0 r) volume := by
  filter_upwards [S.linearize_weak_data] with a ha
  intro e r hr
  have hg : MemLp (fun x => e + (S.linearize.corrector e).grad a x) 2
      (volume.restrict (ball 0 r)) := (memLp_const e).add ((ha e).2.1 r hr).2
  exact ((integrable_dot_mulVec a _ hg).const_mul _).sub
    (integrableOn_const (volume_ball_ne_top' 0 r))

end QSH
