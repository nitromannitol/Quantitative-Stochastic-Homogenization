import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Reduction
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma317Endpoint

/-!
# Unit-ellipticity corrector pairings

The rescaled pairings are identically zero for a unit-coefficient law.
Both the finite test law and the distribution-valued version use this
common deterministic fact.
-/

open MeasureTheory Filter
noncomputable section
namespace QSH
variable {d : ℕ}

/-- Corrector pairings vanish at every rescaling factor, including zero. -/
theorem correctorFluctuation_eq_zero_of_unit_ellipticity (hd : 2 ≤ d)
    {P : Measure (CoefficientField d 1)} [IsProbabilityMeasure P]
    (S : HomogenizationData P) (e : Vec d) (r : ℝ) (F : Vec d → Vec d)
    (a : CoefficientField d 1) : correctorFluctuation S e r F a = 0 := by
  unfold correctorFluctuation
  rcases eq_or_ne r 0 with rfl | hr
  · rw [Real.zero_rpow (by
      have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      linarith : (d : ℝ) / 2 ≠ 0), zero_mul]
  · have hz := ((S.corrector e).const_and_zero_at_unit_ellipticity hd a).1
    have he := (Measure.quasiMeasurePreserving_smul (volume : Measure (Vec d)) hr).ae_eq_comp hz
    have hi : (fun x => dot (F x) ((S.corrector e).grad a (r • x))) =ᵐ[volume]
        fun _ => 0 := by
      filter_upwards [he] with x hx
      simp [Function.comp_apply] at hx
      simp [hx, dot]
    rw [integral_congr_ae hi, integral_zero, mul_zero]

end QSH
