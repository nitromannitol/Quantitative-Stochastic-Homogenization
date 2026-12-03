import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorEnergyTransfer
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorEnergyRms
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorEnergyRate

/-!
# Deterministic corrector energy rate

An affine energy estimate and a gradient comparison give a half-ball energy
estimate with their respective decay rates.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

/-- Transfer an affine energy rate using a decaying gradient comparison. -/
theorem negativeSobolevTwoNorm_corrector_energy_rate {d : ℕ} (hd : 0 < d)
    {Λ r A B M a b : ℝ} (hΛ : 1 ≤ Λ) (hr : 1 ≤ r)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hb : 0 ≤ b)
    (c : CoefficientField d Λ) (g G : Vec d → Vec d) (e : Vec d) (H : Mat d)
    (hg : MemLp g 2 (volume.restrict (ball 0 (r / 2))))
    (hG : MemLp (fun x => e + G x) 2 (volume.restrict (ball 0 (r / 2))))
    (haff : LocallyIntegrableOn (fun x => (1 / 2 : ℝ) * dot (g x) ((c x).mulVec (g x)))
      (ball 0 r) volume)
    (henergy : negativeSobolevTwoNorm 1 (ball 0 r) (fun x =>
      (1 / 2 : ℝ) * dot (g x) ((c x).mulVec (g x)) -
        (1 / 2 : ℝ) * dot e (H.mulVec e)) ≤ ENNReal.ofReal (A * r ^ (2 - a)))
    (hg_bound : vectorRms volume (ball 0 (r / 2)) g ≤ M)
    (hdiff : vectorRms volume (ball 0 (r / 2)) (fun x => g x - (e + G x)) ≤
      B * r ^ (-b)) :
    negativeSobolevTwoNorm 1 (ball 0 (r / 2)) (fun x =>
      (1 / 2 : ℝ) * dot (e + G x) ((c x).mulVec (e + G x)) -
        (1 / 2 : ℝ) * dot e (H.mulVec e)) ≤
    (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (A * r ^ (2 - a)) +
      ENNReal.ofReal (((volume (ball (0 : Vec d) 1)).toReal ^ ((2 : ℝ) / d) * Λ / 8 *
        B * (2 * M + B)) * r ^ (2 - b)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  let V : ℝ := (volume (ball (0 : Vec d) 1)).toReal ^ ((2 : ℝ) / d)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hΛ0 : 0 ≤ Λ := by linarith
  have hcorrected := corrected_gradient_rms_le hr0 g (fun x => e + G x) hg hG
  have hcorrected' : vectorRms volume (ball 0 (r / 2)) (fun x => e + G x) ≤
      vectorRms volume (ball 0 (r / 2)) (fun x => g x - (e + G x)) + M :=
    hcorrected.trans (add_le_add le_rfl hg_bound)
  have herr := corrector_energy_error_rate
    (x := vectorRms volume (ball 0 (r / 2)) (fun x => g x - (e + G x)))
    (y := vectorRms volume (ball 0 (r / 2)) g)
    (z := vectorRms volume (ball 0 (r / 2)) (fun x => e + G x)) hr hb hB hM (show 0 ≤ V * Λ / 2 by positivity)
    (Real.sqrt_nonneg _) hdiff hg_bound hcorrected'
  have herr' : (r / 2) ^ 2 * V *
      (Λ / 2 * vectorRms volume (ball 0 (r / 2)) (fun x => g x - (e + G x)) *
        (vectorRms volume (ball 0 (r / 2)) g +
          vectorRms volume (ball 0 (r / 2)) (fun x => e + G x))) ≤
      (V * Λ / 8 * B * (2 * M + B)) * r ^ (2 - b) := by
    convert herr using 1 <;> ring
  have ht := negativeSobolevTwoNorm_corrector_energy_le hd hr0 c hΛ g G e H hg hG haff
  exact ht.trans (add_le_add (mul_le_mul_right henergy _) (ENNReal.ofReal_le_ofReal herr'))

end QSH
