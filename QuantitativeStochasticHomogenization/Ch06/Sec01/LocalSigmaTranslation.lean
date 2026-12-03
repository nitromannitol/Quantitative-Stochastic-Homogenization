import QuantitativeStochasticHomogenization.Ch04.Sec04.LocalizedEnergyJointMeasurability

/-!
# Translation of local coefficient events

Translation sends the local coefficient sigma algebra on a native metric ball to the
local sigma algebra on the translated ball.
-/

open MeasureTheory

namespace QSH

variable {d : ℕ} {Λ : ℝ}

theorem tsupport_shiftTest_subset_metric_ball {u : SmoothCompactTest d} {R : ℝ}
    (hu : tsupport u.toFun ⊆ Metric.ball 0 R) (y : Vec d) :
    tsupport (shiftTest u y).toFun ⊆ Metric.ball y R := by
  have h := tsupport_comp_eq_preimage u.toFun (Homeomorph.addRight (-y))
  change tsupport (u.toFun ∘ (Homeomorph.addRight (-y))) ⊆ _
  rw [h]
  intro x hx
  have hx' : x + -y ∈ Metric.ball (0 : Vec d) R := hu hx
  simpa only [Metric.mem_ball, dist_eq_norm, sub_zero, sub_eq_add_neg, neg_zero, add_zero] using hx'

/-- Pullback by translation takes events local to a centered native ball to events local
in the corresponding translated ball. -/
theorem measurable_translate_localSigma_metric_ball (y : Vec d) (R : ℝ) :
    @Measurable (CoefficientField d Λ) (CoefficientField d Λ)
      (localSigma (Metric.ball y R)) (localSigma (Metric.ball 0 R)) (translate y) := by
  rw [measurable_iff_comap_le]
  unfold localSigma
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup_le fun u => iSup_le fun i => iSup_le fun j => ?_
  refine Measurable.comap_le ?_
  have heq : (fun a : CoefficientField d Λ => testIntegral (translate y a) u.1 i j) =
      (fun a => testIntegral a (shiftTest u.1 y) i j) := by
    funext a
    exact testIntegral_translate_eq_shiftTest a u.1 y i j
  change @Measurable (CoefficientField d Λ) ℝ (localSigma (Metric.ball y R)) _
    (fun a => testIntegral (translate y a) u.1 i j)
  rw [heq]
  exact measurable_testIntegral_localSigma (shiftTest u.1 y)
    (tsupport_shiftTest_subset_metric_ball u.2 y) i j

theorem measurableSet_preimage_translate_localSigma_metric_ball (y : Vec d) (R : ℝ)
    {s : Set (CoefficientField d Λ)}
    (hs : MeasurableSet[localSigma (Metric.ball 0 R)] s) :
    MeasurableSet[localSigma (Metric.ball y R)] (translate y ⁻¹' s) :=
  (measurable_translate_localSigma_metric_ball y R) hs

end QSH
