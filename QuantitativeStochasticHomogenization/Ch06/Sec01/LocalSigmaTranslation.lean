import QuantitativeStochasticHomogenization.Ch04.Sec04.LocalizedEnergyJointMeasurability
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoefficientSigma
import QuantitativeStochasticHomogenization.Ch05.Sec04.BlockEstimates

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

theorem metric_ball_coordinate_separation (y : Vec d) (i : Fin d) (R S : ℝ)
    (hgap : R + S + 1 < y i) :
    ∃ t : ℝ, 1 < t ∧ ∀ x ∈ Metric.ball (0 : Vec d) R,
      ∀ w ∈ Metric.ball y S, t ≤ euclideanNorm (x - w) := by
  refine ⟨(1 + (y i - R - S)) / 2, by linarith, ?_⟩
  intro x hx w hw
  have hxnorm : ‖x‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hwnorm : ‖w - y‖ < S := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hxc : |x i| < R := by
    exact (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i : |x i| ≤ ‖x‖).trans_lt hxnorm
  have hwc : |w i - y i| < S := by
    exact (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      norm_le_pi_norm (w - y) i : |w i - y i| ≤ ‖w - y‖).trans_lt hwnorm
  have h1 := (abs_lt.mp hxc).2
  have h2 := (abs_lt.mp hwc).1
  have h3 := neg_le_abs ((x - w) i)
  have h4 := abs_apply_le_euclideanNorm (x - w) i
  simp only [Pi.sub_apply] at h3 h4
  linarith

theorem measure_inter_preimage_translate_of_coordinate_gap
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P)
    (z : LatticeIndex d) (i : Fin d) (R S : ℝ)
    (hgap : R + S + 1 < latticeShift z i)
    {A B : Set (CoefficientField d Λ)}
    (hA : MeasurableSet[localSigma (Metric.ball 0 R)] A)
    (hB : MeasurableSet[localSigma (Metric.ball 0 S)] B) :
    P (A ∩ translate (latticeShift z) ⁻¹' B) = P A * P B := by
  have hind := hP.2.2 (Metric.ball 0 R) (Metric.ball (latticeShift z) S)
    Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet
    (metric_ball_coordinate_separation _ i R S hgap)
  have hfactor := (ProbabilityTheory.Indep_iff _ _ _).mp hind A
    (translate (latticeShift z) ⁻¹' B) hA
    (measurableSet_preimage_translate_localSigma_metric_ball _ _ hB)
  have hBg : MeasurableSet B := localSigma_le _ B hB
  have hpres : P (translate (latticeShift z) ⁻¹' B) = P B :=
    Measure.measure_preimage_of_map_eq_self (hP.2.1 z)
      (measurable_translateCoefficient (latticeShift z)).aemeasurable hBg.nullMeasurableSet
  rw [hpres] at hfactor
  exact hfactor

/-- Events on separated native balls remain independent after translating the second event. -/
theorem indepSet_preimage_translate_of_coordinate_gap
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P)
    (z : LatticeIndex d) (i : Fin d) (R S : ℝ)
    (hgap : R + S + 1 < latticeShift z i)
    {A B : Set (CoefficientField d Λ)}
    (hA : MeasurableSet[localSigma (Metric.ball 0 R)] A)
    (hB : MeasurableSet[localSigma (Metric.ball 0 S)] B) :
    ProbabilityTheory.IndepSet A (translate (latticeShift z) ⁻¹' B) P := by
  have hind := hP.2.2 (Metric.ball 0 R) (Metric.ball (latticeShift z) S)
    Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet
    (metric_ball_coordinate_separation _ i R S hgap)
  exact hind.indepSet_of_measurableSet hA
    (measurableSet_preimage_translate_localSigma_metric_ball _ _ hB)

end QSH
