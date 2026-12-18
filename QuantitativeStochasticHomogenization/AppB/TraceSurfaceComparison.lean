import QuantitativeStochasticHomogenization.AppB.TraceUpperDensity
import PDEFoundation.Sobolev.Trace.Chart.Surface

/-!
# Comparison of the two surface measure conventions in the trace theorem

Appendix B uses the Hausdorff measure for the native supremum distance,
and the pinned trace model uses the Euclidean Hausdorff measure. The
finite-dimensional change of metric compares the two measures by positive
finite constants. This gives the same null sets and boundary function
spaces, with equivalent norms.
-/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace QSH

variable {n : ℕ}

theorem lipschitzWith_toHilbertVec_trace (d : ℕ) :
    LipschitzWith (Real.sqrt d).toNNReal (PDE.Vec.toHilbertVec (d := d)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  change ‖PDE.Vec.toHilbertVec (x-y)‖ ≤ Real.sqrt d * ‖x-y‖
  rw [← PDE.Vec.vecEuclideanNorm_eq_norm_toHilbertVec]
  exact PDE.vecEuclideanNorm_le_sqrt_natCast_mul_norm _

theorem lipschitzWith_toVec_trace (d : ℕ) :
    LipschitzWith 1 (PDE.HilbertVec.toVec (d := d)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, PDE.HilbertVec.norm_eq_vecEuclideanNorm]
  change ‖(x - y).toVec‖ ≤ PDE.vecEuclideanNorm (x-y).toVec
  exact PDE.norm_le_vecEuclideanNorm _

/-- Both surface measures dominate each other up to finite positive
dimension-dependent factors. -/
theorem traceSurfaceMeasure_comparable (n : ℕ) :
    ∃ A B : ℝ≥0, 0 < A ∧ 0 < B ∧ ∀ U : Set (Vec (n+1)),
      PDE.boundarySurfaceMeasure U ≤ (A : ℝ≥0∞) •
        (μH[(n : ℝ)] : Measure (Vec (n+1))).restrict (frontier U) ∧
      (μH[(n : ℝ)] : Measure (Vec (n+1))).restrict (frontier U) ≤
        (B : ℝ≥0∞) • PDE.boundarySurfaceMeasure U := by
  let c := Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[n]
  have hc : 0 < c := pos_iff_ne_zero.2 (Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero n)
  let K := (Real.sqrt ((n+1 : ℕ) : ℝ)).toNNReal
  have hK : 0 < K := Real.toNNReal_pos.2 (Real.sqrt_pos.2 (by positivity))
  refine ⟨c*K^n, c⁻¹, mul_pos hc (pow_pos hK _), inv_pos.2 hc, fun U => ⟨?_,?_⟩⟩
  · refine Measure.le_iff.2 fun E hE => ?_
    rw [PDE.TraceLane.boundarySurfaceMeasure_apply hE, Measure.euclideanHausdorffMeasure_def,
      Measure.smul_apply, Measure.smul_apply, Measure.restrict_apply hE, smul_eq_mul, ENNReal.smul_def, smul_eq_mul]
    have h := (lipschitzWith_toHilbertVec_trace (n+1)).hausdorffMeasure_image_le
      (Nat.cast_nonneg n) (E ∩ frontier U)
    rw [ENNReal.rpow_natCast] at h
    calc _ ≤ (c : ℝ≥0∞) * ((K : ℝ≥0∞)^n * μH[(n : ℝ)] (E ∩ frontier U)) :=
      mul_le_mul' le_rfl h
      _ = _ := by simp [K, c, mul_assoc]
  · refine Measure.le_iff.2 fun E hE => ?_
    rw [Measure.restrict_apply hE, Measure.smul_apply, PDE.TraceLane.boundarySurfaceMeasure_apply hE,
      Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, smul_eq_mul, ENNReal.smul_def, smul_eq_mul]
    have h := (lipschitzWith_toVec_trace (n+1)).hausdorffMeasure_image_le
      (Nat.cast_nonneg n) (PDE.Vec.toHilbertVec '' (E ∩ frontier U))
    rw [show PDE.HilbertVec.toVec '' (PDE.Vec.toHilbertVec '' (E ∩ frontier U)) =
      E ∩ frontier U by
        rw [Set.image_image]
        simp] at h
    simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at h
    have h1 : (↑c⁻¹ : ℝ≥0∞) * (c : ℝ≥0∞) = 1 := by
      rw [← ENNReal.coe_mul, inv_mul_cancel₀ hc.ne', ENNReal.coe_one]
    exact h.trans_eq (by rw [← mul_assoc, h1, one_mul])

end QSH
