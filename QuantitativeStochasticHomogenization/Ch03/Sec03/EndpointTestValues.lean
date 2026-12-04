import QuantitativeStochasticHomogenization.Ch03.Sec03.EndpointSmoothingBounds

/-!
# Values of endpoint tests

The zeroth term in the normalized endpoint test norm controls the test uniformly.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The zeroth-order term of the endpoint norm controls the value of a compact test. -/
theorem IsSpatialTest.abs_le_volume_rpow {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) {ψ : Vec d → ℝ} (hψ : IsSpatialTest U ψ)
    (hψ1 : sobolevOneTestNorm ⊤ U ψ ≤ 1) (x : Vec d) :
    |ψ x| ≤ (volume U).toReal ^ ((1 : ℝ) / d) := by
  let A : ℝ := (volume U).toReal ^ (-(1 : ℝ) / d)
  have hv : 0 < (volume U).toReal := ENNReal.toReal_pos hU0 hUt
  have hA : 0 < A := Real.rpow_pos_of_pos hv _
  have hAinv : A⁻¹ = (volume U).toReal ^ ((1 : ℝ) / d) := by
    dsimp [A]
    rw [← Real.rpow_neg hv.le]
    congr 1
    ring
  obtain ⟨M, hM⟩ := hψ.2.1.exists_bound_of_continuous hψ.1.continuous
  have hnorm : eLpNorm ψ ⊤ (PDE.normalizedVolumeOn U) ≠ ⊤ := by
    rw [eLpNorm_exponent_top hψ.1.continuous.aestronglyMeasurable]
    exact (eLpNormEssSup_lt_top_of_ae_bound (Eventually.of_forall hM)).ne
  have hle : (PDE.eLpMeanNormOn U ⊤ ψ).toReal ≤ A⁻¹ := by
    have hs : 0 ≤ ∑ i : Fin d,
        (PDE.eLpMeanNormOn U ⊤ (coordinateDerivative i ψ)).toReal :=
      Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have hb : A * (PDE.eLpMeanNormOn U ⊤ ψ).toReal ≤ 1 := by
      unfold sobolevOneTestNorm at hψ1
      change A * (PDE.eLpMeanNormOn U ⊤ ψ).toReal + _ ≤ 1 at hψ1
      linarith
    rw [← one_div A]
    exact (le_div_iff₀ hA).2 (by simpa only [mul_comm] using hb)
  have hle' : eLpNorm ψ ⊤ (PDE.normalizedVolumeOn U) ≤ ENNReal.ofReal A⁻¹ := by
    apply (ENNReal.toReal_le_toReal hnorm ENNReal.ofReal_ne_top).1
    simpa only [PDE.eLpMeanNormOn, ENNReal.toReal_ofReal (inv_nonneg.mpr hA.le)] using hle
  have hae : ∀ᵐ y ∂(PDE.normalizedVolumeOn U), |ψ y| ≤ A⁻¹ := by
    have hh := (ae_le_eLpNormEssSup (f := ψ) (μ := PDE.normalizedVolumeOn U)).mono
      (fun y hy => hy.trans (eLpNormEssSup_le_eLpNorm_top.trans hle'))
    filter_upwards [hh] with y hy
    simpa only [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr hA.le)] using hy
  have hae' : ∀ᵐ y ∂(volume.restrict U), |ψ y| ≤ A⁻¹ := by
    have hne : (volume U)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hUt
    simpa only [PDE.normalizedVolumeOn, PDE.volumeOn, Measure.ae_ennreal_smul_measure_eq hne] using hae
  have hall : ∀ᵐ y ∂volume, |ψ y| ≤ A⁻¹ := by
    filter_upwards [ae_imp_of_ae_restrict hae'] with y hy
    by_cases hyU : y ∈ U
    · exact hy hyU
    · have hz : ψ y = 0 := by
        by_contra h
        exact hyU (hψ.2.2 (subset_tsupport ψ h))
      simp [hz, hA.le]
  have heq : (fun y => min |ψ y| A⁻¹) = (fun y => |ψ y|) := by
    apply MeasureTheory.Measure.eq_of_ae_eq (μ := volume) ?_
      (hψ.1.continuous.abs.min continuous_const) hψ.1.continuous.abs
    filter_upwards [hall] with y hy
    exact min_eq_left hy
  have hx := min_eq_left_iff.mp (congrFun heq x)
  simpa only [hAinv] using hx

end QSH
