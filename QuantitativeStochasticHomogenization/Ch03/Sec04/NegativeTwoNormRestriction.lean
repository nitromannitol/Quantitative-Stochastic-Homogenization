import QuantitativeStochasticHomogenization.AppB.NegativeSobolevTwo
import QuantitativeStochasticHomogenization.Ch04.Sec04.HarmonicPairSpace
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakLocalization
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakProduct
import QuantitativeStochasticHomogenization.Ch03.Sec04.BallMeanSquareScaling

/-!
# Restriction of the negative second-order norm

Compactly supported tests on a half ball retain their essential supremum norms on the larger ball.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- A supported function has the same normalized essential supremum on nested finite-volume sets. -/
theorem eLpMeanNormOn_top_eq_of_support {U V : Set (Vec d)} (hUV : U ⊆ V)
    (hUt : volume U < ⊤) (hVt : volume V < ⊤) {g : Vec d → ℝ}
    (hg : Continuous g) (hs : Function.support g ⊆ U) :
    PDE.eLpMeanNormOn V ⊤ g = PDE.eLpMeanNormOn U ⊤ g := by
  rw [PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn hVt,
    PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn hUt]
  simp only [one_div, ENNReal.inv_top, ENNReal.toReal_zero, ENNReal.rpow_zero, one_mul,
    PDE.eLpNormOn, PDE.volumeOn]
  rw [eLpNorm_restrict_eq_of_support_subset hg.aestronglyMeasurable (hs.trans hUV),
    eLpNorm_restrict_eq_of_support_subset hg.aestronglyMeasurable hs]

/-- The normalized test norm decreases when a compact test is viewed on a larger set. -/
theorem sobolevTwoTestNorm_top_mono {U V : Set (Vec d)} (hUV : U ⊆ V)
    (hUt : volume U < ⊤) (hVt : volume V < ⊤)
    (hUpos : 0 < volume.real U) (hvol : volume.real U ≤ volume.real V)
    {ψ : Vec d → ℝ} (hψ : IsSpatialTest U ψ) :
    sobolevTwoTestNorm ⊤ V ψ ≤ sobolevTwoTestNorm ⊤ U ψ := by
  have heq (g : Vec d → ℝ) (hg : IsSpatialTest U g) :
      PDE.eLpMeanNormOn V ⊤ g = PDE.eLpMeanNormOn U ⊤ g :=
    eLpMeanNormOn_top_eq_of_support hUV hUt hVt hg.1.continuous
      ((subset_tsupport g).trans hg.2.2)
  have hfirst : ∀ i, PDE.eLpMeanNormOn V ⊤ (coordinateDerivative i ψ) =
      PDE.eLpMeanNormOn U ⊤ (coordinateDerivative i ψ) := fun i =>
    heq _ (isSpatialTest_coordinateDerivative hψ i)
  have hsecond : ∀ i j, PDE.eLpMeanNormOn V ⊤ (coordinateDerivative j (coordinateDerivative i ψ)) =
      PDE.eLpMeanNormOn U ⊤ (coordinateDerivative j (coordinateDerivative i ψ)) := fun i j =>
    heq _ (isSpatialTest_coordinateDerivative (isSpatialTest_coordinateDerivative hψ i) j)
  have h2 : (volume V).toReal ^ (-(2 : ℝ) / d) ≤ (volume U).toReal ^ (-(2 : ℝ) / d) :=
    Real.rpow_le_rpow_of_nonpos hUpos hvol
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg d))
  have h1 : (volume V).toReal ^ (-(1 : ℝ) / d) ≤ (volume U).toReal ^ (-(1 : ℝ) / d) :=
    Real.rpow_le_rpow_of_nonpos hUpos hvol
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg d))
  unfold sobolevTwoTestNorm
  rw [heq ψ hψ]
  simp_rw [hfirst, hsecond]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right h2 ENNReal.toReal_nonneg)
    (mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))) le_rfl

/-- The integrable pairings with a half-ball test differ by the ratio of ball volumes. -/
theorem setAverage_half_ball_mul_test {r : ℝ} (hr : 0 < r) (f : Vec d → ℝ)
    (hf : LocallyIntegrableOn f (ball 0 r) volume)
    {ψ : Vec d → ℝ} (hψ : IsSpatialTest (ball 0 (r / 2)) ψ) :
    IntegrableOn (fun x => f x * ψ x) (ball 0 r) volume ∧
      (⨍ x in ball 0 (r / 2), f x * ψ x ∂volume) =
      (2 : ℝ) ^ d * (⨍ x in ball 0 r, f x * ψ x ∂volume) := by
  have hsub : ball (0 : Vec d) (r / 2) ⊆ ball 0 r := by
    intro x hx
    change euclideanNorm (x - 0) < r / 2 at hx
    change euclideanNorm (x - 0) < r
    linarith
  refine ⟨integrableOn_mul_spatialTest hf ⟨hψ.1, hψ.2.1, hψ.2.2.trans hsub⟩, ?_⟩
  have hint (U : Set (Vec d)) (hU : ball (0 : Vec d) (r / 2) ⊆ U) :
      (∫ x in U, f x * ψ x) = ∫ x, f x * ψ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : ψ x = 0 := by
      by_contra h
      exact hx (hU (hψ.2.2 (subset_tsupport ψ h)))
    rw [hz, mul_zero]
  have hvol : volume.real (ball (0 : Vec d) r) =
      (2 : ℝ) ^ d * volume.real (ball (0 : Vec d) (r / 2)) := by
    rw [volume_real_euclideanBall r hr, volume_real_euclideanBall (r / 2) (by positivity), div_pow]
    field_simp
  have hp : (2 : ℝ) ^ d ≠ 0 := by positivity
  have hv : volume.real (ball (0 : Vec d) (r / 2)) ≠ 0 :=
    ne_of_gt (ball_volume_pos_finite d (r / 2) (by positivity))
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hint _ (Set.Subset.refl _),
    hint _ hsub, hvol, mul_inv]
  field_simp

/-- Restricting the endpoint negative norm to the half ball costs the ball-volume ratio. -/
theorem negativeSobolevTwoNorm_half_ball_le {r : ℝ} (hr : 0 < r) (f : Vec d → ℝ)
    (hf : LocallyIntegrableOn f (ball 0 r) volume) :
    negativeSobolevTwoNorm 1 (ball 0 (r / 2)) f ≤
      (2 : ℝ≥0∞) ^ d * negativeSobolevTwoNorm 1 (ball 0 r) f := by
  have hsub : ball (0 : Vec d) (r / 2) ⊆ ball 0 r := by
    intro x hx
    change euclideanNorm (x - 0) < r / 2 at hx
    change euclideanNorm (x - 0) < r
    linarith
  have hv : volume.real (ball (0 : Vec d) (r / 2)) ≤ volume.real (ball 0 r) :=
    ENNReal.toReal_mono (volume_ball_lt_top (0 : Vec d) r).ne (measure_mono hsub)
  refine negativeSobolevTwoNorm_le fun ψ hψ hψ1 => ?_
  have hψ' : IsSpatialTest (ball 0 r) ψ := ⟨hψ.1, hψ.2.1, hψ.2.2.trans hsub⟩
  have hc : (1 : ℝ≥0∞).conjExponent = ⊤ := by simp [ENNReal.conjExponent]
  have hnorm : sobolevTwoTestNorm (1 : ℝ≥0∞).conjExponent (ball 0 r) ψ ≤ 1 := by
    rw [hc] at hψ1 ⊢
    exact (sobolevTwoTestNorm_top_mono hsub (volume_ball_lt_top _ _)
      (volume_ball_lt_top _ _) (ball_volume_pos_finite d _ (by positivity)) hv hψ).trans hψ1
  have hbound := ofReal_abs_setAverage_le_negativeSobolevTwoNorm (q := 1) (f := f) hψ' hnorm
  rw [(setAverage_half_ball_mul_test hr f hf hψ).2, abs_mul,
    abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d),
    ENNReal.ofReal_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d)]
  simpa only [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] using mul_le_mul_right hbound ((2 : ℝ≥0∞) ^ d)

end QSH
