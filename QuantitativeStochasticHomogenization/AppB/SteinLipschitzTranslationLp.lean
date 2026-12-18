import QuantitativeStochasticHomogenization.AppD.LiftingFractionalSeminorm
import QuantitativeStochasticHomogenization.AppB.FractionalEmbedding

/-!
# Whole-space W¹,p translation bound

The smooth estimate already proved in Appendix D is stable under the pinned
W¹,p smooth approximation. This is the whole-space translation ingredient
for the adjacent-integer-order extension argument for higher fractional orders.
-/

open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace QSH.SteinLipschitz

variable {d : ℕ}

private theorem smoothTranslationLp {p : ℝ} (hp : 1 ≤ p) {f : Vec d → ℝ}
    (hf : ContDiff ℝ 1 f) (z : Vec d) :
    eLpNorm (fun x => f (x + z) - f x) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ‖z‖ * ∑ i : Fin d, eLpNorm (coordinateDerivative i f) (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hm : Continuous (fun x => f (x + z) - f x) :=
    (hf.continuous.comp (continuous_id.add continuous_const)).sub hf.continuous
  have hD := (hf.continuous_fderiv one_ne_zero).norm
  have h := lintegral_enorm_translate_sub_rpow_le hp hf z
  rw [lintegral_enorm_rpow_eq_eLpNorm_rpow hm.aestronglyMeasurable hp0] at h
  have he : (∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ p) =
      ∫⁻ x, ‖‖fderiv ℝ f x‖‖ₑ ^ p := by
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (norm_nonneg _)]
  rw [he, lintegral_enorm_rpow_eq_eLpNorm_rpow hD.aestronglyMeasurable hp0,
    ← ofReal_norm, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le] at h
  exact ((ENNReal.rpow_le_rpow_iff hp0).mp h).trans
    (mul_le_mul_right (eLpNorm_norm_fderiv_le_sum hp hf) _)

/-- The translation estimate for an arbitrary whole-space W¹,p datum, in the
sum-of-coordinate-derivatives norm used by the integer extension theorem. -/
theorem weakTranslationLp {p : ℝ} (hp : 1 < p) {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hu : IsW1p Set.univ (ENNReal.ofReal p) u g) (z : Vec d) :
    eLpNorm (fun x => u (x + z) - u x) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ‖z‖ * ∑ i : Fin d, eLpNorm (fun x => g x i) (ENNReal.ofReal p) volume := by
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.mpr hp.le
  obtain ⟨A⟩ := PDE.W1pFunction.hasSupportedSmoothApproximation_univ (p := q) hq
    ENNReal.ofReal_ne_top hu.toW1pFunction
  let a := fun n => eLpNorm (A.approx n - u) q volume
  let b := fun n => ∑ i : Fin d, eLpNorm
    (fun x => coordinateDerivative i (A.approx n) x - g x i) q volume
  let B := ∑ i : Fin d, eLpNorm (fun x => g x i) q volume
  have ha0 : Tendsto a atTop (𝓝 0) := by
    simpa [a, PDE.volumeOn] using A.tendsto_value
  have hb0 : Tendsto b atTop (𝓝 0) := by
    unfold b
    simpa [PDE.volumeOn, coordinateDerivative, PDE.basisVec, unitVector] using
      (tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ => A.tendsto_grad i)
  have huM : AEStronglyMeasurable u volume := by
    simpa only [Measure.restrict_univ] using hu.1.aestronglyMeasurable
  have hbound (n : ℕ) : eLpNorm (fun x => u (x + z) - u x) q volume ≤
      ENNReal.ofReal ‖z‖ * (B + b n) + 2 * a n := by
    have hn : ContDiff ℝ 1 (A.approx n) := (A.approx_smooth n).of_le (by simp)
    have hs := smoothTranslationLp hp.le hn z
    have hgrad : ∑ i : Fin d, eLpNorm (coordinateDerivative i (A.approx n)) q volume ≤ B + b n := by
      unfold B b
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have he : coordinateDerivative i (A.approx n) =
          (fun x => g x i) + (fun x => coordinateDerivative i (A.approx n) x - g x i) := by
        funext x
        simp
      conv_lhs => rw [he]
      exact eLpNorm_add_le (f := fun x => g x i)
        (g := fun x => coordinateDerivative i (A.approx n) x - g x i) hq
    have hAm : AEStronglyMeasurable (A.approx n - u) volume :=
      hn.continuous.aestronglyMeasurable.sub huM
    have htrans : eLpNorm (fun x => (A.approx n-u) (x+z)) q volume = a n := by
      simpa only [Function.comp_def, a] using
        eLpNorm_comp_measurePreserving (p := q) hAm (measurePreserving_add_right volume z)
    have hdecomp : (fun x => u (x + z) - u x) =
        ((fun x => A.approx n (x + z) - A.approx n x) -
          fun x => (A.approx n - u) (x + z)) + (A.approx n - u) := by
      funext x
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rw [hdecomp]
    calc _ ≤ eLpNorm ((fun x => A.approx n (x + z) - A.approx n x) -
          fun x => (A.approx n - u) (x + z)) q volume + a n := eLpNorm_add_le hq
      _ ≤ (eLpNorm (fun x => A.approx n (x + z) - A.approx n x) q volume +
          eLpNorm (fun x => (A.approx n - u) (x + z)) q volume) + a n :=
        add_le_add (eLpNorm_sub_le hq) le_rfl
      _ ≤ (ENNReal.ofReal ‖z‖ * (B + b n) + a n) + a n := by
        rw [htrans]
        exact add_le_add (add_le_add (hs.trans (mul_le_mul_right hgrad _)) le_rfl) le_rfl
      _ = _ := by rw [add_assoc, ← two_mul]
  have ht : Tendsto (fun n => ENNReal.ofReal ‖z‖ * (B + b n) + 2 * a n) atTop
      (𝓝 (ENNReal.ofReal ‖z‖ * (B + 0) + 2 * 0)) :=
    (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add hb0) (Or.inr ENNReal.ofReal_ne_top)).add
      (ENNReal.Tendsto.const_mul ha0 (Or.inr (by norm_num)))
  simpa [B] using ge_of_tendsto' ht hbound

end QSH.SteinLipschitz
