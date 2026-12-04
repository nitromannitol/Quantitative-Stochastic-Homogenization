import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatVarianceDerivative

/-!
# Time integrals of the Gaussian heat variance

The backward Gaussian weighted gradient energy is integrable in time and gives the
change in variance on compact subintervals of positive time.
-/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The backward Gaussian weighted gradient energy is uniformly bounded on the time interval. -/
theorem exists_heatVariance_energy_bound {T : ℝ} (z : Vec d) {ψ : Vec d → ℝ}
    (hψ : IsSmoothCompact ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo 0 T,
      |∑ j : Fin d, ∫ x, heatKernel z (Real.sqrt (T - t)) x *
        heatSmooth t (coordinateDerivative j ψ) x ^ 2| ≤ C := by
  classical
  have hbounds : ∀ j : Fin d, ∃ M : ℝ, ∀ x, |coordinateDerivative j ψ x| ≤ M := by
    intro j
    obtain ⟨M, hM⟩ := (hψ.coordinateDerivative j).1.continuous.bounded_above_of_compact_support
      (hψ.coordinateDerivative j).2
    exact ⟨M, fun x => by simpa only [Real.norm_eq_abs] using hM x⟩
  choose M hM using hbounds
  refine ⟨∑ j, M j ^ 2, Finset.sum_nonneg (fun j _ => sq_nonneg _), ?_⟩
  intro t ht
  have hr : 0 < Real.sqrt (T - t) := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  have hbound : ∀ x : Vec d, |heatSmooth t (coordinateDerivative j ψ) x| ^ 2 ≤ M j ^ 2 :=
    fun x => pow_le_pow_left₀ (abs_nonneg _) (abs_heatSmooth_le_of_abs_le ht.1 (hM j) x) 2
  calc
    |∫ x, heatKernel z (Real.sqrt (T - t)) x *
        heatSmooth t (coordinateDerivative j ψ) x ^ 2| ≤
        ∫ x, heatKernel z (Real.sqrt (T - t)) x * M j ^ 2 := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ((integrable_heatKernel z hr).mul_const _) ?_
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _ _), abs_pow]
      exact mul_le_mul_of_nonneg_left (hbound x) (heatKernel_nonneg _ _ _)
    _ = M j ^ 2 := by rw [integral_mul_const, integral_heatKernel z hr, one_mul]

/-- The backward Gaussian weighted gradient energy is integrable up to both endpoints. -/
theorem integrableOn_heatVariance_energy {T : ℝ} (z : Vec d) {ψ : Vec d → ℝ}
    (hψ : IsSmoothCompact ψ) :
    IntegrableOn (fun t => ∑ j : Fin d, ∫ x, heatKernel z (Real.sqrt (T - t)) x *
      heatSmooth t (coordinateDerivative j ψ) x ^ 2) (Ioo 0 T) := by
  let F : ℝ → ℝ := fun t => ∫ x, euclideanHeatKernel (T - t) (x - z) * heatSmooth t ψ x ^ 2
  let E : ℝ → ℝ := fun t => ∑ j : Fin d, ∫ x, heatKernel z (Real.sqrt (T - t)) x *
    heatSmooth t (coordinateDerivative j ψ) x ^ 2
  obtain ⟨C, -, hbound⟩ := exists_heatVariance_energy_bound (T := T) z hψ
  have hmeas : AEStronglyMeasurable E (volume.restrict (Ioo 0 T)) := by
    refine ((aestronglyMeasurable_deriv F (volume.restrict (Ioo 0 T))).const_mul (-1 / 2 : ℝ)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hd := (hasDerivAt_integral_heatKernel_heatSmooth_variance ht.1 ht.2 z hψ).deriv
    change deriv F t = -2 * E t at hd
    change (-1 / 2 : ℝ) * deriv F t = E t
    rw [hd]
    ring
  refine (integrableOn_const (C := C) (s := Ioo 0 T) (measure_Ioo_lt_top.ne)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (show ‖E t‖ ≤ C by simpa only [Real.norm_eq_abs] using hbound t ht)

/-- The change in Gaussian weighted variance on a positive compact time interval. -/
theorem integral_heatVariance_energy_of_pos {T a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < T) (z : Vec d) {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    (∫ x, euclideanHeatKernel (T - a) (x - z) * heatSmooth a ψ x ^ 2) -
      (∫ x, euclideanHeatKernel (T - b) (x - z) * heatSmooth b ψ x ^ 2) =
      2 * ∫ t in a..b, ∑ j : Fin d, ∫ x, heatKernel z (Real.sqrt (T - t)) x *
        heatSmooth t (coordinateDerivative j ψ) x ^ 2 := by
  have hint : IntervalIntegrable (fun t => ∑ j : Fin d, ∫ x,
      heatKernel z (Real.sqrt (T - t)) x * heatSmooth t (coordinateDerivative j ψ) x ^ 2)
      volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2
    exact (integrableOn_heatVariance_energy (T := T) z hψ).mono_set (fun t ht =>
      ⟨ha.trans ht.1, ht.2.trans hb⟩)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => by
      have ht' : t ∈ Icc a b := by simpa only [uIcc_of_le hab] using ht
      exact hasDerivAt_integral_heatKernel_heatSmooth_variance
        (ha.trans_le ht'.1) (ht'.2.trans_lt hb) z hψ) (hint.const_mul (-2))
  rw [intervalIntegral.integral_const_mul] at hftc
  linarith

end QSH
