import QuantitativeStochasticHomogenization.AppB.FractionalChangeOfVariables

/-!
# Proposition B.13 on bounded Lipschitz domains: constants, restriction, fractional Poincaré

Tools for Proposition B.13 (Appendix B) on a bounded domain `U`, whose two sides are seminorms:
the whole-space bounds (with the norm `‖u‖_{L^p} + [u]_{W^{α,p}}` on the right) are applied to an
extension of `u - c` for a suitable constant `c`.

* `fractionalSeminormOn_sub_const`: `[u - c]_{W^{α,p}(U)} = [u]_{W^{α,p}(U)}`;
* `fractionalSeminormOn_congr_of_eqOn`, `fractionalSeminormOn_le_univ_of_eqOn`: the seminorm on
  `U` only sees `u` on `U`, and is at most the seminorm on `ℝ^d` of any function equal to `u`
  on `U`;
* `exists_eLpNorm_sub_const_le_fractionalSeminormOn`: on a bounded measurable `U` of positive
  measure, some constant `c` gives `‖u - c‖_{L^p(U)} ≤ C(U, α, p, d) [u]_{W^{α,p}(U)}` for every
  measurable `u` (no integrability of `u` is assumed). With `D` a bound for `|x - y|` on `U`,
  `∫_U ∫_U |u(y) - u(x)|^p ≤ D^{d + αp} ∫_U ∫_U |u(x) - u(y)|^p / |x - y|^{d + αp}`, and `c = u(y₀)`
  for a point `y₀` where `∫_U |u(y₀) - u(x)|^p dx` is at most its average over `y₀ ∈ U`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Constants and restriction -/

/-- `[u - c]_{W^{α,p}(U)} = [u]_{W^{α,p}(U)}`. -/
theorem fractionalSeminormOn_sub_const (α : ℝ) (p : ℝ≥0∞) (U : Set (Vec d)) (u : Vec d → ℝ)
    (c : ℝ) : fractionalSeminormOn α p U (fun x => u x - c) = fractionalSeminormOn α p U u := by
  simp only [fractionalSeminormOn, sub_sub_sub_cancel_right]

/-- The seminorm on a measurable `U` only depends on the values on `U`. -/
theorem fractionalSeminormOn_congr_of_eqOn {α : ℝ} {p : ℝ≥0∞} {U : Set (Vec d)}
    (hU : MeasurableSet U) {v w : Vec d → ℝ} (h : EqOn v w U) :
    fractionalSeminormOn α p U v = fractionalSeminormOn α p U w := by
  unfold fractionalSeminormOn
  split_ifs
  · rw [Measure.prod_restrict]
    refine essSup_congr_ae ?_
    filter_upwards [ae_restrict_mem (hU.prod hU)] with q hq
    rw [h hq.1, h hq.2]
  · congr 2
    refine setLIntegral_congr_fun hU fun x hx => setLIntegral_congr_fun hU fun y hy => ?_
    rw [h hx, h hy]

/-- `[w]_{W^{α,p}(U)} ≤ [v]_{W^{α,p}(ℝ^d)}` if `v = w` on `U`. -/
theorem fractionalSeminormOn_le_univ_of_eqOn {α : ℝ} {p : ℝ≥0∞} {U : Set (Vec d)}
    (hU : MeasurableSet U) {v w : Vec d → ℝ} (h : EqOn v w U) :
    fractionalSeminormOn α p U w ≤ fractionalSeminormOn α p univ v := by
  rw [← fractionalSeminormOn_congr_of_eqOn hU h]
  exact fractionalSeminormOn_mono (subset_univ U) v

/-! ## The fractional Poincaré inequality on a bounded set -/

private theorem euclideanNorm_le_sqrt_mul_norm_b (v : Vec d) :
    euclideanNorm v ≤ Real.sqrt d * ‖v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (Nat.cast_nonneg d)]
  refine Real.sqrt_le_sqrt ?_
  calc euclideanSq v = ∑ k, v k * v k := rfl
    _ ≤ ∑ _k : Fin d, ‖v‖ ^ 2 := Finset.sum_le_sum fun k _ => by
        have h := norm_le_pi_norm v k
        rw [Real.norm_eq_abs] at h
        nlinarith [abs_nonneg (v k), abs_mul_abs_self (v k)]
    _ = d * ‖v‖ ^ 2 := by simp

private theorem eq_of_euclideanNorm_sub_eq_zero' {x y : Vec d} (h : euclideanNorm (x - y) = 0) :
    x = y := by
  rw [euclideanNorm_eq_norm_toLp, norm_eq_zero] at h
  exact sub_eq_zero.1 (by simpa using congrArg WithLp.ofLp h)

/-- A bounded set has a bound `D > 0` on the Euclidean distances of its points. -/
private theorem exists_euclideanNorm_sub_le_of_isBounded {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) :
    ∃ D : ℝ, 0 < D ∧ ∀ x ∈ U, ∀ y ∈ U, euclideanNorm (x - y) ≤ D := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff.1 hUb
  refine ⟨Real.sqrt d * |R| + 1, by positivity, fun x hx y hy => ?_⟩
  refine (euclideanNorm_le_sqrt_mul_norm_b (x - y)).trans ?_
  have h := hR hx hy
  rw [dist_eq_norm] at h
  nlinarith [Real.sqrt_nonneg (d : ℝ), le_abs_self R]

/-- **Fractional Poincaré inequality on a bounded set**: for `U` bounded, measurable, of positive
measure, `0 ≤ α < 1` and `p > 0`, there is `C` such that every measurable `u` has a constant `c`
with `‖u - c‖_{L^p(U)} ≤ C [u]_{W^{α,p}(U)}`. -/
theorem exists_eLpNorm_sub_const_le_fractionalSeminormOn {U : Set (Vec d)} (hU : MeasurableSet U)
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) {α p : ℝ} (hα : 0 ≤ α) (hα1 : α < 1)
    (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Vec d → ℝ, Measurable u → ∃ c : ℝ,
      eLpNorm (fun x => u x - c) (ENNReal.ofReal p) (volume.restrict U) ≤
        ENNReal.ofReal C * fractionalSeminormOn α (ENNReal.ofReal p) U u := by
  obtain ⟨D, hD, hDU⟩ := exists_euclideanNorm_sub_le_of_isBounded hUb
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  set s : ℝ := (d : ℝ) + α * p
  have hs : 0 ≤ s := by positivity
  set m : ℝ := (volume U).toReal
  have hm : 0 < m := ENNReal.toReal_pos hU0 hUt
  set C0 : ℝ := D ^ s / (m * (1 - α))
  have hC0 : 0 < C0 := by
    have : 0 < 1 - α := by linarith
    positivity
  refine ⟨C0 ^ (1 / p), by positivity, fun u hu => ?_⟩
  rw [fractionalSeminormOn_of_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  set F : Vec d → Vec d → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (|u x - u y| ^ p / euclideanNorm (x - y) ^ s)
  set S := ∫⁻ x in U, ∫⁻ y in U, F x y
  set J : Vec d → ℝ≥0∞ := fun y => ∫⁻ x in U, ‖u y - u x‖ₑ ^ p
  have hpt : ∀ x ∈ U, ∀ y ∈ U, ‖u x - u y‖ₑ ^ p ≤ ENNReal.ofReal (D ^ s) * F x y := by
    intro x hx y hy
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := div_rpow_le_mul_div_rpow (N := |u x - u y| ^ p) (b := 1) (by positivity)
      (Real.sqrt_nonneg _) hD hs (by rw [mul_one]; exact hDU x hx y hy) fun h0 => by
        rw [eq_of_euclideanNorm_sub_eq_zero' h0, sub_self, abs_zero, Real.zero_rpow hp.ne']
    rwa [Real.one_rpow, div_one] at h
  have hJS : ∫⁻ y in U, J y ≤ ENNReal.ofReal (D ^ s) * S := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hU fun y hy => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' hU fun x hx => hpt y hy x hx
  by_cases hS : S = ⊤
  · refine ⟨0, le_of_le_of_eq le_top ?_⟩
    have h1 : ENNReal.ofReal (1 - α) ≠ 0 := by simp [hα1]
    rw [hS, ENNReal.mul_top h1, ENNReal.top_rpow_of_pos (by positivity), ENNReal.mul_top]
    simpa using (by positivity : 0 < C0 ^ (1 / p))
  have hJm : AEMeasurable J (volume.restrict U) := by
    refine (Measurable.lintegral_prod_right' (f := fun q : Vec d × Vec d => ‖u q.1 - u q.2‖ₑ ^ p)
      ?_).aemeasurable
    exact ((hu.comp measurable_fst).sub (hu.comp measurable_snd)).enorm.pow_const p
  have hμ : volume.restrict U ≠ 0 := by
    rwa [Ne, Measure.restrict_eq_zero]
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hUt
  obtain ⟨y₀, hy₀⟩ := exists_le_laverage hμ hJm
  refine ⟨u y₀, ?_⟩
  have hL : eLpNorm (fun x => u x - u y₀) (ENNReal.ofReal p) (volume.restrict U) =
      J y₀ ^ (1 / p) := by
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
      (show Measurable fun x => u x - u y₀ from hu.sub measurable_const).aestronglyMeasurable,
      ENNReal.toReal_ofReal hp.le]
    show (∫⁻ x in U, ‖u x - u y₀‖ₑ ^ p) ^ (1 / p) = _
    congr 1
    exact lintegral_congr fun x => by rw [enorm_sub_rev]
  have hav : J y₀ ≤ ENNReal.ofReal (D ^ s) * S / volume U := by
    refine hy₀.trans ?_
    rw [laverage_eq, Measure.restrict_apply_univ]
    exact ENNReal.div_le_div_right hJS _
  have hkey : ENNReal.ofReal (D ^ s) * S / volume U =
      ENNReal.ofReal C0 * (ENNReal.ofReal (1 - α) * S) := by
    have h1 : C0 * (1 - α) = D ^ s / m := by
      have : (1 - α) ≠ 0 := by linarith
      show D ^ s / (m * (1 - α)) * (1 - α) = D ^ s / m
      rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero hm.ne' this) hm.ne']
      ring
    rw [← mul_assoc, ← ENNReal.ofReal_mul hC0.le, h1, ENNReal.ofReal_div_of_pos hm,
      ENNReal.ofReal_toReal hUt, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
  rw [hL, ← ENNReal.ofReal_rpow_of_nonneg hC0.le (by positivity),
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← hkey]
  exact ENNReal.rpow_le_rpow hav (by positivity)

end QSH
