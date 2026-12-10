import QuantitativeStochasticHomogenization.Ch08.Sec06.Corollary821

/-!
# Section 8.6: Corollary 8.21 in dimension 2, the inputs of (8.50)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
(8.50) (AKM.txt 19912–19920) and the proof of Corollary 8.21 (AKM.txt 21434–21435), erratum E3
of Section 8.6.

`ellipticGreen_sub_const_sub_homogenizedEllipticGreen_le_two` (`Corollary821.lean`) takes four
analytic facts as hypotheses. They are proved here, with the AKM text "The convergence of this
limit is a consequence of Nash's Hölder estimate" (19918–19919) filled by the decay of the
integrands (filled gap):

* the heat averages `(P(t, ·, y) ∗ Φ(1, ·))(0)` exist, are bounded by `sup Φ(1, ·)` (mass one,
  (E.4)) and are measurable in `t` (continuity of `P`, Proposition E.1);
* `Ḡ(w)` exists for `w ≠ 0` (`hasHomogenizedEllipticGreen_of_two`): `P̄(t, w) - (P̄(t, ·) ∗ Φ(1,
  ·))(0) = ∫ (P̄(t, w) - P̄(t, z)) Φ(1, -z) dz` is `O(t^{-(d+1)/2})` by the mean value theorem and
  the first moment of `Φ(1, ·)`;
* the limit defining `c(y)` exists: `(P̄(t, ·) - P(t, ·, y)) ∗ Φ(1, ·)` is `O(t^{-(d+1)/2} +
  t^{-β-d/2})` above the scale, by the mean value theorem for `P̄(t, ·) - P̄(t, · - y)` and (8.70);
* `ellipticGreen_sub_const_sub_homogenizedEllipticGreen_le_two_of_green`: (8.74) for `d = 2` with
  only the hypotheses of the case `d > 2`, (8.70) at every point, and the Green function.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem euclideanSq_nonneg_c821b (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem euclideanNorm_eq_norm_c821b (x : Vec d) :
    euclideanNorm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold euclideanNorm euclideanSq dot
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.norm_eq_abs, sq]

private theorem euclideanNorm_sub_le_c821b (x y : Vec d) :
    euclideanNorm (x - y) ≤ euclideanNorm x + euclideanNorm y := by
  rw [euclideanNorm_eq_norm_c821b, euclideanNorm_eq_norm_c821b, euclideanNorm_eq_norm_c821b,
    WithLp.toLp_sub]
  exact norm_sub_le _ _

private theorem euclideanSq_zero_sub_c821b (z : Vec d) : euclideanSq (0 - z) = euclideanSq z := by
  simp only [euclideanSq, dot, zero_sub, Pi.neg_apply, neg_mul_neg]

/-! ## The mask `Φ(1, ·)` -/

/-- `Φ(1, w) ⩽ (4π)^{-d/2}`. -/
private theorem euclideanHeatKernel_one_le (w : Vec d) :
    euclideanHeatKernel 1 w ≤ (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) := by
  unfold euclideanHeatKernel
  have hS := euclideanSq_nonneg_c821b w
  refine mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _) (Real.exp_le_one_iff.2 ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hS) (by norm_num)

theorem continuous_euclideanHeatKernel_one_sub :
    Continuous (fun z : Vec d => euclideanHeatKernel 1 (0 - z)) := by
  unfold euclideanHeatKernel euclideanSq dot
  fun_prop

/-- `z ↦ Φ(1, -z)` is integrable with mass one. -/
theorem integrable_euclideanHeatKernel_one_sub :
    Integrable (fun z : Vec d => euclideanHeatKernel 1 (0 - z)) ∧
      ∫ z : Vec d, euclideanHeatKernel 1 (0 - z) = 1 := by
  refine ⟨(integrable_euclideanHeatKernel one_pos).comp_sub_left 0, ?_⟩
  rw [integral_sub_left_eq_self (fun z : Vec d => euclideanHeatKernel 1 z) (μ := volume) 0]
  exact integral_euclideanHeatKernel one_pos

/-- **A bounded function against `Φ(1, ·)`**: if `|f| ⩽ B`, then `f Φ(1, -·)` is integrable and
`|∫ f(z) Φ(1, -z) dz| ⩽ B`. -/
theorem abs_integral_mul_heatKernelOne_le_of_bound {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f volume) {B : ℝ} (hB : ∀ z, |f z| ≤ B) :
    Integrable (fun z => f z * euclideanHeatKernel 1 (0 - z)) ∧
      |∫ z, f z * euclideanHeatKernel 1 (0 - z)| ≤ B := by
  obtain ⟨hΦi, hΦ1⟩ := integrable_euclideanHeatKernel_one_sub (d := d)
  have hi : Integrable (fun z => f z * euclideanHeatKernel 1 (0 - z)) :=
    hΦi.bdd_mul hf (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hB z)
  refine ⟨hi, ?_⟩
  calc |∫ z, f z * euclideanHeatKernel 1 (0 - z)|
      ≤ ∫ z, |f z * euclideanHeatKernel 1 (0 - z)| := abs_integral_le_integral_abs
    _ ≤ ∫ z, B * euclideanHeatKernel 1 (0 - z) := by
        refine integral_mono hi.abs (hΦi.const_mul B) fun z => ?_
        have hΦ := euclideanHeatKernel_nonneg (t := 1) zero_le_one (0 - z)
        rw [abs_mul, abs_of_nonneg hΦ]
        exact mul_le_mul_of_nonneg_right (hB z) hΦ
    _ = B := by rw [integral_const_mul, hΦ1, mul_one]

/-- **An integrable function against `Φ(1, ·)`**: `f Φ(1, -·)` is integrable and
`|∫ f(z) Φ(1, -z) dz| ⩽ (4π)^{-d/2} ∫ |f|`. -/
theorem abs_integral_mul_heatKernelOne_le_of_integrable {f : Vec d → ℝ} (hf : Integrable f) :
    Integrable (fun z => f z * euclideanHeatKernel 1 (0 - z)) ∧
      |∫ z, f z * euclideanHeatKernel 1 (0 - z)| ≤
        (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) * ∫ z, |f z| := by
  have hb : ∀ z : Vec d, ‖euclideanHeatKernel 1 (0 - z)‖ ≤ (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) :=
    fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (euclideanHeatKernel_nonneg zero_le_one _)]
      exact euclideanHeatKernel_one_le _
  have hi : Integrable (fun z => f z * euclideanHeatKernel 1 (0 - z)) :=
    hf.mul_bdd continuous_euclideanHeatKernel_one_sub.aestronglyMeasurable
      (Eventually.of_forall hb)
  refine ⟨hi, ?_⟩
  calc |∫ z, f z * euclideanHeatKernel 1 (0 - z)|
      ≤ ∫ z, |f z * euclideanHeatKernel 1 (0 - z)| := abs_integral_le_integral_abs
    _ ≤ ∫ z, (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) * |f z| := by
        refine integral_mono hi.abs (hf.abs.const_mul _) fun z => ?_
        have h := hb z
        rw [Real.norm_eq_abs] at h
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
    _ = _ := integral_const_mul _ _

/-- **The first moment of `Φ(1, ·)`**: `z ↦ |z| Φ(1, -z)` is integrable (Gaussian absorption
`|z| e^{-|z|²/4} ⩽ 2 e^{-|z|²/8}`). -/
theorem integrable_euclideanNorm_mul_heatKernelOne :
    Integrable (fun z : Vec d => euclideanNorm z * euclideanHeatKernel 1 (0 - z)) := by
  set c : ℝ := 2 * (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) * ((4 * Real.pi * 2) ^ (-(d : ℝ) / 2))⁻¹
  have h2 : Integrable (fun z : Vec d => c * euclideanHeatKernel 2 (0 - z)) :=
    ((integrable_euclideanHeatKernel two_pos).comp_sub_left 0).const_mul c
  refine h2.mono' ((show Continuous (fun z : Vec d => euclideanNorm z) by
    unfold euclideanNorm euclideanSq dot; fun_prop).aestronglyMeasurable.mul
    continuous_euclideanHeatKernel_one_sub.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
  have hS := euclideanSq_nonneg_c821b z
  set S := euclideanSq z with hSdef
  have hn : euclideanNorm z = Real.sqrt S := rfl
  have hn0 : 0 ≤ Real.sqrt S := Real.sqrt_nonneg _
  have hn2 : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS
  have hΦ1 : 0 ≤ euclideanHeatKernel 1 (0 - z) := euclideanHeatKernel_nonneg zero_le_one _
  rw [Real.norm_eq_abs, hn, abs_of_nonneg (mul_nonneg hn0 hΦ1)]
  unfold euclideanHeatKernel
  rw [euclideanSq_zero_sub_c821b, ← hSdef]
  have hp1 : 0 < (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hp2 : 0 < (4 * Real.pi * 2) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hkey : Real.sqrt S ≤ 2 * Real.exp (S / 8) := by
    nlinarith [Real.add_one_le_exp (S / 8), sq_nonneg (Real.sqrt S / 2 - 1)]
  have hexp : Real.sqrt S * Real.exp (-S / (4 * 1)) ≤ 2 * Real.exp (-S / (4 * 2)) := by
    calc Real.sqrt S * Real.exp (-S / (4 * 1)) ≤ 2 * Real.exp (S / 8) * Real.exp (-S / (4 * 1)) :=
          mul_le_mul_of_nonneg_right hkey (Real.exp_pos _).le
      _ = 2 * Real.exp (-S / (4 * 2)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  calc Real.sqrt S * ((4 * Real.pi * 1) ^ (-(d : ℝ) / 2) * Real.exp (-S / (4 * 1)))
      = (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) * (Real.sqrt S * Real.exp (-S / (4 * 1))) := by ring
    _ ≤ (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) * (2 * Real.exp (-S / (4 * 2))) :=
        mul_le_mul_of_nonneg_left hexp hp1.le
    _ = c * ((4 * Real.pi * 2) ^ (-(d : ℝ) / 2) * Real.exp (-S / (4 * 2))) := by
        simp only [c]
        field_simp

/-! ## Measurability in time -/

/-- **The heat average at the origin is measurable in `t`** when `(t, z) ↦ F(t, z)` is. -/
theorem aestronglyMeasurable_heatAverage {F : ℝ → Vec d → ℝ}
    (hF : AEStronglyMeasurable (fun p : ℝ × Vec d => F p.1 p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume)) :
    AEStronglyMeasurable (fun t => ∫ z, F t z * euclideanHeatKernel 1 (0 - z))
      (volume.restrict (Ioi 0)) := by
  have hΦ : AEStronglyMeasurable (fun p : ℝ × Vec d => euclideanHeatKernel 1 (0 - p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    (continuous_euclideanHeatKernel_one_sub.comp continuous_snd).aestronglyMeasurable
  exact (hF.mul hΦ).integral_prod_right'

/-- `(t, z) ↦ P(t, z, y)` is measurable on `(0, ∞) × ℝ^d` (continuity, Proposition E.1). -/
theorem aestronglyMeasurable_timeGreen_prod {Λ : ℝ} {a : CoefficientField d Λ}
    {P : ℝ → Vec d → Vec d → ℝ} {DxP DyP : ℝ → Vec d → Vec d → Vec d}
    (hP : IsParabolicGreenFunction a P DxP DyP) (y : Vec d) :
    AEStronglyMeasurable (fun p : ℝ × Vec d => P p.1 p.2 y)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hc : ContinuousOn (fun p : ℝ × Vec d => P p.1 p.2 y) (Ioi 0 ×ˢ univ) :=
    hP.continuousOn.comp (f := fun p : ℝ × Vec d => (p.1, p.2, y)) (by fun_prop)
      (fun p hp => ⟨hp.1, mem_univ _⟩)
  have hμ : (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Vec d)) =
      ((volume : Measure ℝ).prod (volume : Measure (Vec d))).restrict (Ioi 0 ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hμ]
  exact hc.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)

theorem measurable_homogenizedHeatKernel_prod (A : Mat d) :
    Measurable (fun p : ℝ × Vec d => homogenizedHeatKernel A p.1 p.2) := by
  unfold homogenizedHeatKernel dot
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

/-! ## The heat averages of `P` and `P̄` -/

/-- `P̄(t, ·)` is integrable with `∫ |P̄(t, ·)| = 1`, and its heat average at the origin is at most
`(4π)^{-d/2}`. -/
theorem homogenizedHeatKernel_heatAverage_le {A : Mat d} (hsymm : A.transpose = A) {Λ' : ℝ}
    (hA : HomogenizedMatrixBounds A Λ') {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ'⁻¹) {t : ℝ} (ht : 0 < t) :
    Integrable (fun z => homogenizedHeatKernel A t z * euclideanHeatKernel 1 (0 - z)) ∧
      |∫ z, homogenizedHeatKernel A t z * euclideanHeatKernel 1 (0 - z)| ≤
        (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) := by
  obtain ⟨Kb, -, hb⟩ := exists_homogenizedHeatKernel_le_gaussianDecay (d := d) hα
  have hi := integrable_homogenizedHeatKernel hsymm hA ht
  obtain ⟨h1, h2⟩ := abs_integral_mul_heatKernelOne_le_of_integrable hi
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  have habs : ∫ z, |homogenizedHeatKernel A t z| = 1 := by
    rw [← integral_homogenizedHeatKernel hsymm hA ht]
    exact integral_congr_ae (Eventually.of_forall fun z =>
      abs_of_nonneg (hb A hsymm hA t ht z).1)
  rw [habs, mul_one]

/-- `P(t, ·, y) Φ(1, -·)` is integrable and its integral is at most `(4π)^{-d/2}` ((E.4)). -/
theorem green_heatAverage_le {Λ : ℝ} {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
    {DxP DyP : ℝ → Vec d → Vec d → Vec d} (hP : IsParabolicGreenFunction a P DxP DyP) {t : ℝ}
    (ht : 0 < t) (y : Vec d) :
    Integrable (fun z => P t z y * euclideanHeatKernel 1 (0 - z)) ∧
      |∫ z, P t z y * euclideanHeatKernel 1 (0 - z)| ≤ (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) := by
  obtain ⟨h1, h2⟩ := abs_integral_mul_heatKernelOne_le_of_integrable (integrable_green_slice hP ht
      y)
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  have habs : ∫ z, |P t z y| = 1 := by
    rw [← integral_green_fst_eq_one hP ht y]
    exact integral_congr_ae (Eventually.of_forall fun z => abs_of_nonneg (hP.nonneg t ht z y))
  rw [habs, mul_one]

/-- **`hPci`**: `t ↦ (P(t, ·, y) ∗ Φ(1, ·))(0)` is integrable on `(0, T)`. -/
theorem intervalIntegrable_green_heatAverage {Λ : ℝ} {a : CoefficientField d Λ}
    {P : ℝ → Vec d → Vec d → ℝ} {DxP DyP : ℝ → Vec d → Vec d → Vec d}
    (hP : IsParabolicGreenFunction a P DxP DyP) (y : Vec d) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => ∫ z, P t z y * euclideanHeatKernel 1 (0 - z)) volume 0 T := by
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 ?_
  refine Integrable.mono'
    (integrableOn_const measure_Ioc_lt_top.ne (C := (4 * Real.pi * 1) ^ (-(d : ℝ) / 2)))
    ((aestronglyMeasurable_heatAverage (aestronglyMeasurable_timeGreen_prod hP y)).mono_set
      Ioc_subset_Ioi_self) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
  rw [Real.norm_eq_abs]
  exact (green_heatAverage_le hP ht.1 y).2

/-! ## The mean value theorem for `P̄(t, ·)` -/

theorem gaussianDecay_le_zero {α t : ℝ} (hα : 0 ≤ α) (ht : 0 < t) (w : Vec d) :
    gaussianDecay α t w ≤ t ^ (-(d : ℝ) / 2) := by
  unfold gaussianDecay
  refine mul_le_of_le_one_right (Real.rpow_nonneg ht.le _) (Real.exp_le_one_iff.2 ?_)
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.2 (mul_nonneg hα (euclideanSq_nonneg_c821b w))) (by positivity)

/-- **`|P̄(t, a) - P̄(t, b)| ⩽ d C₁ |a - b| t^{-(d+1)/2}`** when `√t |∂_kP̄(t, ·)| ⩽ C₁ t^{-d/2}
exp(-α|·|²/(4t))`: the mean value theorem on the segment `[b, a]` (as in
`abs_homogenizedHeatKernel_sub_le` of `Theorem820SecondTerm.lean`, with the exponent `0`). -/
theorem abs_homogenizedHeatKernel_sub_le_rpow {A : Mat d} {α t C₁ : ℝ} (hα : 0 ≤ α) (ht : 0 < t)
    (hC₁ : 0 ≤ C₁)
    (hD : ∀ (w : Vec d) (k : Fin d),
      Real.sqrt t * |coordinateDerivative k (homogenizedHeatKernel A t) w| ≤
        C₁ * gaussianDecay α t w) (a b : Vec d) :
    |homogenizedHeatKernel A t a - homogenizedHeatKernel A t b| ≤
      (d : ℝ) * C₁ * euclideanNorm (a - b) * t ^ (-((d : ℝ) + 1) / 2) := by
  set v := a - b with hv
  set f := homogenizedHeatKernel A t with hf
  have hdiff : Differentiable ℝ f :=
    (contDiff_homogenizedHeatKernel A t).differentiable (by simp)
  set φ : ℝ → ℝ := fun s => f (b + s • v) with hφ
  have hderiv : ∀ s : ℝ, HasDerivAt φ (fderiv ℝ f (b + s • v) v) s := fun s => by
    have hline : HasDerivAt (fun s : ℝ => b + s • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add b
    exact (hdiff (b + s • v)).hasFDerivAt.comp_hasDerivAt s hline
  have hcont : ContinuousOn φ (Icc 0 1) :=
    (continuous_iff_continuousAt.2 fun s => (hderiv s).continuousAt).continuousOn
  obtain ⟨c, -, hslope⟩ := exists_hasDerivAt_eq_slope φ
    (fun s => fderiv ℝ f (b + s • v) v) one_pos hcont (fun s _ => hderiv s)
  have hφ1 : φ 1 = f a := by simp [hφ, hv]
  have hφ0 : φ 0 = f b := by simp [hφ]
  rw [hφ1, hφ0, sub_zero, div_one] at hslope
  rw [← hslope]
  set w := b + c • v
  have hvsum : v = ∑ k : Fin d, v k • (unitVector k : Vec d) := by
    ext i
    simp [unitVector, Finset.sum_apply, Pi.single_apply]
  have hsum : fderiv ℝ f w v = ∑ k : Fin d, v k * coordinateDerivative k f w := by
    conv_lhs => rw [hvsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  rw [hsum]
  have hsT : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hkey : t ^ (-((d : ℝ) + 1) / 2) = t ^ (-(d : ℝ) / 2) / Real.sqrt t := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub ht]
    congr 1
    ring
  have hk : ∀ k : Fin d, |v k * coordinateDerivative k f w| ≤
      euclideanNorm v * (C₁ * t ^ (-((d : ℝ) + 1) / 2)) := by
    intro k
    rw [abs_mul]
    refine mul_le_mul (abs_apply_le_euclideanNorm v k) ?_ (abs_nonneg _) (Real.sqrt_nonneg _)
    rw [hkey, mul_div_assoc', le_div_iff₀ hsT, mul_comm]
    exact (hD w k).trans (mul_le_mul_of_nonneg_left (gaussianDecay_le_zero hα ht w) hC₁)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ => hk k).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ## `Ḡ` in dimension 2 -/

/-- **The integrand of (8.50) for `Ḡ` is integrable on `(0, ∞)`** for `d ⩾ 2`, `w ≠ 0`: near
`t = 0` it is bounded by the Gaussian of `P̄` and `sup Φ(1, ·)`; for `t ⩾ 1`,
`|P̄(t, w) - (P̄(t, ·) ∗ Φ(1, ·))(0)| ⩽ d C₁ t^{-(d+1)/2} (|w| + ∫ |z| Φ(1, z) dz)`. -/
theorem integrableOn_homogenizedHeatKernel_sub_heatAverage (hd : 2 ≤ d) {A : Mat d}
    (hsymm : A.transpose = A) {Λ' : ℝ} (hA : HomogenizedMatrixBounds A Λ') {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ'⁻¹) {w : Vec d} (hw : 0 < euclideanNorm w) :
    IntegrableOn (fun t => homogenizedHeatKernel A t w -
      ∫ z, homogenizedHeatKernel A t z * euclideanHeatKernel 1 (0 - z)) (Ioi 0) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨Kb, hKb, hb⟩ := exists_homogenizedHeatKernel_le_gaussianDecay (d := d) hα
  obtain ⟨C₁, hC₁, hD⟩ := exists_coordinateDerivative_homogenizedHeatKernel_le_gaussianDecay
    (d := d) hα
  set M := (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) with hM
  have hBm : AEStronglyMeasurable (fun t => ∫ z, homogenizedHeatKernel A t z *
      euclideanHeatKernel 1 (0 - z)) (volume.restrict (Ioi 0)) :=
    aestronglyMeasurable_heatAverage
      (measurable_homogenizedHeatKernel_prod A).aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun t => homogenizedHeatKernel A t w -
      ∫ z, homogenizedHeatKernel A t z * euclideanHeatKernel 1 (0 - z)) (volume.restrict (Ioi 0)) :=
    (measurable_homogenizedHeatKernel_time A w).aestronglyMeasurable.sub hBm
  set m₁ := ∫ z : Vec d, euclideanNorm z * euclideanHeatKernel 1 (0 - z) with hm₁
  obtain ⟨hΦi, hΦ1⟩ := integrable_euclideanHeatKernel_one_sub (d := d)
  have hmi := integrable_euclideanNorm_mul_heatKernelOne (d := d)
  -- large times
  have hlarge : ∀ t : ℝ, 0 < t → |homogenizedHeatKernel A t w -
      ∫ z, homogenizedHeatKernel A t z * euclideanHeatKernel 1 (0 - z)| ≤
      (d : ℝ) * C₁ * (euclideanNorm w + m₁) * t ^ (-((d : ℝ) + 1) / 2) := by
    intro t ht
    obtain ⟨hBi, -⟩ := homogenizedHeatKernel_heatAverage_le hsymm hA hα ht
    have hrep : homogenizedHeatKernel A t w -
        ∫ z, homogenizedHeatKernel A t z * euclideanHeatKernel 1 (0 - z) =
        ∫ z, (homogenizedHeatKernel A t w - homogenizedHeatKernel A t z) *
          euclideanHeatKernel 1 (0 - z) := by
      simp_rw [sub_mul]
      rw [integral_sub (hΦi.const_mul _) hBi, integral_const_mul, hΦ1, mul_one]
    rw [hrep]
    set k := (d : ℝ) * C₁ * t ^ (-((d : ℝ) + 1) / 2) with hk
    have hk0 : 0 ≤ k := by positivity
    have hpt : ∀ z : Vec d, |(homogenizedHeatKernel A t w - homogenizedHeatKernel A t z) *
        euclideanHeatKernel 1 (0 - z)| ≤
        k * euclideanNorm w * euclideanHeatKernel 1 (0 - z) +
          k * (euclideanNorm z * euclideanHeatKernel 1 (0 - z)) := by
      intro z
      have hΦ := euclideanHeatKernel_nonneg (t := 1) zero_le_one (0 - z)
      have h1 := abs_homogenizedHeatKernel_sub_le_rpow hα.1.le ht hC₁ (hD A hsymm hA t ht) w z
      have h2 := euclideanNorm_sub_le_c821b w z
      rw [abs_mul, abs_of_nonneg hΦ]
      calc |homogenizedHeatKernel A t w - homogenizedHeatKernel A t z| *
            euclideanHeatKernel 1 (0 - z)
          ≤ (k * (euclideanNorm w + euclideanNorm z)) * euclideanHeatKernel 1 (0 - z) := by
            refine mul_le_mul_of_nonneg_right (h1.trans ?_) hΦ
            rw [hk]
            have := mul_le_mul_of_nonneg_left h2 (by positivity :
              0 ≤ (d : ℝ) * C₁ * t ^ (-((d : ℝ) + 1) / 2))
            nlinarith [this]
        _ = _ := by ring
    have hdi : Integrable (fun z => (homogenizedHeatKernel A t w - homogenizedHeatKernel A t z) *
        euclideanHeatKernel 1 (0 - z)) :=
      ((hΦi.const_mul (homogenizedHeatKernel A t w)).sub hBi).congr
        (Eventually.of_forall fun z => by simp only [Pi.sub_apply]; ring)
    have hint : Integrable (fun z => k * euclideanNorm w * euclideanHeatKernel 1 (0 - z) +
        k * (euclideanNorm z * euclideanHeatKernel 1 (0 - z))) :=
      (hΦi.const_mul _).add (hmi.const_mul _)
    calc |∫ z, (homogenizedHeatKernel A t w - homogenizedHeatKernel A t z) *
          euclideanHeatKernel 1 (0 - z)|
        ≤ ∫ z, |(homogenizedHeatKernel A t w - homogenizedHeatKernel A t z) *
          euclideanHeatKernel 1 (0 - z)| := abs_integral_le_integral_abs
      _ ≤ ∫ z, (k * euclideanNorm w * euclideanHeatKernel 1 (0 - z) +
          k * (euclideanNorm z * euclideanHeatKernel 1 (0 - z))) :=
          integral_mono hdi.abs hint hpt
      _ = (d : ℝ) * C₁ * (euclideanNorm w + m₁) * t ^ (-((d : ℝ) + 1) / 2) := by
          rw [integral_add (hΦi.const_mul _) (hmi.const_mul _), integral_const_mul,
            integral_const_mul, hΦ1, ← hm₁, hk]
          ring
  -- small times
  have hsmall : IntegrableOn (fun t => homogenizedHeatKernel A t w -
      ∫ z, homogenizedHeatKernel A t z * euclideanHeatKernel 1 (0 - z)) (Ioc 0 1) := by
    refine Integrable.mono' (((integrableOn_gaussianDecay_Ioc (T := 1) (by omega)
      hα.1 hw).const_mul Kb).add (integrableOn_const measure_Ioc_lt_top.ne (C := M)))
      (hm.mono_set Ioc_subset_Ioi_self) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs]
    have h1 := (hb A hsymm hA t ht.1 w)
    have h2 := (homogenizedHeatKernel_heatAverage_le hsymm hA hα ht.1).2
    simp only [Pi.add_apply]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg h1.1]
    linarith [h1.2, hM]
  have hbig : IntegrableOn (fun t => homogenizedHeatKernel A t w -
      ∫ z, homogenizedHeatKernel A t z * euclideanHeatKernel 1 (0 - z)) (Ioi 1) := by
    refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (by linarith : -((d : ℝ) + 1) / 2 < -1)
      one_pos).const_mul ((d : ℝ) * C₁ * (euclideanNorm w + m₁)))
      (hm.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs]
    exact hlarge t (zero_lt_one.trans ht)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hsmall.union hbig

/-- **`Ḡ(w)` exists in dimension 2** (`hGb`), `w ≠ 0`: the integrand of (8.50) is integrable on
`(0, ∞)` (`integrableOn_homogenizedHeatKernel_sub_heatAverage`), so the limit exists. -/
theorem hasHomogenizedEllipticGreen_of_two (hd : d = 2) {A : Mat d} (hsymm : A.transpose = A)
    {Λ' : ℝ} (hA : HomogenizedMatrixBounds A Λ') {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ'⁻¹) {w : Vec d}
    (hw : 0 < euclideanNorm w) : HasHomogenizedEllipticGreen A w := by
  have hnd : ¬ (2 < d) := by omega
  have hint := integrableOn_homogenizedHeatKernel_sub_heatAverage (by omega) hsymm hA hα hw
  rw [HasHomogenizedEllipticGreen, HasEllipticGreenOf, ite_eq_right_of_eq_false _ _ (eq_false hnd)]
  simp only [sub_zero]
  refine ⟨fun t ht => (homogenizedHeatKernel_heatAverage_le hsymm hA hα ht).1, fun T hT => ?_,
    _, intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id⟩
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2
    (hint.mono_set Ioc_subset_Ioi_self)

/-! ## The constant `c(y)` in dimension 2 -/

/-- **The integrand of `c(y)` is integrable on `(0, ∞)`** (`hc`), for `d ⩾ 2`: it is bounded by
`2 sup Φ(1, ·)` and, for `√t ⩾ ρ`, by `d C₁ |y| t^{-(d+1)/2} + K t^{-β-d/2}`
(`P̄(t, z) - P̄(t, z - y)` by the mean value theorem, `P̄(t, z - y) - P(t, z, y)` by (8.70)). -/
theorem integrableOn_heatAverage_homogenized_sub_green (hd : 2 ≤ d) {Λ : ℝ}
    {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ} {DxP DyP : ℝ → Vec d → Vec d → Vec d}
    (hP : IsParabolicGreenFunction a P DxP DyP) {A : Mat d} (hsymm : A.transpose = A) {Λ' : ℝ}
    (hA : HomogenizedMatrixBounds A Λ') {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ'⁻¹) {y : Vec d}
    {β ρ K : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (h870 : ∀ t : ℝ, 0 < t → ρ ≤ Real.sqrt t → ∀ z : Vec d,
      |P t z y - homogenizedHeatKernel A t (z - y)| ≤ K * t ^ (-β) * gaussianDecay α t (z - y)) :
    IntegrableOn (fun t => (∫ z, homogenizedHeatKernel A t z * euclideanHeatKernel 1 (0 - z)) -
      ∫ z, P t z y * euclideanHeatKernel 1 (0 - z)) (Ioi 0) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C₁, hC₁, hD⟩ := exists_coordinateDerivative_homogenizedHeatKernel_le_gaussianDecay
    (d := d) hα
  set M := (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) with hM
  have hm : AEStronglyMeasurable (fun t =>
      (∫ z, homogenizedHeatKernel A t z * euclideanHeatKernel 1 (0 - z)) -
        ∫ z, P t z y * euclideanHeatKernel 1 (0 - z)) (volume.restrict (Ioi 0)) :=
    (aestronglyMeasurable_heatAverage
      (measurable_homogenizedHeatKernel_prod A).aestronglyMeasurable).sub
      (aestronglyMeasurable_heatAverage (aestronglyMeasurable_timeGreen_prod hP y))
  have hsmall : IntegrableOn (fun t =>
      (∫ z, homogenizedHeatKernel A t z * euclideanHeatKernel 1 (0 - z)) -
        ∫ z, P t z y * euclideanHeatKernel 1 (0 - z)) (Ioc 0 (ρ ^ 2)) := by
    refine Integrable.mono' (integrableOn_const measure_Ioc_lt_top.ne (C := M + M))
      (hm.mono_set Ioc_subset_Ioi_self) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs]
    have h1 := (homogenizedHeatKernel_heatAverage_le hsymm hA hα ht.1).2
    have h2 := (green_heatAverage_le hP ht.1 y).2
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hlarge : ∀ t : ℝ, ρ ^ 2 < t →
      |(∫ z, homogenizedHeatKernel A t z * euclideanHeatKernel 1 (0 - z)) -
        ∫ z, P t z y * euclideanHeatKernel 1 (0 - z)| ≤
      (d : ℝ) * C₁ * euclideanNorm y * t ^ (-((d : ℝ) + 1) / 2) + K * t ^ (-β - (d : ℝ) / 2) := by
    intro t ht
    have ht0 : 0 < t := (sq_nonneg ρ).trans_lt ht
    have hρt : ρ ≤ Real.sqrt t := by
      rw [← Real.sqrt_sq hρ.le]
      exact Real.sqrt_le_sqrt ht.le
    obtain ⟨hBi, -⟩ := homogenizedHeatKernel_heatAverage_le hsymm hA hα ht0
    obtain ⟨hPi, -⟩ := green_heatAverage_le hP ht0 y
    rw [← integral_sub hBi hPi]
    simp_rw [← sub_mul]
    have hfm : AEStronglyMeasurable (fun z => homogenizedHeatKernel A t z - P t z y) volume :=
      (integrable_homogenizedHeatKernel hsymm hA ht0).aestronglyMeasurable.sub
        (integrable_green_slice hP ht0 y).aestronglyMeasurable
    refine (abs_integral_mul_heatKernelOne_le_of_bound hfm fun z => ?_).2
    have h1 := abs_homogenizedHeatKernel_sub_le_rpow hα.1.le ht0 hC₁ (hD A hsymm hA t ht0) z (z - y)
    rw [sub_sub_cancel] at h1
    have h2 := h870 t ht0 hρt z
    have h3 : K * t ^ (-β) * gaussianDecay α t (z - y) ≤ K * t ^ (-β - (d : ℝ) / 2) := by
      have e : t ^ (-β - (d : ℝ) / 2) = t ^ (-β) * t ^ (-(d : ℝ) / 2) := by
        rw [← Real.rpow_add ht0]
        congr 1
        ring
      rw [e, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (gaussianDecay_le_zero hα.1.le ht0 _) (Real.rpow_nonneg ht0.le _)) hK
    calc |homogenizedHeatKernel A t z - P t z y|
        ≤ |homogenizedHeatKernel A t z - homogenizedHeatKernel A t (z - y)| +
          |P t z y - homogenizedHeatKernel A t (z - y)| := by
          rw [abs_sub_comm (P t z y)]
          exact abs_sub_le _ _ _
      _ ≤ _ := add_le_add h1 (h2.trans h3)
  have hbig : IntegrableOn (fun t =>
      (∫ z, homogenizedHeatKernel A t z * euclideanHeatKernel 1 (0 - z)) -
        ∫ z, P t z y * euclideanHeatKernel 1 (0 - z)) (Ioi (ρ ^ 2)) := by
    have hρ2 : 0 < ρ ^ 2 := by positivity
    refine Integrable.mono'
      (((integrableOn_Ioi_rpow_of_lt (by linarith : -((d : ℝ) + 1) / 2 < -1) hρ2).const_mul
        ((d : ℝ) * C₁ * euclideanNorm y)).add
        ((integrableOn_Ioi_rpow_of_lt (by linarith : -β - (d : ℝ) / 2 < -1) hρ2).const_mul K))
      (hm.mono_set (Ioi_subset_Ioi hρ2.le)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs]
    exact hlarge t ht
  rw [← Ioc_union_Ioi_eq_Ioi (sq_nonneg ρ)]
  exact hsmall.union hbig

/-! ## (8.74) in dimension 2 for the Green function -/

/-- **(8.74) for `d = 2`** (AKM 21434–21435; ROUTE DEVIATION, erratum E3 of Section 8.6, as in
`ellipticGreen_sub_const_sub_homogenizedEllipticGreen_le_two`), with the inputs of (8.50) proved:
for the Green function `P` of `a` (`IsParabolicGreenFunction`), `aBar` symmetric with
`HomogenizedMatrixBounds aBar Λ'`, `α ∈ (0, Λ'⁻¹)`, (8.47) for `P` at `(x, y)`, the Gaussian bound
of `P̄`, and (8.70) at every point `z` above `ρ`, `G(x, y)` exists and
`|G(x, y) - c(y) - Ḡ(x - y)|` has the bound of the case `d > 2`, with the small-time term written
out. -/
theorem ellipticGreen_sub_const_sub_homogenizedEllipticGreen_le_two_of_green (hd : d = 2)
    {Λ : ℝ} {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
    {DxP DyP : ℝ → Vec d → Vec d → Vec d} (hP : IsParabolicGreenFunction a P DxP DyP)
    {aBar : Mat d} (hsymm : aBar.transpose = aBar) {Λ' : ℝ} (hA : HomogenizedMatrixBounds aBar Λ')
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ'⁻¹) {x y : Vec d} {β ρ KA Kb K : ℝ}
    (hR : 0 < euclideanNorm (x - y)) (hβ : 0 < β) (hρ : 0 < ρ) (hKA : 0 ≤ KA) (hKb : 0 ≤ Kb)
    (hK : 0 ≤ K)
    (hNA : ∀ t : ℝ, 0 < t → |P t x y| ≤ KA * gaussianDecay α t (x - y))
    (hbar : ∀ t : ℝ, 0 < t → |homogenizedHeatKernel aBar t (x - y)| ≤
      Kb * gaussianDecay α t (x - y))
    (h870 : ∀ t : ℝ, 0 < t → ρ ≤ Real.sqrt t → ∀ z : Vec d,
      |P t z y - homogenizedHeatKernel aBar t (z - y)| ≤
        K * t ^ (-β) * gaussianDecay α t (z - y)) :
    HasEllipticGreenOf P x y ∧
      |ellipticGreenOf P x y - ellipticGreenConstantTwo P aBar y -
          homogenizedEllipticGreen aBar (x - y)| ≤
        K * (4 / α) ^ ((d : ℝ) / 2 + β - 1) * Real.Gamma ((d : ℝ) / 2 + β - 1) *
            euclideanNorm (x - y) ^ (-(2 * β)) * euclideanNorm (x - y) ^ (2 - (d : ℝ)) +
          (KA + Kb) * ∫ t in Ioc (0 : ℝ) (ρ ^ 2), gaussianDecay α t (x - y) := by
  have hcont : ContinuousOn (fun t => P t x y) (Ioi 0) :=
    hP.continuousOn.comp (f := fun t : ℝ => (t, x, y)) (by fun_prop) (fun t ht => ⟨ht, mem_univ _⟩)
  have hc := integrableOn_heatAverage_homogenized_sub_green (by omega) hP hsymm hA hα hβ hρ hK h870
  exact ellipticGreen_sub_const_sub_homogenizedEllipticGreen_le_two hd hcont hα.1 hR hβ hρ hKA hKb
    hK hNA hbar (fun t ht hρt => h870 t ht hρt x) (fun t ht => (green_heatAverage_le hP ht y).1)
    (fun T hT => intervalIntegrable_green_heatAverage hP y hT.le)
    (hasHomogenizedEllipticGreen_of_two hd hsymm hA hα hR)
    ⟨_, intervalIntegral_tendsto_integral_Ioi 0 hc tendsto_id⟩

/-- ROUTE DEVIATION (erratum E3 of Section 8.6 and erratum 8.21-small): **(8.74) for `d = 2`
above the scale `ρ^q`**, with the inputs of (8.50) proved: under the hypotheses of
`ellipticGreen_sub_const_sub_homogenizedEllipticGreen_le_two_of_green`, with `1 ⩽ ρ`, `q > 1` and
`ρ^q ⩽ R = |x - y|`, `G(x, y)` exists and `|G(x, y) - c(y) - Ḡ(x - y)| ⩽ C' R^{-δ'} R^{2-d}` with
the constants of `ellipticGreen_sub_homogenizedEllipticGreen_le_of_rpow_le`. -/
theorem ellipticGreen_sub_const_sub_homogenizedEllipticGreen_le_two_of_rpow_le (hd : d = 2)
    {Λ : ℝ} {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
    {DxP DyP : ℝ → Vec d → Vec d → Vec d} (hP : IsParabolicGreenFunction a P DxP DyP)
    {aBar : Mat d} (hsymm : aBar.transpose = aBar) {Λ' : ℝ} (hA : HomogenizedMatrixBounds aBar Λ')
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ'⁻¹) {x y : Vec d} {β ρ q KA Kb K : ℝ}
    (hR : 0 < euclideanNorm (x - y)) (hβ : 0 < β) (hρ : 1 ≤ ρ) (hq : 1 < q)
    (hρR : ρ ^ q ≤ euclideanNorm (x - y)) (hKA : 0 ≤ KA) (hKb : 0 ≤ Kb) (hK : 0 ≤ K)
    (hNA : ∀ t : ℝ, 0 < t → |P t x y| ≤ KA * gaussianDecay α t (x - y))
    (hbar : ∀ t : ℝ, 0 < t → |homogenizedHeatKernel aBar t (x - y)| ≤
      Kb * gaussianDecay α t (x - y))
    (h870 : ∀ t : ℝ, 0 < t → ρ ≤ Real.sqrt t → ∀ z : Vec d,
      |P t z y - homogenizedHeatKernel aBar t (z - y)| ≤
        K * t ^ (-β) * gaussianDecay α t (z - y)) :
    HasEllipticGreenOf P x y ∧
      |ellipticGreenOf P x y - ellipticGreenConstantTwo P aBar y -
          homogenizedEllipticGreen aBar (x - y)| ≤
        (K * (4 / α) ^ ((d : ℝ) / 2 + β - 1) * Real.Gamma ((d : ℝ) / 2 + β - 1) +
            (KA + Kb) * ((4 / α) ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2))) *
          euclideanNorm (x - y) ^ (-min (2 * β) (2 * (1 - 1 / q))) *
          euclideanNorm (x - y) ^ (2 - (d : ℝ)) := by
  have hd' : (d : ℝ) = 2 := by exact_mod_cast hd
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨h1, h3⟩ := ellipticGreen_sub_const_sub_homogenizedEllipticGreen_le_two_of_green hd hP
    hsymm hA hα hR hβ hρ0 hKA hKb hK hNA hbar h870
  refine ⟨h1, ?_⟩
  have hsmall := setIntegral_gaussianDecay_Ioc_le_of_rpow_le (by omega) hα.1 hR hρ0
    (by linarith) hρR
  have hR1 : 1 ≤ euclideanNorm (x - y) :=
    (Real.one_le_rpow hρ (by linarith)).trans hρR
  have hΓa : 0 < Real.Gamma ((d : ℝ) / 2 + β - 1) := Real.Gamma_pos_of_pos (by rw [hd']; linarith)
  have hΓ : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by rw [hd']; norm_num)
  have hα0 := hα.1
  refine h3.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hsmall (add_nonneg hKA hKb))).trans
    ?_)
  have hc := add_rpow_neg_le_of_one_le (R := euclideanNorm (x - y)) (a := 2 * β)
    (b := 2 * (1 - 1 / q)) (δ := min (2 * β) (2 * (1 - 1 / q))) (e := 2 - (d : ℝ)) hR1
    (min_le_left _ _) (min_le_right _ _)
    (by positivity : 0 ≤ K * (4 / α) ^ ((d : ℝ) / 2 + β - 1) * Real.Gamma ((d : ℝ) / 2 + β - 1))
    (by positivity : 0 ≤ (KA + Kb) * ((4 / α) ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2)))
  calc K * (4 / α) ^ ((d : ℝ) / 2 + β - 1) * Real.Gamma ((d : ℝ) / 2 + β - 1) *
          euclideanNorm (x - y) ^ (-(2 * β)) * euclideanNorm (x - y) ^ (2 - (d : ℝ)) +
        (KA + Kb) * ((4 / α) ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) *
          (euclideanNorm (x - y) ^ (-(2 * (1 - 1 / q))) * euclideanNorm (x - y) ^ (2 - (d : ℝ))))
      = K * (4 / α) ^ ((d : ℝ) / 2 + β - 1) * Real.Gamma ((d : ℝ) / 2 + β - 1) *
          euclideanNorm (x - y) ^ (-(2 * β)) * euclideanNorm (x - y) ^ (2 - (d : ℝ)) +
        (KA + Kb) * ((4 / α) ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2)) *
          (euclideanNorm (x - y) ^ (-(2 * (1 - 1 / q))) *
            euclideanNorm (x - y) ^ (2 - (d : ℝ))) := by ring
    _ ≤ _ := hc

end QSH
