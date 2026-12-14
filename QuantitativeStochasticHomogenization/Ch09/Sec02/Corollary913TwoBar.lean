import QuantitativeStochasticHomogenization.Ch08.Sec06.Corollary821Two

/-!
# Corollary 9.13 for `d = 2`: the integrand of `Ḡ` at the pole `y`

Armstrong–Kuusi–Mourrat, (8.50), AKM.txt 19913–19917. In `corollary_9_13_statement`, `Ḡ(x − y)` is
`ellipticGreenOf` of `P̄(t, x' − y')` at `(x, y)`, so (8.50) normalizes it by the heat average at
the pole `y`, `(P̄(t, · − y) ∗ Φ(1, ·))(0) = ∫ P̄(t, z − y) Φ(1, −z) dz`. Here:

* `homogenizedHeatKernel_heatAverage_pole_le`: that heat average exists and is at most `sup Φ(1, ·)`
  (`P̄(t, ·)` has mass one);
* `integrableOn_homogenizedGreenIntegrand_pole`: the integrand
  `P̄(t, x − y) − (P̄(t, · − y) ∗ Φ(1, ·))(0)` of (8.50) is integrable on `(0, ∞)` for `x ≠ y`. It
  is the integrand at the pole `0` (`integrableOn_homogenizedHeatKernel_sub_heatAverage`) minus the
  difference of the heat averages at `y` and at `0`, which is bounded by `2 sup Φ(1, ·)` and, by the
  mean value theorem, by `d C₁ |y| t^{-(d+1)/2}`.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

namespace Corollary913

variable {d : ℕ}

/-- `(t, z) ↦ P̄(t, z − y)` is measurable. -/
theorem measurable_homogenizedHeatKernel_pole (A : Mat d) (y : Vec d) :
    Measurable (fun p : ℝ × Vec d => homogenizedHeatKernel A p.1 (p.2 - y)) :=
  (measurable_homogenizedHeatKernel_prod A).comp
    (measurable_fst.prodMk (measurable_snd.sub measurable_const))

/-- `t ↦ (P̄(t, · − y) ∗ Φ(1, ·))(0)` is measurable on `(0, ∞)`. -/
theorem aestronglyMeasurable_homogenizedHeatAverage_pole (A : Mat d) (y : Vec d) :
    AEStronglyMeasurable
      (fun t => ∫ z, homogenizedHeatKernel A t (z - y) * euclideanHeatKernel 1 (0 - z))
      (volume.restrict (Ioi 0)) :=
  aestronglyMeasurable_heatAverage (F := fun t z => homogenizedHeatKernel A t (z - y))
    (measurable_homogenizedHeatKernel_pole A y).aestronglyMeasurable

/-- `P̄(t, · − y) Φ(1, −·)` is integrable and the absolute value of its integral is at most
`(4π)^{-d/2}`. -/
theorem homogenizedHeatKernel_heatAverage_pole_le {A : Mat d} (hsymm : A.transpose = A)
    {Λ' : ℝ} (hA : HomogenizedMatrixBounds A Λ') {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ'⁻¹) {t : ℝ}
    (ht : 0 < t) (y : Vec d) :
    Integrable (fun z => homogenizedHeatKernel A t (z - y) * euclideanHeatKernel 1 (0 - z)) ∧
      |∫ z, homogenizedHeatKernel A t (z - y) * euclideanHeatKernel 1 (0 - z)| ≤
        (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) := by
  obtain ⟨Kb, -, hb⟩ := exists_homogenizedHeatKernel_le_gaussianDecay (d := d) hα
  have hi : Integrable (fun z => homogenizedHeatKernel A t (z - y)) :=
    (integrable_homogenizedHeatKernel hsymm hA ht).comp_sub_right y
  obtain ⟨h1, h2⟩ := abs_integral_mul_heatKernelOne_le_of_integrable hi
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  have habs : ∫ z, |homogenizedHeatKernel A t (z - y)| = 1 := by
    rw [integral_sub_right_eq_self (fun z => |homogenizedHeatKernel A t z|) y,
      ← integral_homogenizedHeatKernel hsymm hA ht]
    exact integral_congr_ae (Eventually.of_forall fun z =>
      abs_of_nonneg (hb A hsymm hA t ht z).1)
  rw [habs, mul_one]

/-- The heat averages of `P̄(t, ·)` at the poles `y` and `0` differ by at most
`d C₁ |y| t^{-(d+1)/2}` (mean value theorem). -/
theorem abs_homogenizedHeatAverage_pole_sub_le {A : Mat d} (hsymm : A.transpose = A)
    {Λ' : ℝ} (hA : HomogenizedMatrixBounds A Λ') {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ'⁻¹) {C₁ : ℝ}
    (hC₁ : 0 ≤ C₁) (hD : ∀ t : ℝ, 0 < t → ∀ (w : Vec d) (k : Fin d),
      Real.sqrt t * |coordinateDerivative k (homogenizedHeatKernel A t) w| ≤
        C₁ * gaussianDecay α t w)
    {t : ℝ} (ht : 0 < t) (y : Vec d) :
    |(∫ z, homogenizedHeatKernel A t (z - y) * euclideanHeatKernel 1 (0 - z)) -
        ∫ z, homogenizedHeatKernel A t z * euclideanHeatKernel 1 (0 - z)| ≤
      (d : ℝ) * C₁ * euclideanNorm y * t ^ (-((d : ℝ) + 1) / 2) := by
  obtain ⟨hYi, -⟩ := homogenizedHeatKernel_heatAverage_pole_le hsymm hA hα ht y
  obtain ⟨h0i, -⟩ := homogenizedHeatKernel_heatAverage_le hsymm hA hα ht
  rw [← integral_sub hYi h0i]
  simp_rw [← sub_mul]
  have hfm : AEStronglyMeasurable
      (fun z => homogenizedHeatKernel A t (z - y) - homogenizedHeatKernel A t z) volume :=
    ((integrable_homogenizedHeatKernel hsymm hA ht).comp_sub_right y).aestronglyMeasurable.sub
      (integrable_homogenizedHeatKernel hsymm hA ht).aestronglyMeasurable
  refine (abs_integral_mul_heatKernelOne_le_of_bound hfm fun z => ?_).2
  have h1 := abs_homogenizedHeatKernel_sub_le_rpow hα.1.le ht hC₁ (hD t ht) z (z - y)
  rw [sub_sub_cancel] at h1
  rw [abs_sub_comm]
  exact h1

/-- **The integrand of (8.50) for `Ḡ` at the pole `y` is integrable on `(0, ∞)`**, `x ≠ y`,
`d ⩾ 2`. -/
theorem integrableOn_homogenizedGreenIntegrand_pole (hd : 2 ≤ d) {A : Mat d}
    (hsymm : A.transpose = A) {Λ' : ℝ} (hA : HomogenizedMatrixBounds A Λ') {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ'⁻¹) {x y : Vec d} (hxy : 0 < euclideanNorm (x - y)) :
    IntegrableOn (fun t => homogenizedHeatKernel A t (x - y) -
      ∫ z, homogenizedHeatKernel A t (z - y) * euclideanHeatKernel 1 (0 - z)) (Ioi 0) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C₁, hC₁, hD⟩ := exists_coordinateDerivative_homogenizedHeatKernel_le_gaussianDecay
    (d := d) hα
  set M := (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) with hM
  set D := fun t => (∫ z, homogenizedHeatKernel A t (z - y) * euclideanHeatKernel 1 (0 - z)) -
    ∫ z, homogenizedHeatKernel A t z * euclideanHeatKernel 1 (0 - z) with hDdef
  have hm : AEStronglyMeasurable D (volume.restrict (Ioi 0)) :=
    (aestronglyMeasurable_homogenizedHeatAverage_pole A y).sub
      (aestronglyMeasurable_heatAverage
        (measurable_homogenizedHeatKernel_prod A).aestronglyMeasurable)
  have hsmall : IntegrableOn D (Ioc 0 1) := by
    refine Integrable.mono' (integrableOn_const measure_Ioc_lt_top.ne (C := M + M))
      (hm.mono_set Ioc_subset_Ioi_self) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs]
    have h1 := (homogenizedHeatKernel_heatAverage_pole_le hsymm hA hα ht.1 y).2
    have h2 := (homogenizedHeatKernel_heatAverage_le hsymm hA hα ht.1).2
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hbig : IntegrableOn D (Ioi 1) := by
    refine Integrable.mono'
      ((integrableOn_Ioi_rpow_of_lt (by linarith : -((d : ℝ) + 1) / 2 < -1) one_pos).const_mul
        ((d : ℝ) * C₁ * euclideanNorm y))
      (hm.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs]
    exact abs_homogenizedHeatAverage_pole_sub_le hsymm hA hα hC₁ (hD A hsymm hA)
      (zero_lt_one.trans ht) y
  have hDi : IntegrableOn D (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hsmall.union hbig
  have h0 := integrableOn_homogenizedHeatKernel_sub_heatAverage hd hsymm hA hα hxy
  refine (h0.sub hDi).congr (Eventually.of_forall fun t => ?_)
  simp only [hDdef, Pi.sub_apply]
  ring

end Corollary913

end QSH
