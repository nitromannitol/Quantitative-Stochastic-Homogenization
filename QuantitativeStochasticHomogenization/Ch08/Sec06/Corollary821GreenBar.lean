import QuantitativeStochasticHomogenization.Ch08.Sec06.Corollary821Two
import QuantitativeStochasticHomogenization.Ch08.Sec06.Corollary821Gradient

/-!
# Section 8.6: Corollary 8.21, the bounds on `Ḡ` for (8.75)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
(8.49)–(8.50) (AKM.txt 19906–19920) and the proof of (8.75) by the elliptic analogue of Step 3
of the proof of Theorem 8.20 (AKM.txt 21443–21445 and 21274–21426). In that argument the role of (8.92) for `P̄` is played by the bounds
`|∇Ḡ(w)| ⩽ C |w|^{1-d}` and `|∇²Ḡ(w)| ⩽ C |w|^{-d}` and the expansion
`|Ḡ(w + v) - Ḡ(w) - ∇Ḡ(w)·v| ⩽ C |v|² |w|^{-d}` for `2|v| ⩽ |w|`. The print uses these without
proof (filled gap):

* `homogenizedGreenIntegrand`: the integrand of (8.49) (`d > 2`) or (8.50) (`d = 2`) at the pole
  `0`, so that `Ḡ(w) = ∫_0^∞ homogenizedGreenIntegrand A t w dt` for `w ≠ 0`
  (`homogenizedEllipticGreen_eq_setIntegral_integrand`);
* `coordinateDerivative_homogenizedEllipticGreen_of_two_le` and
  `coordinateDerivative_two_homogenizedEllipticGreen_of_two_le`: `∂_kḠ = ∫ ∂_kP̄` and
  `∂_i∂_kḠ = ∫ ∂_i∂_kP̄` for `d ⩾ 2` (the `Φ(1, ·)` term of (8.50) is constant in `w`);
* `abs_coordinateDerivative_homogenizedEllipticGreen_le`,
  `abs_coordinateDerivative_two_homogenizedEllipticGreen_le`: the two bounds;
* `abs_sub_le_of_coordinateDerivative_le_segment`, `abs_sub_sub_fderiv_le_of_coordinateDerivative_le`:
  the mean value theorem and the second-order expansion on a segment;
* `homogenizedEllipticGreen_segment_bounds`: their application to `Ḡ` (the three conjuncts: the
  mean value bound for `Ḡ`, for each `∂_kḠ`, and the second-order expansion of `Ḡ`).
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem euclideanSq_nonneg_c821h (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem euclideanNorm_eq_norm_c821h (x : Vec d) :
    euclideanNorm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold euclideanNorm euclideanSq dot
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.norm_eq_abs, sq]

private theorem euclideanNorm_sub_le_c821h (x y : Vec d) :
    euclideanNorm (x - y) ≤ euclideanNorm x + euclideanNorm y := by
  rw [euclideanNorm_eq_norm_c821h, euclideanNorm_eq_norm_c821h, euclideanNorm_eq_norm_c821h,
    WithLp.toLp_sub]
  exact norm_sub_le _ _

private theorem continuous_euclideanNorm_c821h : Continuous (fun z : Vec d => euclideanNorm z) := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

/-- On the segment `[w, w + v]` with `2|v| ⩽ |w|`, `|w + s v| ⩾ |w|/2`. -/
theorem half_le_euclideanNorm_add_smul {w v : Vec d} (hv : 2 * euclideanNorm v ≤ euclideanNorm w)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : euclideanNorm w / 2 ≤ euclideanNorm (w + s • v) := by
  have h1 := euclideanNorm_sub_le_c821h (w + s • v) (s • v)
  rw [add_sub_cancel_right, euclideanNorm_smul, abs_of_nonneg hs.1] at h1
  have h2 : s * euclideanNorm v ≤ euclideanNorm v :=
    mul_le_of_le_one_left (Real.sqrt_nonneg _) hs.2
  linarith

/-! ## The mean value theorem and the second-order expansion on a segment -/

/-- `|∑_k v_k g_k| ⩽ d B |v|` when every `|g_k| ⩽ B` (used for the directional derivative along a
segment). -/
private theorem abs_sum_mul_le_of_le_c821h {v : Vec d} {g : Fin d → ℝ} {B : ℝ} (hg : ∀ k, |g k| ≤ B) :
    |∑ k : Fin d, v k * g k| ≤ (d : ℝ) * B * euclideanNorm v := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hk : ∀ k : Fin d, |v k * g k| ≤ euclideanNorm v * B := fun k => by
    rw [abs_mul]
    exact mul_le_mul (abs_apply_le_euclideanNorm v k) (hg k) (abs_nonneg _) (Real.sqrt_nonneg _)
  refine (Finset.sum_le_sum fun k _ => hk k).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem hasDerivAt_segment {f : Vec d → ℝ} {w v : Vec d} {s : ℝ}
    (h : DifferentiableAt ℝ f (w + s • v)) :
    HasDerivAt (fun s : ℝ => f (w + s • v)) (fderiv ℝ f (w + s • v) v) s := by
  have hline : HasDerivAt (fun s : ℝ => w + s • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add w
  exact h.hasFDerivAt.comp_hasDerivAt s hline

/-- **The mean value theorem on a segment**: if `f` is differentiable on `[w, w + v]` with
`|∂_kf| ⩽ B` there, then `|f(w + v) - f(w)| ⩽ d B |v|`. -/
theorem abs_sub_le_of_coordinateDerivative_le_segment {f : Vec d → ℝ} {w v : Vec d} {B : ℝ}
    (hdiff : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f (w + s • v))
    (hB : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k : Fin d, |coordinateDerivative k f (w + s • v)| ≤ B) :
    |f (w + v) - f w| ≤ (d : ℝ) * B * euclideanNorm v := by
  have hcont : ContinuousOn (fun s : ℝ => f (w + s • v)) (Icc 0 1) := fun s hs =>
    (hasDerivAt_segment (hdiff s hs)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => f (w + s • v))
    (fun s => fderiv ℝ f (w + s • v) v) one_pos hcont
    (fun s hs => hasDerivAt_segment (hdiff s (Ioo_subset_Icc_self hs)))
  simp only [one_smul, zero_smul, add_zero, sub_zero, div_one] at hslope
  rw [← hslope, fderiv_apply_eq_sum_coordinateDerivative]
  exact abs_sum_mul_le_of_le_c821h (hB c (Ioo_subset_Icc_self hc))

/-- **The second-order expansion on a segment**: if `f` and its coordinate derivatives are
differentiable on `[w, w + v]`, with `|∂_i∂_kf| ⩽ B` there, then
`|f(w + v) - f(w) - ∇f(w)·v| ⩽ d² B |v|²`. -/
theorem abs_sub_sub_fderiv_le_of_coordinateDerivative_le {f : Vec d → ℝ} {w v : Vec d} {B : ℝ}
    (hdiff : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f (w + s • v))
    (hdiff2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k : Fin d,
      DifferentiableAt ℝ (coordinateDerivative k f) (w + s • v))
    (hB : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i k : Fin d,
      |coordinateDerivative i (coordinateDerivative k f) (w + s • v)| ≤ B) :
    |f (w + v) - f w - fderiv ℝ f w v| ≤ (d : ℝ) * ((d : ℝ) * B * euclideanNorm v) *
      euclideanNorm v := by
  set D := fderiv ℝ f w v
  have hg : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => f (w + s • v) - f w - s * D)
      (fderiv ℝ f (w + s • v) v - D) s := fun s hs => by
    exact ((hasDerivAt_segment (hdiff s hs)).sub_const (f w)).sub (hasDerivAt_mul_const D)
  have hcont : ContinuousOn (fun s : ℝ => f (w + s • v) - f w - s * D) (Icc 0 1) := fun s hs =>
    (hg s hs).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun s : ℝ => f (w + s • v) - f w - s * D) (fun s => fderiv ℝ f (w + s • v) v - D) one_pos
    hcont (fun s hs => hg s (Ioo_subset_Icc_self hs))
  simp only [one_smul, zero_smul, add_zero, sub_self, one_mul, zero_mul, sub_zero,
    div_one] at hslope
  rw [← hslope, fderiv_apply_eq_sum_coordinateDerivative,
    show D = _ from fderiv_apply_eq_sum_coordinateDerivative (χ := f) w v, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  refine abs_sum_mul_le_of_le_c821h fun k => ?_
  -- the coordinate derivative on the segment `[w, w + c v]`
  have hc' := Ioo_subset_Icc_self hc
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, s * c ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨mul_nonneg hs.1 hc'.1, (mul_le_mul hs.2 hc'.2 hc'.1 zero_le_one).trans (by norm_num)⟩
  have hpt : ∀ s : ℝ, w + s • (c • v) = w + (s * c) • v := fun s => by rw [smul_smul]
  have h := abs_sub_le_of_coordinateDerivative_le_segment (f := coordinateDerivative k f) (w := w)
    (v := c • v) (B := B) (fun s hs => by rw [hpt]; exact hdiff2 _ (hseg s hs) k)
    (fun s hs i => by rw [hpt]; exact hB _ (hseg s hs) i k)
  rw [euclideanNorm_smul, abs_of_nonneg hc'.1] at h
  refine h.trans ?_
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩ k k)
  have hn := Real.sqrt_nonneg (euclideanSq v)
  have : (d : ℝ) * B * (c * euclideanNorm v) ≤ (d : ℝ) * B * euclideanNorm v :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hn hc'.2) (by positivity)
  exact this

/-! ## The integrand of `Ḡ` -/

/-- **The integrand of (8.49)/(8.50) for `Ḡ`** at the pole `0`: `P̄(t, w)` if `d > 2`, and
`P̄(t, w) - (P̄(t, ·) ∗ Φ(1, ·))(0)` if `d ⩽ 2`. -/
def homogenizedGreenIntegrand (A : Mat d) (t : ℝ) (w : Vec d) : ℝ :=
  if 2 < d then homogenizedHeatKernel A t w
  else homogenizedHeatKernel A t w -
    ∫ z, homogenizedHeatKernel A t z * euclideanHeatKernel 1 (0 - z)

theorem homogenizedGreenIntegrand_eq_sub (A : Mat d) (t : ℝ) :
    ∃ c : ℝ, homogenizedGreenIntegrand A t = fun w => homogenizedHeatKernel A t w - c := by
  by_cases h : 2 < d
  · exact ⟨0, funext fun w => by simp [homogenizedGreenIntegrand, h]⟩
  · exact ⟨∫ z, homogenizedHeatKernel A t z * euclideanHeatKernel 1 (0 - z),
      funext fun w => by simp [homogenizedGreenIntegrand, h]⟩

theorem coordinateDerivative_homogenizedGreenIntegrand (A : Mat d) (t : ℝ) (k : Fin d)
    (w : Vec d) :
    coordinateDerivative k (homogenizedGreenIntegrand A t) w =
      coordinateDerivative k (homogenizedHeatKernel A t) w := by
  obtain ⟨c, hc⟩ := homogenizedGreenIntegrand_eq_sub A t
  rw [hc]
  unfold coordinateDerivative
  rw [fderiv_sub_const]

theorem differentiable_homogenizedGreenIntegrand (A : Mat d) (t : ℝ) :
    Differentiable ℝ (homogenizedGreenIntegrand A t) := by
  obtain ⟨c, hc⟩ := homogenizedGreenIntegrand_eq_sub A t
  rw [hc]
  exact ((contDiff_homogenizedHeatKernel A t).differentiable (by simp)).sub_const c

theorem aestronglyMeasurable_homogenizedGreenIntegrand (A : Mat d) (w : Vec d) :
    AEStronglyMeasurable (fun t => homogenizedGreenIntegrand A t w) (volume.restrict (Ioi 0)) := by
  by_cases h : 2 < d
  · simpa [homogenizedGreenIntegrand, h] using
      (measurable_homogenizedHeatKernel_time A w).aestronglyMeasurable
  · refine ((measurable_homogenizedHeatKernel_time A w).aestronglyMeasurable.sub
      (aestronglyMeasurable_heatAverage
        (measurable_homogenizedHeatKernel_prod A).aestronglyMeasurable)).congr
      (Eventually.of_forall fun t => ?_)
    simp [homogenizedGreenIntegrand, h]

/-- The integrand of `Ḡ` is integrable on `(0, ∞)` for `d ⩾ 2`, `w ≠ 0`. -/
theorem integrableOn_homogenizedGreenIntegrand (hd : 2 ≤ d) {A : Mat d} (hsymm : A.transpose = A)
    {Λ' : ℝ} (hA : HomogenizedMatrixBounds A Λ') {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ'⁻¹) {w : Vec d}
    (hw : 0 < euclideanNorm w) :
    IntegrableOn (fun t => homogenizedGreenIntegrand A t w) (Ioi 0) := by
  by_cases h : 2 < d
  · have hd' : (2 : ℝ) < d := by exact_mod_cast h
    obtain ⟨Kb, -, hb⟩ := exists_homogenizedHeatKernel_le_gaussianDecay (d := d) hα
    refine Integrable.mono'
      ((integral_rpow_mul_gaussianDecay (β := 0) hα.1 hw (by linarith)).1.const_mul Kb)
      (aestronglyMeasurable_homogenizedGreenIntegrand A w)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
    simp only [homogenizedGreenIntegrand, h, ite_true, Real.norm_eq_abs, neg_zero, Real.rpow_zero,
      one_mul]
    rw [abs_of_nonneg (hb A hsymm hA t ht w).1]
    exact (hb A hsymm hA t ht w).2
  · simpa [homogenizedGreenIntegrand, h] using
      integrableOn_homogenizedHeatKernel_sub_heatAverage hd hsymm hA hα hw

/-- **`Ḡ(w) = ∫_0^∞ homogenizedGreenIntegrand A t w dt`** for `d ⩾ 2`, `w ≠ 0` ((8.49); for
`d = 2`, the limit of (8.50) is the integral over `(0, ∞)`). -/
theorem homogenizedEllipticGreen_eq_setIntegral_integrand (hd : 2 ≤ d) {A : Mat d}
    (hsymm : A.transpose = A) {Λ' : ℝ} (hA : HomogenizedMatrixBounds A Λ') {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ'⁻¹) {w : Vec d} (hw : 0 < euclideanNorm w) :
    homogenizedEllipticGreen A w = ∫ t in Ioi (0 : ℝ), homogenizedGreenIntegrand A t w := by
  by_cases h : 2 < d
  · rw [homogenizedEllipticGreen_eq_setIntegral h]
    simp [homogenizedGreenIntegrand, h]
  · have hint := integrableOn_homogenizedGreenIntegrand hd hsymm hA hα hw
    unfold homogenizedEllipticGreen ellipticGreenOf
    rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    simp only [sub_zero]
    refine Tendsto.limUnder_eq ?_
    have := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
    simpa [homogenizedGreenIntegrand, h] using this

/-! ## The derivatives of `Ḡ` for `d ⩾ 2` -/

private theorem abs_le_of_sqrt_mul_le_c821h {t a b : ℝ} (ht : 0 < t)
    (h : Real.sqrt t * |a| ≤ b) : |a| ≤ t ^ (-(1 / 2 : ℝ)) * b := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, inv_mul_eq_div, le_div_iff₀ hst, mul_comm]
  exact h

/-- `Ḡ` near `w ≠ 0` is the time integral of its integrand. -/
theorem homogenizedEllipticGreen_eventuallyEq (hd : 2 ≤ d) {A : Mat d} (hsymm : A.transpose = A)
    {Λ' : ℝ} (hA : HomogenizedMatrixBounds A Λ') {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ'⁻¹) {w : Vec d}
    (hw : 0 < euclideanNorm w) :
    homogenizedEllipticGreen A =ᶠ[𝓝 w]
      fun w' => ∫ t in Ioi (0 : ℝ), homogenizedGreenIntegrand A t w' := by
  filter_upwards [(isOpen_lt continuous_const continuous_euclideanNorm_c821h).mem_nhds hw]
    with w' hw'
  exact homogenizedEllipticGreen_eq_setIntegral_integrand hd hsymm hA hα hw'

/-- **`Ḡ` is differentiable at `w ≠ 0` and `∂_kḠ(w) = ∫_0^∞ ∂_kP̄(t, w) dt`** for `d ⩾ 2` (filled
gap: differentiation under the integral). -/
theorem coordinateDerivative_homogenizedEllipticGreen_of_two_le (hd : 2 ≤ d) {A : Mat d}
    (hsymm : A.transpose = A) {Λ' : ℝ} (hA : HomogenizedMatrixBounds A Λ') {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ'⁻¹) {w : Vec d} (hw : 0 < euclideanNorm w) :
    DifferentiableAt ℝ (homogenizedEllipticGreen A) w ∧ ∀ k : Fin d,
      IntegrableOn (fun t => coordinateDerivative k (homogenizedHeatKernel A t) w) (Ioi 0) ∧
      coordinateDerivative k (homogenizedEllipticGreen A) w =
        ∫ t in Ioi (0 : ℝ), coordinateDerivative k (homogenizedHeatKernel A t) w := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C₁, hC₁, hD⟩ := exists_coordinateDerivative_homogenizedHeatKernel_le_gaussianDecay
    (d := d) hα
  have h1 : ∀ t : ℝ, 0 < t → ∀ w' (i : Fin d),
      |coordinateDerivative i (homogenizedGreenIntegrand A t) w'| ≤
        C₁ * (t ^ (-(1 / 2 : ℝ)) * gaussianDecay α t w') := by
    intro t ht w' i
    rw [coordinateDerivative_homogenizedGreenIntegrand]
    refine (abs_le_of_sqrt_mul_le_c821h ht (hD A hsymm hA t ht w' i)).trans (le_of_eq ?_)
    ring
  have H := hasFDerivAt_setIntegral_Ioi_of_integrable
    (fun w' => aestronglyMeasurable_homogenizedGreenIntegrand A w')
    (fun t _ => differentiable_homogenizedGreenIntegrand A t) hα.1 hC₁ (by linarith) h1 hw
    (integrableOn_homogenizedGreenIntegrand hd hsymm hA hα hw)
  have hloc := homogenizedEllipticGreen_eventuallyEq hd hsymm hA hα hw
  refine ⟨(H.1.congr_of_eventuallyEq hloc).differentiableAt, fun k => ⟨?_, ?_⟩⟩
  · simpa only [coordinateDerivative_homogenizedGreenIntegrand] using (H.2 k).1
  · show fderiv ℝ (homogenizedEllipticGreen A) w (unitVector k) = _
    rw [hloc.fderiv_eq]
    refine (H.2 k).2.trans ?_
    simp only [coordinateDerivative_homogenizedGreenIntegrand]

/-- **`∂_kḠ` is differentiable at `w ≠ 0` and `∂_i∂_kḠ(w) = ∫_0^∞ ∂_i∂_kP̄(t, w) dt`** for
`d ⩾ 2` (filled gap: the identity of `coordinateDerivative_homogenizedEllipticGreen_of_two_le`
holds on `{w' ≠ 0}`; then differentiation under the integral). -/
theorem coordinateDerivative_two_homogenizedEllipticGreen_of_two_le (hd : 2 ≤ d) {A : Mat d}
    (hsymm : A.transpose = A) {Λ' : ℝ} (hA : HomogenizedMatrixBounds A Λ') {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ'⁻¹) {w : Vec d} (hw : 0 < euclideanNorm w) (k : Fin d) :
    DifferentiableAt ℝ (coordinateDerivative k (homogenizedEllipticGreen A)) w ∧ ∀ i : Fin d,
      IntegrableOn (fun t => coordinateDerivative i
        (coordinateDerivative k (homogenizedHeatKernel A t)) w) (Ioi 0) ∧
      coordinateDerivative i (coordinateDerivative k (homogenizedEllipticGreen A)) w =
        ∫ t in Ioi (0 : ℝ), coordinateDerivative i
          (coordinateDerivative k (homogenizedHeatKernel A t)) w := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C₁, hC₁, hD⟩ := exists_coordinateDerivative_homogenizedHeatKernel_le_gaussianDecay
    (d := d) hα
  obtain ⟨C₂, hC₂, hD2⟩ := exists_coordinateDerivative_two_homogenizedHeatKernel_le_gaussianDecay
    (d := d) hα
  have hsm : ∀ t : ℝ, Differentiable ℝ (homogenizedHeatKernel A t) := fun t =>
    (contDiff_homogenizedHeatKernel A t).differentiable (by simp)
  have hdk : ∀ t : ℝ, Differentiable ℝ (coordinateDerivative k (homogenizedHeatKernel A t)) :=
    fun t => (((contDiff_homogenizedHeatKernel A t).fderiv_right (m := 1) (by simp)).clm_apply
      contDiff_const).differentiable (by simp)
  have h0 : ∀ t : ℝ, 0 < t → ∀ w',
      |coordinateDerivative k (homogenizedHeatKernel A t) w'| ≤
        C₁ * (t ^ (-(1 / 2 : ℝ)) * gaussianDecay α t w') := by
    intro t ht w'
    refine (abs_le_of_sqrt_mul_le_c821h ht (hD A hsymm hA t ht w' k)).trans (le_of_eq ?_)
    ring
  have h1 : ∀ t : ℝ, 0 < t → ∀ w' (j : Fin d),
      |coordinateDerivative j (coordinateDerivative k (homogenizedHeatKernel A t)) w'| ≤
        C₂ * (t ^ (-(1 : ℝ)) * gaussianDecay α t w') := by
    intro t ht w' j
    have h := hD2 A hsymm hA t ht w' j k
    rw [Real.rpow_neg_one, ← mul_assoc, mul_comm C₂, mul_assoc, inv_mul_eq_div, le_div_iff₀ ht,
      mul_comm]
    exact h
  have H := hasFDerivAt_setIntegral_Ioi_of_gaussian
    (f := fun t w' => coordinateDerivative k (homogenizedHeatKernel A t) w')
    (fun w' => aestronglyMeasurable_coordinateDerivative_time
      (fun w'' => (measurable_homogenizedHeatKernel_time A w'').aestronglyMeasurable)
      (fun t _ => hsm t) k w')
    (fun t _ => hdk t) hα.1 hC₂ (by linarith) (by linarith) h0 h1 hw
  have hloc : coordinateDerivative k (homogenizedEllipticGreen A) =ᶠ[𝓝 w]
      fun w' => ∫ t in Ioi (0 : ℝ), coordinateDerivative k (homogenizedHeatKernel A t) w' := by
    filter_upwards [(isOpen_lt continuous_const continuous_euclideanNorm_c821h).mem_nhds hw]
      with w' hw'
    exact ((coordinateDerivative_homogenizedEllipticGreen_of_two_le hd hsymm hA hα hw').2 k).2
  refine ⟨(H.2.1.congr_of_eventuallyEq hloc).differentiableAt, fun i => ⟨(H.2.2 i).1, ?_⟩⟩
  show fderiv ℝ (coordinateDerivative k (homogenizedEllipticGreen A)) w (unitVector i) = _
  rw [hloc.fderiv_eq]
  exact (H.2.2 i).2

/-! ## The bounds on `∇Ḡ` and `∇²Ḡ` -/

/-- `|∫_0^∞ g| ⩽ K (4/α)^a Γ(a) |w|^{-2β} |w|^{2-d}`, `a = d/2 + β - 1`, when
`|g(t)| ⩽ K t^{-β} gaussianDecay α t w`. -/
theorem abs_setIntegral_le_of_rpow_gaussianDecay {g : ℝ → ℝ} {α β K : ℝ} (hα : 0 < α)
    {w : Vec d} (hw : 0 < euclideanNorm w) (ha : 0 < (d : ℝ) / 2 + β - 1)
    (hg : ∀ t : ℝ, 0 < t → |g t| ≤ K * (t ^ (-β) * gaussianDecay α t w)) :
    |∫ t in Ioi (0 : ℝ), g t| ≤ K * ((4 / α) ^ ((d : ℝ) / 2 + β - 1) *
      Real.Gamma ((d : ℝ) / 2 + β - 1)) * (euclideanNorm w ^ (-(2 * β)) *
        euclideanNorm w ^ (2 - (d : ℝ))) := by
  obtain ⟨hi, hv⟩ := integral_rpow_mul_gaussianDecay (β := β) hα hw ha
  have hS : euclideanSq w = euclideanNorm w ^ 2 := (Real.sq_sqrt (euclideanSq_nonneg_c821h w)).symm
  calc |∫ t in Ioi (0 : ℝ), g t| ≤ ∫ t in Ioi (0 : ℝ), |g t| := abs_integral_le_integral_abs
    _ ≤ ∫ t in Ioi (0 : ℝ), K * (t ^ (-β) * gaussianDecay α t w) :=
        integral_mono_of_nonneg (Eventually.of_forall fun t => abs_nonneg _) (hi.const_mul K)
          ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => hg t ht))
    _ = _ := by
        rw [integral_const_mul, hv, hS, four_div_mul_sq_rpow hα hw]
        ring

/-- **`|∂_kḠ(w)| ⩽ M₁ |w|^{1-d}`** for `d ⩾ 2`, `w ≠ 0`, with `M₁` chosen before the matrix. -/
theorem abs_coordinateDerivative_homogenizedEllipticGreen_le (hd : 2 ≤ d) {Λ' α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ'⁻¹) :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ' →
      ∀ w : Vec d, 0 < euclideanNorm w → ∀ k : Fin d,
        |coordinateDerivative k (homogenizedEllipticGreen A) w| ≤
          M₁ * euclideanNorm w ^ (1 - (d : ℝ)) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C₁, hC₁, hD⟩ := exists_coordinateDerivative_homogenizedHeatKernel_le_gaussianDecay
    (d := d) hα
  have ha : 0 < (d : ℝ) / 2 + 1 / 2 - 1 := by linarith
  refine ⟨C₁ * ((4 / α) ^ ((d : ℝ) / 2 + 1 / 2 - 1) * Real.Gamma ((d : ℝ) / 2 + 1 / 2 - 1)),
    mul_nonneg hC₁ (mul_nonneg (Real.rpow_nonneg (by linarith [hα.1, div_pos four_pos hα.1]) _)
      (Real.Gamma_pos_of_pos ha).le), fun A hsymm hA w hw k => ?_⟩
  rw [((coordinateDerivative_homogenizedEllipticGreen_of_two_le hd hsymm hA hα hw).2 k).2]
  have hint := abs_setIntegral_le_of_rpow_gaussianDecay
    (g := fun t => coordinateDerivative k (homogenizedHeatKernel A t) w) (β := 1 / 2) (K := C₁)
    hα.1 hw ha fun t ht =>
      (abs_le_of_sqrt_mul_le_c821h ht (hD A hsymm hA t ht w k)).trans (le_of_eq (by ring))
  refine hint.trans (le_of_eq ?_)
  rw [← Real.rpow_add hw]
  congr 2
  ring

/-- **`|∂_i∂_kḠ(w)| ⩽ M₂ |w|^{-d}`** for `d ⩾ 2`, `w ≠ 0`, with `M₂` chosen before the matrix. -/
theorem abs_coordinateDerivative_two_homogenizedEllipticGreen_le (hd : 2 ≤ d) {Λ' α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ'⁻¹) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ' →
      ∀ w : Vec d, 0 < euclideanNorm w → ∀ i k : Fin d,
        |coordinateDerivative i (coordinateDerivative k (homogenizedEllipticGreen A)) w| ≤
          M₂ * euclideanNorm w ^ (-(d : ℝ)) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C₂, hC₂, hD2⟩ := exists_coordinateDerivative_two_homogenizedHeatKernel_le_gaussianDecay
    (d := d) hα
  have ha : 0 < (d : ℝ) / 2 + 1 - 1 := by linarith
  refine ⟨C₂ * ((4 / α) ^ ((d : ℝ) / 2 + 1 - 1) * Real.Gamma ((d : ℝ) / 2 + 1 - 1)),
    mul_nonneg hC₂ (mul_nonneg (Real.rpow_nonneg (div_pos four_pos hα.1).le _)
      (Real.Gamma_pos_of_pos ha).le), fun A hsymm hA w hw i k => ?_⟩
  rw [((coordinateDerivative_two_homogenizedEllipticGreen_of_two_le hd hsymm hA hα hw k).2 i).2]
  have hint := abs_setIntegral_le_of_rpow_gaussianDecay
    (g := fun t => coordinateDerivative i (coordinateDerivative k (homogenizedHeatKernel A t)) w)
    (β := 1) (K := C₂) hα.1 hw ha fun t ht => by
      have h := hD2 A hsymm hA t ht w i k
      rw [Real.rpow_neg_one, ← mul_assoc, mul_comm C₂, mul_assoc, inv_mul_eq_div, le_div_iff₀ ht,
        mul_comm]
      exact h
  refine hint.trans (le_of_eq ?_)
  rw [← Real.rpow_add hw]
  congr 2
  ring

/-- **`Ḡ` on a segment away from the pole** (filled gap, the role of (8.92) for `P̄` in Step 3):
for `d ⩾ 2`, `w ≠ 0` and `2|v| ⩽ |w|`, with `M₁`, `M₂` the constants above,
* `|Ḡ(w + v) - Ḡ(w)| ⩽ d M₁ (|w|/2)^{1-d} |v|`;
* `|∂_kḠ(w + v) - ∂_kḠ(w)| ⩽ d M₂ (|w|/2)^{-d} |v|`;
* `|Ḡ(w + v) - Ḡ(w) - ∇Ḡ(w)·v| ⩽ d² M₂ (|w|/2)^{-d} |v|²`. -/
theorem homogenizedEllipticGreen_segment_bounds (hd : 2 ≤ d) {Λ' α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ'⁻¹) :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ ∀ A : Mat d, A.transpose = A →
      HomogenizedMatrixBounds A Λ' → ∀ w v : Vec d, 0 < euclideanNorm w →
        2 * euclideanNorm v ≤ euclideanNorm w →
        |homogenizedEllipticGreen A (w + v) - homogenizedEllipticGreen A w| ≤
            (d : ℝ) * (M₁ * (euclideanNorm w / 2) ^ (1 - (d : ℝ))) * euclideanNorm v ∧
          (∀ k : Fin d, |coordinateDerivative k (homogenizedEllipticGreen A) (w + v) -
              coordinateDerivative k (homogenizedEllipticGreen A) w| ≤
            (d : ℝ) * (M₂ * (euclideanNorm w / 2) ^ (-(d : ℝ))) * euclideanNorm v) ∧
          |homogenizedEllipticGreen A (w + v) - homogenizedEllipticGreen A w -
              fderiv ℝ (homogenizedEllipticGreen A) w v| ≤
            (d : ℝ) * ((d : ℝ) * (M₂ * (euclideanNorm w / 2) ^ (-(d : ℝ))) * euclideanNorm v) *
              euclideanNorm v := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨M₁, hM₁, hb1⟩ := abs_coordinateDerivative_homogenizedEllipticGreen_le hd hα
  obtain ⟨M₂, hM₂, hb2⟩ := abs_coordinateDerivative_two_homogenizedEllipticGreen_le hd hα
  refine ⟨M₁, M₂, hM₁, hM₂, fun A hsymm hA w v hw hv => ?_⟩
  have hw2 : 0 < euclideanNorm w / 2 := by positivity
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, euclideanNorm w / 2 ≤ euclideanNorm (w + s • v) :=
    fun s hs => half_le_euclideanNorm_add_smul hv hs
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < euclideanNorm (w + s • v) := fun s hs =>
    hw2.trans_le (hseg s hs)
  have hdiff : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (homogenizedEllipticGreen A) (w + s • v) :=
    fun s hs => (coordinateDerivative_homogenizedEllipticGreen_of_two_le hd hsymm hA hα
      (hpos s hs)).1
  have hdiff2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k : Fin d,
      DifferentiableAt ℝ (coordinateDerivative k (homogenizedEllipticGreen A)) (w + s • v) :=
    fun s hs k => (coordinateDerivative_two_homogenizedEllipticGreen_of_two_le hd hsymm hA hα
      (hpos s hs) k).1
  have hB1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k : Fin d,
      |coordinateDerivative k (homogenizedEllipticGreen A) (w + s • v)| ≤
        M₁ * (euclideanNorm w / 2) ^ (1 - (d : ℝ)) := fun s hs k =>
    (hb1 A hsymm hA _ (hpos s hs) k).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hw2 (hseg s hs) (by linarith)) hM₁)
  have hB2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i k : Fin d,
      |coordinateDerivative i (coordinateDerivative k (homogenizedEllipticGreen A)) (w + s • v)| ≤
        M₂ * (euclideanNorm w / 2) ^ (-(d : ℝ)) := fun s hs i k =>
    (hb2 A hsymm hA _ (hpos s hs) i k).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hw2 (hseg s hs) (by linarith)) hM₂)
  refine ⟨abs_sub_le_of_coordinateDerivative_le_segment hdiff hB1, fun k => ?_,
    abs_sub_sub_fderiv_le_of_coordinateDerivative_le hdiff hdiff2 hB2⟩
  exact abs_sub_le_of_coordinateDerivative_le_segment (fun s hs => hdiff2 s hs k)
    (fun s hs i => hB2 s hs i k)

end QSH
