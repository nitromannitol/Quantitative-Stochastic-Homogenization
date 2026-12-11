import QuantitativeStochasticHomogenization.Ch08.Sec06.Lemma825Global

/-!
# Lemma 8.25 from Lemma 8.24

Armstrong–Kuusi–Mourrat, Section 8.6, Lemma 8.25 (AKM.txt 20958–21117). The remaining inputs of
`lemma_8_25_of_energy`:
* `t ↦ ‖w(t, ·, s, y)‖²_{L²}` is continuous on `(s, ∞)` and interval integrable on `[s, t]`
  (`continuousOn_integral_greenExpansionRemainder_sq`, filled gap: Grönwall's inequality in
  Step 2 is applied to this function): `w(t, x)` is continuous in `t` for every `x` (`H` directly,
  `Q` and `v` by dominated convergence with (8.47)) and the Gaussian bound of `w` dominates;
* the integrated (8.88) on `ℝ^d` (`isIntegratedRemainderEnergy_greenExpansionRemainder`).

With (8.84), the second part of `lemma_8_24_statement`, this gives `lemma_8_25_statement`
(`lemma_8_25_of_lemma_8_24`).
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem euclideanNorm_unitVector_l825j (k : Fin d) :
    euclideanNorm (unitVector k : Vec d) = 1 := by
  have h : euclideanSq (unitVector k : Vec d) = 1 := by
    simp [euclideanSq, dot, unitVector, Pi.single_apply]
  rw [euclideanNorm, h, Real.sqrt_one]

/-- `gaussianDecay α τ w ^ 2 ≤ gaussianDecay (2α) τ w` for `τ ≥ 1`. -/
theorem gaussianDecay_sq_le {α τ : ℝ} (hτ : 1 ≤ τ) (w : Vec d) :
    gaussianDecay α τ w ^ 2 ≤ gaussianDecay (2 * α) τ w := by
  have hτ0 : 0 < τ := by linarith
  unfold gaussianDecay
  have ha0 : 0 ≤ τ ^ (-(d : ℝ) / 2) := Real.rpow_nonneg hτ0.le _
  have ha1 : τ ^ (-(d : ℝ) / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hτ
    (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
  have he : Real.exp (-(α * euclideanSq w) / (4 * τ)) ^ 2 =
      Real.exp (-(2 * α * euclideanSq w) / (4 * τ)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [mul_pow, he]
  have hpos := (Real.exp_pos (-(2 * α * euclideanSq w) / (4 * τ))).le
  have : (τ ^ (-(d : ℝ) / 2)) ^ 2 ≤ τ ^ (-(d : ℝ) / 2) := by nlinarith
  exact mul_le_mul_of_nonneg_right this hpos

section Continuity

variable {Λ : ℝ} {a : CoefficientField d Λ} {aBar : Mat d} {P : ℝ → Vec d → Vec d → ℝ}
  {DP DyP : ℝ → Vec d → Vec d → Vec d}

/-- `τ ↦ P(τ - s, x, z)` is continuous at `τ₀ > s`. -/
theorem continuousAt_green_sub (hP : IsParabolicGreenFunction a P DP DyP) {s τ₀ : ℝ}
    (h : s < τ₀) (x z : Vec d) : ContinuousAt (fun τ => P (τ - s) x z) τ₀ := by
  have h1 : ContinuousAt (fun p : ℝ × Vec d × Vec d => P p.1 p.2.1 p.2.2) (τ₀ - s, x, z) :=
    hP.continuousOn.continuousAt (prod_mem_nhds (Ioi_mem_nhds (sub_pos.2 h)) univ_mem)
  exact h1.comp (f := fun τ : ℝ => (τ - s, x, z)) (by fun_prop)

/-- `τ ↦ H(τ, x, y)` is continuous at `τ₀ > 0` for every `x`. -/
theorem continuousAt_greenTwoScaleExpansion_time (hsymm : aBar.transpose = aBar)
    {φ : Vec d → Vec d → ℝ} {y : Vec d}
    (hφ : ∀ t : ℝ, 0 < t → ∀ k : Fin d, HasHeatAverage (φ (unitVector k)) t y) {τ₀ : ℝ}
    (hτ₀ : 0 < τ₀) (x : Vec d) :
    ContinuousAt (fun τ => greenTwoScaleExpansion aBar φ τ x y) τ₀ := by
  have hslice : ∀ {c : Vec d × ℝ → ℝ}, ContinuousOn c (posTime d) →
      ContinuousAt (fun τ => c (x, τ)) τ₀ := fun hc =>
    (hc.continuousAt (isOpen_posTime.mem_nhds (show (0 : ℝ) < (x, τ₀).2 from hτ₀))).comp
      (f := fun τ : ℝ => (x, τ)) (by fun_prop)
  unfold greenTwoScaleExpansion
  refine (hslice (continuousOn_homogenizedHeatKernel_joint aBar y)).add ?_
  refine tendsto_finsetSum _ fun k _ => ?_
  exact (continuousAt_const.sub (continuousAt_heatKernelConvolution_of_hasHeatAverage
    (fun t ht => hφ t ht k) hτ₀)).mul (hslice (continuousOn_greenSlope_joint hsymm y k))

/-- `τ ↦ Q(τ, x, s, y)` is continuous at `τ₀ > s`, by dominated convergence with (8.47). -/
theorem continuousAt_greenInitialValueApprox_time (hΛ : 0 < Λ)
    (hP : IsParabolicGreenFunction a P DP DyP) {CA : ℝ → ℝ} (hNA : IsNashAronsonBounded Λ P CA)
    (hsymm : aBar.transpose = aBar) (haBar : HomogenizedMatrixBounds aBar Λ) {s τ₀ : ℝ}
    (hs : 0 < s) (hsτ : s < τ₀) (x y : Vec d) :
    ContinuousAt (fun τ => greenInitialValueApprox aBar P τ x s y) τ₀ := by
  have hα : (0 : ℝ) < Λ⁻¹ / 2 := by positivity
  have hαΛ : Λ⁻¹ / 2 < Λ⁻¹ := by linarith [inv_pos.2 hΛ]
  obtain ⟨C₀, hC₀, h₀⟩ :=
    exists_homogenizedHeatKernel_le_gaussianDecay (d := d) (Λ := Λ) ⟨hα, hαΛ⟩
  set τ₁ := (s + τ₀) / 2 with hτ₁
  have hsτ₁ : s < τ₁ := by rw [hτ₁]; linarith
  have hτ₁τ₀ : τ₁ < τ₀ := by rw [hτ₁]; linarith
  set c := max (CA (Λ⁻¹ / 2)) 0 * (τ₁ - s) ^ (-(d : ℝ) / 2) with hc
  have hc0 : 0 ≤ c := mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (by linarith) _)
  unfold greenInitialValueApprox
  refine continuousAt_of_dominated
    (bound := fun z => C₀ * gaussianDecay (Λ⁻¹ / 2) s (z - y) * c) ?_ ?_ ?_ ?_
  · filter_upwards [Ioi_mem_nhds hsτ] with τ hτ
    have hK : Continuous fun z => homogenizedHeatKernel aBar s (z - y) :=
      continuous_slice_of_continuousOn (continuousOn_homogenizedHeatKernel_joint aBar y) hs
    exact (hK.mul ((continuous_green_joint hP (sub_pos.2 hτ)).comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · filter_upwards [Ioi_mem_nhds hτ₁τ₀] with τ hτ
    refine Eventually.of_forall fun z => ?_
    have hτs : 0 < τ - s := by linarith [mem_Ioi.1 hτ]
    obtain ⟨h0, h1⟩ := h₀ aBar hsymm haBar s hs (z - y)
    have hP' : |P (τ - s) x z| ≤ c := by
      rw [hc]
      refine (hNA _ hα hαΛ (τ - s) hτs x z).trans ?_
      refine (mul_le_mul_of_nonneg_right (le_max_left (CA (Λ⁻¹ / 2)) 0)
        (gaussianDecay_nonneg hτs _)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
      exact (gaussianDecay_le_rpow hα.le hτs _).trans
        (Real.rpow_le_rpow_of_nonpos (show (0 : ℝ) < τ₁ - s by linarith)
          (show τ₁ - s ≤ τ - s by linarith [mem_Ioi.1 hτ])
          (show -(d : ℝ) / 2 ≤ 0 by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith))
    rw [norm_mul, Real.norm_of_nonneg h0, Real.norm_eq_abs]
    exact mul_le_mul h1 hP' (abs_nonneg _) (mul_nonneg hC₀ (gaussianDecay_nonneg hs _))
  · exact (((integrable_gaussianDecay (d := d) hα hs).comp_sub_right y).const_mul C₀).mul_const c
  · exact Eventually.of_forall fun z => continuousAt_const.mul (continuousAt_green_sub hP hsτ x z)

/-- `τ ↦ v(τ, x, s, y)` is continuous at `τ₀ > s` under (3.94) above `X ≤ √s`, by dominated
convergence with (8.47) and (8.82). -/
theorem continuousAt_greenCorrectorInitialError_time (hΛ : 0 < Λ)
    (hP : IsParabolicGreenFunction a P DP DyP) {CA : ℝ → ℝ} (hNA : IsNashAronsonBounded Λ P CA)
    (hsymm : aBar.transpose = aBar) (haBar : HomogenizedMatrixBounds aBar Λ)
    {φ : Vec d → Vec d → ℝ} {y : Vec d} {X θ K : ℝ} (hθ0 : 0 ≤ θ)
    (hosc : CorrectorOscillationAbove φ y X θ K) {s τ₀ : ℝ} (hs : 0 < s)
    (hXs : X ≤ Real.sqrt s) (hsτ : s < τ₀) (x : Vec d) :
    ContinuousAt (fun τ => greenCorrectorInitialError aBar φ P τ x s y) τ₀ := by
  have hα : (0 : ℝ) < Λ⁻¹ / 2 := by positivity
  have hαΛ : Λ⁻¹ / 2 < Λ⁻¹ := by linarith [inv_pos.2 hΛ]
  have hε : (0 : ℝ) < Λ⁻¹ / 16 := by positivity
  obtain ⟨C₁, hC₁, h₁⟩ :=
    exists_coordinateDerivative_homogenizedHeatKernel_le_gaussianDecay (d := d) (Λ := Λ)
      ⟨hα, hαΛ⟩
  set τ₁ := (s + τ₀) / 2 with hτ₁
  have hsτ₁ : s < τ₁ := by rw [hτ₁]; linarith
  have hτ₁τ₀ : τ₁ < τ₀ := by rw [hτ₁]; linarith
  set c := max (CA (Λ⁻¹ / 2)) 0 * (τ₁ - s) ^ (-(d : ℝ) / 2) with hc
  have hc0 : 0 ≤ c := mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (by linarith) _)
  set A := 2 * |K| * (1 + correctorHeatAverageConst d) * Real.sqrt s ^ (1 - θ) with hA
  have hA0 : 0 ≤ A := by
    have := correctorHeatAverageConst_nonneg (d := d)
    have := Real.rpow_nonneg (Real.sqrt_nonneg s) (1 - θ)
    positivity
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  unfold greenCorrectorInitialError
  refine tendsto_finsetSum _ fun k _ => ?_
  have hgr := (hasHeatAverage_and_ae_abs_sub_heatKernelConvolution_le hθ0 hosc hs hXs k).2
  have hφm := aestronglyMeasurable_of_correctorOscillationAbove hosc k
  refine continuousAt_of_dominated (bound := fun z => A / Real.sqrt s * C₁ *
    ((1 + 1 / (4 * (Λ⁻¹ / 16))) * gaussianDecay (Λ⁻¹ / 2 - 4 * (Λ⁻¹ / 16)) s (z - y)) * c)
    ?_ ?_ ?_ ?_
  · filter_upwards [Ioi_mem_nhds hsτ] with τ hτ
    have hD : Continuous fun z => coordinateDerivative k (homogenizedHeatKernel aBar s) (z - y) :=
      continuous_slice_of_continuousOn (continuousOn_greenSlope_joint hsymm y k) hs
    exact ((hφm.sub aestronglyMeasurable_const).mul hD.aestronglyMeasurable).mul
      ((continuous_green_joint hP (sub_pos.2 hτ)).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [Ioi_mem_nhds hτ₁τ₀] with τ hτ
    filter_upwards [hgr] with z hz
    have hτs : 0 < τ - s := by linarith [mem_Ioi.1 hτ]
    have hP' : |P (τ - s) x z| ≤ c := by
      rw [hc]
      refine (hNA _ hα hαΛ (τ - s) hτs x z).trans ?_
      refine (mul_le_mul_of_nonneg_right (le_max_left (CA (Λ⁻¹ / 2)) 0)
        (gaussianDecay_nonneg hτs _)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
      exact (gaussianDecay_le_rpow hα.le hτs _).trans
        (Real.rpow_le_rpow_of_nonpos (show (0 : ℝ) < τ₁ - s by linarith)
          (show τ₁ - s ≤ τ - s by linarith [mem_Ioi.1 hτ])
          (show -(d : ℝ) / 2 ≤ 0 by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith))
    have hdk := h₁ aBar hsymm haBar s hs (z - y) k
    have hdk' : |coordinateDerivative k (homogenizedHeatKernel aBar s) (z - y)| ≤
        C₁ * gaussianDecay (Λ⁻¹ / 2) s (z - y) / Real.sqrt s := by
      rw [le_div_iff₀ hsq, mul_comm]
      exact hdk
    have hone := one_add_mul_gaussianDecay_le (β := Λ⁻¹ / 2) hε hs (z - y)
    have h1 : 0 ≤ 1 + euclideanNorm (z - y) / Real.sqrt s := by
      have : 0 ≤ euclideanNorm (z - y) := Real.sqrt_nonneg _
      positivity
    have hφz : |φ (unitVector k) z - heatKernelConvolution s (φ (unitVector k)) y| ≤
        A * (1 + euclideanNorm (z - y) / Real.sqrt s) := by rw [hA]; exact hz
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have hg0 := gaussianDecay_nonneg (α := Λ⁻¹ / 2) hs (z - y)
    calc |φ (unitVector k) z - heatKernelConvolution s (φ (unitVector k)) y| *
          |coordinateDerivative k (homogenizedHeatKernel aBar s) (z - y)| * |P (τ - s) x z|
        ≤ (A * (1 + euclideanNorm (z - y) / Real.sqrt s)) *
          (C₁ * gaussianDecay (Λ⁻¹ / 2) s (z - y) / Real.sqrt s) * c := by
          gcongr
      _ = A / Real.sqrt s * C₁ * ((1 + euclideanNorm (z - y) / Real.sqrt s) *
          gaussianDecay (Λ⁻¹ / 2) s (z - y)) * c := by
          field_simp
      _ ≤ A / Real.sqrt s * C₁ * ((1 + 1 / (4 * (Λ⁻¹ / 16))) *
          gaussianDecay (Λ⁻¹ / 2 - 4 * (Λ⁻¹ / 16)) s (z - y)) * c := by
          gcongr
  · have hα' : 0 < Λ⁻¹ / 2 - 4 * (Λ⁻¹ / 16) := by linarith
    exact ((((integrable_gaussianDecay (d := d) hα' hs).comp_sub_right y).const_mul
      (1 + 1 / (4 * (Λ⁻¹ / 16)))).const_mul (A / Real.sqrt s * C₁)).mul_const c
  · exact Eventually.of_forall fun z => continuousAt_const.mul (continuousAt_green_sub hP hsτ x z)

/-- **`t ↦ ‖w(t, ·, s, y)‖²_{L²}` is continuous on `(s, ∞)` and interval integrable on
`[s, t]`** (filled gap: Step 2 applies Grönwall's inequality to it). For `d ≥ 2`, `θ ∈ (0, 1]`,
(3.94) at `y` above `X ≥ 1` and `s ≥ X²`: `w(τ, x)` is continuous in `τ > s` for every `x`, and on
`(τ₁, τ₁ + 1)` it is dominated by `M τ₁^{-d/2} exp(-α₁|x - y|²/(4(τ₁ + 1)))`
(`exists_ae_abs_greenExpansionRemainder_le`); on `(s, t]` the integral is at most
`M²(4π/(2α₁))^{d/2}`. -/
theorem continuousOn_integral_greenExpansionRemainder_sq (hd : 2 ≤ d) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) (hΛ : 0 < Λ) (hsymm : aBar.transpose = aBar)
    (haBar : HomogenizedMatrixBounds aBar Λ) (cd : CorrectorData a aBar)
    (hP : IsParabolicGreenFunction a P DP DyP) (hsg : HasGreenSemigroupProperty P)
    {CA : ℝ → ℝ} (hNA : IsNashAronsonBounded Λ P CA) (y : Vec d) {X K : ℝ} (hX : 1 ≤ X)
    (hosc : CorrectorOscillationAbove cd.φ y X θ K) {s : ℝ} (hXs : X ^ 2 ≤ s) :
    ContinuousOn (fun τ => ∫ x, greenExpansionRemainder aBar cd.φ P τ x s y ^ 2) (Ioi s) ∧
      ∀ t : ℝ, s < t → IntervalIntegrable
        (fun τ => ∫ x, greenExpansionRemainder aBar cd.φ P τ x s y ^ 2) volume s t := by
  have hα : (0 : ℝ) < Λ⁻¹ / 2 := by positivity
  have hαΛ : Λ⁻¹ / 2 < Λ⁻¹ := by linarith [inv_pos.2 hΛ]
  obtain ⟨M, hM0, hM⟩ := exists_ae_abs_greenExpansionRemainder_le hd hθ0 hθ1 hα hαΛ hsymm haBar
    cd hP hsg hNA y hX hosc hXs
  have hX0 : 0 < X := by linarith
  have hs1 : 1 ≤ s := le_trans (by nlinarith) hXs
  have hs : 0 < s := by linarith
  have hXs' : X ≤ Real.sqrt s := (le_abs_self _).trans (Real.abs_le_sqrt hXs)
  have hφ := hasHeatAverage_of_correctorOscillationAbove hθ0.le hX0 hosc
  have hφm : ∀ k : Fin d, AEStronglyMeasurable (cd.φ (unitVector k)) volume := fun k =>
    aestronglyMeasurable_of_correctorOscillationAbove hosc k
  have hWm : ∀ τ, s < τ → AEStronglyMeasurable
      (fun x => greenExpansionRemainder aBar cd.φ P τ x s y ^ 2) volume := fun τ h =>
    (aestronglyMeasurable_greenExpansionRemainder hP hsymm cd y hφm hs h).pow 2
  have hcont : ContinuousOn (fun τ => ∫ x, greenExpansionRemainder aBar cd.φ P τ x s y ^ 2)
      (Ioi s) := by
    intro τ₀ hτ₀
    have hsτ₀ : s < τ₀ := hτ₀
    refine ContinuousAt.continuousWithinAt ?_
    set τ₁ := max ((s + τ₀) / 2) (τ₀ - 1 / 2) with hτ₁
    have hsτ₁ : s < τ₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hτ₁τ₀ : τ₁ < τ₀ := max_lt (by linarith) (by linarith)
    have hτ₀τ₁ : τ₀ < τ₁ + 1 := by
      have := le_max_right ((s + τ₀) / 2) (τ₀ - 1 / 2)
      linarith
    have hτ₁0 : 0 < τ₁ := by linarith
    refine continuousAt_of_dominated (bound := fun x => (M * τ₁ ^ (-(d : ℝ) / 2)) ^ 2 *
      Real.exp (-(2 * (Λ⁻¹ / 2) * euclideanSq (x - y)) / (4 * (τ₁ + 1)))) ?_ ?_ ?_ ?_
    · filter_upwards [Ioi_mem_nhds hsτ₀] with τ hτ
      exact hWm τ hτ
    · filter_upwards [Ioo_mem_nhds hτ₁τ₀ hτ₀τ₁] with τ hτ
      filter_upwards [hM τ (hsτ₁.trans hτ.1)] with x hx
      have hg := gaussianDecay_le_of_mem_Icc (d := d) (α := Λ⁻¹ / 2) hα.le hτ₁0 hτ.1.le hτ.2.le
        (x - y)
      have hb : |greenExpansionRemainder aBar cd.φ P τ x s y| ≤
          M * τ₁ ^ (-(d : ℝ) / 2) * Real.exp (-(Λ⁻¹ / 2 * euclideanSq (x - y)) / (4 * (τ₁ + 1))) :=
        hx.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hg hM0)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have he : Real.exp (-(Λ⁻¹ / 2 * euclideanSq (x - y)) / (4 * (τ₁ + 1))) ^ 2 =
          Real.exp (-(2 * (Λ⁻¹ / 2) * euclideanSq (x - y)) / (4 * (τ₁ + 1))) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      calc greenExpansionRemainder aBar cd.φ P τ x s y ^ 2
          = |greenExpansionRemainder aBar cd.φ P τ x s y| ^ 2 := (sq_abs _).symm
        _ ≤ (M * τ₁ ^ (-(d : ℝ) / 2) *
            Real.exp (-(Λ⁻¹ / 2 * euclideanSq (x - y)) / (4 * (τ₁ + 1)))) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hb 2
        _ = _ := by rw [mul_pow, he]
    · exact ((integrable_exp_neg_euclideanSq (d := d) (by positivity : (0 : ℝ) < 2 * (Λ⁻¹ / 2))
        (by linarith : (0 : ℝ) < τ₁ + 1)).comp_sub_right y).const_mul _
    · refine Eventually.of_forall fun x => ?_
      unfold greenExpansionRemainder
      exact (((continuousAt_greenTwoScaleExpansion_time hsymm hφ (hs.trans hsτ₀) x).sub
        (continuousAt_greenInitialValueApprox_time hΛ hP hNA hsymm haBar hs hsτ₀ x y)).sub
        (continuousAt_greenCorrectorInitialError_time hΛ hP hNA hsymm haBar hθ0.le hosc hs hXs'
          hsτ₀ x)).pow 2
  refine ⟨hcont, fun t hst => ?_⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le]
  have hfin : IsFiniteMeasure (volume.restrict (Ioc s t)) := by
    rw [isFiniteMeasure_restrict]
    exact measure_Ioc_lt_top.ne
  refine (integrable_const (M ^ 2 * (4 * Real.pi / (2 * (Λ⁻¹ / 2))) ^ ((d : ℝ) / 2))).mono'
    ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  have hτ1 : 1 ≤ τ := by linarith [hτ.1]
  have hτ0 : 0 < τ := by linarith
  have hg : Integrable (fun x => M ^ 2 * gaussianDecay (2 * (Λ⁻¹ / 2)) τ (x - y)) :=
    ((integrable_gaussianDecay (d := d) (by positivity) hτ0).comp_sub_right y).const_mul _
  have hb : ∀ᵐ x, greenExpansionRemainder aBar cd.φ P τ x s y ^ 2 ≤
      M ^ 2 * gaussianDecay (2 * (Λ⁻¹ / 2)) τ (x - y) := by
    filter_upwards [hM τ hτ.1] with x hx
    calc greenExpansionRemainder aBar cd.φ P τ x s y ^ 2
        = |greenExpansionRemainder aBar cd.φ P τ x s y| ^ 2 := (sq_abs _).symm
      _ ≤ (M * gaussianDecay (Λ⁻¹ / 2) τ (x - y)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
      _ = M ^ 2 * gaussianDecay (Λ⁻¹ / 2) τ (x - y) ^ 2 := by ring
      _ ≤ M ^ 2 * gaussianDecay (2 * (Λ⁻¹ / 2)) τ (x - y) :=
          mul_le_mul_of_nonneg_left (gaussianDecay_sq_le hτ1 _) (sq_nonneg _)
  have hint : Integrable (fun x => greenExpansionRemainder aBar cd.φ P τ x s y ^ 2) :=
    hg.mono' (hWm τ hτ.1) (by
      filter_upwards [hb] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hx)
  rw [Real.norm_of_nonneg (integral_nonneg fun x => sq_nonneg _)]
  refine (integral_mono_ae hint hg hb).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_sub_right_eq_self
    (fun x => gaussianDecay (2 * (Λ⁻¹ / 2)) τ x) y, integral_gaussianDecay (by positivity) hτ0]

end Continuity

/-- **Lemma 8.25 from Lemma 8.24** (AKM 20958–21117): `lemma_8_24_statement` implies
`lemma_8_25_statement`. With `C₈₄` of (8.84) (the second part of `lemma_8_24_statement`, chosen
from `d, Λ, θ, α, K`), `C` is the constant of `lemma_8_25_of_energy`; its hypotheses are the
continuity and interval integrability of `‖w(t)‖²_{L²}`
(`continuousOn_integral_greenExpansionRemainder_sq`) and the integrated (8.88) with `ψ = 1` and
`ψ = exp(α|x - y|²/(4t))` (`isIntegratedRemainderEnergy_greenExpansionRemainder`, `β = 0, α`);
the first two conjuncts are `lemma_8_25_heatAverage_integrable`. -/
theorem lemma_8_25_of_lemma_8_24 (h824 : lemma_8_24_statement) : lemma_8_25_statement := by
  intro d Λ hd θ hθ0 hθ1 α hα0 hαΛ ε hε0 _ CA K
  obtain ⟨C₈₄, hC₈₄, h84⟩ := h824 d Λ hd θ hθ0 hθ1 α hα0 hαΛ K
  obtain ⟨C, hC0, hC⟩ := lemma_8_25_of_energy (d := d) hθ0 hα0 hαΛ hε0 hC₈₄
  refine ⟨C, hC0, fun a aBar hsymm haBar cd P DP DyP hP hsg hNA y X hX hosc hL2 hFL2 s t hXs
    hst => ?_⟩
  have hΛ : 0 < Λ := inv_pos.1 (lt_of_le_of_lt hα0 hαΛ)
  obtain ⟨hHA, hInt⟩ := lemma_8_25_heatAverage_integrable hd hθ0 hθ1 hα0 hαΛ hsymm haBar cd hP
    hsg hNA hX hosc hXs hst
  have h84' := fun τ (hτ : X ^ 2 ≤ τ) => ((h84 a aBar hsymm haBar cd y).2 X hX hL2 hFL2 τ hτ).2
  obtain ⟨hρc, hρi⟩ := continuousOn_integral_greenExpansionRemainder_sq hd hθ0 hθ1 hΛ hsymm
    haBar cd hP hsg hNA y hX hosc hXs
  refine ⟨hHA, hInt, hC a aBar cd P y X hX h84' s hXs hρc hρi (fun ε' hε'0 hε' => ⟨?_, ?_⟩) t hst⟩
  · exact isIntegratedRemainderEnergy_greenExpansionRemainder hd hθ0 hθ1 hα0 hαΛ hsymm haBar cd
      hP hsg hNA y hX hosc hC₈₄.le h84' hXs hα0 hε'0 hε'
  · exact isIntegratedRemainderEnergy_greenExpansionRemainder hd hθ0 hθ1 hα0 hαΛ hsymm haBar cd
      hP hsg hNA y hX hosc hC₈₄.le h84' hXs le_rfl hε'0 hε'

end QSH
