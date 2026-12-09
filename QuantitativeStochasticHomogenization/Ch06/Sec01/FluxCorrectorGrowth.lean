import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectorHeatCalculus
import QuantitativeStochasticHomogenization.Ch04.Sec04.LocalizationObjectivePair
import QuantitativeStochasticHomogenization.Ch04.Sec05.GaussianMasses
import QuantitativeStochasticHomogenization.Ch03.Sec04.HeatKernelConvolution
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrector
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUnitGradient
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorGradientGaussianSquareEnergy
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatWeightedSquareIntegrability
import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianPolynomialGrowth

/-!
# Polynomial growth of the flux corrector and its heat calculus data

Armstrong–Kuusi–Mourrat, proof of Proposition 6.2 (AKM 15612-15615): "the second and third
statements follow from (6.9), (6.8) and Lemma 4.19 in exactly the same way as (4.5) and (4.6) are
proved". Lemma 4.19 is applied to the entries `S_{e,jk}` of the flux corrector, which needs
`∫ Ψ_R S_{e,jk}² < ∞` and `Φ_{x,s} |∇S_{e,jk}| ∈ L¹`. The print uses this integrability without
comment, as for the corrector in (4.6); this file fills it in, for every `d ≥ 2`.

* Growth of the gradient (`FluxCorrector.ae_ball_gradient_growth`): by (6.8),
  `X_n = ∫ Φ_{0,n+1} |∇S_{e,jk}|² ≤ O_{1+δ}(C)`, so `E[X_n] ≤ 2C`, hence
  `E[∑ₙ (n+1)^{-2} X_n] < ∞` and almost surely `X_n ≤ M (n+1)²` for all `n`. The lower bound
  `Φ_{0,ρ} ≥ (4πρ²)^{-d/2} e^{-1/4}` on `B_ρ` gives `∫_{B_R} |∇S_{e,jk}|² ≤ M' R^{d+2}`.
* Growth of the entry (`ball_sq_integral_le_of_gradient_growth`): the Poincaré inequality on `B_R`
  and the comparison of the means on `B_1` and `B_R` give `∫_{B_R} S_{e,jk}² ≤ A R^{2d+4}`.
* Integrability (`heatCalculusData_of_gradient_growth`): the weight `Ψ_R` is summed over the shells
  `n ≤ |x| < n + 1` (`lintegral_expMask_mul_sq_lt_top_of_pow_growth`), and
  `Φ_{x,s} |∂_j S| ≤ Φ_{x,s} (1 + |∇S|²)` is integrable by
  `exists_lintegral_mul_heatKernel_le_of_ball_mass`.
-/

open MeasureTheory Set Filter

open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The weight `Ψ_R` under polynomial growth of any degree -/

/-- **Polynomial growth gives `L²(Ψ_R)`**: if `∫_{B_ρ} f² ≤ M ρ^N` for `ρ ≥ 1`, then
`∫ Ψ_R f² < ∞` for every `R > 0`. -/
theorem lintegral_expMask_mul_sq_lt_top_of_pow_growth {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f volume) (N : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hball : ∀ ρ : ℝ, 1 ≤ ρ → ∫⁻ y in ball 0 ρ, ‖f y‖ₑ ^ 2 ≤ ENNReal.ofReal (M * ρ ^ N))
    {R : ℝ} (hR : 0 < R) :
    ∫⁻ y, ENNReal.ofReal (expMask d R y * f y ^ 2) < ⊤ := by
  have hF : AEMeasurable (fun y => ‖f y‖ₑ ^ 2) volume := hf.enorm.pow_const 2
  have hpt : ∀ y, ENNReal.ofReal (expMask d R y * f y ^ 2) =
      ENNReal.ofReal (expMask d R y) * ‖f y‖ₑ ^ 2 := by
    intro y
    rw [ENNReal.ofReal_mul (expMask_pos hR y).le, Real.enorm_eq_ofReal_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  simp_rw [hpt]
  refine (lintegral_expMask_mul_le_tsum hR hF).trans_lt ?_
  have hterm : ∀ n : ℕ, ENNReal.ofReal (R ^ (-(d : ℝ)) * Real.exp (-(n : ℝ) / R)) *
      ∫⁻ y in ball 0 ((n : ℝ) + 1), ‖f y‖ₑ ^ 2 ≤
      ENNReal.ofReal (R ^ (-(d : ℝ)) * M *
        (((n : ℝ) + 1) ^ N * Real.exp (-(1 / R) * n))) := by
    intro n
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 := hball ((n : ℝ) + 1) (by linarith)
    calc _ ≤ ENNReal.ofReal (R ^ (-(d : ℝ)) * Real.exp (-(n : ℝ) / R)) *
          ENNReal.ofReal (M * ((n : ℝ) + 1) ^ N) := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show -(1 / R) * (n : ℝ) = -(n : ℝ) / R by ring]
          ring
  have hsum := summable_pow_mul_exp_neg_div hR N (R ^ (-(d : ℝ)) * M)
  calc _ ≤ ∑' n : ℕ, ENNReal.ofReal (R ^ (-(d : ℝ)) * M *
        (((n : ℝ) + 1) ^ N * Real.exp (-(1 / R) * n))) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' n : ℕ, R ^ (-(d : ℝ)) * M *
        (((n : ℝ) + 1) ^ N * Real.exp (-(1 / R) * n))) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-! ## Growth of a function from the growth of its gradient -/

/-- **Poincaré on `B_R`**: if `∫_{B_R} |g|² ≤ M R^n` for `R ≥ 1`, then
`∫_{B_R} f² ≤ A R^{d+2+n}` for `R ≥ 1`. The mean of `f` on `B_R` is compared with
`∫_{B_1} f²` through `∫_{B_1} (f - (f)_{B_R})² ≤ ∫_{B_R} (f - (f)_{B_R})²`. -/
theorem ball_sq_integral_le_of_gradient_growth (hd : 2 ≤ d) {f : Vec d → ℝ} {g : Vec d → Vec d}
    (hweak : HasWeakGradient Set.univ f g)
    (hloc : ∀ R : ℝ, 0 < R → MemLp f 2 (volume.restrict (ball (0 : Vec d) R)) ∧
      MemLp g 2 (volume.restrict (ball (0 : Vec d) R)))
    (n : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hG : ∀ R : ℝ, 1 ≤ R → ∫ x in ball (0 : Vec d) R, euclideanSq (g x) ≤ M * R ^ n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ R : ℝ, 1 ≤ R →
      ∫ x in ball (0 : Vec d) R, f x ^ 2 ≤ A * R ^ (d + 2 + n) := by
  obtain ⟨CP, hCP, hP⟩ := ballPoincareEstimate_from_pde d hd
  set F1 := ∫ x in ball (0 : Vec d) 1, f x ^ 2 with hF1
  have hF10 : 0 ≤ F1 := setIntegral_nonneg (measurableSet_ball' 0 1) fun x _ => sq_nonneg _
  refine ⟨6 * (CP ^ 2 * M) + 4 * F1, by positivity, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨hfR, hgR⟩ := hloc R hR0
  obtain ⟨hf1, -⟩ := hloc 1 one_pos
  have hfin : ∀ r : ℝ, volume (ball (0 : Vec d) r) ≠ ⊤ := fun r => (volume_ball_lt_top 0 r).ne
  set m := ⨍ x in ball (0 : Vec d) R, f x with hm
  have hweakR : HasWeakGradient (ball (0 : Vec d) R) f g :=
    hasWeakGradient_mono (Set.subset_univ _) hweak
  have hPo := hP 0 R hR0 f g hfR hgR hweakR
  simp only [sq_abs] at hPo
  set P := ∫ x in ball (0 : Vec d) R, (f x - m) ^ 2 with hPdef
  set G := ∫ x in ball (0 : Vec d) R, euclideanSq (g x) with hGdef
  have hG0 : 0 ≤ G := setIntegral_nonneg (measurableSet_ball' 0 R) fun x _ =>
    heatWeightedSq_euclideanSq_nonneg _
  have hPle : P ≤ (CP * R) ^ 2 * G := by
    have := (Real.sqrt_le_iff.mp hPo).2
    rwa [mul_pow, Real.sq_sqrt hG0] at this
  have hsub : ball (0 : Vec d) 1 ⊆ ball 0 R := by
    intro x hx
    have hx' : euclideanNorm (x - 0) < 1 := hx
    exact lt_of_lt_of_le hx' hR
  have hint2 : Integrable (fun x => (f x - m) ^ 2) (volume.restrict (ball (0 : Vec d) R)) := by
    have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
      isFiniteMeasure_restrict.mpr (hfin R)
    exact (hfR.sub (memLp_const m)).integrable_sq
  have hP1 : ∫ x in ball (0 : Vec d) 1, (f x - m) ^ 2 ≤ P :=
    setIntegral_mono_set hint2 (Eventually.of_forall fun x => sq_nonneg _)
      (Eventually.of_forall hsub)
  have hA := heatWeightedSq_integral_sq_le (hfin R) hfR m
  have hB := heatWeightedSq_sq_mul_volume_le (hfin 1) hf1 m
  have hvol := heatWeightedSq_volume_real_ball (z := (0 : Vec d)) hR0
  have hP0 : 0 ≤ P := setIntegral_nonneg (measurableSet_ball' 0 R) fun x _ => sq_nonneg _
  have hRd : (1 : ℝ) ≤ R ^ d := one_le_pow₀ hR
  have hRn : (1 : ℝ) ≤ R ^ n := one_le_pow₀ hR
  have hR2 : (1 : ℝ) ≤ R ^ 2 := one_le_pow₀ hR
  have hPQ : P ≤ R ^ 2 * R ^ n * (CP ^ 2 * M) := by
    calc P ≤ (CP * R) ^ 2 * G := hPle
      _ ≤ (CP * R) ^ 2 * (M * R ^ n) := mul_le_mul_of_nonneg_left (hG R hR) (sq_nonneg _)
      _ = _ := by ring
  have hm1 : m ^ 2 * volume.real (ball (0 : Vec d) 1) ≤ 2 * F1 + 2 * P := by linarith
  have hmR : m ^ 2 * volume.real (ball (0 : Vec d) R) ≤ R ^ d * (2 * F1 + 2 * P) := by
    rw [hvol, ← mul_assoc, mul_comm (m ^ 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left hm1 (by positivity)
  have hFR : ∫ x in ball (0 : Vec d) R, f x ^ 2 ≤ (2 + 4 * R ^ d) * P + 4 * R ^ d * F1 := by
    linarith
  have hXY : R ^ (d + 2 + n) = R ^ d * (R ^ 2 * R ^ n) := by rw [pow_add, pow_add]; ring
  have h1 : 4 * R ^ d * F1 ≤ 4 * F1 * (R ^ d * (R ^ 2 * R ^ n)) := by
    have h2 : 1 ≤ R ^ 2 * R ^ n := one_le_mul_of_one_le_of_one_le hR2 hRn
    calc 4 * R ^ d * F1 = 4 * R ^ d * F1 * 1 := by ring
      _ ≤ 4 * R ^ d * F1 * (R ^ 2 * R ^ n) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have h3 : (2 + 4 * R ^ d) * P ≤ (6 * R ^ d) * (R ^ 2 * R ^ n * (CP ^ 2 * M)) :=
    calc (2 + 4 * R ^ d) * P ≤ (6 * R ^ d) * P :=
          mul_le_mul_of_nonneg_right (by linarith) hP0
      _ ≤ _ := mul_le_mul_of_nonneg_left hPQ (by positivity)
  calc ∫ x in ball (0 : Vec d) R, f x ^ 2 ≤ (2 + 4 * R ^ d) * P + 4 * R ^ d * F1 := hFR
    _ ≤ (6 * R ^ d) * (R ^ 2 * R ^ n * (CP ^ 2 * M)) +
        4 * F1 * (R ^ d * (R ^ 2 * R ^ n)) := add_le_add h3 h1
    _ = _ := by rw [hXY]; ring

/-! ## The heat calculus data from polynomial growth of the gradient -/

/-- **The heat calculus data from polynomial growth of the gradient**: a locally square integrable
`f` with weak gradient `g` and `∫_{B_R} |g|² ≤ M R^n` (`R ≥ 1`) has `∫ Ψ_R f² < ∞` for every
`R > 0` and `Φ_{x,s} |∂_j f| ∈ L¹` for every `s > 0`. -/
theorem heatCalculusData_of_gradient_growth (hd : 2 ≤ d) {f : Vec d → ℝ} {g : Vec d → Vec d}
    (hweak : HasWeakGradient Set.univ f g) (hgm : Measurable g)
    (hloc : ∀ R : ℝ, 0 < R → MemLp f 2 (volume.restrict (ball (0 : Vec d) R)) ∧
      MemLp g 2 (volume.restrict (ball (0 : Vec d) R)))
    (n : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hG : ∀ R : ℝ, 1 ≤ R → ∫ x in ball (0 : Vec d) R, euclideanSq (g x) ≤ M * R ^ n) :
    HeatCalculusData f g := by
  refine ⟨hweak, fun R hR => (hloc R hR).1, fun R hR => ?_, fun s hs x j => ?_⟩
  · obtain ⟨A, hA, hAR⟩ := ball_sq_integral_le_of_gradient_growth hd hweak hloc n hM hG
    have hfm : AEStronglyMeasurable f volume :=
      aestronglyMeasurable_of_memLp_ball fun R hR => (hloc R hR).1
    refine lintegral_expMask_mul_sq_lt_top_of_pow_growth hfm (d + 2 + n) hA (fun ρ hρ => ?_) hR
    have hρ0 : 0 < ρ := by linarith
    have hf2 := (hloc ρ hρ0).1
    have hpt : ∀ y, ‖f y‖ₑ ^ 2 = ENNReal.ofReal (f y ^ 2) := fun y => by
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    simp_rw [hpt]
    rw [← ofReal_integral_eq_lintegral_ofReal hf2.integrable_sq
      (Eventually.of_forall fun y => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hAR ρ hρ)
  · have hEm : Measurable fun y => euclideanSq (g y) := by
      unfold euclideanSq dot
      exact Finset.measurable_sum _ fun i _ =>
        ((measurable_pi_apply i).comp hgm).mul ((measurable_pi_apply i).comp hgm)
    have hv1 : 0 ≤ volume.real (ball (0 : Vec d) 1) := measureReal_nonneg
    have hmass : ∀ R : ℝ, 1 ≤ R →
        ∫⁻ y in ball (0 : Vec d) R, ENNReal.ofReal (1 + euclideanSq (g y)) ≤
          ENNReal.ofReal ((volume.real (ball (0 : Vec d) 1) + M) * R ^ (d + n)) := by
      intro R hR
      have hR0 : 0 < R := by linarith
      have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
        isFiniteMeasure_restrict.mpr (volume_ball_lt_top 0 R).ne
      have hE := heatWeightedSq_integrable_euclideanSq (hloc R hR0).2
      have hint : Integrable (fun y => 1 + euclideanSq (g y))
          (volume.restrict (ball (0 : Vec d) R)) := (integrable_const 1).add hE
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun y =>
        add_nonneg zero_le_one (heatWeightedSq_euclideanSq_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_add (integrable_const 1) hE, setIntegral_const, smul_eq_mul, mul_one,
        heatWeightedSq_volume_real_ball hR0]
      have h1 : R ^ d ≤ R ^ (d + n) := pow_le_pow_right₀ hR (by omega)
      have h2 : R ^ n ≤ R ^ (d + n) := pow_le_pow_right₀ hR (by omega)
      have h3 := hG R hR
      nlinarith [mul_le_mul_of_nonneg_right h1 hv1, mul_le_mul_of_nonneg_left h2 hM]
    obtain ⟨B, hB, hBle⟩ := exists_lintegral_mul_heatKernel_le_of_ball_mass (d + n)
      (add_nonneg hv1 hM) hs x
    have hfin := hBle (hEm.const_add 1).ennreal_ofReal hmass
    have hK0 : ∀ y, 0 ≤ euclideanHeatKernel s (x - y) := fun y =>
      euclideanHeatKernel_nonneg hs.le _
    refine ⟨(((continuous_euclideanHeatKernel s).comp
      (continuous_const.sub continuous_id)).measurable.mul
      (continuous_abs.measurable.comp ((measurable_pi_apply j).comp hgm))).aestronglyMeasurable,
      ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y =>
      mul_nonneg (hK0 y) (abs_nonneg _))]
    refine lt_of_le_of_lt (lintegral_mono fun y => ?_) (hfin.trans_lt hB.lt_top)
    show ENNReal.ofReal (euclideanHeatKernel s (x - y) * |g y j|) ≤
      ENNReal.ofReal (1 + euclideanSq (g y)) * ENNReal.ofReal (euclideanHeatKernel s (x - y))
    rw [← ENNReal.ofReal_mul (add_nonneg zero_le_one (heatWeightedSq_euclideanSq_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hc := abs_component_le_euclideanNorm (g y) j
    have hn := euclideanNorm_nonneg (g y)
    have hle : |g y j| ≤ 1 + euclideanSq (g y) := by
      rw [euclideanSq_eq_euclideanNorm_sq]
      nlinarith [sq_nonneg (euclideanNorm (g y) - 1)]
    calc euclideanHeatKernel s (x - y) * |g y j| ≤
        euclideanHeatKernel s (x - y) * (1 + euclideanSq (g y)) :=
          mul_le_mul_of_nonneg_left hle (hK0 y)
      _ = _ := mul_comm _ _

/-! ## Growth of the gradient of the flux corrector -/

/-- `(Φ_{0,r}(0))^{-1} = (4π)^{d/2} r^d`. -/
theorem heatKernelPeak_inv_eq {r : ℝ} (hr : 0 < r) :
    (heatKernelPeak d r)⁻¹ = (4 * Real.pi) ^ ((d : ℝ) / 2) * r ^ d := by
  unfold heatKernelPeak
  rw [neg_div, Real.rpow_neg (by positivity), inv_inv,
    Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  rw [← Real.rpow_natCast r d, ← Real.rpow_two, ← Real.rpow_mul hr.le]
  congr 1
  ring

/-- **The gradient energy on `B_r` from the heat kernel at scale `r`**:
`Φ_{0,r} ≥ (Φ_{0,r}(0)) e^{-1/4}` on `B_r`. -/
theorem integral_ball_euclideanSq_le_heatKernel {g : Vec d → Vec d} {r : ℝ} (hr : 0 < r)
    (hgr : MemLp g 2 (volume.restrict (ball (0 : Vec d) r)))
    (hE : Integrable fun x => heatKernel 0 r x * euclideanSq (g x)) :
    ∫ x in ball (0 : Vec d) r, euclideanSq (g x) ≤
      (heatKernelPeak d r)⁻¹ * Real.exp (1 / 4) * ∫ x, heatKernel 0 r x * euclideanSq (g x) := by
  have hpk : 0 < heatKernelPeak d r := by unfold heatKernelPeak; positivity
  set c := heatKernelPeak d r * Real.exp (-(1 / 4)) with hc
  have hc0 : 0 < c := by positivity
  have hint := heatWeightedSq_integrable_euclideanSq hgr
  have hlow : ∀ x ∈ ball (0 : Vec d) r, c ≤ heatKernel 0 r x := by
    intro x hx
    have hx' : euclideanNorm (x - 0) < r := hx
    rw [heatKernel_eq, hc]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hpk.le
    rw [euclideanSq_eq_euclideanNorm_sq]
    have h0 := euclideanNorm_nonneg (x - 0)
    have h1 : euclideanNorm (x - 0) ^ 2 ≤ r ^ 2 := by nlinarith
    have h4 : 0 < 4 * r ^ 2 := by positivity
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ h4]
    linarith
  have h1 : ∫ x in ball (0 : Vec d) r, c * euclideanSq (g x) ≤
      ∫ x in ball (0 : Vec d) r, heatKernel 0 r x * euclideanSq (g x) :=
    setIntegral_mono_on (hint.const_mul c) hE.integrableOn (measurableSet_ball' 0 r)
      fun x hx => mul_le_mul_of_nonneg_right (hlow x hx) (heatWeightedSq_euclideanSq_nonneg _)
  have h2 : ∫ x in ball (0 : Vec d) r, heatKernel 0 r x * euclideanSq (g x) ≤
      ∫ x, heatKernel 0 r x * euclideanSq (g x) :=
    setIntegral_le_integral hE (Eventually.of_forall fun x =>
      mul_nonneg (heatWeightedSq_heatKernel_nonneg _ _ _) (heatWeightedSq_euclideanSq_nonneg _))
  rw [integral_const_mul] at h1
  have hcinv : c⁻¹ = (heatKernelPeak d r)⁻¹ * Real.exp (1 / 4) := by
    rw [hc, mul_inv, ← Real.exp_neg, neg_neg]
  rw [← hcinv, ← div_eq_inv_mul, le_div_iff₀ hc0]
  calc (∫ x in ball (0 : Vec d) r, euclideanSq (g x)) * c =
      c * ∫ x in ball (0 : Vec d) r, euclideanSq (g x) := mul_comm _ _
    _ ≤ _ := h1.trans h2

variable {K : ℝ} {P : Measure (CoefficientField d K)} {e : Vec d}

/-- **Almost sure polynomial growth of `∇S_{e,jk}`**: by (6.8), almost surely
`∫_{B_R} |∇S_{e,jk}|² ≤ M R^{d+2}` for all `R ≥ 1`. The expectations of
`X_n = ∫ Φ_{0,n+1} |∇S_{e,jk}|²` are bounded, so `∑ₙ (n+1)^{-2} X_n` is almost surely finite. -/
theorem FluxCorrector.ae_ball_gradient_growth (hd : 2 ≤ d) (hK : 1 ≤ K) (hP : LawHypotheses P)
    (he : euclideanNorm e = 1) {φ : Corrector P e} (S : FluxCorrector φ) (j k : Fin d) :
    ∀ᵐ a ∂P, ∃ M : ℝ, 0 ≤ M ∧ ∀ R : ℝ, 1 ≤ R →
      ∫ x in ball (0 : Vec d) R, euclideanSq (S.grad a j k x) ≤ M * R ^ (d + 2) := by
  have : IsProbabilityMeasure P := hP.1
  rcases hK.eq_or_lt with rfl | hK1
  · filter_upwards [S.ae_grad_eq_zero_of_unit_ellipticity hd] with a ha
    refine ⟨0, le_rfl, fun R _ => ?_⟩
    have h0 : ∫ x in ball (0 : Vec d) R, euclideanSq (S.grad a j k x) = 0 :=
      integral_eq_zero_of_ae (ae_restrict_of_ae (ha.mono fun x hx => by
        simp [hx j k, euclideanSq, dot]))
    rw [h0, zero_mul]
  obtain ⟨δ, C, hδ, hC, hE⟩ := exists_fluxCorrector_gradient_gaussian_square_energy_tail d hd K hK1
  have hn1 : ∀ n : ℕ, (1 : ℝ) ≤ (n : ℝ) + 1 := fun n => by
    have := Nat.cast_nonneg (α := ℝ) n; linarith
  set X : ℕ → CoefficientField d K → ℝ := fun n a =>
    ∫ x, heatKernel 0 ((n : ℝ) + 1) x * euclideanSq (S.grad a j k x) with hX
  have hOs : ∀ n, OsBound P (X n) (1 + δ) C := fun n =>
    (hE P hP e he φ S j k 0 _ (hn1 n)).2
  have hint : ∀ n : ℕ, ∀ᵐ a ∂P, Integrable (fun x =>
      heatKernel 0 ((n : ℝ) + 1) x * euclideanSq (S.grad a j k x)) := fun n =>
    (hE P hP e he φ S j k 0 _ (hn1 n)).1.mono fun a ha => ha.2
  have hX0 : ∀ n a, 0 ≤ X n a := fun n a => integral_nonneg fun x =>
    mul_nonneg (heatWeightedSq_heatKernel_nonneg _ _ _) (heatWeightedSq_euclideanSq_nonneg _)
  have hEX : ∀ n, ∫⁻ a, ENNReal.ofReal (X n a) ∂P ≤ ENNReal.ofReal (2 * C) := by
    intro n
    obtain ⟨hi, hle⟩ := (hOs n).integrable_and_integral_le (by linarith) (hX0 n)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (hX0 n))]
    exact ENNReal.ofReal_le_ofReal hle
  set w : ℕ → ℝ := fun n => (((n : ℝ) + 1) ^ 2)⁻¹ with hw
  have hw0 : ∀ n, 0 < w n := fun n => by
    have := hn1 n
    simp only [hw]
    positivity
  have hwsum : Summable w := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
    refine h.congr fun n => ?_
    simp [hw]
  have hYm : Measurable fun a => ∑' n, ENNReal.ofReal (w n) * ENNReal.ofReal (X n a) := by
    simp_rw [ENNReal.tsum_eq_iSup_sum]
    exact .iSup fun t => t.measurable_fun_sum fun n _ => (hOs n).1.ennreal_ofReal.const_mul _
  have hYfin : ∫⁻ a, ∑' n, ENNReal.ofReal (w n) * ENNReal.ofReal (X n a) ∂P < ⊤ := by
    rw [lintegral_tsum fun n => ((hOs n).1.ennreal_ofReal.const_mul _).aemeasurable]
    calc ∑' n, ∫⁻ a, ENNReal.ofReal (w n) * ENNReal.ofReal (X n a) ∂P
        ≤ ∑' n, ENNReal.ofReal (w n * (2 * C)) := ENNReal.tsum_le_tsum fun n => by
          rw [lintegral_const_mul _ (hOs n).1.ennreal_ofReal, ENNReal.ofReal_mul (hw0 n).le]
          gcongr; exact hEX n
      _ = ENNReal.ofReal (∑' n, w n * (2 * C)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (hw0 n).le (by linarith))
            (hwsum.mul_right _)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top hYm hYfin.ne, ae_all_iff.mpr hint, S.locally_square_integrable]
    with a hYa hia hloc
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℝ,
      M0 = (∑' n, ENNReal.ofReal (w n) * ENNReal.ofReal (X n a)).toReal := ⟨_, rfl⟩
  have hM00 : 0 ≤ M0 := by rw [hM0]; exact ENNReal.toReal_nonneg
  have hXn : ∀ n : ℕ, X n a ≤ ((n : ℝ) + 1) ^ 2 * M0 := by
    intro n
    have h1 : ENNReal.ofReal (w n) * ENNReal.ofReal (X n a) ≤
        ∑' n, ENNReal.ofReal (w n) * ENNReal.ofReal (X n a) :=
      ENNReal.le_tsum (f := fun n => ENNReal.ofReal (w n) * ENNReal.ofReal (X n a)) n
    have h2 : w n * X n a ≤ M0 := by
      rw [hM0, ← ENNReal.ofReal_le_iff_le_toReal hYa.ne, ENNReal.ofReal_mul (hw0 n).le]
      exact h1
    have hq : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by have := hn1 n; positivity
    calc X n a = ((n : ℝ) + 1) ^ 2 * (w n * X n a) := by
          simp only [hw]
          rw [← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hq.le
  set cd := (4 * Real.pi) ^ ((d : ℝ) / 2) * Real.exp (1 / 4) with hcd
  have hcd0 : 0 ≤ cd := by positivity
  refine ⟨cd * 2 ^ (d + 2) * M0, by positivity, fun R hR => ?_⟩
  obtain ⟨n, hρR, hρ2⟩ : ∃ n : ℕ, R ≤ (n : ℝ) + 1 ∧ (n : ℝ) + 1 ≤ 2 * R :=
    ⟨⌊R⌋₊, (Nat.lt_floor_add_one R).le,
      by have := Nat.floor_le (by linarith : (0 : ℝ) ≤ R); linarith⟩
  have hρ0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hsub : ball (0 : Vec d) R ⊆ ball 0 ((n : ℝ) + 1) := fun x hx =>
    show euclideanNorm (x - 0) < (n : ℝ) + 1 from
      lt_of_lt_of_le (show euclideanNorm (x - 0) < R from hx) hρR
  have hgρ := (hloc _ hρ0 j k).2
  have hmono : ∫ x in ball (0 : Vec d) R, euclideanSq (S.grad a j k x) ≤
      ∫ x in ball (0 : Vec d) ((n : ℝ) + 1), euclideanSq (S.grad a j k x) :=
    setIntegral_mono_set (heatWeightedSq_integrable_euclideanSq hgρ)
      (Eventually.of_forall fun x => heatWeightedSq_euclideanSq_nonneg _)
      (Eventually.of_forall hsub)
  have hball := integral_ball_euclideanSq_le_heatKernel hρ0 hgρ (hia n)
  rw [heatKernelPeak_inv_eq hρ0] at hball
  calc ∫ x in ball (0 : Vec d) R, euclideanSq (S.grad a j k x)
      ≤ (4 * Real.pi) ^ ((d : ℝ) / 2) * ((n : ℝ) + 1) ^ d * Real.exp (1 / 4) * X n a :=
        hmono.trans hball
    _ ≤ (4 * Real.pi) ^ ((d : ℝ) / 2) * ((n : ℝ) + 1) ^ d * Real.exp (1 / 4) *
        (((n : ℝ) + 1) ^ 2 * M0) := mul_le_mul_of_nonneg_left (hXn n) (by positivity)
    _ = cd * M0 * ((n : ℝ) + 1) ^ (d + 2) := by rw [hcd, pow_add]; ring
    _ ≤ cd * M0 * (2 * R) ^ (d + 2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0.le hρ2 _) (by positivity)
    _ = cd * 2 ^ (d + 2) * M0 * R ^ (d + 2) := by rw [mul_pow]; ring

/-- **The heat calculus data of the flux corrector entries.**
Filled gap: the print uses this integrability without comment (AKM 15612-15615, as for the
corrector in (4.6)). Almost surely, every entry `S_{e,jk}` has `∫ Ψ_R S_{e,jk}² < ∞` for `R > 0`
and `Φ_{x,s} |∇S_{e,jk}| ∈ L¹` for `s > 0`, for every `d ≥ 2`. -/
theorem FluxCorrector.ae_heatCalculusData (hd : 2 ≤ d) (hK : 1 ≤ K) (hP : LawHypotheses P)
    (he : euclideanNorm e = 1) {φ : Corrector P e} (S : FluxCorrector φ) :
    ∀ᵐ a ∂P, ∀ j k : Fin d,
      HeatCalculusData (fun x => S.potential a x j k) (S.grad a j k) := by
  have hgr : ∀ᵐ a ∂P, ∀ j k : Fin d, ∃ M : ℝ, 0 ≤ M ∧ ∀ R : ℝ, 1 ≤ R →
      ∫ x in ball (0 : Vec d) R, euclideanSq (S.grad a j k x) ≤ M * R ^ (d + 2) :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => S.ae_ball_gradient_growth hd hK hP he j k
  filter_upwards [S.weak_gradient, S.locally_square_integrable, hgr] with a hw hloc hG j k
  obtain ⟨M, hM, hMR⟩ := hG j k
  exact heatCalculusData_of_gradient_growth hd (hw j k)
    ((S.measurable_grad j k).comp (measurable_const.prodMk measurable_id))
    (fun R hR => hloc R hR j k) (d + 2) hM hMR

end QSH
