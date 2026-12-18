import QuantitativeStochasticHomogenization.Ch08.Sec05.Lemma819FarAnnuli

/-!
# Lemma 8.19, Step 4, the term with `∇_y P` for `t > 4s`: the assembly (erratum 8.19-g)

Armstrong–Kuusi–Mourrat, Section 8.5, proof of Lemma 8.19, Step 4 (pp. 331–332).

Departure from the printed proof (erratum 8.19-g): the second line of (8.67) fails for `t ≫ s` (see
`Lemma819FarAnnuli.lean`); for `t > 4s` the bound of the last line of (8.67), in the radial form
used by "the same argument as in the end of Step 3", is proved by the split
`h^q = h^q 1_{N^c} + h^q 1_N`, `N = B_{√t/4}(y)`; (ii) for the first term on balls of radius
`ε√t/4` and (8.61)-(8.62) with the semigroup property, as printed; (iii)-(iv) for the second term
(`radial_grad_large_fa`). Then (8.66) (Hölder in the balls and in `r`) and the closing, as printed
(`lemma819_far_grad_large_finite`, `lemma819_far_grad_large_top`).
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The exponents of (iv): for `4s < t`, `2θα ≤ γ` and `S ≥ 0`,
`t^{-d/2} e^{-qα(1-2θ)S/(4t)} e^{-qγS/(4t)} ≤ (4/5)^{-d/2} (t + s)^{-d/2} (e^{-αS/(4(t+s))})^q`. -/
theorem near_exponent_le_fa {q α θ γ t s S : ℝ} (hq : 0 < q) (hα : 0 < α)
    (hθα : 2 * θ * α ≤ γ) (ht : 0 < t) (hs : 0 < s) (hts : 4 * s < t) (hS : 0 ≤ S) :
    t ^ (-(d : ℝ) / 2) * (Real.exp (-(q * α * (1 - 2 * θ) * S) / (4 * t)) *
        Real.exp (-(q * γ * S) / (4 * t))) ≤
      (4 / 5 : ℝ) ^ (-(d : ℝ) / 2) * (t + s) ^ (-(d : ℝ) / 2) *
        Real.exp (-(α * S) / (4 * (t + s))) ^ q := by
  have hu : 0 < t + s := by linarith
  have htu : t ^ (-(d : ℝ) / 2) ≤ (4 / 5 : ℝ) ^ (-(d : ℝ) / 2) * (t + s) ^ (-(d : ℝ) / 2) := by
    rw [← Real.mul_rpow (by norm_num) hu.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
      (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
  have hexp : Real.exp (-(q * α * (1 - 2 * θ) * S) / (4 * t)) *
      Real.exp (-(q * γ * S) / (4 * t)) ≤ Real.exp (-(α * S) / (4 * (t + s))) ^ q := by
    rw [← Real.exp_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : 0 ≤ q * (γ - 2 * θ * α) * S / (4 * t) := by
      have : 0 ≤ γ - 2 * θ * α := by linarith
      positivity
    have h2 : q * α * S / (4 * (t + s)) ≤ q * α * S / (4 * t) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have e1 : -(q * α * (1 - 2 * θ) * S) / (4 * t) + -(q * γ * S) / (4 * t) =
        -(q * α * S / (4 * t)) - q * (γ - 2 * θ * α) * S / (4 * t) := by ring
    have e2 : -(α * S) / (4 * (t + s)) * q = -(q * α * S / (4 * (t + s))) := by ring
    rw [e1, e2]
    linarith only [h1, h2]
  exact mul_le_mul htu hexp (by positivity) (by positivity)

/-- **(ii) in radial form**: the part of `h^q` away from `N = B_{√t/4}(y)`, for `t, s > 0`:
balls of radius `ε√t/4` (`average_far_region_fa`, `lintegral_ball_le_average_balls`), then (8.62)
and the semigroup property (`lintegral_average_le_heatKernel_far`), as printed. -/
theorem radial_far_region_fa_of_grad (hd : 2 ≤ d) {Λ α α' β β₂ α₃ α₁ K ε q c : ℝ} (hα : 0 < α)
    (hα' : 0 < α') (hεα : α * (1 + ε) ^ 2 ≤ α') (hβ : 0 < β) (hββ₂ : β < β₂) (hβ₂α₃ : β₂ ≤ α₃)
    (hα₃α₁ : α₃ < α₁) (hK : 0 < K) (hε : 0 < ε) (hε1 : ε ≤ 1) (hq : 0 < q) (hq2 : q ≤ 2)
    (hc : 0 ≤ c) :
    ∃ A : ℝ, 0 < A ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d),
      IsParabolicGreenFunction a P DxP DyP →
      (∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y)) →
      (∀ t x, 0 < t → HasWeakGradient univ (fun y => P t x y) (fun y => DyP t x y)) →
      GreenGradientEnergyBound DxP DyP α₁ K →
      ∀ (x y : Vec d) (t s : ℝ), 0 < t → 0 < s →
        ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) *
          ((volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t),
            (ball y (Real.sqrt t / 4))ᶜ.indicator (fun w => ENNReal.ofReal
              (c * euclideanHeatKernel (s / α') (y - w) *
                (Real.sqrt t * euclideanNorm (DyP t x w)) /
                euclideanHeatKernel (t / β) (x - w)) ^ q) w) ≤
        ENNReal.ofReal (A * s ^ (-((q - 1) * d) / 2) * (t + s) ^ (-(d : ℝ) / 2) *
          Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))) ^ q) := by
  have hβ₂ : 0 < β₂ := hβ.trans hββ₂
  have hα₃0 : 0 < α₃ := hβ₂.trans_le hβ₂α₃
  have hqα : 0 < q * α := mul_pos hq hα
  obtain ⟨Cb, hCb, hb⟩ := green_slice_dy_ball_fg_of_grad (d := d) (Λ := Λ) hα₃0 hα₃α₁ hK hε hε1
  obtain ⟨CB, hCB, hB⟩ := lintegral_average_le_heatKernel_far (d := d) (by omega) hqα
  obtain ⟨KF, hKF⟩ : ∃ KF : ℝ, KF = c * (α' / α) ^ ((d : ℝ) / 2) * lemma819StepTwoConst d β β₂ *
      Cb * (4 * Real.pi / β₂) ^ ((d : ℝ) / 2) := ⟨_, rfl⟩
  have hKF0 : 0 ≤ KF := by
    have := lemma819StepTwoConst_pos (d := d) hβ hββ₂
    rw [hKF]
    positivity
  obtain ⟨kF, hkF⟩ : ∃ kF : ℝ,
      kF = KF ^ q * q ^ (-(d : ℝ) / 2) * (4 * Real.pi / α) ^ (-((q - 1) * d) / 2) := ⟨_, rfl⟩
  have hkF0 : 0 ≤ kF := by rw [hkF]; positivity
  refine ⟨2 ^ d * kF * CB * (4 * Real.pi / (q * α)) ^ (-(d : ℝ) / 2) + 1, by positivity,
    fun a P DxP DyP hP hDx hDy hE8 x y t s ht hs => ?_⟩
  have hst := Real.sqrt_pos.2 ht
  have hu : 0 < t + s := by linarith
  have hDm : AEMeasurable (fun w => euclideanNorm (DyP t x w)) volume :=
    continuous_euclideanNorm_fg.measurable.comp_aemeasurable
      (aemeasurable_greenDyP_of_grad hDy x ht)
  have hFFm : AEMeasurable (fun w => (ball y (Real.sqrt t / 4))ᶜ.indicator (fun w =>
      ENNReal.ofReal (c * euclideanHeatKernel (s / α') (y - w) *
        (Real.sqrt t * euclideanNorm (DyP t x w)) / euclideanHeatKernel (t / β) (x - w)) ^ q) w)
      volume :=
    (((((continuous_const.mul (continuous_euclideanHeatKernel_sub_far _ y)).measurable
      |>.aemeasurable).mul (continuous_const.measurable.aemeasurable.mul hDm)).div
      (continuous_euclideanHeatKernel_sub_far (t / β) x).measurable.aemeasurable
      |>.ennreal_ofReal).pow_const q).indicator (measurableSet_ball_fg y _).compl
  have hFz : ∀ z, (volume (ball z (ε * Real.sqrt t / 4)))⁻¹ *
      ∫⁻ w in ball z (ε * Real.sqrt t / 4), (ball y (Real.sqrt t / 4))ᶜ.indicator (fun w =>
        ENNReal.ofReal (c * euclideanHeatKernel (s / α') (y - w) *
          (Real.sqrt t * euclideanNorm (DyP t x w)) / euclideanHeatKernel (t / β) (x - w)) ^ q) w ≤
      ENNReal.ofReal (kF * s ^ (-((q - 1) * d) / 2)) *
        ENNReal.ofReal (euclideanHeatKernel (s / (q * α)) (z - y)) := by
    intro z
    have h := average_far_region_fa hα hα' hεα hβ hββ₂ hβ₂α₃ hCb.le ht hs hε hε1 hq hq2
      (fun w => Real.sqrt_nonneg _) hDm x y (fun z => hb a P DxP DyP hP hDx hDy hE8 x z t ht) hc z
    rw [← hKF, ofReal_mul_heatKernel_rpow_fg hKF0 hs hα hq y z, ← hkF] at h
    exact h
  have e2 : ENNReal.ofReal (2 ^ d) = 2 ^ d := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have hFr : ∀ r : ℝ, 1 < r →
      (volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t),
        (ball y (Real.sqrt t / 4))ᶜ.indicator (fun w => ENNReal.ofReal
          (c * euclideanHeatKernel (s / α') (y - w) * (Real.sqrt t * euclideanNorm (DyP t x w)) /
            euclideanHeatKernel (t / β) (x - w)) ^ q) w ≤
        ENNReal.ofReal (2 ^ d * (kF * s ^ (-((q - 1) * d) / 2))) *
          ((volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t),
            ENNReal.ofReal (euclideanHeatKernel (s / (q * α)) (w - y))) := by
    intro r hr
    have hρR : ε * Real.sqrt t / 4 ≤ r * Real.sqrt t := by nlinarith
    refine (lintegral_ball_le_average_balls (by positivity) hρR x hFFm).trans ?_
    refine (mul_le_mul_right (mul_le_mul_right (lintegral_mono fun z => hFz z) _) _).trans
      (le_of_eq ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ d), e2]
    ring
  have hΦ : euclideanHeatKernel (t / (q * α) + s / (q * α)) (x - y) =
      (4 * Real.pi / (q * α)) ^ (-(d : ℝ) / 2) * (t + s) ^ (-(d : ℝ) / 2) *
        Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))) ^ q := by
    rw [show t / (q * α) + s / (q * α) = (t + s) / (q * α) by ring,
      euclideanHeatKernel_div_eq_rpow_far hqα hu, ← Real.exp_mul]
    congr 2
    ring
  refine (hB t ht x y (s / (q * α)) (div_pos hs hqα) _ _ hFr).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hΦ]
  refine ENNReal.ofReal_le_ofReal ?_
  have h0 : 0 ≤ s ^ (-((q - 1) * d) / 2) * ((t + s) ^ (-(d : ℝ) / 2) *
      Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))) ^ q) := by positivity
  have e : (2 ^ d * kF * CB * (4 * Real.pi / (q * α)) ^ (-(d : ℝ) / 2) + 1) *
      s ^ (-((q - 1) * d) / 2) * (t + s) ^ (-(d : ℝ) / 2) *
        Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))) ^ q =
      2 ^ d * (kF * s ^ (-((q - 1) * d) / 2)) * CB * ((4 * Real.pi / (q * α)) ^ (-(d : ℝ) / 2) *
        (t + s) ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))) ^ q) +
      s ^ (-((q - 1) * d) / 2) * ((t + s) ^ (-(d : ℝ) / 2) *
        Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))) ^ q) := by ring
  rw [e]
  exact le_add_of_nonneg_right h0

/-- `radial_far_region_fa_of_grad` under `IsParabolicGreenRegular` (its first two clauses). -/
theorem radial_far_region_fa (hd : 2 ≤ d) {Λ α α' β β₂ α₃ α₁ K ε q c : ℝ} (hα : 0 < α)
    (hα' : 0 < α') (hεα : α * (1 + ε) ^ 2 ≤ α') (hβ : 0 < β) (hββ₂ : β < β₂) (hβ₂α₃ : β₂ ≤ α₃)
    (hα₃α₁ : α₃ < α₁) (hK : 0 < K) (hε : 0 < ε) (hε1 : ε ≤ 1) (hq : 0 < q) (hq2 : q ≤ 2)
    (hc : 0 ≤ c) :
    ∃ A : ℝ, 0 < A ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d),
      IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenRegular a P DxP DyP DDP →
      GreenGradientEnergyBound DxP DyP α₁ K →
      ∀ (x y : Vec d) (t s : ℝ), 0 < t → 0 < s →
        ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) *
          ((volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t),
            (ball y (Real.sqrt t / 4))ᶜ.indicator (fun w => ENNReal.ofReal
              (c * euclideanHeatKernel (s / α') (y - w) *
                (Real.sqrt t * euclideanNorm (DyP t x w)) /
                euclideanHeatKernel (t / β) (x - w)) ^ q) w) ≤
        ENNReal.ofReal (A * s ^ (-((q - 1) * d) / 2) * (t + s) ^ (-(d : ℝ) / 2) *
          Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))) ^ q) := by
  obtain ⟨C, hC, h⟩ := radial_far_region_fa_of_grad (Λ := Λ) (α := α) (α' := α') (β := β) (β₂ := β₂)
    (α₃ := α₃) (α₁ := α₁) (K := K) (ε := ε) (q := q) (c := c) hd hα hα' hεα hβ hββ₂ hβ₂α₃ hα₃α₁ hK
    hε hε1 hq hq2 hc
  exact ⟨C, hC, fun a P DxP DyP _ hP hR => h a P DxP DyP hP hR.1 hR.2.1⟩

/-- **(iii)-(iv) in radial form**: the part of `h^q` in `N = B_{√t/4}(y)`, for `s ≥ X(y)²` and
`4s < t`: the mass `lintegral_near_mass_fa`, its position `radial_near_fa`, and
`near_exponent_le_fa` (`2θα ≤ α₃ - β₂`, `t ≤ t + s ≤ 5t/4`). -/
theorem radial_near_region_fa_of_grad (d : ℕ) (Λ α α' β β₂ α₃ α₁ K CL c q θ : ℝ) (hd : 2 ≤ d)
    (hΛ : 1 ≤ Λ) (hα : 0 < α) (hα' : 0 < α') (hβ : 0 < β) (hββ₂ : β < β₂) (hβ₂α₃ : β₂ < α₃)
    (hα₃α₁ : α₃ < α₁) (hK : 0 < K) (hCL : 0 < CL) (hc : 0 ≤ c) (hq : 0 < q) (hq2 : q ≤ 2)
    (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hθα : 2 * θ * α ≤ α₃ - β₂) :
    ∃ A : ℝ, 0 < A ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP →
      (∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y)) →
      (∀ t x, 0 < t → HasWeakGradient univ (fun y => P t x y) (fun y => DyP t x y)) →
      NashAronsonUpperBound P α₁ K → (∀ x, 1 ≤ X x) → ParabolicLipschitzEstimateAbove a X CL →
      ∀ (x y : Vec d) (t s : ℝ), X y ^ 2 ≤ s → 4 * s < t →
        ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) *
          ((volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t),
            (ball y (Real.sqrt t / 4)).indicator (fun w => ENNReal.ofReal
              (c * euclideanHeatKernel (s / α') (y - w) *
                (Real.sqrt t * euclideanNorm (DyP t x w)) /
                euclideanHeatKernel (t / β) (x - w)) ^ q) w) ≤
        ENNReal.ofReal (A * s ^ (-((q - 1) * d) / 2) * (t + s) ^ (-(d : ℝ) / 2) *
          Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))) ^ q) := by
  have hqα : 0 < q * α := mul_pos hq hα
  obtain ⟨CN, hCN, hNm⟩ := lintegral_near_mass_fa_of_grad d Λ α' β β₂ α₃ α₁ K CL c q hd hΛ hα' hβ
    hββ₂
    hβ₂α₃ hα₃α₁ hK hCL hc hq hq2
  obtain ⟨CR, hCR, hRad⟩ := radial_near_fa (d := d) (by omega) hqα hθ hθ2
  refine ⟨CR * CN * (4 / 5 : ℝ) ^ (-(d : ℝ) / 2), by positivity,
    fun a P DxP DyP X hP hDx hDy hNA hX1 hXL x y t s hs hts => ?_⟩
  have hs0 : 0 < s := lt_of_lt_of_le (by nlinarith [hX1 y]) hs
  have ht : 0 < t := by linarith
  refine (hRad x y t ht _ _ (by positivity) (fun w hw => Set.indicator_of_notMem hw _)
    (hNm a P DxP DyP X hP hDx hDy hNA hX1 hXL x y t s ht hs (by linarith))).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hS := euclideanSq_nonneg (x - y)
  have key := near_exponent_le_fa (d := d) hq hα hθα ht hs0 hts hS
  have hs' : 0 ≤ s ^ (-((q - 1) * d) / 2) := Real.rpow_nonneg hs0.le _
  calc CR * t ^ (-(d : ℝ) / 2) *
        Real.exp (-(q * α * (1 - 2 * θ) * euclideanSq (x - y)) / (4 * t)) *
        (CN * s ^ (-((q - 1) * d) / 2) *
          Real.exp (-(q * (α₃ - β₂) * euclideanSq (x - y)) / (4 * t)))
      = (CR * CN * s ^ (-((q - 1) * d) / 2)) * (t ^ (-(d : ℝ) / 2) *
          (Real.exp (-(q * α * (1 - 2 * θ) * euclideanSq (x - y)) / (4 * t)) *
            Real.exp (-(q * (α₃ - β₂) * euclideanSq (x - y)) / (4 * t)))) := by ring
    _ ≤ (CR * CN * s ^ (-((q - 1) * d) / 2)) * ((4 / 5 : ℝ) ^ (-(d : ℝ) / 2) *
          (t + s) ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))) ^ q) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

/-- `radial_near_region_fa_of_grad` under `IsParabolicGreenRegular` (its first two clauses). -/
theorem radial_near_region_fa (d : ℕ) (Λ α α' β β₂ α₃ α₁ K CL c q θ : ℝ) (hd : 2 ≤ d)
    (hΛ : 1 ≤ Λ) (hα : 0 < α) (hα' : 0 < α') (hβ : 0 < β) (hββ₂ : β < β₂) (hβ₂α₃ : β₂ < α₃)
    (hα₃α₁ : α₃ < α₁) (hK : 0 < K) (hCL : 0 < CL) (hc : 0 ≤ c) (hq : 0 < q) (hq2 : q ≤ 2)
    (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hθα : 2 * θ * α ≤ α₃ - β₂) :
    ∃ A : ℝ, 0 < A ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenRegular a P DxP DyP DDP →
      NashAronsonUpperBound P α₁ K → (∀ x, 1 ≤ X x) → ParabolicLipschitzEstimateAbove a X CL →
      ∀ (x y : Vec d) (t s : ℝ), X y ^ 2 ≤ s → 4 * s < t →
        ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) *
          ((volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t),
            (ball y (Real.sqrt t / 4)).indicator (fun w => ENNReal.ofReal
              (c * euclideanHeatKernel (s / α') (y - w) *
                (Real.sqrt t * euclideanNorm (DyP t x w)) /
                euclideanHeatKernel (t / β) (x - w)) ^ q) w) ≤
        ENNReal.ofReal (A * s ^ (-((q - 1) * d) / 2) * (t + s) ^ (-(d : ℝ) / 2) *
          Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))) ^ q) := by
  obtain ⟨C, hC, h⟩ := radial_near_region_fa_of_grad d Λ α α' β β₂ α₃ α₁ K CL c q θ hd hΛ hα hα' hβ
    hββ₂ hβ₂α₃ hα₃α₁ hK hCL hc hq hq2 hθ hθ2 hθα
  exact ⟨C, hC, fun a P DxP DyP _ X hP hR => h a P DxP DyP X hP hR.1 hR.2.1⟩

/-- Departure from the printed proof (erratum 8.19-g): **the last line of (8.67) in radial form, `t > 4s`**
((ii)-(iv) of the split): with
`α' = ½(α + β)` and `h(w) = (β/α')^{d/2} Φ(s/α', y - w) t^{1/2} |∇_y P(t, x, w)| / Φ(t/β, x - w)`,
for `q ∈ (0, 2]`, `∫_1^∞ r^{d+1} e^{-qαr²/4} ⨍_{B_{r√t}(x)} h^q dr` is at most
`A s^{-(q-1)d/2} (t + s)^{-d/2} e^{-qα|x-y|²/(4(t+s))}`: `h^q = h^q 1_{N^c} + h^q 1_N`,
`radial_far_region_fa` and `radial_near_region_fa`. The exponents: `β₂ = β + (α₁ - β)/3` (the
denominator), `α₃ = β + 2(α₁ - β)/3` (the decay of `∇_y P`), `ε` with `α(1 + ε)² ≤ α'` ((ii)) and
`θ` with `2θα ≤ α₃ - β₂` ((iv)). -/
theorem radial_grad_large_fa_of_grad (d : ℕ) (Λ α β α₁ K CL q : ℝ) (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    (hα : 0 < α) (hαβ : α < β) (hβα₁ : β < α₁) (hK : 0 < K) (hCL : 0 < CL) (hq : 0 < q)
    (hq2 : q ≤ 2) :
    ∃ A : ℝ, 0 < A ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP →
      (∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y)) →
      (∀ t x, 0 < t → HasWeakGradient univ (fun y => P t x y) (fun y => DyP t x y)) →
      NashAronsonUpperBound P α₁ K → GreenGradientEnergyBound DxP DyP α₁ K →
      (∀ x, 1 ≤ X x) → ParabolicLipschitzEstimateAbove a X CL →
      ∀ (x y : Vec d) (t s : ℝ), X y ^ 2 ≤ s → 4 * s < t →
        ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) *
          ((volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t),
            ENNReal.ofReal ((β / ((α + β) / 2)) ^ ((d : ℝ) / 2) *
              euclideanHeatKernel (s / ((α + β) / 2)) (y - w) *
              (Real.sqrt t * euclideanNorm (DyP t x w)) /
              euclideanHeatKernel (t / β) (x - w)) ^ q) ≤
        ENNReal.ofReal (A * s ^ (-((q - 1) * d) / 2) * (t + s) ^ (-(d : ℝ) / 2) *
          Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))) ^ q) := by
  have hβ : 0 < β := hα.trans hαβ
  have hα'0 : 0 < (α + β) / 2 := by linarith
  have hββ₂ : β < β + (α₁ - β) / 3 := by linarith
  have hβ₂α₃ : β + (α₁ - β) / 3 < β + 2 * (α₁ - β) / 3 := by linarith
  have hα₃α₁ : β + 2 * (α₁ - β) / 3 < α₁ := by linarith
  obtain ⟨ε, hε, hε1, hεα⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ α * (1 + ε) ^ 2 ≤ (α + β) / 2 := by
    refine ⟨min 1 (((α + β) / 2 - α) / (3 * α)), lt_min one_pos (div_pos (by linarith)
      (by positivity)), min_le_left _ _, ?_⟩
    have h1 := min_le_left 1 (((α + β) / 2 - α) / (3 * α))
    have h2 := min_le_right 1 (((α + β) / 2 - α) / (3 * α))
    have h0 : 0 < min 1 (((α + β) / 2 - α) / (3 * α)) :=
      lt_min one_pos (div_pos (by linarith) (by positivity))
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hα.le h0.le)]
  obtain ⟨θ, hθ, hθ2, hθα⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧
      2 * θ * α ≤ β + 2 * (α₁ - β) / 3 - (β + (α₁ - β) / 3) := by
    refine ⟨min (1 / 2) ((α₁ - β) / 3 / (2 * α)), lt_min (by norm_num) (div_pos (by linarith)
      (by positivity)), min_le_left _ _, ?_⟩
    have h := min_le_right (1 / 2 : ℝ) ((α₁ - β) / 3 / (2 * α))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hc0 : 0 ≤ (β / ((α + β) / 2)) ^ ((d : ℝ) / 2) := by positivity
  obtain ⟨A1, hA1, hF⟩ := radial_far_region_fa_of_grad (d := d) (Λ := Λ) hd hα hα'0 hεα hβ hββ₂
    hβ₂α₃.le hα₃α₁ hK hε hε1 hq hq2 hc0
  obtain ⟨A2, hA2, hN⟩ := radial_near_region_fa_of_grad d Λ α ((α + β) / 2) β (β + (α₁ - β) / 3)
    (β + 2 * (α₁ - β) / 3) α₁ K CL _ q θ hd hΛ hα hα'0 hβ hββ₂ hβ₂α₃ hα₃α₁ hK hCL hc0 hq hq2
    hθ hθ2 hθα
  refine ⟨A1 + A2, by positivity,
    fun a P DxP DyP X hP hDx hDy hNA hE8 hX1 hXL x y t s hs hts => ?_⟩
  have hs0 : 0 < s := lt_of_lt_of_le (by nlinarith [hX1 y]) hs
  have ht : 0 < t := by linarith
  have hst := Real.sqrt_pos.2 ht
  have hDm : AEMeasurable (fun w => euclideanNorm (DyP t x w)) volume :=
    continuous_euclideanNorm_fg.measurable.comp_aemeasurable
      (aemeasurable_greenDyP_of_grad hDy x ht)
  obtain ⟨Hq, hHq⟩ : ∃ Hq : Vec d → ℝ≥0∞, Hq = fun w => ENNReal.ofReal
      ((β / ((α + β) / 2)) ^ ((d : ℝ) / 2) * euclideanHeatKernel (s / ((α + β) / 2)) (y - w) *
        (Real.sqrt t * euclideanNorm (DyP t x w)) / euclideanHeatKernel (t / β) (x - w)) ^ q :=
    ⟨_, rfl⟩
  have hHqm : AEMeasurable Hq volume := by
    rw [hHq]
    exact ((((continuous_const.mul (continuous_euclideanHeatKernel_sub_far _ y)).measurable
      |>.aemeasurable).mul (continuous_const.measurable.aemeasurable.mul hDm)).div
      (continuous_euclideanHeatKernel_sub_far (t / β) x).measurable.aemeasurable
      |>.ennreal_ofReal).pow_const q
  have hFFm : AEMeasurable ((ball y (Real.sqrt t / 4))ᶜ.indicator Hq) volume :=
    hHqm.indicator (measurableSet_ball_fg y _).compl
  have hsplit : ∀ r : ℝ,
      ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) *
          ((volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t), Hq w) =
        ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) *
            ((volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t),
              (ball y (Real.sqrt t / 4))ᶜ.indicator Hq w) +
          ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) *
            ((volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t),
              (ball y (Real.sqrt t / 4)).indicator Hq w) := by
    intro r
    have e : ∫⁻ w in ball x (r * Real.sqrt t), Hq w =
        (∫⁻ w in ball x (r * Real.sqrt t), (ball y (Real.sqrt t / 4))ᶜ.indicator Hq w) +
          ∫⁻ w in ball x (r * Real.sqrt t), (ball y (Real.sqrt t / 4)).indicator Hq w :=
      (lintegral_congr fun w =>
        (Set.indicator_compl_add_self_apply (ball y (Real.sqrt t / 4)) Hq w).symm).trans
        (lintegral_add_left' hFFm.restrict _)
    rw [e, mul_add, mul_add]
  have hF' := hF a P DxP DyP hP hDx hDy hE8 x y t s ht hs0
  have hN' := hN a P DxP DyP X hP hDx hDy hNA hX1 hXL x y t s hs hts
  rw [← hHq] at hF' hN'
  rw [← hHq]
  calc ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) *
        ((volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t), Hq w)
      = (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) *
            ((volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t),
              (ball y (Real.sqrt t / 4))ᶜ.indicator Hq w)) +
          ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) *
            ((volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t),
              (ball y (Real.sqrt t / 4)).indicator Hq w) :=
        (lintegral_congr hsplit).trans (lintegral_add_left
          ((measurable_radialWeight_far (d := d) (q * α)).mul
            (measurable_average_ball_far x hst.le _)) _)
    _ ≤ _ := add_le_add hF' hN'
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- `radial_grad_large_fa_of_grad` under `IsParabolicGreenRegular` (its first two clauses). -/
theorem radial_grad_large_fa (d : ℕ) (Λ α β α₁ K CL q : ℝ) (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    (hα : 0 < α) (hαβ : α < β) (hβα₁ : β < α₁) (hK : 0 < K) (hCL : 0 < CL) (hq : 0 < q)
    (hq2 : q ≤ 2) :
    ∃ A : ℝ, 0 < A ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenRegular a P DxP DyP DDP →
      NashAronsonUpperBound P α₁ K → GreenGradientEnergyBound DxP DyP α₁ K →
      (∀ x, 1 ≤ X x) → ParabolicLipschitzEstimateAbove a X CL →
      ∀ (x y : Vec d) (t s : ℝ), X y ^ 2 ≤ s → 4 * s < t →
        ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) *
          ((volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t),
            ENNReal.ofReal ((β / ((α + β) / 2)) ^ ((d : ℝ) / 2) *
              euclideanHeatKernel (s / ((α + β) / 2)) (y - w) *
              (Real.sqrt t * euclideanNorm (DyP t x w)) /
              euclideanHeatKernel (t / β) (x - w)) ^ q) ≤
        ENNReal.ofReal (A * s ^ (-((q - 1) * d) / 2) * (t + s) ^ (-(d : ℝ) / 2) *
          Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))) ^ q) := by
  obtain ⟨C, hC, h⟩ := radial_grad_large_fa_of_grad d Λ α β α₁ K CL q hd hΛ hα hαβ hβα₁ hK hCL hq
    hq2
  exact ⟨C, hC, fun a P DxP DyP _ X hP hR => h a P DxP DyP X hP hR.1 hR.2.1⟩

/-- Departure from the printed proof (erratum 8.19-g): **the `∇_y P` term of Step 4, `p ∈ [2, ∞)`, `t > 4s`**:
with `q = p/(p - 1)`,
the bound of `lemma819_far_grad_finite` for `t > 4s`: (8.66)
(`lintegral_heatKernel_mul_le_holder_far`) with the radial bound `radial_grad_large_fa`, and the
closing `rpow_closing_far`. -/
theorem lemma819_far_grad_large_finite_of_grad {Λ α β α₁ K CL p q : ℝ} (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    (hα : 0 < α) (hαβ : α < β) (hβα₁ : β < α₁) (hK : 0 < K) (hCL : 0 < CL)
    (hpq : p.HolderConjugate q) (hq2 : q ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP →
      (∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y)) →
      (∀ t x, 0 < t → HasWeakGradient univ (fun y => P t x y) (fun y => DyP t x y)) →
      NashAronsonUpperBound P α₁ K → GreenGradientEnergyBound DxP DyP α₁ K →
      (∀ x, 1 ≤ X x) → ParabolicLipschitzEstimateAbove a X CL →
      ∀ (x y : Vec d) (t s : ℝ), X y ^ 2 ≤ s → 4 * s < t → ∀ g : Vec d → ℝ, Measurable g →
      ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
          (Real.sqrt t * euclideanNorm (DyP t x z))) ≤
        ENNReal.ofReal (C * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))) *
          (ENNReal.ofReal (((t + s) / s) ^ ((d : ℝ) / (2 * p))) *
            (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) *
                Real.exp (-(p * (β - α) * r ^ 2) / 8)) *
              normalizedLqNorm (ball x (r * Real.sqrt t)) p (fun z => ‖g z‖ₑ) ^ p) ^ (1 / p)) := by
  have hβ : 0 < β := hα.trans hαβ
  have hp := hpq.pos
  have hq := hpq.symm.pos
  have hα'0 : 0 < (α + β) / 2 := by linarith
  have hα'β : (α + β) / 2 < β := by linarith
  obtain ⟨A, hA, hrad⟩ := radial_grad_large_fa_of_grad d Λ α β α₁ K CL q hd hΛ hα hαβ hβα₁ hK hCL
    hq hq2
  obtain ⟨CA, hCA, hH⟩ := lintegral_heatKernel_mul_le_holder_far (d := d) (by omega) hα hαβ hpq
  refine ⟨CA * A ^ (1 / q), by positivity,
    fun a P DxP DyP X hP hDx hDy hNA hE8 hX1 hXL x y t s hs hts g hg => ?_⟩
  have hs0 : 0 < s := lt_of_lt_of_le (by nlinarith [hX1 y]) hs
  have ht : 0 < t := by linarith
  have hu : 0 < t + s := by linarith
  set gt : Vec d → ℝ := fun z =>
    Real.exp (-((β - (α + β) / 2) * euclideanSq (z - y)) / (4 * s)) * g z with hgt
  have hgtm : Measurable gt :=
    ((by unfold euclideanSq dot; fun_prop : Continuous fun z : Vec d =>
      Real.exp (-((β - (α + β) / 2) * euclideanSq (z - y)) / (4 * s))).measurable).mul hg
  set H : Vec d → ℝ≥0∞ := fun w => ENNReal.ofReal ((β / ((α + β) / 2)) ^ ((d : ℝ) / 2) *
    euclideanHeatKernel (s / ((α + β) / 2)) (y - w) *
    (Real.sqrt t * euclideanNorm (DyP t x w)) / euclideanHeatKernel (t / β) (x - w)) with hH'
  have hDm : AEMeasurable (fun w => euclideanNorm (DyP t x w)) volume :=
    continuous_euclideanNorm_fg.measurable.comp_aemeasurable
      (aemeasurable_greenDyP_of_grad hDy x ht)
  have hHm : AEMeasurable H volume :=
    (((continuous_const.mul (continuous_euclideanHeatKernel_sub_far _ y)).measurable
      |>.aemeasurable).mul (continuous_const.measurable.aemeasurable.mul hDm)).div
      (continuous_euclideanHeatKernel_sub_far (t / β) x).measurable.aemeasurable
      |>.ennreal_ofReal
  set E := Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))) with hE
  have hI : ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) *
        normalizedLqNorm (ball x (r * Real.sqrt t)) q H ^ q ≤
      ENNReal.ofReal (A * s ^ (-((q - 1) * d) / 2) * (t + s) ^ (-(d : ℝ) / 2) * E ^ q) := by
    simp_rw [normalizedLqNorm_rpow_self_far _ hq H]
    exact hrad a P DxP DyP X hP hDx hDy hNA hE8 hX1 hXL x y t s hs hts
  set G := fun f : Vec d → ℝ => (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) *
      Real.exp (-(p * (β - α) * r ^ 2) / 8)) *
      normalizedLqNorm (ball x (r * Real.sqrt t)) p (fun z => ‖f z‖ₑ) ^ p) ^ (1 / p) with hG
  have hY : G gt ≤ G g :=
    ENNReal.rpow_le_rpow (lintegral_mono fun r => mul_le_mul_right (ENNReal.rpow_le_rpow
      (normalizedLqNorm_mono_far _ hp.le fun z =>
        enorm_exp_mul_le_far (exponent_nonpos_far hα'β hs0 (z - y)) (g z)) hp.le) _)
      (one_div_nonneg.2 hp.le)
  have hcl : ENNReal.ofReal CA * ENNReal.ofReal (A * s ^ (-((q - 1) * d) / 2) *
      (t + s) ^ (-(d : ℝ) / 2) * E ^ q) ^ (1 / q) =
      ENNReal.ofReal (CA * A ^ (1 / q) * (t + s) ^ (-(d : ℝ) / 2) * E) *
        ENNReal.ofReal (((t + s) / s) ^ ((d : ℝ) / (2 * p))) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.2 hq.le),
      rpow_closing_far hpq hA.le hs0 hu (Real.exp_pos _).le, ← ENNReal.ofReal_mul hCA.le,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  calc ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
          (Real.sqrt t * euclideanNorm (DyP t x z)))
      = ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (t / β) (x - z)) * (‖gt z‖ₑ * H z) :=
        lintegral_congr fun z => heatKernel_mul_eq_far hα'0 hβ hs0 ht x y z (g z) _
    _ ≤ ENNReal.ofReal CA *
          (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) *
            normalizedLqNorm (ball x (r * Real.sqrt t)) q H ^ q) ^ (1 / q) * G gt :=
        hH t ht x gt hgtm H hHm
    _ ≤ ENNReal.ofReal CA * ENNReal.ofReal (A * s ^ (-((q - 1) * d) / 2) *
          (t + s) ^ (-(d : ℝ) / 2) * E ^ q) ^ (1 / q) * G g :=
        mul_le_mul' (mul_le_mul_right (ENNReal.rpow_le_rpow hI (one_div_nonneg.2 hq.le)) _) hY
    _ = _ := by rw [hcl, mul_assoc]

/-- `lemma819_far_grad_large_finite_of_grad` under `IsParabolicGreenRegular` (its first two
clauses). -/
theorem lemma819_far_grad_large_finite {Λ α β α₁ K CL p q : ℝ} (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    (hα : 0 < α) (hαβ : α < β) (hβα₁ : β < α₁) (hK : 0 < K) (hCL : 0 < CL)
    (hpq : p.HolderConjugate q) (hq2 : q ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenRegular a P DxP DyP DDP →
      NashAronsonUpperBound P α₁ K → GreenGradientEnergyBound DxP DyP α₁ K →
      (∀ x, 1 ≤ X x) → ParabolicLipschitzEstimateAbove a X CL →
      ∀ (x y : Vec d) (t s : ℝ), X y ^ 2 ≤ s → 4 * s < t → ∀ g : Vec d → ℝ, Measurable g →
      ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
          (Real.sqrt t * euclideanNorm (DyP t x z))) ≤
        ENNReal.ofReal (C * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))) *
          (ENNReal.ofReal (((t + s) / s) ^ ((d : ℝ) / (2 * p))) *
            (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) *
                Real.exp (-(p * (β - α) * r ^ 2) / 8)) *
              normalizedLqNorm (ball x (r * Real.sqrt t)) p (fun z => ‖g z‖ₑ) ^ p) ^ (1 / p)) := by
  obtain ⟨C, hC, h⟩ := lemma819_far_grad_large_finite_of_grad (Λ := Λ) (α := α) (β := β) (α₁ := α₁)
    (K := K) (CL := CL) (p := p) (q := q) hd hΛ hα hαβ hβα₁ hK hCL hpq hq2
  exact ⟨C, hC, fun a P DxP DyP _ X hP hR => h a P DxP DyP X hP hR.1 hR.2.1⟩

/-- Departure from the printed proof (erratum 8.19-g): **the `∇_y P` term of Step 4, `p = ∞`, `t > 4s`**
(Hölder with `q = 1`): `lintegral_heatKernel_mul_le_sup_far` with
`radial_grad_large_fa` at `q = 1`. -/
theorem lemma819_far_grad_large_top_of_grad {Λ α β α₁ K CL : ℝ} (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    (hα : 0 < α) (hαβ : α < β) (hβα₁ : β < α₁) (hK : 0 < K) (hCL : 0 < CL) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP →
      (∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y)) →
      (∀ t x, 0 < t → HasWeakGradient univ (fun y => P t x y) (fun y => DyP t x y)) →
      NashAronsonUpperBound P α₁ K → GreenGradientEnergyBound DxP DyP α₁ K →
      (∀ x, 1 ≤ X x) → ParabolicLipschitzEstimateAbove a X CL →
      ∀ (x y : Vec d) (t s : ℝ), X y ^ 2 ≤ s → 4 * s < t → ∀ g : Vec d → ℝ, Measurable g →
      ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
          (Real.sqrt t * euclideanNorm (DyP t x z))) ≤
        ENNReal.ofReal (C * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))) *
          ⨆ (r : ℝ) (_ : 1 ≤ r), ENNReal.ofReal (Real.exp (-((β - α) * r ^ 2) / 8)) *
            eLpNorm g ∞ (volume.restrict (ball x (r * Real.sqrt t))) := by
  have hβ : 0 < β := hα.trans hαβ
  have hα'0 : 0 < (α + β) / 2 := by linarith
  have hα'β : (α + β) / 2 < β := by linarith
  obtain ⟨A, hA, hrad⟩ := radial_grad_large_fa_of_grad d Λ α β α₁ K CL 1 hd hΛ hα hαβ hβα₁ hK hCL
    one_pos one_le_two
  obtain ⟨CA, hCA, hH⟩ := lintegral_heatKernel_mul_le_sup_far (d := d) (by omega) hα hαβ
  refine ⟨CA * A, by positivity,
    fun a P DxP DyP X hP hDx hDy hNA hE8 hX1 hXL x y t s hs hts g hg => ?_⟩
  have hs0 : 0 < s := lt_of_lt_of_le (by nlinarith [hX1 y]) hs
  have ht : 0 < t := by linarith
  set gt : Vec d → ℝ := fun z =>
    Real.exp (-((β - (α + β) / 2) * euclideanSq (z - y)) / (4 * s)) * g z with hgt
  have hgtm : Measurable gt :=
    ((by unfold euclideanSq dot; fun_prop : Continuous fun z : Vec d =>
      Real.exp (-((β - (α + β) / 2) * euclideanSq (z - y)) / (4 * s))).measurable).mul hg
  set H : Vec d → ℝ≥0∞ := fun w => ENNReal.ofReal ((β / ((α + β) / 2)) ^ ((d : ℝ) / 2) *
    euclideanHeatKernel (s / ((α + β) / 2)) (y - w) *
    (Real.sqrt t * euclideanNorm (DyP t x w)) / euclideanHeatKernel (t / β) (x - w)) with hH'
  have hDm : AEMeasurable (fun w => euclideanNorm (DyP t x w)) volume :=
    continuous_euclideanNorm_fg.measurable.comp_aemeasurable
      (aemeasurable_greenDyP_of_grad hDy x ht)
  have hHm : AEMeasurable H volume :=
    (((continuous_const.mul (continuous_euclideanHeatKernel_sub_far _ y)).measurable
      |>.aemeasurable).mul (continuous_const.measurable.aemeasurable.mul hDm)).div
      (continuous_euclideanHeatKernel_sub_far (t / β) x).measurable.aemeasurable
      |>.ennreal_ofReal
  set E := Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))) with hE
  have hI : ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(α * r ^ 2) / 4)) *
        ((volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t), H w) ≤
      ENNReal.ofReal (A * (t + s) ^ (-(d : ℝ) / 2) * E) := by
    have h := hrad a P DxP DyP X hP hDx hDy hNA hE8 hX1 hXL x y t s hs hts
    simp only [one_mul, ENNReal.rpow_one, Real.rpow_one, sub_self, zero_mul, neg_zero,
      zero_div, Real.rpow_zero, mul_one] at h
    exact h
  have hS : (⨆ (r : ℝ) (_ : 1 ≤ r), ENNReal.ofReal (Real.exp (-((β - α) * r ^ 2) / 8)) *
        eLpNorm gt ∞ (volume.restrict (ball x (r * Real.sqrt t)))) ≤
      ⨆ (r : ℝ) (_ : 1 ≤ r), ENNReal.ofReal (Real.exp (-((β - α) * r ^ 2) / 8)) *
        eLpNorm g ∞ (volume.restrict (ball x (r * Real.sqrt t))) :=
    iSup₂_mono fun r _ => mul_le_mul_right (eLpNorm_mono hgtm.aestronglyMeasurable fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact abs_exp_mul_le_far (exponent_nonpos_far hα'β hs0 (z - y)) (g z)) _
  calc ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
          (Real.sqrt t * euclideanNorm (DyP t x z)))
      = ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (t / β) (x - z)) * (‖gt z‖ₑ * H z) :=
        lintegral_congr fun z => heatKernel_mul_eq_far hα'0 hβ hs0 ht x y z (g z) _
    _ ≤ _ := hH t ht x gt hgtm H hHm
    _ ≤ ENNReal.ofReal CA * ENNReal.ofReal (A * (t + s) ^ (-(d : ℝ) / 2) * E) *
          ⨆ (r : ℝ) (_ : 1 ≤ r), ENNReal.ofReal (Real.exp (-((β - α) * r ^ 2) / 8)) *
            eLpNorm g ∞ (volume.restrict (ball x (r * Real.sqrt t))) :=
        mul_le_mul' (mul_le_mul_right hI _) hS
    _ = _ := by
        rw [← ENNReal.ofReal_mul hCA.le]
        congr 2
        ring

/-- `lemma819_far_grad_large_top_of_grad` under `IsParabolicGreenRegular` (its first two clauses).
-/
theorem lemma819_far_grad_large_top {Λ α β α₁ K CL : ℝ} (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    (hα : 0 < α) (hαβ : α < β) (hβα₁ : β < α₁) (hK : 0 < K) (hCL : 0 < CL) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenRegular a P DxP DyP DDP →
      NashAronsonUpperBound P α₁ K → GreenGradientEnergyBound DxP DyP α₁ K →
      (∀ x, 1 ≤ X x) → ParabolicLipschitzEstimateAbove a X CL →
      ∀ (x y : Vec d) (t s : ℝ), X y ^ 2 ≤ s → 4 * s < t → ∀ g : Vec d → ℝ, Measurable g →
      ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
          (Real.sqrt t * euclideanNorm (DyP t x z))) ≤
        ENNReal.ofReal (C * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))) *
          ⨆ (r : ℝ) (_ : 1 ≤ r), ENNReal.ofReal (Real.exp (-((β - α) * r ^ 2) / 8)) *
            eLpNorm g ∞ (volume.restrict (ball x (r * Real.sqrt t))) := by
  obtain ⟨C, hC, h⟩ := lemma819_far_grad_large_top_of_grad (Λ := Λ) (α := α) (β := β) (α₁ := α₁)
    (K := K) (CL := CL) hd hΛ hα hαβ hβα₁ hK hCL
  exact ⟨C, hC, fun a P DxP DyP _ X hP hR => h a P DxP DyP X hP hR.1 hR.2.1⟩

end QSH
