import QuantitativeStochasticHomogenization.Ch05.Sec05.GaussianTailFar

/-!
# Theorem 5.32: monopole and dipole bounds for fields with Gaussian tails

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 5.32, (5.140) for `F_m` (AKM 15134-15137). Filled gap: (AKM 15134-15137) the
estimate (5.140) remains valid for `F_m` with Gaussian tails.

For `|f(y)| ≤ C e^{-|y|²/C}` and a bounded kernel `L` with `|L(z)| ≤ B|z|^β`,
`‖DL(z)‖ ≤ B|z|^{β-1}` for `|z| ≥ ρ₀`:
* `|∫ f(y) L(x - y) dy| ≤ C' |x|^β` for `|x| ≥ 2ρ₀` (`exists_abs_integral_mul_sub_le`);
* if moreover `∫ f = 0`, `|∫ f(y) L(x - y) dy| ≤ C' |x|^{β-1}`
  (`exists_abs_integral_mul_sub_le_of_integral_eq_zero`): subtract `L(x) ∫ f`, use the mean
  value inequality on `|y| ≤ |x|/2` and the Gaussian tail `e^{-|x|²/(8C)}` beyond.
Here `|·|` is the Euclidean norm.
-/

open MeasureTheory Filter Set
open scoped ContDiff Topology Nat

noncomputable section

namespace QSH

variable {d : ℕ}

theorem euclideanNorm_sq_eq_gt (v : Vec d) : euclideanNorm v ^ 2 = euclideanSq v :=
  Real.sq_sqrt (euclideanSq_nonneg_gt v)

private theorem euclideanNorm_add_le_gt (x y : Vec d) :
    euclideanNorm (x + y) ≤ euclideanNorm x + euclideanNorm y :=
  PDE.vecEuclideanNorm_add_le x y

theorem euclideanNorm_neg_gt (v : Vec d) : euclideanNorm (-v) = euclideanNorm v := by
  unfold euclideanNorm euclideanSq dot
  simp only [Pi.neg_apply, neg_mul_neg]

/-- `|x| - |y| ≤ |x - y|`. -/
theorem euclideanNorm_sub_ge_gt (x y : Vec d) :
    euclideanNorm x - euclideanNorm y ≤ euclideanNorm (x - y) := by
  have := euclideanNorm_add_le_gt (x - y) y
  rw [sub_add_cancel] at this
  linarith

/-- `e^{-s} ≤ n! s^{-n}`. -/
theorem exp_neg_le_factorial_div_pow {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Real.exp (-s) ≤ n ! / s ^ n := by
  have h := Real.pow_div_factorial_le_exp _ hs.le n
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hs n), one_mul]
  rw [div_le_iff₀ (by positivity)] at h
  linarith

/-- The Gaussian tail beats every power: `e^{-t²/(8C)} ≤ c t^β` for `t ≥ 1`,
`β ≥ -2(d + 1)`. -/
theorem exp_neg_sq_div_le_rpow {C β t : ℝ} (hC : 0 < C) (ht : 1 ≤ t)
    (hβ : -(2 * ((d : ℝ) + 1)) ≤ β) :
    Real.exp (-(t ^ 2 / (8 * C))) ≤ (d + 1)! * (8 * C) ^ (d + 1) * t ^ β := by
  have ht0 : 0 < t := by linarith
  have hs : 0 < t ^ 2 / (8 * C) := by positivity
  have e : ((d + 1)! : ℝ) / (t ^ 2 / (8 * C)) ^ (d + 1) =
      (d + 1)! * (8 * C) ^ (d + 1) * t ^ (-(2 * ((d : ℝ) + 1))) := by
    rw [Real.rpow_neg ht0.le, show (2 * ((d : ℝ) + 1)) = ((2 * (d + 1) : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, div_pow, pow_mul]
    field_simp
  calc Real.exp (-(t ^ 2 / (8 * C))) ≤ (d + 1)! / (t ^ 2 / (8 * C)) ^ (d + 1) :=
        exp_neg_le_factorial_div_pow hs (d + 1)
    _ = (d + 1)! * (8 * C) ^ (d + 1) * t ^ (-(2 * ((d : ℝ) + 1))) := e
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht hβ) (by positivity)

/-- For `|y| > |x|/2`: `e^{-|y|²/C} ≤ e^{-|x|²/(8C)} e^{-|y|²/(2C)}`. -/
theorem exp_neg_euclideanSq_le_of_half_lt {C : ℝ} (hC : 0 < C) {x y : Vec d}
    (hy : euclideanNorm x / 2 < euclideanNorm y) :
    Real.exp (-euclideanSq y / C) ≤
      Real.exp (-(euclideanNorm x ^ 2 / (8 * C))) * Real.exp (-euclideanSq y / (2 * C)) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have h0 : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _
  have h2 : euclideanNorm x ^ 2 / 4 ≤ euclideanSq y := by
    rw [← euclideanNorm_sq_eq_gt y]
    nlinarith
  have e1 : -euclideanSq y / C = -(euclideanSq y / (2 * C)) - euclideanSq y / (2 * C) := by
    field_simp
    ring
  rw [e1, neg_div]
  have : euclideanNorm x ^ 2 / (8 * C) ≤ euclideanSq y / (2 * C) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

/-- `|y| e^{-|y|²/C} ≤ (1 + 2C) e^{-|y|²/(2C)}`. -/
theorem euclideanNorm_mul_exp_le {C : ℝ} (hC : 0 < C) (y : Vec d) :
    euclideanNorm y * Real.exp (-euclideanSq y / C) ≤
      (1 + 2 * C) * Real.exp (-euclideanSq y / (2 * C)) := by
  have hs := euclideanSq_nonneg_gt y
  have hn : euclideanNorm y ≤ 1 + euclideanSq y := by
    rw [← euclideanNorm_sq_eq_gt y]
    nlinarith [Real.sqrt_nonneg (euclideanSq y), sq_nonneg (euclideanNorm y - 1)]
  have e1 : Real.exp (-euclideanSq y / C) =
      Real.exp (-euclideanSq y / (2 * C)) * Real.exp (-euclideanSq y / (2 * C)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hE : 0 < Real.exp (-euclideanSq y / (2 * C)) := Real.exp_pos _
  have hE1 : Real.exp (-euclideanSq y / (2 * C)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_div, neg_nonpos]
    positivity
  -- `s e^{-s/(2C)} ≤ 2C`
  have hq : euclideanSq y * Real.exp (-euclideanSq y / (2 * C)) ≤ 2 * C := by
    have h1 := Real.add_one_le_exp (euclideanSq y / (2 * C))
    have h2 : Real.exp (euclideanSq y / (2 * C)) * Real.exp (-euclideanSq y / (2 * C)) = 1 := by
      rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
    have h3 : euclideanSq y / (2 * C) * Real.exp (-euclideanSq y / (2 * C)) ≤ 1 := by
      nlinarith
    rw [div_mul_eq_mul_div, div_le_one (by positivity)] at h3
    exact h3
  calc euclideanNorm y * Real.exp (-euclideanSq y / C)
      ≤ (1 + euclideanSq y) * Real.exp (-euclideanSq y / C) :=
        mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le
    _ = (Real.exp (-euclideanSq y / (2 * C)) +
          euclideanSq y * Real.exp (-euclideanSq y / (2 * C))) *
          Real.exp (-euclideanSq y / (2 * C)) := by rw [e1]; ring
    _ ≤ (1 + 2 * C) * Real.exp (-euclideanSq y / (2 * C)) :=
        mul_le_mul_of_nonneg_right (by linarith) hE.le

/-- `(|x|/2)^r = 2^{-r} |x|^r`. -/
private theorem half_rpow_eq {t : ℝ} (ht : 0 ≤ t) (r : ℝ) : (t / 2) ^ r = t ^ r * 2 ^ (-r) := by
  rw [Real.div_rpow ht zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two]

/-- **Dipole bound** (5.140): for `∫ f = 0`, `|∫ f(y) L(x - y) dy| ≤ C' |x|^{β-1}`. -/
theorem exists_abs_integral_mul_sub_le_of_integral_eq_zero {L : Vec d → ℝ} (hLc : Continuous L)
    {A B β ρ₀ : ℝ} (hB : 0 ≤ B) (hβ : β ≤ 0) (hβd : -(2 * ((d : ℝ) + 1)) ≤ β - 1) (hρ₀ : 1 ≤ ρ₀)
    (hLA : ∀ z, |L z| ≤ A)
    (hLd : ∀ z, ρ₀ ≤ euclideanNorm z → DifferentiableAt ℝ L z ∧
      ‖fderiv ℝ L z‖ ≤ B * euclideanNorm z ^ (β - 1))
    {f : Vec d → ℝ} (hfc : Continuous f) {C : ℝ} (hC : 0 < C)
    (hf : ∀ y, |f y| ≤ C * Real.exp (-euclideanSq y / C)) (hmean : ∫ y, f y = 0) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ x : Vec d, 2 * ρ₀ ≤ euclideanNorm x →
      |∫ y, f y * L (x - y)| ≤ C' * euclideanNorm x ^ (β - 1) := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (hLA 0)
  set G : Vec d → ℝ := fun y => Real.exp (-euclideanSq y / (2 * C)) with hGdef
  have hGi : Integrable G := integrable_exp_neg_euclideanSq_div_gt (by positivity)
  have hG0 : 0 ≤ ∫ y, G y := integral_nonneg fun y => (Real.exp_pos _).le
  have hfi : Integrable f := integrable_of_abs_le_gaussianBound hfc hC hf
  set c₁ : ℝ := B * 2 ^ (-(β - 1)) * (C * (1 + 2 * C)) with hc₁
  set c₂ : ℝ := 2 * A * (C * ((d + 1)! * (8 * C) ^ (d + 1))) with hc₂
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₂0 : 0 ≤ c₂ := by positivity
  refine ⟨(c₁ + c₂) * ∫ y, G y, mul_nonneg (by linarith) hG0, fun x hx => ?_⟩
  have hx1 : 1 ≤ euclideanNorm x := by linarith
  have hx0 : 0 < euclideanNorm x := by linarith
  have hxp : 0 ≤ euclideanNorm x ^ (β - 1) := Real.rpow_nonneg hx0.le _
  have hI1 : Integrable fun y => f y * L (x - y) :=
    (hfi.norm.mul_const A).mono' (hfi.1.mul (hLc.comp (continuous_const.sub
      continuous_id)).aestronglyMeasurable) (Eventually.of_forall fun y => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hLA _) (abs_nonneg _))
  have hsub : ∫ y, f y * L (x - y) = ∫ y, f y * (L (x - y) - L x) := by
    simp only [mul_sub]
    rw [integral_sub hI1 (hfi.mul_const _), integral_mul_const, hmean, zero_mul, sub_zero]
  -- the pointwise bound
  have hpt : ∀ y, ‖f y * (L (x - y) - L x)‖ ≤
      euclideanNorm x ^ (β - 1) * (c₁ + c₂) * G y := by
    intro y
    have hGy : 0 ≤ G y := (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hy : euclideanNorm y ≤ euclideanNorm x / 2
    · -- the mean value inequality on the segment `[x, x - y]`
      have hseg : ∀ w ∈ segment ℝ x (x - y), euclideanNorm x / 2 ≤ euclideanNorm w := by
        intro w hw
        rw [segment_eq_image'] at hw
        obtain ⟨θ, hθ, rfl⟩ := hw
        have h1 := euclideanNorm_sub_ge_gt x (θ • y)
        rw [euclideanNorm_smul_abs, abs_of_nonneg hθ.1] at h1
        have h2 : θ * euclideanNorm y ≤ euclideanNorm y :=
          mul_le_of_le_one_left (Real.sqrt_nonneg _) hθ.2
        dsimp only
        rw [show x + θ • (x - y - x) = x - θ • y by
          rw [sub_sub_cancel_left, smul_neg, ← sub_eq_add_neg]]
        linarith
      have hmv := (convex_segment x (x - y)).norm_image_sub_le_of_norm_fderiv_le (f := L)
        (fun w hw => (hLd w (le_trans (by linarith) (hseg w hw))).1)
        (fun w hw => (hLd w (le_trans (by linarith) (hseg w hw))).2.trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) (hseg w hw)
            (by linarith)) hB))
        (left_mem_segment ℝ x (x - y)) (right_mem_segment ℝ x (x - y))
      rw [show x - y - x = -y by abel, norm_neg, half_rpow_eq hx0.le] at hmv
      have hyn : ‖y‖ ≤ euclideanNorm y := norm_le_euclideanNorm y
      have hL : |L (x - y) - L x| ≤
          B * (euclideanNorm x ^ (β - 1) * 2 ^ (-(β - 1))) * euclideanNorm y :=
        (Real.norm_eq_abs _ ▸ hmv).trans (mul_le_mul_of_nonneg_left hyn (by positivity))
      have hfy := euclideanNorm_mul_exp_le hC y
      calc |f y| * |L (x - y) - L x|
          ≤ (C * Real.exp (-euclideanSq y / C)) *
              (B * (euclideanNorm x ^ (β - 1) * 2 ^ (-(β - 1))) * euclideanNorm y) :=
            mul_le_mul (hf y) hL (abs_nonneg _) (by positivity)
        _ = euclideanNorm x ^ (β - 1) * (B * 2 ^ (-(β - 1)) * C) *
              (euclideanNorm y * Real.exp (-euclideanSq y / C)) := by ring
        _ ≤ euclideanNorm x ^ (β - 1) * (B * 2 ^ (-(β - 1)) * C) *
              ((1 + 2 * C) * G y) := mul_le_mul_of_nonneg_left hfy (by positivity)
        _ = euclideanNorm x ^ (β - 1) * c₁ * G y := by rw [hc₁]; ring
        _ ≤ _ := by gcongr; linarith
    · -- the Gaussian tail
      have hy' : euclideanNorm x / 2 < euclideanNorm y := lt_of_not_ge hy
      have he := exp_neg_euclideanSq_le_of_half_lt hC hy'
      have hp := exp_neg_sq_div_le_rpow (d := d) hC hx1 hβd
      have hL : |L (x - y) - L x| ≤ 2 * A := by
        have := abs_sub (L (x - y)) (L x)
        linarith [hLA (x - y), hLA x]
      calc |f y| * |L (x - y) - L x|
          ≤ (C * (Real.exp (-(euclideanNorm x ^ 2 / (8 * C))) * G y)) * (2 * A) :=
            mul_le_mul ((hf y).trans (mul_le_mul_of_nonneg_left he hC.le)) hL (abs_nonneg _)
              (by positivity)
        _ ≤ (C * (((d + 1)! * (8 * C) ^ (d + 1) * euclideanNorm x ^ (β - 1)) * G y)) * (2 * A) :=
            by gcongr
        _ = euclideanNorm x ^ (β - 1) * c₂ * G y := by rw [hc₂]; ring
        _ ≤ _ := by gcongr; linarith
  rw [hsub, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hGi.const_mul _) (Eventually.of_forall hpt)).trans
    (le_of_eq ?_)
  rw [integral_const_mul]
  ring

/-- **Monopole bound**: `|∫ f(y) L(x - y) dy| ≤ C' |x|^β` for `|x| ≥ 2ρ₀`. -/
theorem exists_abs_integral_mul_sub_le {L : Vec d → ℝ}
    {A B β ρ₀ : ℝ} (hB : 0 ≤ B) (hβ : β ≤ 0) (hβd : -(2 * ((d : ℝ) + 1)) ≤ β) (hρ₀ : 1 ≤ ρ₀)
    (hLA : ∀ z, |L z| ≤ A) (hLb : ∀ z, ρ₀ ≤ euclideanNorm z → |L z| ≤ B * euclideanNorm z ^ β)
    {f : Vec d → ℝ} {C : ℝ} (hC : 0 < C)
    (hf : ∀ y, |f y| ≤ C * Real.exp (-euclideanSq y / C)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ x : Vec d, 2 * ρ₀ ≤ euclideanNorm x →
      |∫ y, f y * L (x - y)| ≤ C' * euclideanNorm x ^ β := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (hLA 0)
  set G : Vec d → ℝ := fun y => Real.exp (-euclideanSq y / (2 * C)) with hGdef
  have hGi : Integrable G := integrable_exp_neg_euclideanSq_div_gt (by positivity)
  have hG0 : 0 ≤ ∫ y, G y := integral_nonneg fun y => (Real.exp_pos _).le
  set c₁ : ℝ := B * 2 ^ (-β) * C with hc₁
  set c₂ : ℝ := A * (C * ((d + 1)! * (8 * C) ^ (d + 1))) with hc₂
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₂0 : 0 ≤ c₂ := by positivity
  refine ⟨(c₁ + c₂) * ∫ y, G y, mul_nonneg (by linarith) hG0, fun x hx => ?_⟩
  have hx1 : 1 ≤ euclideanNorm x := by linarith
  have hx0 : 0 < euclideanNorm x := by linarith
  have hpt : ∀ y, ‖f y * L (x - y)‖ ≤ euclideanNorm x ^ β * (c₁ + c₂) * G y := by
    intro y
    have hGy : 0 ≤ G y := (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hy : euclideanNorm y ≤ euclideanNorm x / 2
    · have hxy : euclideanNorm x / 2 ≤ euclideanNorm (x - y) := by
        linarith [euclideanNorm_sub_ge_gt x y]
      have hL : |L (x - y)| ≤ B * (euclideanNorm x ^ β * 2 ^ (-β)) := by
        refine (hLb _ (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ hB)
        rw [← half_rpow_eq hx0.le]
        exact Real.rpow_le_rpow_of_nonpos (by linarith) hxy hβ
      have hfy : |f y| ≤ C * G y := (hf y).trans (mul_le_mul_of_nonneg_left
        (exp_neg_euclideanSq_div_mono hC (by linarith) y) hC.le)
      calc |f y| * |L (x - y)| ≤ (C * G y) * (B * (euclideanNorm x ^ β * 2 ^ (-β))) :=
            mul_le_mul hfy hL (abs_nonneg _) (by positivity)
        _ = euclideanNorm x ^ β * c₁ * G y := by rw [hc₁]; ring
        _ ≤ _ := by gcongr; linarith
    · have hy' : euclideanNorm x / 2 < euclideanNorm y := lt_of_not_ge hy
      have he := exp_neg_euclideanSq_le_of_half_lt hC hy'
      have hp := exp_neg_sq_div_le_rpow (d := d) hC hx1 hβd
      calc |f y| * |L (x - y)|
          ≤ (C * (Real.exp (-(euclideanNorm x ^ 2 / (8 * C))) * G y)) * A :=
            mul_le_mul ((hf y).trans (mul_le_mul_of_nonneg_left he hC.le)) (hLA _)
              (abs_nonneg _) (by positivity)
        _ ≤ (C * (((d + 1)! * (8 * C) ^ (d + 1) * euclideanNorm x ^ β) * G y)) * A := by
            gcongr
        _ = euclideanNorm x ^ β * c₂ * G y := by rw [hc₂]; ring
        _ ≤ _ := by gcongr; linarith
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hGi.const_mul _) (Eventually.of_forall hpt)).trans
    (le_of_eq ?_)
  rw [integral_const_mul]
  ring

end QSH
