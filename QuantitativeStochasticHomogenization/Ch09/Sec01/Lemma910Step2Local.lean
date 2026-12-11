import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma910Step2
import QuantitativeStochasticHomogenization.Ch09.Sec01.QuenchedGreenGradient
import QuantitativeStochasticHomogenization.Ch07.Sec01.Theorem71Deterministic

/-!
# Lemma 9.10, Step 2 on the `z`-side: the localization error

Armstrong–Kuusi–Mourrat, Lemma 9.10, proof, Step 2, AKM.txt 22704-22722 (the bound on
`f − f(r, ·)` "by Lemma 9.4", and the same for `g_k(r, ·)`).

ROUTE DEVIATION (erratum L910-S2). Step 2 runs on the `z`-side (check coord-check-L910-S1S2,
ruling lc-coord2 10 Dec 02:24Z): the localized `h(z) = u(t/2, z) W(z)` is
`h_r(z) = u′(r, t/2, z) W_r(z)`, with `W_r(z) = ∫ (ā − a(y))∇_yP_r(t/2, z, y)·∇P̄(s, x − y) dy`;
`|h − h_r| ≤ |u − u′||W| + |u′||W − W_r|`, with (9.23) for the first term and, for the second,
(9.14) (normalized `L²` on the balls `B_{√(t/2)}(y)`) against the Gaussian bound of `∇P̄(s, ·)`.

This file proves the bound on `W − W_r`:
* `lintegral_gradY_sub_localized_mul_exp_le`: `∫ |∇_yP(τ, z, y) − ∇_yP_r(τ, z, y)| e^{β|z−y|²/(4τ)} dy
  ≤ K τ^{-1/2} e^{-r²/(2C′τ)}` for `βC′ ≤ 1`, `C′ = max C 1`, from (9.14);
* `lintegral_flux_gradY_sub_localized_le`: `∫ |(A − a(y))(∇_yP − ∇_yP_r)(τ, z, y)·∇P̄_A(s, x − y)| dy
  ≤ 2ΛC_w e^{-β|x−z|²/(8s)} K τ^{-1/2} e^{-r²/(2C′τ)}` for `τ ≤ s`, when
  `|∇P̄_A(s, w)| ≤ C_w e^{-β|w|²/(4s)}`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- On the ball `B_{√τ}(y)`, `|z − y′|² ≤ 2|z − y|² + 2τ`. -/
theorem euclideanSq_le_of_mem_ball_sqrt_l910 (z : Vec d) {y y' : Vec d} {τ : ℝ} (hτ : 0 < τ)
    (hy' : y' ∈ ball y (Real.sqrt τ)) :
    euclideanSq (z - y') ≤ 2 * euclideanSq (z - y) + 2 * τ := by
  have h1 := euclideanSq_add_le_two_mul (z - y) (y - y')
  rw [show z - y + (y - y') = z - y' by abel] at h1
  have hn : euclideanNorm (y' - y) < Real.sqrt τ := hy'
  have h2 : euclideanSq (y' - y) ≤ τ := by
    have h0 := euclideanSq_nonneg_l910 (y' - y)
    have hsq := Real.sq_sqrt h0
    have hn0 : 0 ≤ euclideanNorm (y' - y) := Real.sqrt_nonneg _
    have hst := Real.sq_sqrt hτ.le
    unfold euclideanNorm at hn hn0
    nlinarith [Real.sqrt_nonneg τ]
  rw [euclideanSq_sub_comm_l910 y y'] at h1
  linarith

/-- **(9.14) in `L¹` against the growing weight `e^{β|z−y|²/(4τ)}`**: for `βC′ ≤ 1`,
`C′ = max C 1`, `∫ |∇_yP(τ, z, ·) − ∇_yP_r(τ, z, ·)| e^{β|z−·|²/(4τ)} ≤
e^{β/2}C′(2πC′)^{d/2} τ^{-1/2} e^{-r²/(2C′τ)}`. On each ball `B_{√τ}(y)` the weight is at most
`e^{β/2}e^{β|z−y|²/(2τ)}`, which (9.14) absorbs into `e^{-(r²+|z−y|²)/(2C′τ)}`; then
`lintegral_le_of_normalizedLqNorm_le_gaussian`. -/
theorem lintegral_gradY_sub_localized_mul_exp_le {C r : ℝ}
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    {Pr : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DPr : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hL : IsLocalizedGreenFunction C r G DyG Pr DPr) (a : CoefficientField d Λ) {τ : ℝ}
    (hτ : τ ∈ Ioc (0 : ℝ) (r ^ 2)) (z : Vec d)
    (hm : Measurable fun y => DyG a τ z y - DPr a τ z y) {β : ℝ} (hβ : 0 ≤ β)
    (hβC : β * max C 1 ≤ 1) :
    ∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG a τ z y - DPr a τ z y)) *
        ENNReal.ofReal (Real.exp (β * euclideanSq (z - y) / (4 * τ))) ≤
      ENNReal.ofReal (Real.exp (β / 2) * max C 1 * (Real.pi * (2 * max C 1)) ^ ((d : ℝ) / 2) /
        Real.sqrt τ * Real.exp (-(r ^ 2) / (2 * max C 1 * τ))) := by
  have hτ0 := hτ.1
  set C' := max C 1 with hC'def
  have hC' : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set D : Vec d → ℝ≥0∞ := fun y => ENNReal.ofReal (euclideanNorm (DyG a τ z y - DPr a τ z y))
    with hDdef
  have hDm : Measurable D := ENNReal.measurable_ofReal.comp
    (continuous_euclideanNorm_vec.measurable.comp hm)
  have hEc : Continuous fun y : Vec d => Real.exp (β * euclideanSq (z - y) / (4 * τ)) := by
    unfold euclideanSq dot
    fun_prop
  set B : ℝ := Real.exp (β / 2) * C' * τ ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) with hBdef
  have hB : 0 ≤ B := by positivity
  have h := lintegral_le_of_normalizedLqNorm_le_gaussian
    (f := fun y => D y * ENNReal.ofReal (Real.exp (β * euclideanSq (z - y) / (4 * τ))))
    (hDm.mul (ENNReal.measurable_ofReal.comp hEc.measurable)) hτ0
    (by positivity : (0 : ℝ) < 2 * C') (B := B) (r := r) hB z ?_
  · refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [show Real.pi * (2 * C' * τ) = Real.pi * (2 * C') * τ by ring,
      Real.mul_rpow (by positivity) hτ0.le, Real.sqrt_eq_rpow]
    have e : τ ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * τ ^ ((d : ℝ) / 2) = (τ ^ (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.rpow_add hτ0, ← Real.rpow_neg hτ0.le]
      ring_nf
    calc B * Real.exp (-(r ^ 2) / (2 * C' * τ)) *
          ((Real.pi * (2 * C')) ^ ((d : ℝ) / 2) * τ ^ ((d : ℝ) / 2))
        = Real.exp (β / 2) * C' * (Real.pi * (2 * C')) ^ ((d : ℝ) / 2) *
            (τ ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * τ ^ ((d : ℝ) / 2)) *
            Real.exp (-(r ^ 2) / (2 * C' * τ)) := by rw [hBdef]; ring
      _ = _ := by rw [e]; ring
  · intro y
    set q := euclideanSq (z - y) with hq
    have hq0 : 0 ≤ q := euclideanSq_nonneg_l910 _
    set E : ℝ := Real.exp (β / 2) * Real.exp (β * q / (2 * τ)) with hEdef
    have hpt : ∀ y' ∈ ball y (Real.sqrt τ),
        D y' * ENNReal.ofReal (Real.exp (β * euclideanSq (z - y') / (4 * τ))) ≤
          ENNReal.ofReal E * D y' := by
      intro y' hy'
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
      rw [hEdef, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 := euclideanSq_le_of_mem_ball_sqrt_l910 z hτ0 hy'
      have e : β / 2 + β * q / (2 * τ) = β * (2 * q + 2 * τ) / (4 * τ) := by
        field_simp
        ring
      rw [e]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hβ) (by positivity)
    have hball := (hL.approxGrad a τ hτ z y).trans (ofReal_mul_exp_le_max_one
      (Real.rpow_nonneg hτ0.le _) (add_nonneg (sq_nonneg r) hq0) hτ0)
    calc normalizedLqNorm (ball y (Real.sqrt τ)) 2
          (fun y' => D y' * ENNReal.ofReal (Real.exp (β * euclideanSq (z - y') / (4 * τ))))
        ≤ normalizedLqNorm (ball y (Real.sqrt τ)) 2 (fun y' => ENNReal.ofReal E * D y') := by
          unfold normalizedLqNorm
          refine ENNReal.rpow_le_rpow (mul_le_mul' le_rfl ?_) (by norm_num)
          exact setLIntegral_mono' (isOpen_ball y (Real.sqrt τ)).measurableSet fun y' hy' =>
            ENNReal.rpow_le_rpow (hpt y' hy') (by norm_num)
      _ = ENNReal.ofReal E * normalizedLqNorm (ball y (Real.sqrt τ)) 2 D :=
          normalizedLqNorm_const_mul (by norm_num) ENNReal.ofReal_ne_top D
      _ ≤ ENNReal.ofReal E * ENNReal.ofReal (C' * τ ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
            Real.exp (-(r ^ 2 + q) / (C' * τ))) := mul_le_mul' le_rfl hball
      _ ≤ ENNReal.ofReal (B * Real.exp (-(r ^ 2 + q) / (2 * C' * τ))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hexp : Real.exp (β * q / (2 * τ)) * Real.exp (-(r ^ 2 + q) / (C' * τ)) ≤
              Real.exp (-(r ^ 2 + q) / (2 * C' * τ)) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.2 ?_
            have key : β * q / (2 * τ) + -(r ^ 2 + q) / (C' * τ) - -(r ^ 2 + q) / (2 * C' * τ) =
                (β * C' * q - (r ^ 2 + q)) / (2 * C' * τ) := by
              field_simp
              ring
            have hnum : β * C' * q - (r ^ 2 + q) ≤ 0 := by
              have := mul_le_mul_of_nonneg_right hβC hq0
              nlinarith [sq_nonneg r]
            have : (β * C' * q - (r ^ 2 + q)) / (2 * C' * τ) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
            linarith
          calc E * (C' * τ ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * Real.exp (-(r ^ 2 + q) / (C' * τ)))
              = Real.exp (β / 2) * C' * τ ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
                  (Real.exp (β * q / (2 * τ)) * Real.exp (-(r ^ 2 + q) / (C' * τ))) := by
                rw [hEdef]; ring
            _ ≤ Real.exp (β / 2) * C' * τ ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
                  Real.exp (-(r ^ 2 + q) / (2 * C' * τ)) :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
            _ = B * Real.exp (-(r ^ 2 + q) / (2 * C' * τ)) := by rw [hBdef]

/-- `e^{-β|x−y|²/(4s)} ≤ e^{-β|x−z|²/(8s)} e^{β|z−y|²/(4τ)}` for `0 < τ ≤ s`, `β ≥ 0`. -/
theorem exp_gaussian_le_shift_l910 (x y z : Vec d) {β τ s : ℝ} (hβ : 0 ≤ β) (hτ : 0 < τ)
    (hτs : τ ≤ s) :
    Real.exp (-β * euclideanSq (x - y) / (4 * s)) ≤
      Real.exp (-β * euclideanSq (x - z) / (8 * s)) *
        Real.exp (β * euclideanSq (z - y) / (4 * τ)) := by
  have hs : 0 < s := hτ.trans_le hτs
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := euclideanSq_add_le_two_mul (x - y) (y - z)
  rw [show x - y + (y - z) = x - z by abel, euclideanSq_sub_comm_l910 y z] at h1
  have hq0 := euclideanSq_nonneg_l910 (z - y)
  have h2 : β * euclideanSq (z - y) / (4 * s) ≤ β * euclideanSq (z - y) / (4 * τ) :=
    div_le_div_of_nonneg_left (mul_nonneg hβ hq0) (by positivity) (by linarith)
  have h3 : -β * euclideanSq (x - y) / (4 * s) ≤
      -β * euclideanSq (x - z) / (8 * s) + β * euclideanSq (z - y) / (4 * s) := by
    have key : -β * euclideanSq (x - z) / (8 * s) + β * euclideanSq (z - y) / (4 * s) -
        -β * euclideanSq (x - y) / (4 * s) =
        β * (2 * euclideanSq (x - y) + 2 * euclideanSq (z - y) - euclideanSq (x - z)) / (8 * s) := by
      field_simp
      ring
    have : 0 ≤ β * (2 * euclideanSq (x - y) + 2 * euclideanSq (z - y) - euclideanSq (x - z)) /
        (8 * s) := div_nonneg (mul_nonneg hβ (by linarith)) (by positivity)
    linarith
  linarith

/-- **The localization error of `W`** (Step 2, erratum L910-S2): for `0 < τ ≤ min(r², s)`,
`βC′ ≤ 1` (`C′ = max C 1`) and `|∇P̄_A(s, w)| ≤ C_w e^{-β|w|²/(4s)}`,
`∫ |(A − a(y))(∇_yP − ∇_yP_r)(τ, z, y)·∇P̄_A(s, x − y)| dy ≤
2ΛC_w e^{-β|x−z|²/(8s)} e^{β/2}C′(2πC′)^{d/2} τ^{-1/2} e^{-r²/(2C′τ)}`. The coefficient gives `2Λ`
(`abs_dot_sub_mulVec_le`), the Gaussian of `x − y` is split at `z`
(`exp_gaussian_le_shift_l910`), and the rest is `lintegral_gradY_sub_localized_mul_exp_le`. -/
theorem lintegral_flux_gradY_sub_localized_le {C r : ℝ}
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    {Pr : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DPr : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hL : IsLocalizedGreenFunction C r G DyG Pr DPr) (hΛ : 0 ≤ Λ) (a : CoefficientField d Λ)
    {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) (r ^ 2)) (z : Vec d)
    (hm : Measurable fun y => DyG a τ z y - DPr a τ z y) {β : ℝ} (hβ : 0 ≤ β)
    (hβC : β * max C 1 ≤ 1) (A : Mat d) (hAs : A.transpose = A)
    (hAb : ∀ ξ : Vec d, 0 ≤ dot ξ (A.mulVec ξ) ∧ dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ)
    {s Cw : ℝ} (hτs : τ ≤ s)
    (hw : ∀ w : Vec d, euclideanNorm (gradient (homogenizedHeatKernel A s) w) ≤
      Cw * Real.exp (-β * euclideanSq w / (4 * s))) (x : Vec d) :
    ∫⁻ y, ENNReal.ofReal |dot ((A - a y).mulVec (DyG a τ z y - DPr a τ z y))
        (gradient (homogenizedHeatKernel A s) (x - y))| ≤
      ENNReal.ofReal (2 * Λ * Cw * Real.exp (-β * euclideanSq (x - z) / (8 * s)) *
        (Real.exp (β / 2) * max C 1 * (Real.pi * (2 * max C 1)) ^ ((d : ℝ) / 2) /
          Real.sqrt τ * Real.exp (-(r ^ 2) / (2 * max C 1 * τ)))) := by
  have hτ0 := hτ.1
  have hCw : 0 ≤ Cw := by
    have h := (Real.sqrt_nonneg _).trans (hw 0)
    exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)
  set κ : ℝ := 2 * Λ * Cw * Real.exp (-β * euclideanSq (x - z) / (8 * s)) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hpt : ∀ y, ENNReal.ofReal |dot ((A - a y).mulVec (DyG a τ z y - DPr a τ z y))
        (gradient (homogenizedHeatKernel A s) (x - y))| ≤
      ENNReal.ofReal κ * (ENNReal.ofReal (euclideanNorm (DyG a τ z y - DPr a τ z y)) *
        ENNReal.ofReal (Real.exp (β * euclideanSq (z - y) / (4 * τ)))) := by
    intro y
    have hn : 0 ≤ euclideanNorm (DyG a τ z y - DPr a τ z y) := Real.sqrt_nonneg _
    rw [← ENNReal.ofReal_mul hn, ← ENNReal.ofReal_mul hκ0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := abs_dot_sub_mulVec_le hAs (a.symmetric y) hΛ hAb
      (fun ξ => ⟨(euclideanSq_nonneg_l910 ξ).trans (a.elliptic y ξ).1, (a.elliptic y ξ).2⟩)
      (DyG a τ z y - DPr a τ z y) (gradient (homogenizedHeatKernel A s) (x - y))
    have h2 := hw (x - y)
    have h3 := exp_gaussian_le_shift_l910 x y z hβ hτ0 hτs
    calc _ ≤ 2 * Λ * euclideanNorm (DyG a τ z y - DPr a τ z y) *
          euclideanNorm (gradient (homogenizedHeatKernel A s) (x - y)) := h1
      _ ≤ 2 * Λ * euclideanNorm (DyG a τ z y - DPr a τ z y) *
          (Cw * (Real.exp (-β * euclideanSq (x - z) / (8 * s)) *
            Real.exp (β * euclideanSq (z - y) / (4 * τ)))) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hCw))
            (by positivity)
      _ = _ := by rw [hκ]; ring
  have hint := lintegral_gradY_sub_localized_mul_exp_le hL a hτ z hm hβ hβC
  calc _ ≤ ∫⁻ y, ENNReal.ofReal κ * (ENNReal.ofReal (euclideanNorm (DyG a τ z y - DPr a τ z y)) *
          ENNReal.ofReal (Real.exp (β * euclideanSq (z - y) / (4 * τ)))) := lintegral_mono hpt
    _ = ENNReal.ofReal κ * ∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG a τ z y - DPr a τ z y)) *
          ENNReal.ofReal (Real.exp (β * euclideanSq (z - y) / (4 * τ))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul hκ0]
        exact mul_le_mul' le_rfl hint

/-- The flux integrand `y ↦ (A − a(y))V(y)·w(y)` is a.e. strongly measurable for measurable `V`, `w`
(the entries of `a` are locally integrable). -/
theorem aestronglyMeasurable_flux_l910 (a : CoefficientField d Λ) (A : Mat d) {V w : Vec d → Vec d}
    (hV : Measurable V) (hw : Measurable w) :
    AEStronglyMeasurable (fun y => dot ((A - a y).mulVec (V y)) (w y)) volume := by
  have e : (fun y => dot ((A - a y).mulVec (V y)) (w y)) =
      fun y => ∑ j, V y j * ∑ i, (A i j - a y i j) * w y i := by
    funext y
    rw [dot_mulVec_eq_sum_l910]
    rfl
  rw [e]
  refine Finset.univ.aestronglyMeasurable_fun_sum fun j _ => ?_
  refine ((measurable_pi_apply j).comp hV).aestronglyMeasurable.mul ?_
  refine Finset.univ.aestronglyMeasurable_fun_sum fun i _ => ?_
  exact (aestronglyMeasurable_const.sub (a.locally_integrable i j).aestronglyMeasurable).mul
    ((measurable_pi_apply i).comp hw).aestronglyMeasurable

/-- ROUTE DEVIATION (erratum L910-S2): the localization of `W` on the `z`-side.

**`|W(z) − W_r(z)|`** (Step 2): with `W(z) = ∫ (A − a(y))∇ₓP(τ, y, z)·∇P̄_A(s, x − y) dy`
and `W_r(z) = ∫ (A − a(y))∇_yP_r(τ, z, y)·∇P̄_A(s, x − y) dy`, for `0 < τ ≤ min(r², s)`, `βC′ ≤ 1`
and `∫ |(A − a(y))∇ₓP(τ, y, z)·∇P̄_A(s, x − y)| dy < ∞` (the quenched bound):
`|W(z) − W_r(z)| ≤ 2ΛC_w e^{-β|x−z|²/(8s)} e^{β/2}C′(2πC′)^{d/2} τ^{-1/2} e^{-r²/(2C′τ)}`.
`∇ₓP(τ, ·, z) = ∇_yP(τ, z, ·)` a.e. (`ae_gradX_eq_gradY`), then
`lintegral_flux_gradY_sub_localized_le`; both integrands are integrable. -/
theorem abs_flux_sub_localized_le {P : Measure (CoefficientField d Λ)}
    {g : CoefficientField d Λ → Vec d → Vec d} {C r : ℝ}
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    {Pr : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DPr : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hD : IsSemigroupDecayData P g G DxG DyG) (hL : IsLocalizedGreenFunction C r G DyG Pr DPr)
    (hΛ : 0 ≤ Λ) (a : CoefficientField d Λ) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) (r ^ 2)) (z : Vec d)
    {β : ℝ} (hβ : 0 ≤ β) (hβC : β * max C 1 ≤ 1) (A : Mat d) (hAs : A.transpose = A)
    (hAb : ∀ ξ : Vec d, 0 ≤ dot ξ (A.mulVec ξ) ∧ dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ)
    {s Cw : ℝ} (hτs : τ ≤ s)
    (hw : ∀ w : Vec d, euclideanNorm (gradient (homogenizedHeatKernel A s) w) ≤
      Cw * Real.exp (-β * euclideanSq w / (4 * s)))
    (hwm : Measurable (gradient (homogenizedHeatKernel A s))) (x : Vec d)
    (hfin : ∫⁻ y, ENNReal.ofReal |dot ((A - a y).mulVec (DxG a τ y z))
        (gradient (homogenizedHeatKernel A s) (x - y))| ≠ ⊤) :
    |(∫ y, dot ((A - a y).mulVec (DxG a τ y z)) (gradient (homogenizedHeatKernel A s) (x - y))) -
        ∫ y, dot ((A - a y).mulVec (DPr a τ z y)) (gradient (homogenizedHeatKernel A s) (x - y))| ≤
      2 * Λ * Cw * Real.exp (-β * euclideanSq (x - z) / (8 * s)) *
        (Real.exp (β / 2) * max C 1 * (Real.pi * (2 * max C 1)) ^ ((d : ℝ) / 2) /
          Real.sqrt τ * Real.exp (-(r ^ 2) / (2 * max C 1 * τ))) := by
  have hτ0 := hτ.1
  have hCw : 0 ≤ Cw := by
    have h := (Real.sqrt_nonneg _).trans (hw 0)
    exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)
  set gv : Vec d → Vec d := fun y => gradient (homogenizedHeatKernel A s) (x - y) with hgv
  have hgvm : Measurable gv := hwm.comp (measurable_const.sub measurable_id)
  have hmG : Measurable fun y => DyG a τ z y :=
    hD.measurable_gradY.comp (measurable_const.prodMk (measurable_const.prodMk
      (measurable_const.prodMk measurable_id)))
  have hmP : Measurable fun y => DPr a τ z y :=
    measurable_section_of_prod (hL.measurable τ hτ z).2.1 a
  set F1 : Vec d → ℝ := fun y => dot ((A - a y).mulVec (DyG a τ z y)) (gv y) with hF1
  set F2 : Vec d → ℝ := fun y => dot ((A - a y).mulVec (DPr a τ z y)) (gv y) with hF2
  set F3 : Vec d → ℝ := fun y => dot ((A - a y).mulVec (DyG a τ z y - DPr a τ z y)) (gv y)
    with hF3
  have hae : (fun y => dot ((A - a y).mulVec (DxG a τ y z)) (gv y)) =ᵐ[volume] F1 := by
    filter_upwards [ae_gradX_eq_gradY hD a hτ0 z] with y hy
    simp only [hF1, hy]
  have hF13 : ∀ y, F1 y - F2 y = F3 y := by
    intro y
    simp only [hF1, hF2, hF3, Matrix.mulVec_sub, dot]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply]; ring
  have hI1 : Integrable F1 volume := by
    refine ⟨aestronglyMeasurable_flux_l910 a A hmG hgvm, ?_⟩
    show ∫⁻ y, ‖F1 y‖ₑ < ⊤
    simp_rw [Real.enorm_eq_ofReal_abs]
    have hcongr : ∫⁻ y, ENNReal.ofReal |dot ((A - a y).mulVec (DxG a τ y z)) (gv y)| =
        ∫⁻ y, ENNReal.ofReal |F1 y| :=
      lintegral_congr_ae (hae.mono fun y hy => congrArg (fun v => ENNReal.ofReal |v|) hy)
    rw [← hcongr]
    exact lt_top_iff_ne_top.2 hfin
  have hb := lintegral_flux_gradY_sub_localized_le hL hΛ a hτ z (hmG.sub hmP) hβ hβC A hAs hAb
    hτs hw x
  have hI3 : Integrable F3 volume := by
    refine ⟨aestronglyMeasurable_flux_l910 a A (hmG.sub hmP) hgvm, ?_⟩
    show ∫⁻ y, ‖F3 y‖ₑ < ⊤
    simp_rw [Real.enorm_eq_ofReal_abs]
    exact hb.trans_lt ENNReal.ofReal_lt_top
  have hI2 : Integrable F2 volume :=
    (hI1.sub hI3).congr (Eventually.of_forall fun y => by
      show F1 y - F3 y = F2 y
      rw [← hF13 y]
      ring)
  rw [integral_congr_ae hae, ← integral_sub hI1 hI2]
  simp_rw [hF13]
  refine abs_integral_le_integral_abs.trans ?_
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => abs_nonneg _)
    hI3.abs.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  exact hb

/-- **The localization error of `h = u W`** (Step 2, erratum L910-S2), the algebra:
`u W − u′ W_r = (u − u′) W + u′ (W − W_r)` and `|u′| ≤ |u| + |u − u′|`, so
`|u W − u′ W_r| ≤ e₁ w₀ + (M + e₁) e₂` when `|u − u′| ≤ e₁` ((9.23)), `|u| ≤ M`, `|W| ≤ w₀`
(the quenched bound) and `|W − W_r| ≤ e₂` (`abs_flux_sub_localized_le`). -/
theorem abs_mul_sub_mul_localized_le {u u' W Wr e₁ M w₀ e₂ : ℝ} (h₁ : |u - u'| ≤ e₁)
    (hM : |u| ≤ M) (hW : |W| ≤ w₀) (h₂ : |W - Wr| ≤ e₂) :
    |u * W - u' * Wr| ≤ e₁ * w₀ + (M + e₁) * e₂ := by
  have e : u * W - u' * Wr = (u - u') * W + u' * (W - Wr) := by ring
  have hu' : |u'| ≤ M + e₁ := by
    have h := abs_sub_abs_le_abs_sub u' u
    rw [abs_sub_comm u' u] at h
    linarith
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul h₁ hW (abs_nonneg _) ((abs_nonneg _).trans h₁))
    (mul_le_mul hu' h₂ (abs_nonneg _) ((abs_nonneg _).trans hu'))

/-- `C τ′ e^{-v/(Ct)} ≤ max C 1 · τ′ e^{-v/(max C 1 · t)}` (real form of `ofReal_mul_exp_le_max_one`). -/
theorem mul_exp_le_max_one_l910 {C τ v t : ℝ} (hτ : 0 ≤ τ) (hv : 0 ≤ v) (ht : 0 < t) :
    C * τ * Real.exp (-v / (C * t)) ≤ max C 1 * τ * Real.exp (-v / (max C 1 * t)) :=
  (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg
    (zero_le_one.trans (le_max_right _ _)) hτ) (Real.exp_pos _).le)).1
    (ofReal_mul_exp_le_max_one hτ hv ht)

/-- `e^{-r²/(c₁t)} ≤ e^{-r²/(c₂t)}` for `0 < c₁ ≤ c₂`, `t > 0`. -/
theorem exp_neg_sq_div_le_l910 (r : ℝ) {c₁ c₂ t : ℝ} (hc₁ : 0 < c₁) (h : c₁ ≤ c₂) (ht : 0 < t) :
    Real.exp (-(r ^ 2) / (c₁ * t)) ≤ Real.exp (-(r ^ 2) / (c₂ * t)) := by
  refine Real.exp_le_exp.2 ?_
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg r) (by positivity)
    (mul_le_mul_of_nonneg_right h ht.le)

/-- ROUTE DEVIATION (erratum L910-S2): the localization of `h` on the `z`-side.

**The localization error of `h(z) = u(t/2, z)W(z)`, Gaussian form** (Step 2): there are `K, c, β > 0` (depending on `d, Λ, C₀`) such that, for the Section 9.1 data, every `Pr` with the
conclusions of Lemma 9.3 (constant `C₀`, radius `r ≥ 2`), every `A` with the bounds of `ā`, `0 < τ ≤ min(r², s)`,
`|u(τ, z)W(z) − u′(r, τ, z)W_r(z)| ≤ K τ^{-1} e^{-r²/(cτ)} s^{-1/2}
  ((τ + s)^{-d/2} e^{-|z−x|²/(8Λ(τ+s))} + s^{-d/2} e^{-β|x−z|²/(8s)})`.
From (9.23) (Lemma 9.4, second conjunct), `|u| ≤ C/√τ` (`exists_abs_semigroupSolution_le`), the quenched
bound for `|W|` and `abs_flux_sub_localized_le` for `|W − W_r|`, with `abs_mul_sub_mul_localized_le`. -/
theorem exists_abs_localizedFlux_sub_le (hE1 : propositionE1_statement d Λ) (hd : 2 ≤ d)
    (hΛ : 1 ≤ Λ) (hq : quenchedGreenGradient_9_10_statement) (h94 : lemma_9_4_statement)
    (C₀ : ℝ) :
    ∃ K c β : ℝ, 0 ≤ K ∧ 0 < c ∧ 0 < β ∧
      ∀ (P : Measure (CoefficientField d Λ)) (g : CoefficientField d Λ → Vec d → Vec d)
        (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
        (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
        (Du : CoefficientField d Λ → ℝ → Vec d → Vec d),
        IsSemigroupDecayData P g G DxG DyG → IsSolutionGradient (semigroupSolution g DyG) Du →
        ∀ r : ℝ, 2 ≤ r → ∀ (Pr : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
          (DPr : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
          IsLocalizedGreenFunction C₀ r G DyG Pr DPr →
          ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
          ∀ τ s : ℝ, τ ∈ Ioc (0 : ℝ) (r ^ 2) → τ ≤ s →
          ∀ (a : CoefficientField d Λ) (x z : Vec d),
            |semigroupSolution g DyG a τ z * (∫ y, dot ((A - a y).mulVec (DxG a τ y z))
                (gradient (homogenizedHeatKernel A s) (x - y))) -
              semigroupSolution g DPr a τ z * ∫ y, dot ((A - a y).mulVec (DPr a τ z y))
                (gradient (homogenizedHeatKernel A s) (x - y))| ≤
            K / τ * Real.exp (-(r ^ 2) / (c * τ)) * s ^ (-(1 / 2 : ℝ)) *
              ((τ + s) ^ (-(d : ℝ) / 2) *
                  Real.exp (-((2 * Λ)⁻¹ * euclideanSq (z - x)) / (4 * (τ + s))) +
                s ^ (-(d : ℝ) / 2) * Real.exp (-β * euclideanSq (x - z) / (8 * s))) := by
  have hΛ0 : 0 < Λ := by linarith
  have hα : (2 * Λ)⁻¹ ∈ Ioo (0 : ℝ) Λ⁻¹ := ⟨by positivity, inv_strictAnti₀ hΛ0 (by linarith)⟩
  obtain ⟨Cq, hCq, hqb⟩ := hq d hd Λ hΛ _ hα
  obtain ⟨Cg, hCg, hgb⟩ := exists_gradient_homogenizedHeatKernel_le_uniform (d := d) hα
  obtain ⟨Mu, hMu, hub⟩ := exists_abs_semigroupSolution_le hE1 hΛ
  obtain ⟨C₄, h4⟩ := h94 d hd Λ hΛ C₀
  obtain ⟨C', hC'def⟩ : ∃ C' : ℝ, C' = max C₀ 1 := ⟨_, rfl⟩
  have hC' : 0 < C' := by rw [hC'def]; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨c4, hc4def⟩ : ∃ c4 : ℝ, c4 = max C₄ 1 := ⟨_, rfl⟩
  have hc4 : 0 < c4 := by rw [hc4def]; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = min (2 * Λ)⁻¹ (1 / C') := ⟨_, rfl⟩
  have hβ : 0 < β := by rw [hβdef]; exact lt_min (by positivity) (by positivity)
  have hβα : β ≤ (2 * Λ)⁻¹ := by rw [hβdef]; exact min_le_left _ _
  have hβC : β * C' ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (by rw [hβdef]; exact min_le_right _ _ : β ≤ 1 / C') hC'.le
    rwa [one_div_mul_cancel hC'.ne'] at h
  obtain ⟨K₁, hK₁def⟩ : ∃ K₁ : ℝ,
      K₁ = Real.exp (β / 2) * C' * (Real.pi * (2 * C')) ^ ((d : ℝ) / 2) := ⟨_, rfl⟩
  have hK₁ : 0 ≤ K₁ := by rw [hK₁def]; positivity
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = max c4 (2 * C') := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; exact lt_of_lt_of_le hc4 (le_max_left _ _)
  set X1 : ℝ := Cq * c4 with hX1
  set X2 : ℝ := (Mu + c4) * (2 * Λ * Cg * K₁) with hX2
  have hX10 : 0 ≤ X1 := by positivity
  have hX20 : 0 ≤ X2 := by positivity
  refine ⟨X1 + X2, c, β, by positivity, hc, hβ, ?_⟩
  intro P g G DxG DyG Du hD hDu r hr Pr DPr hL A hAs hAb τ s hτ hτs a x z
  have hτ0 := hτ.1
  have hs : 0 < s := hτ0.trans_le hτs
  have hst : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ0
  set p : ℝ := 1 / Real.sqrt τ with hpdef
  have hp0 : 0 ≤ p := by positivity
  have hτh : τ ^ (-(1 / 2 : ℝ)) = p := by
    rw [Real.rpow_neg hτ0.le, ← Real.sqrt_eq_rpow, hpdef, one_div]
  have hpp : p * p = 1 / τ := by
    rw [hpdef, div_mul_div_comm, one_mul, Real.mul_self_sqrt hτ0.le]
  set Ec : ℝ := Real.exp (-(r ^ 2) / (c * τ)) with hEc
  have hEc0 : 0 ≤ Ec := (Real.exp_pos _).le
  set sh : ℝ := s ^ (-(1 / 2 : ℝ)) with hsh
  have hsh0 : 0 ≤ sh := by positivity
  set T1 : ℝ := (τ + s) ^ (-(d : ℝ) / 2) *
    Real.exp (-((2 * Λ)⁻¹ * euclideanSq (z - x)) / (4 * (τ + s))) with hT1
  have hT10 : 0 ≤ T1 := by positivity
  set S2 : ℝ := s ^ (-(d : ℝ) / 2) * Real.exp (-β * euclideanSq (x - z) / (8 * s)) with hS2
  have hS20 : 0 ≤ S2 := by positivity
  -- (9.23)
  set E4 : ℝ := Real.exp (-(r ^ 2) / (c4 * τ)) with hE4
  have hu1 : |semigroupSolution g DyG a τ z - semigroupSolution g DPr a τ z| ≤ c4 * p * E4 := by
    have h := (h4 P g G DxG DyG Du hD hDu r hr Pr DPr hL τ hτ).2 a z
    have h' := h.trans (mul_exp_le_max_one_l910 (C := C₄) (Real.rpow_nonneg hτ0.le _)
      (sq_nonneg r) hτ0)
    rw [← hc4def, hτh] at h'
    exact h'
  have hE4c : E4 ≤ Ec := exp_neg_sq_div_le_l910 r hc4 (by rw [hcdef]; exact le_max_left _ _) hτ0
  have hE41 : E4 ≤ 1 := Real.exp_le_one_iff.2 (by
    rw [neg_div]; exact neg_nonpos.2 (div_nonneg (sq_nonneg r) (by positivity)))
  -- `|u| ≤ M`
  have hu0 : |semigroupSolution g DyG a τ z| ≤ Mu * p := by
    rw [hpdef, ← div_eq_mul_one_div]
    exact hub P g G DxG DyG hD a τ hτ0 z
  -- the quenched bound for `|W|`
  have hAb' : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (A.mulVec ξ) ∧
      dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ := hAb
  have hq' := hqb a A hAs hAb' (G a) (DxG a) (DyG a) (hD.green a) (hD.sliceGradX a) τ s hτ0 hτs x z
  have hW : |∫ y, dot ((A - a y).mulVec (DxG a τ y z))
      (gradient (homogenizedHeatKernel A s) (x - y))| ≤ Cq * p * sh * T1 := by
    have h1 := norm_integral_le_lintegral_norm (μ := volume)
      (fun y => dot ((A - a y).mulVec (DxG a τ y z)) (gradient (homogenizedHeatKernel A s) (x - y)))
    simp only [Real.norm_eq_abs] at h1
    refine h1.trans (ENNReal.toReal_le_of_le_ofReal (by positivity) (hq'.trans (le_of_eq ?_)))
    congr 1
    rw [hτh]
    simp only [hsh, hT1]
    ring
  -- `|W − W_r|`
  have hwm : Measurable (gradient (homogenizedHeatKernel A s)) :=
    (measurable_gradient_homogenizedHeatKernel_comp (τ := fun _ => s) continuous_const
      (fun _ => hs) A).comp ((measurable_const (a := (0 : ℝ))).prodMk measurable_id)
  have hw : ∀ w : Vec d, euclideanNorm (gradient (homogenizedHeatKernel A s) w) ≤
      (Cg * sh * s ^ (-(d : ℝ) / 2)) * Real.exp (-β * euclideanSq w / (4 * s)) := by
    intro w
    refine (hgb A hAs hAb s hs w).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (by positivity))
    have hq0 := euclideanSq_nonneg_l910 w
    have : β * euclideanSq w ≤ (2 * Λ)⁻¹ * euclideanSq w := mul_le_mul_of_nonneg_right hβα hq0
    exact div_le_div_of_nonneg_right (by rw [neg_mul, neg_mul]; linarith) (by positivity)
  have hAb0 : ∀ ξ : Vec d, 0 ≤ dot ξ (A.mulVec ξ) ∧ dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ :=
    fun ξ => ⟨(euclideanSq_nonneg_l910 ξ).trans (hAb ξ).1, (hAb ξ).2⟩
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq'
  have hWW := abs_flux_sub_localized_le hD hL hΛ0.le a hτ z hβ.le (by rw [← hC'def]; exact hβC) A hAs hAb0 hτs
    hw hwm x hfin
  rw [← hC'def] at hWW
  have hE2c : Real.exp (-(r ^ 2) / (2 * C' * τ)) ≤ Ec :=
    exp_neg_sq_div_le_l910 r (by positivity) (by rw [hcdef]; exact le_max_right _ _) hτ0
  have hcomb := abs_mul_sub_mul_localized_le hu1 hu0 hW hWW
  -- the bookkeeping
  have hMe : Mu * p + c4 * p * E4 ≤ (Mu + c4) * p := by
    have : c4 * p * E4 ≤ c4 * p := mul_le_of_le_one_right (by positivity) hE41
    linarith
  have hexx : Real.exp (-β * euclideanSq (x - z) / (8 * s)) ≥ 0 := (Real.exp_pos _).le
  have h1 : c4 * p * E4 * (Cq * p * sh * T1) ≤ X1 * (p * p) * Ec * sh * T1 := by
    have e : c4 * p * E4 * (Cq * p * sh * T1) = X1 * (p * p) * E4 * sh * T1 := by
      rw [hX1]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hE4c (by positivity)) hsh0) hT10
  have h2 : (Mu * p + c4 * p * E4) * (2 * Λ * (Cg * sh * s ^ (-(d : ℝ) / 2)) *
      Real.exp (-β * euclideanSq (x - z) / (8 * s)) *
      (Real.exp (β / 2) * C' * (Real.pi * (2 * C')) ^ ((d : ℝ) / 2) / Real.sqrt τ *
        Real.exp (-(r ^ 2) / (2 * C' * τ)))) ≤ X2 * (p * p) * Ec * sh * S2 := by
    have e : 2 * Λ * (Cg * sh * s ^ (-(d : ℝ) / 2)) *
        Real.exp (-β * euclideanSq (x - z) / (8 * s)) *
        (Real.exp (β / 2) * C' * (Real.pi * (2 * C')) ^ ((d : ℝ) / 2) / Real.sqrt τ *
          Real.exp (-(r ^ 2) / (2 * C' * τ))) =
        (2 * Λ * Cg * K₁) * p * Real.exp (-(r ^ 2) / (2 * C' * τ)) * sh * S2 := by
      rw [hK₁def, hS2, hpdef]; ring
    rw [e]
    calc (Mu * p + c4 * p * E4) * ((2 * Λ * Cg * K₁) * p * Real.exp (-(r ^ 2) / (2 * C' * τ)) *
          sh * S2)
        ≤ ((Mu + c4) * p) * ((2 * Λ * Cg * K₁) * p * Ec * sh * S2) := by
          refine mul_le_mul hMe (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hE2c (by positivity)) hsh0) hS20) (by positivity)
            (by positivity)
      _ = X2 * (p * p) * Ec * sh * S2 := by rw [hX2]; ring
  have e : (X1 + X2) / τ * Ec * sh * (T1 + S2) =
      X1 * (p * p) * Ec * sh * T1 + X2 * (p * p) * Ec * sh * S2 +
        (X2 * (p * p) * Ec * sh * T1 + X1 * (p * p) * Ec * sh * S2) := by
    rw [hpp]; ring
  have h3 : 0 ≤ X2 * (p * p) * Ec * sh * T1 + X1 * (p * p) * Ec * sh * S2 := by positivity
  refine hcomb.trans ((add_le_add h1 h2).trans ?_)
  rw [e]
  linarith

end QSH
