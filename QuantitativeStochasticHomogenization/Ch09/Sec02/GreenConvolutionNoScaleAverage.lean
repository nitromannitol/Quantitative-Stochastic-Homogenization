import QuantitativeStochasticHomogenization.Ch09.Sec02.GreenConvolutionNoScaleSlice
import QuantitativeStochasticHomogenization.Ch09.Sec02.GreenConvolutionNoScaleClose

/-!
# (8.60) without the scale: (8.65) and (8.67) with `(t ∧ s)^{1/2}` (FILL c95f; batch b26)

Armstrong–Kuusi–Mourrat, proof of Lemma 8.19, Step 3, (8.65) (AKM.txt 20488-20520), and Step 4,
(8.67) (AKM.txt 20584-20602), for the gradient term `(t ∧ s)^{1/2} |∇_y P(t, x, ·)|` and with no
scale. Filled gap (c95f; lc-chk2, coord-check-c95f §1):

* `average_near_grad_noScale` ((8.65), balls `B_R(y)`, `R ≥ √s`): the three inequalities of the
  print, the first ("a triviality") on the balls `B_ρ(z)`, `ρ = R ∧ √t`, the second Hölder, the
  third with Lemma 8.2 and (E.8) at radius `ρ ≤ √t` (`green_slice_dy_radius`) in place of (8.52);
  `(t ∧ s)^{1/2} ≤ ρ` absorbs the factor `ρ⁻¹`.
* `average_far_grad_noScale` ((8.67), balls `B_R(x)`, `R ≥ √t`): the print's first two lines on the
  balls `B_ρ(z)`, `ρ = (t ∧ s)^{1/2}/4` (for `s ≥ t` the print's `B_{√t/4}(z)`; for `s < t` the
  balls `B_{√s/4}(z)` of c95f): (8.63) for both Gaussian ratios (`ρ ≤ √s`, `ρ ≤ √t`), Hölder, and
  Lemma 8.2 with (E.8) at radius `ρ` (`green_slice_dy_radius`); `(t ∧ s)^{1/2} ρ⁻¹ = 4`.

Exponents as in the print and coord-check-c95f: `α' = ½(α + β)` in `h`, `β₂ = ½(β + α₁)` for the
Gaussian in the denominator (the print's `β' = ½(Λ⁻¹ + β)`) and the decay of `∇_y P`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

theorem continuous_euclideanNorm_ns : Continuous fun v : Vec d => euclideanNorm v := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

/-- `(c Φ(s/α, y - z))^q = c^q q^{-d/2} (4π/α)^{-(q-1)d/2} s^{-(q-1)d/2} Φ(s/(qα), z - y)`. -/
theorem ofReal_mul_heatKernel_rpow_ns {c s α q : ℝ} (hc : 0 ≤ c) (hs : 0 < s) (hα : 0 < α)
    (hq : 0 < q) (y z : Vec d) :
    ENNReal.ofReal (c * euclideanHeatKernel (s / α) (y - z)) ^ q =
      ENNReal.ofReal (c ^ q * q ^ (-(d : ℝ) / 2) * (4 * Real.pi / α) ^ (-((q - 1) * d) / 2) *
        s ^ (-((q - 1) * d) / 2)) *
      ENNReal.ofReal (euclideanHeatKernel (s / (q * α)) (z - y)) := by
  have hΦ := euclideanHeatKernel_nonneg (d := d) (div_pos hs hα).le (y - z)
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hc hΦ) hq.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.mul_rpow hc hΦ, euclideanHeatKernel_rpow_far hs hα hq,
    euclideanHeatKernel_sub_comm_far _ y z,
    show 4 * Real.pi * (s / α) = (4 * Real.pi / α) * s by ring,
    Real.mul_rpow (by positivity) hs.le]
  ring

/-- `t^{-d/2} exp(-γ|v|²/(4t)) = (4π/γ)^{d/2} Φ(t/γ, v)`. -/
theorem rpow_mul_exp_eq_heatKernel_ns {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) (v : Vec d) :
    t ^ (-(d : ℝ) / 2) * Real.exp (-(γ * euclideanSq v) / (4 * t)) =
      (4 * Real.pi / γ) ^ ((d : ℝ) / 2) * euclideanHeatKernel (t / γ) v := by
  rw [euclideanHeatKernel_div_eq_rpow_far hγ ht, ← mul_assoc, ← mul_assoc,
    ← Real.rpow_add (by positivity), show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero,
    one_mul]

/-- `√(t ∧ s) ≤ √t` and `√(t ∧ s) ≤ √s`. -/
theorem sqrt_min_le_ns (t s : ℝ) : Real.sqrt (min t s) ≤ Real.sqrt t ∧
    Real.sqrt (min t s) ≤ Real.sqrt s :=
  ⟨Real.sqrt_le_sqrt (min_le_left _ _), Real.sqrt_le_sqrt (min_le_right _ _)⟩

/-- On a ball `U` with `0 < |U| < ∞`, `⨍_U (A D)^q ≤ (A ‖D‖_{L̲²(U)})^q` for `q ∈ (0, 2]`, `A ≥ 0`
(Hölder, the second inequality of (8.65)). -/
theorem average_const_mul_rpow_le_ns {U : Set (Vec d)} (hU0 : volume U ≠ 0) (hUt : volume U ≠ ⊤)
    {q : ℝ} (hq : 0 < q) (hq2 : q ≤ 2) {D : Vec d → ℝ} (hD0 : ∀ w, 0 ≤ D w)
    (hDm : AEMeasurable D volume) {A B : ℝ} (hA : 0 ≤ A)
    (hB : setMeanLpNorm volume U 2 D ≤ ENNReal.ofReal B) :
    (volume U)⁻¹ * ∫⁻ w in U, ENNReal.ofReal (A * D w) ^ q ≤ ENNReal.ofReal (A * B) ^ q := by
  have hDe : AEMeasurable (fun w => ENNReal.ofReal (D w)) volume := hDm.ennreal_ofReal
  have hN : normalizedLqNorm U q (fun w => ENNReal.ofReal (D w)) ≤ ENNReal.ofReal B :=
    (normalizedLqNorm_le_two hU0 hUt hq hq2 hDe).trans
      ((normalizedLqNorm_two_le_setMeanLpNorm _ hD0).trans hB)
  calc (volume U)⁻¹ * ∫⁻ w in U, ENNReal.ofReal (A * D w) ^ q
      = ENNReal.ofReal A ^ q * normalizedLqNorm U q (fun w => ENNReal.ofReal (D w)) ^ q := by
        rw [normalizedLqNorm_rpow_self _ hq, mul_left_comm, ← lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top)]
        congr 1
        refine lintegral_congr fun w => ?_
        rw [ENNReal.ofReal_mul hA, ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    _ ≤ ENNReal.ofReal A ^ q * ENNReal.ofReal B ^ q :=
        mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hN hq.le)
    _ = ENNReal.ofReal (A * B) ^ q := by
        rw [ENNReal.ofReal_mul hA, ENNReal.mul_rpow_of_nonneg _ _ hq.le]

/-- The first inequality of (8.65) followed by a bound on each small ball:
if `⨍_{B_ρ(z)} h ≤ ofReal(k) Φ(u/γ, z - c')` for `z ∈ B_R(c)`, `0 < ρ ≤ R`, then
`⨍_{B_R(c)} h ≤ ofReal(2^d k) ⨍_{B_R(c)} Φ(u/γ, · - c')`. -/
theorem average_le_of_small_balls_ns {R ρ k u γ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (c c' : Vec d) {h : Vec d → ℝ≥0∞} (hh : AEMeasurable h volume)
    (hb : ∀ z ∈ ball c R, (volume (ball z ρ))⁻¹ * ∫⁻ w in ball z ρ, h w ≤
      ENNReal.ofReal k * ENNReal.ofReal (euclideanHeatKernel (u / γ) (z - c'))) :
    (volume (ball c R))⁻¹ * ∫⁻ w in ball c R, h w ≤
      ENNReal.ofReal (2 ^ d * k) * ((volume (ball c R))⁻¹ *
        ∫⁻ w in ball c R, ENNReal.ofReal (euclideanHeatKernel (u / γ) (w - c'))) := by
  refine (lintegral_ball_le_average_balls hρ hρR c hh).trans ?_
  calc (2 : ℝ≥0∞) ^ d * ((volume (ball c R))⁻¹ *
        ∫⁻ z in ball c R, (volume (ball z ρ))⁻¹ * ∫⁻ w in ball z ρ, h w)
      ≤ 2 ^ d * ((volume (ball c R))⁻¹ * ∫⁻ z in ball c R,
          ENNReal.ofReal k * ENNReal.ofReal (euclideanHeatKernel (u / γ) (z - c'))) := by
        exact mul_le_mul' le_rfl (mul_le_mul' le_rfl
          (setLIntegral_mono' (measurableSet_ball' c R) hb))
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
        ring

section Green

/-- **(8.65) without the scale, with `(t ∧ s)^{1/2}`** (Filled gap (c95f)): for `R ≥ √s` and
`q ∈ (0, 2]`,
`⨍_{B_R(y)} ((t ∧ s)^{1/2} |∇_y P(t, x, ·)|)^q ≤ C' t^{-(q-1)d/2} ⨍_{B_R(y)} Φ(t/(qα), · - x)`,
`C' = 2^d C₀^q q^{-d/2} (4π/α)^{-(q-1)d/2}`. The print's three inequalities on the balls `B_ρ(z)`,
`ρ = R ∧ √t` (for `R ≥ √t` the print's case `√t ≤ R`); the third with Lemma 8.2 and (E.8) at radius
`ρ ≤ √t` (`green_slice_dy_radius`) in place of (8.52), as in (8.67), Remark 8.18, (9.9); then
`(t ∧ s)^{1/2} ≤ ρ`. (8.52) is replaced only for `R < √t`. For `√t ≤ R` the third inequality is the print's
"Caccioppoli (Lemma E.4) after integration in time, together with (E.8)", done as in `green_slice_dy_sqrt`: the
difference of form F1 (lc-chk2, FORCED), with the citation erratum E-8.65-cite and the fill 8.5-c (i). -/
theorem average_near_grad_noScale {Λ α α₁ K : ℝ} (hd : 2 ≤ d) (hα : 0 < α) (hαα : α < α₁)
    (hK : 0 < K) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d),
      IsParabolicGreenFunction a P DxP DyP →
      (∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y)) →
      (∀ t x, 0 < t → HasWeakGradient univ (fun y => P t x y) (fun y => DyP t x y)) →
      GreenGradientEnergyBound DxP DyP α₁ K →
      ∀ (x y : Vec d) (t s q R : ℝ), 0 < t → 0 < s → 0 < q → q ≤ 2 → Real.sqrt s ≤ R →
        AEMeasurable (fun w => euclideanNorm (DyP t x w)) volume →
        (volume (ball y R))⁻¹ * ∫⁻ w in ball y R,
            ENNReal.ofReal (Real.sqrt (min t s) * euclideanNorm (DyP t x w)) ^ q ≤
          ENNReal.ofReal (2 ^ d * (C₀ ^ q * q ^ (-(d : ℝ) / 2) *
              (4 * Real.pi / α) ^ (-((q - 1) * d) / 2)) * t ^ (-((q - 1) * d) / 2)) *
            ((volume (ball y R))⁻¹ * ∫⁻ w in ball y R,
              ENNReal.ofReal (euclideanHeatKernel (t / (q * α)) (w - x))) := by
  obtain ⟨Cs, hCs, hsl⟩ := green_slice_dy_radius (d := d) (Λ := Λ) hd hα hαα hK
  refine ⟨Cs * (4 * Real.pi / α) ^ ((d : ℝ) / 2), by positivity,
    fun a P DxP DyP hP hRx hRy hE8 x y t s q R ht hs hq hq2 hR hDm => ?_⟩
  set m := min t s with hm
  have hst := Real.sqrt_pos.2 ht
  have hss := Real.sqrt_pos.2 hs
  have hR0 : 0 < R := hss.trans_le hR
  set ρ := min R (Real.sqrt t) with hρdef
  have hρ : 0 < ρ := lt_min hR0 hst
  have hρR : ρ ≤ R := min_le_left _ _
  have hρt : ρ ≤ Real.sqrt t := min_le_right _ _
  have hmρ : Real.sqrt m ≤ ρ :=
    le_min ((sqrt_min_le_ns t s).2.trans hR) (sqrt_min_le_ns t s).1
  have hm0 : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
  set k : ℝ := (Cs * (4 * Real.pi / α) ^ ((d : ℝ) / 2)) ^ q * q ^ (-(d : ℝ) / 2) *
    (4 * Real.pi / α) ^ (-((q - 1) * d) / 2) * t ^ (-((q - 1) * d) / 2) with hk
  have hhm : AEMeasurable (fun w =>
      ENNReal.ofReal (Real.sqrt m * euclideanNorm (DyP t x w)) ^ q) volume :=
    ((continuous_const.measurable.aemeasurable.mul hDm).ennreal_ofReal).pow_const q
  have key := average_le_of_small_balls_ns (d := d) (k := k) hρ hρR y x (u := t) (γ := q * α) hhm
    (fun z _ => by
      have hz := hsl a P DxP DyP hP hRx hRy hE8 x z t ρ ht hρ hρt
      have h1 := average_const_mul_rpow_le_ns (volume_ball_ne_zero_l819 z hρ)
        (volume_ball_ne_top_l819 z hρ) hq hq2 (fun w => Real.sqrt_nonneg _) hDm hm0 hz
      refine h1.trans ?_
      have hE : t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - z)) / (4 * t)) =
          (4 * Real.pi / α) ^ ((d : ℝ) / 2) * euclideanHeatKernel (t / α) (x - z) :=
        rpow_mul_exp_eq_heatKernel_ns hα ht _
      have hΦ0 := euclideanHeatKernel_nonneg (d := d) (div_pos ht hα).le (x - z)
      have hle : Real.sqrt m * (Cs * ρ⁻¹ * (t ^ (-(d : ℝ) / 2) *
          Real.exp (-(α * euclideanSq (x - z)) / (4 * t)))) ≤
          Cs * (4 * Real.pi / α) ^ ((d : ℝ) / 2) * euclideanHeatKernel (t / α) (x - z) := by
        rw [hE]
        have h1 : Real.sqrt m * ρ⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one hρ]
          exact hmρ
        have hX : 0 ≤ Cs * ((4 * Real.pi / α) ^ ((d : ℝ) / 2) *
            euclideanHeatKernel (t / α) (x - z)) := by positivity
        calc Real.sqrt m * (Cs * ρ⁻¹ * ((4 * Real.pi / α) ^ ((d : ℝ) / 2) *
              euclideanHeatKernel (t / α) (x - z)))
            = (Real.sqrt m * ρ⁻¹) * (Cs * ((4 * Real.pi / α) ^ ((d : ℝ) / 2) *
              euclideanHeatKernel (t / α) (x - z))) := by ring
          _ ≤ 1 * (Cs * ((4 * Real.pi / α) ^ ((d : ℝ) / 2) *
              euclideanHeatKernel (t / α) (x - z))) := mul_le_mul_of_nonneg_right h1 hX
          _ = _ := by ring
      calc ENNReal.ofReal (Real.sqrt m * (Cs * ρ⁻¹ * (t ^ (-(d : ℝ) / 2) *
            Real.exp (-(α * euclideanSq (x - z)) / (4 * t))))) ^ q
          ≤ ENNReal.ofReal (Cs * (4 * Real.pi / α) ^ ((d : ℝ) / 2) *
              euclideanHeatKernel (t / α) (x - z)) ^ q :=
            ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) hq.le
        _ = ENNReal.ofReal k * ENNReal.ofReal (euclideanHeatKernel (t / (q * α)) (z - x)) := by
            rw [ofReal_mul_heatKernel_rpow_ns (by positivity) ht hα hq x z, hk])
  refine key.trans (le_of_eq ?_)
  rw [hk]
  congr 2
  ring

/-- **(8.67) on a ball `B_ρ(z)`, `ρ = (t ∧ s)^{1/2}/4`** (AKM 20584-20600, the first two lines;
Filled gap (c95f) for `s < t`, where the print's `B_{√t/4}(z)` becomes `B_{√s/4}(z)`): for
`w ∈ B_ρ(z)`, `Φ(s/α', y - w) ≤ C Φ(s/α, y - z)` and `Φ(t/β, x - w)⁻¹ ≤ C Φ(t/β₂, x - z)⁻¹`
((8.63), since `ρ ≤ √s` and `ρ ≤ √t`); Hölder `L̲^q ≤ L̲²`; and the slice bound on `B_ρ(z)` at the
time `t` with decay `β₂` (`hslice`, from `green_slice_dy_radius`). With
`h(w) = c Φ(s/α', y - w) (t ∧ s)^{1/2} D(w) / Φ(t/β, x - w)`:
`⨍_{B_ρ(z)} h^q ≤ (4 c C C C_b (4π/β₂)^{d/2} Φ(s/α, y - z))^q`. -/
theorem average_ratio_grad_le_noScale {α α' β β₂ Cb t s : ℝ} (hα : 0 < α) (hαα' : α < α')
    (hβ : 0 < β) (hββ₂ : β < β₂) (ht : 0 < t) (hs : 0 < s)
    {q : ℝ} (hq : 0 < q) (hq2 : q ≤ 2) {D : Vec d → ℝ} (hD0 : ∀ w, 0 ≤ D w)
    (hDm : AEMeasurable D volume) (x y z : Vec d)
    (hslice : setMeanLpNorm volume (ball z (Real.sqrt (min t s) / 4)) 2 D ≤
      ENNReal.ofReal (Cb * (Real.sqrt (min t s) / 4)⁻¹ * (t ^ (-(d : ℝ) / 2) *
        Real.exp (-(β₂ * euclideanSq (x - z)) / (4 * t)))))
    {c : ℝ} (hc : 0 ≤ c) :
    (volume (ball z (Real.sqrt (min t s) / 4)))⁻¹ * ∫⁻ w in ball z (Real.sqrt (min t s) / 4),
        ENNReal.ofReal (c * euclideanHeatKernel (s / α') (y - w) *
          (Real.sqrt (min t s) * D w) / euclideanHeatKernel (t / β) (x - w)) ^ q ≤
      ENNReal.ofReal (4 * c * lemma819StepTwoConst d α α' * lemma819StepTwoConst d β β₂ *
        Cb * (4 * Real.pi / β₂) ^ ((d : ℝ) / 2) *
        euclideanHeatKernel (s / α) (y - z)) ^ q := by
  have hβ₂ : 0 < β₂ := hβ.trans hββ₂
  set μ := Real.sqrt (min t s) with hμ
  have hμ0 : 0 < μ := Real.sqrt_pos.2 (lt_min ht hs)
  have hρ : 0 < μ / 4 := by positivity
  set K1 := lemma819StepTwoConst d α α' with hK1
  set K2 := lemma819StepTwoConst d β β₂ with hK2
  have hK10 : 0 < K1 := lemma819StepTwoConst_pos hα hαα'
  have hK20 : 0 < K2 := lemma819StepTwoConst_pos hβ hββ₂
  set Φsz := euclideanHeatKernel (s / α) (y - z) with hΦsz
  set Φtz := euclideanHeatKernel (t / β₂) (x - z) with hΦtz
  have hΦsz0 : 0 ≤ Φsz := euclideanHeatKernel_nonneg (div_pos hs hα).le _
  have hΦtz0 : 0 < Φtz := euclideanHeatKernel_pos_far (div_pos ht hβ₂) _
  set A := c * K1 * K2 * μ * Φsz / Φtz with hA
  have hA0 : 0 ≤ A := by positivity
  -- the pointwise bound on the small ball
  have hpt : ∀ w ∈ ball z (μ / 4),
      ENNReal.ofReal (c * euclideanHeatKernel (s / α') (y - w) * (μ * D w) /
          euclideanHeatKernel (t / β) (x - w)) ^ q ≤ ENNReal.ofReal (A * D w) ^ q := by
    intro w hw
    have hwz : euclideanNorm (w - z) < μ / 4 := hw
    have hws : w ∈ ball z (Real.sqrt s) := show euclideanNorm (w - z) < Real.sqrt s by
      have := (sqrt_min_le_ns t s).2
      linarith
    have hwt : w ∈ ball z (Real.sqrt t) := show euclideanNorm (w - z) < Real.sqrt t by
      have := (sqrt_min_le_ns t s).1
      linarith
    have hl := heatKernel_div_le_of_mem_ball_left hα hαα' hs y z w hws
    have hr := heatKernel_div_le_of_mem_ball_right hβ hββ₂ ht x z w hwt
    have hΦtw := euclideanHeatKernel_pos_far (d := d) (div_pos ht hβ) (x - w)
    have hDw := hD0 w
    have h1 : 1 ≤ K2 * euclideanHeatKernel (t / β) (x - w) / Φtz :=
      (one_le_div hΦtz0).2 hr
    have hreal : c * euclideanHeatKernel (s / α') (y - w) * (μ * D w) /
        euclideanHeatKernel (t / β) (x - w) ≤ A * D w := by
      rw [div_le_iff₀ hΦtw, hA]
      calc c * euclideanHeatKernel (s / α') (y - w) * (μ * D w)
          ≤ c * (K1 * Φsz) * (μ * D w) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hc)
              (mul_nonneg hμ0.le hDw)
        _ = (c * K1 * μ * Φsz * D w) * 1 := by ring
        _ ≤ (c * K1 * μ * Φsz * D w) *
            (K2 * euclideanHeatKernel (t / β) (x - w) / Φtz) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = c * K1 * K2 * μ * Φsz / Φtz * D w * euclideanHeatKernel (t / β) (x - w) := by
            ring
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hreal) hq.le
  have hmain := average_const_mul_rpow_le_ns (volume_ball_ne_zero_l819 z hρ)
    (volume_ball_ne_top_l819 z hρ) hq hq2 hD0 hDm hA0 hslice
  -- the Gaussians: `t^{-d/2} e^{-β₂|x-z|²/(4t)} = (4π/β₂)^{d/2} Φ(t/β₂, x - z)`
  have hG := rpow_mul_exp_eq_heatKernel_ns (d := d) hβ₂ ht (x - z)
  have hfin : A * (Cb * (μ / 4)⁻¹ * (t ^ (-(d : ℝ) / 2) *
      Real.exp (-(β₂ * euclideanSq (x - z)) / (4 * t)))) =
      4 * c * K1 * K2 * Cb * (4 * Real.pi / β₂) ^ ((d : ℝ) / 2) * Φsz := by
    rw [hG, ← hΦtz, hA]
    field_simp
  calc (volume (ball z (μ / 4)))⁻¹ * ∫⁻ w in ball z (μ / 4),
        ENNReal.ofReal (c * euclideanHeatKernel (s / α') (y - w) * (μ * D w) /
          euclideanHeatKernel (t / β) (x - w)) ^ q
      ≤ (volume (ball z (μ / 4)))⁻¹ * ∫⁻ w in ball z (μ / 4), ENNReal.ofReal (A * D w) ^ q :=
        mul_le_mul' le_rfl (setLIntegral_mono' (measurableSet_ball' z _) hpt)
    _ ≤ _ := hmain
    _ = _ := by rw [hfin]

/-- **(8.67) without the scale, with `(t ∧ s)^{1/2}`** (AKM 20584-20600; Filled gap (c95f) for
`s < t`): for `R ≥ √t` and `q ∈ (0, 2]`, with `α' = ½(α + β)`,
`⨍_{B_R(x)} h^q ≤ C' s^{-(q-1)d/2} ⨍_{B_R(x)} Φ(s/(qα), · - y)`,
`h(w) = (β/α')^{d/2} Φ(s/α', y - w) (t ∧ s)^{1/2} |∇_y P(t, x, w)| / Φ(t/β, x - w)`,
`C' = 2^d C₀^q q^{-d/2} (4π/α)^{-(q-1)d/2}`. The first inequality of (8.65) on the balls
`B_ρ(z)`, `ρ = (t ∧ s)^{1/2}/4 ≤ R` (`average_le_of_small_balls_ns`), then
`average_ratio_grad_le_noScale` with the slice bound `green_slice_dy_radius` at decay
`β₂ = ½(β + α₁)`. -/
theorem average_far_grad_noScale {Λ α β α₁ K : ℝ} (hd : 2 ≤ d) (hα : 0 < α) (hαβ : α < β)
    (hβα₁ : β < α₁) (hK : 0 < K) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d),
      IsParabolicGreenFunction a P DxP DyP →
      (∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y)) →
      (∀ t x, 0 < t → HasWeakGradient univ (fun y => P t x y) (fun y => DyP t x y)) →
      GreenGradientEnergyBound DxP DyP α₁ K →
      ∀ (x y : Vec d) (t s q R : ℝ), 0 < t → 0 < s → 0 < q → q ≤ 2 → Real.sqrt t ≤ R →
        AEMeasurable (fun w => euclideanNorm (DyP t x w)) volume →
        (volume (ball x R))⁻¹ * ∫⁻ w in ball x R,
            ENNReal.ofReal ((β / ((α + β) / 2)) ^ ((d : ℝ) / 2) *
              euclideanHeatKernel (s / ((α + β) / 2)) (y - w) *
              (Real.sqrt (min t s) * euclideanNorm (DyP t x w)) /
              euclideanHeatKernel (t / β) (x - w)) ^ q ≤
          ENNReal.ofReal (2 ^ d * (C₀ ^ q * q ^ (-(d : ℝ) / 2) *
              (4 * Real.pi / α) ^ (-((q - 1) * d) / 2)) * s ^ (-((q - 1) * d) / 2)) *
            ((volume (ball x R))⁻¹ * ∫⁻ w in ball x R,
              ENNReal.ofReal (euclideanHeatKernel (s / (q * α)) (w - y))) := by
  have hβ : 0 < β := hα.trans hαβ
  set α' := (α + β) / 2 with hα'
  have hαα' : α < α' := by rw [hα']; linarith
  set β₂ := (β + α₁) / 2 with hβ₂
  have hββ₂ : β < β₂ := by rw [hβ₂]; linarith
  have hβ₂0 : 0 < β₂ := hβ.trans hββ₂
  have hβ₂α₁ : β₂ < α₁ := by rw [hβ₂]; linarith
  obtain ⟨Cb, hCb, hb⟩ := green_slice_dy_radius (d := d) (Λ := Λ) hd hβ₂0 hβ₂α₁ hK
  set c := (β / α') ^ ((d : ℝ) / 2) with hc
  have hc0 : 0 ≤ c := by positivity
  set C₀ := 4 * c * lemma819StepTwoConst d α α' * lemma819StepTwoConst d β β₂ * Cb *
    (4 * Real.pi / β₂) ^ ((d : ℝ) / 2) with hC₀
  have hC₀0 : 0 < C₀ := by
    have := lemma819StepTwoConst_pos (d := d) hα hαα'
    have := lemma819StepTwoConst_pos (d := d) hβ hββ₂
    have : 0 < c := by positivity
    positivity
  refine ⟨C₀, hC₀0, fun a P DxP DyP hP hRx hRy hE8 x y t s q R ht hs hq hq2 hR' hDm => ?_⟩
  have hst := Real.sqrt_pos.2 ht
  set μ := Real.sqrt (min t s) with hμ
  have hμ0 : 0 < μ := Real.sqrt_pos.2 (lt_min ht hs)
  have hρ : 0 < μ / 4 := by positivity
  have hρR : μ / 4 ≤ R := by
    have := (sqrt_min_le_ns t s).1
    linarith
  have hρt : μ / 4 ≤ Real.sqrt t := by
    have := (sqrt_min_le_ns t s).1
    linarith
  set k : ℝ := C₀ ^ q * q ^ (-(d : ℝ) / 2) * (4 * Real.pi / α) ^ (-((q - 1) * d) / 2) *
    s ^ (-((q - 1) * d) / 2) with hk
  have hhm : AEMeasurable (fun w => ENNReal.ofReal (c * euclideanHeatKernel (s / α') (y - w) *
      (μ * euclideanNorm (DyP t x w)) / euclideanHeatKernel (t / β) (x - w)) ^ q) volume :=
    ((((continuous_const.mul (continuous_euclideanHeatKernel_sub_far (s / α') y)).measurable
      |>.aemeasurable).mul (continuous_const.measurable.aemeasurable.mul hDm)).div
      (continuous_euclideanHeatKernel_sub_far (t / β) x).measurable.aemeasurable
      |>.ennreal_ofReal).pow_const q
  have key := average_le_of_small_balls_ns (d := d) (k := k) hρ hρR x y (u := s) (γ := q * α) hhm
    (fun z _ => by
      have h1 := average_ratio_grad_le_noScale hα hαα' hβ hββ₂ ht hs hq hq2
        (fun w => Real.sqrt_nonneg _) hDm x y z
        (hb a P DxP DyP hP hRx hRy hE8 x z t (μ / 4) ht hρ hρt) hc0
      refine h1.trans (le_of_eq ?_)
      rw [← hC₀, ofReal_mul_heatKernel_rpow_ns hC₀0.le hs hα hq y z, hk])
  refine key.trans (le_of_eq ?_)
  rw [hk]
  congr 2
  ring

end Green

end QSH
