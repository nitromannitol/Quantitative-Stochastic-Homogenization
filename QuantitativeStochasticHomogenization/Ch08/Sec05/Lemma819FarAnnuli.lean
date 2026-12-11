import QuantitativeStochasticHomogenization.Ch08.Sec05.Lemma819FarGrad
import QuantitativeStochasticHomogenization.Ch07.Sec01.CoarsenedMaximal

/-!
# Lemma 8.19, Step 4, the term with `∇_y P` for `t > 4s` (erratum 8.19-g)

Armstrong–Kuusi–Mourrat, Section 8.5, proof of Lemma 8.19, Step 4 (AKM.txt 20538-20603).

ROUTE DEVIATION (erratum 8.19-g): the second line of (8.67) (AKM 20584-20600) bounds
`sup_{w ∈ B_{√t/4}(z)} Φ(s/β', y - w)` by `C Φ(s/α', y - z)` for every `z ∈ B_R(x)`; this needs
`|w - z| = O(√s)` and fails for `t ≫ s` (`|z - y| = √t/8`, `w = y`: the ratio is
`C e^{α't/(256 s)}`). Replacement (lc-chk2's fill, `tasks/coord-check-8.19-g.md`, ruled 10 Dec
01:42Z): for `t ≤ 4s` the printed line (`Lemma819FarGrad.lean`); for `t > 4s`, with
`N = B_{√t/4}(y)`:
* (ii) away from `y` (`h 1_{N^c}`): balls of radius `ε√t/4` instead of `√t/4`; then
  `|y - z| ≤ (1 + ε)|y - w|` and `Φ(s/α', y - w) ≤ C Φ(s/α, y - z)` with `α(1 + ε)² ≤ α'`
  (`heatKernel_le_of_far_fa`, `average_far_region_fa`), and the printed energy bound on each ball
  (Lemma 8.2 on `Q_{ε√t/2}(t, z)`, (E.8) at the centre `z`: `green_slice_dy_ball_fg` with `κ = ε`);
* (iii) near `y` (`h 1_N`): the mass `∫_N h^q` by (8.52) at the centre `y`
  (`theorem_8_15_first_second`, radii in `[X(y), √t]`) on the balls `B_{r√s}(y)`, `r ≥ 1`, summed
  by the layer cake (8.61) at the centre `y`, scale `s` (the continuous form of the dyadic annuli
  `2^{k-1}√s ≤ |w - y| < 2^k√s` of the fill) (`lintegral_near_mass_fa`);
* (iv) the near mass meets `B_{r√t}(x)` only if `|x - y|² ≤ (1 + θ)r²t + c_θ t`, which gives the
  decay `e^{-qα(1-2θ)|x-y|²/(4t)}`; with the extra decay `e^{-q(α₃-β₂)|x-y|²/(4t)}` of the mass
  (`2θα ≤ α₃ - β₂`) and `t ≤ t + s ≤ 5t/4` this is the form of the last line of (8.67)
  (`radial_near_fa`).
The exponents between `β` and `α₁`: `β₂ = β + (α₁ - β)/3` (the denominator) and
`α₃ = β + 2(α₁ - β)/3` (the decay of `∇_y P`), as in `radial_grad_large_fa`
(`Lemma819FarLarge.lean`); `Lemma819FarGrad.lean` (`t ≤ 4s`) uses `β' = (α₁ + β)/2` for both.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

theorem euclideanNorm_sq_fa (v : Vec d) : euclideanNorm v ^ 2 = euclideanSq v :=
  Real.sq_sqrt (euclideanSq_nonneg v)

/-- `∫_1^∞ r^{d+1} e^{-γr²/4} dr < ∞`: by (8.62) with `f = 1` and `∫ Φ = 1`. -/
theorem lintegral_radialWeight_le_fa (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∫⁻ r in Ioi (1 : ℝ),
      ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(γ * r ^ 2) / 4)) ≤ ENNReal.ofReal C₀ := by
  obtain ⟨C, C', hC, -, hlc⟩ := heatKernel_layerCake d γ hd hγ
  refine ⟨C⁻¹, inv_pos.2 hC, ?_⟩
  have h := (hlc 1 one_pos (fun _ => 1) measurable_const 0).1
  beta_reduce at h
  have hint : ∫ w : Vec d, euclideanHeatKernel (1 / γ) (0 - w) = 1 := by
    rw [integral_sub_left_eq_self (fun z => euclideanHeatKernel (1 / γ) z) (μ := volume) 0]
    exact integral_euclideanHeatKernel (by positivity)
  have hI : Integrable (fun w : Vec d => euclideanHeatKernel (1 / γ) (0 - w)) :=
    Integrable.of_integral_ne_zero (by rw [hint]; exact one_ne_zero)
  have hL : ∫⁻ w : Vec d, ENNReal.ofReal (euclideanHeatKernel (1 / γ) (0 - w)) * 1 = 1 := by
    simp only [mul_one]
    rw [← ofReal_integral_eq_lintegral_ofReal hI
      (ae_of_all _ fun w => euclideanHeatKernel_nonneg (by positivity) _), hint, ENNReal.ofReal_one]
  have hR : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(γ * r ^ 2) / 4)) *
      ((volume (ball (0 : Vec d) (r * Real.sqrt 1)))⁻¹ *
        ∫⁻ _ in ball (0 : Vec d) (r * Real.sqrt 1), 1) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(γ * r ^ 2) / 4)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr' : 0 < r * Real.sqrt 1 := by rw [Real.sqrt_one, mul_one]; exact hr
    rw [setLIntegral_one, ENNReal.inv_mul_cancel (volume_ball_ne_zero_l819 0 hr')
      (volume_ball_ne_top_l819 0 hr'), mul_one]
  rw [hL, hR] at h
  have hc0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.2 hC).ne'
  calc ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(γ * r ^ 2) / 4))
      ≤ ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(γ * r ^ 2) / 4)) :=
        lintegral_mono_set (Ioi_subset_Ioi zero_le_one)
    _ = (ENNReal.ofReal C)⁻¹ * (ENNReal.ofReal C * ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(γ * r ^ 2) / 4))) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
    _ = ENNReal.ofReal C⁻¹ := by rw [← h, mul_one, ENNReal.ofReal_inv_of_pos hC]

/-- ROUTE DEVIATION (erratum 8.19-g): **(ii) of the fill**: if `|y - w| ≥ r₀` and
`|w - z| ≤ εr₀`, then `|y - z| ≤ (1 + ε)|y - w|`, and
`Φ(s/α', y - w) ≤ (α'/α)^{d/2} Φ(s/α, y - z)` when `α(1 + ε)² ≤ α'`. -/
theorem heatKernel_le_of_far_fa {α α' s ε r₀ : ℝ} (hα : 0 < α) (hα' : 0 < α') (hs : 0 < s)
    (hε : 0 < ε) (hεα : α * (1 + ε) ^ 2 ≤ α') (y z w : Vec d)
    (hw : r₀ ^ 2 ≤ euclideanSq (y - w)) (hwz : euclideanSq (w - z) ≤ ε ^ 2 * r₀ ^ 2) :
    euclideanHeatKernel (s / α') (y - w) ≤
      (α' / α) ^ ((d : ℝ) / 2) * euclideanHeatKernel (s / α) (y - z) := by
  have key := euclideanSq_sub_le_div_mul_add (α := 1) (β := 1 + ε) one_pos (by linarith) y w z
  rw [div_one, show 1 + ε - 1 = ε by ring] at key
  have hS := euclideanSq_nonneg (y - w)
  have h1 : (1 + ε) / ε * euclideanSq (w - z) ≤ (1 + ε) * ε * euclideanSq (y - w) := by
    calc (1 + ε) / ε * euclideanSq (w - z) ≤ (1 + ε) / ε * (ε ^ 2 * euclideanSq (y - w)) :=
          mul_le_mul_of_nonneg_left (hwz.trans (mul_le_mul_of_nonneg_left hw (sq_nonneg ε)))
            (by positivity)
      _ = (1 + ε) * ε * euclideanSq (y - w) := by field_simp
  have h2 : euclideanSq (y - z) ≤ (1 + ε) ^ 2 * euclideanSq (y - w) := by
    have e : (1 + ε) * euclideanSq (y - w) + (1 + ε) * ε * euclideanSq (y - w) =
        (1 + ε) ^ 2 * euclideanSq (y - w) := by ring
    linarith
  have h3 : α * euclideanSq (y - z) - α' * euclideanSq (y - w) ≤ 4 * s * 0 := by
    have := mul_le_mul_of_nonneg_left h2 hα.le
    have := mul_le_mul_of_nonneg_right hεα hS
    nlinarith
  have := euclideanHeatKernel_div_le_mul hα hα' hs h3
  rwa [Real.exp_zero, mul_one] at this

/-! ## (ii): the region away from `y` -/

section FarRegion

/-- **(ii) on a ball `B_{ε√t/4}(z)`**: for `w ∈ B_{ε√t/4}(z)` outside `N = B_{√t/4}(y)`,
`Φ(s/α', y - w) ≤ C Φ(s/α, y - z)` (`heatKernel_le_of_far_fa`) and
`Φ(t/β, x - w)⁻¹ ≤ C Φ(t/β₂, x - z)⁻¹` ((8.63)); then Hölder `L̲^q ≤ L̲²` and the slice bound
`hslice` on `B_{ε√t/4}(z)` at the time `t` (`green_slice_dy_ball_fg` with `κ = ε`: Lemma 8.2 on
`Q_{ε√t/2}(t, z)` and (E.8) at the centre `z`, the printed energy bound). -/
theorem average_far_region_fa {α α' β β₂ α₃ Cb t s ε : ℝ} (hα : 0 < α) (hα' : 0 < α')
    (hεα : α * (1 + ε) ^ 2 ≤ α') (hβ : 0 < β) (hββ₂ : β < β₂) (hβ₂α₃ : β₂ ≤ α₃) (hCb : 0 ≤ Cb)
    (ht : 0 < t) (hs : 0 < s) (hε : 0 < ε) (hε1 : ε ≤ 1) {q : ℝ} (hq : 0 < q) (hq2 : q ≤ 2)
    {D : Vec d → ℝ} (hD0 : ∀ w, 0 ≤ D w) (hDm : AEMeasurable D volume) (x y : Vec d)
    (hslice : ∀ z, setMeanLpNorm volume (ball z (ε * Real.sqrt t / 4)) 2 D ≤
      ENNReal.ofReal (Cb * t ^ (-(d : ℝ) / 2 - 1 / 2) *
        Real.exp (-(α₃ * euclideanSq (x - z)) / (4 * t))))
    {c : ℝ} (hc : 0 ≤ c) (z : Vec d) :
    (volume (ball z (ε * Real.sqrt t / 4)))⁻¹ * ∫⁻ w in ball z (ε * Real.sqrt t / 4),
        (ball y (Real.sqrt t / 4))ᶜ.indicator (fun w => ENNReal.ofReal
          (c * euclideanHeatKernel (s / α') (y - w) * (Real.sqrt t * D w) /
            euclideanHeatKernel (t / β) (x - w)) ^ q) w ≤
      ENNReal.ofReal (c * (α' / α) ^ ((d : ℝ) / 2) * lemma819StepTwoConst d β β₂ *
        Cb * (4 * Real.pi / β₂) ^ ((d : ℝ) / 2) *
        euclideanHeatKernel (s / α) (y - z)) ^ q := by
  have hβ₂ : 0 < β₂ := hβ.trans hββ₂
  have hst := Real.sqrt_pos.2 ht
  have hρ : 0 < ε * Real.sqrt t / 4 := by positivity
  set K1 := (α' / α) ^ ((d : ℝ) / 2) with hK1
  set K2 := lemma819StepTwoConst d β β₂ with hK2
  have hK10 : 0 ≤ K1 := by positivity
  have hK20 : 0 < K2 := lemma819StepTwoConst_pos hβ hββ₂
  set Φsz := euclideanHeatKernel (s / α) (y - z) with hΦsz
  set Φtz := euclideanHeatKernel (t / β₂) (x - z) with hΦtz
  have hΦsz0 : 0 ≤ Φsz := euclideanHeatKernel_nonneg (div_pos hs hα).le _
  have hΦtz0 : 0 < Φtz := euclideanHeatKernel_pos_far (div_pos ht hβ₂) _
  have hKz0 : 0 ≤ c * K1 * K2 * Real.sqrt t * Φsz / Φtz := by positivity
  have hpt : ∀ w ∈ ball z (ε * Real.sqrt t / 4),
      (ball y (Real.sqrt t / 4))ᶜ.indicator (fun w => ENNReal.ofReal
          (c * euclideanHeatKernel (s / α') (y - w) * (Real.sqrt t * D w) /
            euclideanHeatKernel (t / β) (x - w)) ^ q) w ≤
        ENNReal.ofReal (c * K1 * K2 * Real.sqrt t * Φsz / Φtz) ^ q *
          ENNReal.ofReal (D w) ^ q := by
    intro w hw
    by_cases hwN : w ∈ ball y (Real.sqrt t / 4)
    · rw [Set.indicator_of_notMem (fun h : w ∈ (ball y (Real.sqrt t / 4))ᶜ => h hwN)]
      exact bot_le
    rw [Set.indicator_of_mem (show w ∈ (ball y (Real.sqrt t / 4))ᶜ from hwN)]
    have hwz : euclideanNorm (w - z) < ε * Real.sqrt t / 4 := hw
    have hwy : Real.sqrt t / 4 ≤ euclideanNorm (w - y) := not_lt.1 hwN
    have hw1 : (Real.sqrt t / 4) ^ 2 ≤ euclideanSq (y - w) := by
      rw [euclideanSq_sub_comm_far, ← euclideanNorm_sq_fa]
      exact pow_le_pow_left₀ (by positivity) hwy 2
    have hw2 : euclideanSq (w - z) ≤ ε ^ 2 * (Real.sqrt t / 4) ^ 2 := by
      rw [← euclideanNorm_sq_fa, show ε ^ 2 * (Real.sqrt t / 4) ^ 2 = (ε * Real.sqrt t / 4) ^ 2
        by ring]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hwz.le 2
    have hwt : w ∈ ball z (Real.sqrt t) := show euclideanNorm (w - z) < Real.sqrt t by
      have : ε * Real.sqrt t / 4 ≤ Real.sqrt t := by nlinarith
      linarith
    have hl := heatKernel_le_of_far_fa hα hα' hs hε hεα y z w hw1 hw2
    have hr := heatKernel_div_le_of_mem_ball_right hβ hββ₂ ht x z w hwt
    have hΦtw := euclideanHeatKernel_pos_far (d := d) (div_pos ht hβ) (x - w)
    have hDw := hD0 w
    have h1 : 1 ≤ K2 * euclideanHeatKernel (t / β) (x - w) / Φtz := (one_le_div hΦtz0).2 hr
    have hreal : c * euclideanHeatKernel (s / α') (y - w) * (Real.sqrt t * D w) /
        euclideanHeatKernel (t / β) (x - w) ≤ c * K1 * K2 * Real.sqrt t * Φsz / Φtz * D w := by
      rw [div_le_iff₀ hΦtw]
      calc c * euclideanHeatKernel (s / α') (y - w) * (Real.sqrt t * D w)
          ≤ c * (K1 * Φsz) * (Real.sqrt t * D w) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hc)
              (mul_nonneg (Real.sqrt_nonneg _) hDw)
        _ = (c * K1 * Real.sqrt t * Φsz * D w) * 1 := by ring
        _ ≤ (c * K1 * Real.sqrt t * Φsz * D w) *
            (K2 * euclideanHeatKernel (t / β) (x - w) / Φtz) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = c * K1 * K2 * Real.sqrt t * Φsz / Φtz * D w *
            euclideanHeatKernel (t / β) (x - w) := by ring
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.ofReal_mul hKz0]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hreal) hq.le
  have hDe : AEMeasurable (fun w => ENNReal.ofReal (D w)) volume := hDm.ennreal_ofReal
  have hN : normalizedLqNorm (ball z (ε * Real.sqrt t / 4)) q (fun w => ENNReal.ofReal (D w)) ≤
      ENNReal.ofReal (Cb * t ^ (-(d : ℝ) / 2 - 1 / 2) *
        Real.exp (-(α₃ * euclideanSq (x - z)) / (4 * t))) :=
    (normalizedLqNorm_le_two (volume_ball_ne_zero_l819 z hρ) (volume_ball_ne_top_l819 z hρ)
      hq hq2 hDe).trans ((normalizedLqNorm_two_le_setMeanLpNorm _ hD0).trans (hslice z))
  have hG : Real.sqrt t * (t ^ (-(d : ℝ) / 2 - 1 / 2) *
      Real.exp (-(α₃ * euclideanSq (x - z)) / (4 * t))) ≤
      (4 * Real.pi / β₂) ^ ((d : ℝ) / 2) * Φtz := by
    have e1 : (4 * Real.pi / β₂) ^ ((d : ℝ) / 2) * ((4 * Real.pi / β₂) ^ (-(d : ℝ) / 2) *
        t ^ (-(d : ℝ) / 2) * Real.exp (-(β₂ * euclideanSq (x - z)) / (4 * t))) =
        t ^ (-(d : ℝ) / 2) * Real.exp (-(β₂ * euclideanSq (x - z)) / (4 * t)) := by
      rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add (by positivity),
        show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
    have e2 : Real.sqrt t * (t ^ (-(d : ℝ) / 2 - 1 / 2) *
        Real.exp (-(α₃ * euclideanSq (x - z)) / (4 * t))) =
        t ^ (-(d : ℝ) / 2) * Real.exp (-(α₃ * euclideanSq (x - z)) / (4 * t)) := by
      rw [← mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add ht,
        show 1 / 2 + (-(d : ℝ) / 2 - 1 / 2) = -(d : ℝ) / 2 by ring]
    rw [hΦtz, euclideanHeatKernel_div_eq_rpow_far hβ₂ ht, e1, e2]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg ht.le _)
    have hS := euclideanSq_nonneg (x - z)
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hfin : c * K1 * K2 * Real.sqrt t * Φsz / Φtz *
      (Cb * t ^ (-(d : ℝ) / 2 - 1 / 2) * Real.exp (-(α₃ * euclideanSq (x - z)) / (4 * t))) ≤
      c * K1 * K2 * Cb * (4 * Real.pi / β₂) ^ ((d : ℝ) / 2) * Φsz := by
    have e : c * K1 * K2 * Real.sqrt t * Φsz / Φtz *
        (Cb * t ^ (-(d : ℝ) / 2 - 1 / 2) * Real.exp (-(α₃ * euclideanSq (x - z)) / (4 * t))) =
        (c * K1 * K2 * Cb * Φsz) * ((Real.sqrt t * (t ^ (-(d : ℝ) / 2 - 1 / 2) *
          Real.exp (-(α₃ * euclideanSq (x - z)) / (4 * t)))) / Φtz) := by ring
    rw [e]
    calc (c * K1 * K2 * Cb * Φsz) * ((Real.sqrt t * (t ^ (-(d : ℝ) / 2 - 1 / 2) *
          Real.exp (-(α₃ * euclideanSq (x - z)) / (4 * t)))) / Φtz)
        ≤ (c * K1 * K2 * Cb * Φsz) * (4 * Real.pi / β₂) ^ ((d : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hΦtz0).2 hG) (by positivity)
      _ = _ := by ring
  calc (volume (ball z (ε * Real.sqrt t / 4)))⁻¹ * ∫⁻ w in ball z (ε * Real.sqrt t / 4),
        (ball y (Real.sqrt t / 4))ᶜ.indicator (fun w => ENNReal.ofReal
          (c * euclideanHeatKernel (s / α') (y - w) * (Real.sqrt t * D w) /
            euclideanHeatKernel (t / β) (x - w)) ^ q) w
      ≤ (volume (ball z (ε * Real.sqrt t / 4)))⁻¹ * ∫⁻ w in ball z (ε * Real.sqrt t / 4),
          ENNReal.ofReal (c * K1 * K2 * Real.sqrt t * Φsz / Φtz) ^ q * ENNReal.ofReal (D w) ^ q :=
        mul_le_mul_right (setLIntegral_mono' (measurableSet_ball_fg z _) hpt) _
    _ = ENNReal.ofReal (c * K1 * K2 * Real.sqrt t * Φsz / Φtz) ^ q *
          normalizedLqNorm (ball z (ε * Real.sqrt t / 4)) q
            (fun w => ENNReal.ofReal (D w)) ^ q := by
        rw [normalizedLqNorm_rpow_self _ hq, lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top)]
        ring
    _ ≤ ENNReal.ofReal (c * K1 * K2 * Real.sqrt t * Φsz / Φtz) ^ q *
          ENNReal.ofReal (Cb * t ^ (-(d : ℝ) / 2 - 1 / 2) *
            Real.exp (-(α₃ * euclideanSq (x - z)) / (4 * t))) ^ q :=
        mul_le_mul_right (ENNReal.rpow_le_rpow hN hq.le) _
    _ = ENNReal.ofReal (c * K1 * K2 * Real.sqrt t * Φsz / Φtz *
          (Cb * t ^ (-(d : ℝ) / 2 - 1 / 2) *
            Real.exp (-(α₃ * euclideanSq (x - z)) / (4 * t)))) ^ q := by
        rw [ENNReal.ofReal_mul hKz0, ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    _ ≤ _ := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hfin) hq.le

end FarRegion

/-! ## (iv): the region near `y` in the radial integral -/

section NearRadial

/-- The weight inequality of (iv): if `|x - y|² ≤ (1 + θ)r²t + ct` with `0 < θ ≤ 1/2`, then
`r^{d+1} e^{-qαr²/4} ≤ r^{d+1} e^{-qαθr²/4} e^{qαc/4} e^{-qα(1-2θ)|x-y|²/(4t)}`. -/
theorem radialWeight_le_of_near_fa {q α θ c t r S : ℝ} (hqα : 0 < q * α) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hc : 0 ≤ c) (ht : 0 < t) (hr : 0 ≤ r)
    (hS : S ≤ (1 + θ) * r ^ 2 * t + c * t) :
    r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4) ≤
      r ^ (d + 1) * Real.exp (-(q * α * θ * r ^ 2) / 4) *
        (Real.exp (q * α * c / 4) * Real.exp (-(q * α * (1 - 2 * θ) * S) / (4 * t))) := by
  have k1 : (1 - 2 * θ) * S ≤ ((1 - θ) * r ^ 2 + c) * t := by
    have h12 : 0 ≤ 1 - 2 * θ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hS h12, mul_nonneg (mul_nonneg (sq_nonneg θ)
      (sq_nonneg r)) ht.le, mul_nonneg (mul_nonneg hθ.le hc) ht.le]
  have k2 : (1 - 2 * θ) * S / t ≤ (1 - θ) * r ^ 2 + c := by rw [div_le_iff₀ ht]; linarith
  have e0 : r ^ (d + 1) * Real.exp (-(q * α * θ * r ^ 2) / 4) *
      (Real.exp (q * α * c / 4) * Real.exp (-(q * α * (1 - 2 * θ) * S) / (4 * t))) =
      r ^ (d + 1) * Real.exp (-(q * α * θ * r ^ 2) / 4 + (q * α * c / 4 +
        -(q * α * (1 - 2 * θ) * S) / (4 * t))) := by
    rw [Real.exp_add, Real.exp_add]
    ring
  rw [e0]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (pow_nonneg hr _)
  have e : -(q * α * r ^ 2) / 4 - (-(q * α * θ * r ^ 2) / 4 + (q * α * c / 4 +
      -(q * α * (1 - 2 * θ) * S) / (4 * t))) =
      q * α / 4 * ((1 - 2 * θ) * S / t - ((1 - θ) * r ^ 2 + c)) := by
    field_simp
    ring
  have : q * α / 4 * ((1 - 2 * θ) * S / t - ((1 - θ) * r ^ 2 + c)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  linarith

/-- ROUTE DEVIATION (erratum 8.19-g): **(iv) of the fill**: for `F` vanishing outside
`N = B_{√t/4}(y)` with `∫ F ≤ M`,
`∫_1^∞ r^{d+1} e^{-qαr²/4} ⨍_{B_{r√t}(x)} F dr ≤ C t^{-d/2} e^{-qα(1-2θ)|x-y|²/(4t)} M`:
`B_{r√t}(x)` meets `N` only if `|x - y|² ≤ (1 + θ)r²t + (1 + θ)t/(16θ)`. -/
theorem radial_near_fa (hd : 1 ≤ d) {q α θ : ℝ} (hqα : 0 < q * α) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : Vec d) (t : ℝ), 0 < t → ∀ (F : Vec d → ℝ≥0∞) (M : ℝ), 0 ≤ M →
      (∀ w, w ∉ ball y (Real.sqrt t / 4) → F w = 0) → ∫⁻ w, F w ≤ ENNReal.ofReal M →
      ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) *
          ((volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t), F w) ≤
        ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2) *
          Real.exp (-(q * α * (1 - 2 * θ) * euclideanSq (x - y)) / (4 * t)) * M) := by
  obtain ⟨C₀, hC₀, hrad⟩ := lintegral_radialWeight_le_fa (d := d) hd (mul_pos hqα hθ)
  set ω : ℝ := (volume (ball (0 : Vec d) 1)).toReal with hω
  have hω0 : 0 < ω := ENNReal.toReal_pos (volume_ball_ne_zero_l819 0 one_pos)
    (volume_ball_ne_top_l819 0 one_pos)
  set c : ℝ := (1 + θ) / (16 * θ) with hcdef
  have hc : 0 ≤ c := by positivity
  refine ⟨C₀ * Real.exp (q * α * c / 4) * ω⁻¹, by positivity,
    fun x y t ht F M hM hF hFM => ?_⟩
  have hst := Real.sqrt_pos.2 ht
  set B : ℝ := Real.exp (q * α * c / 4) *
    Real.exp (-(q * α * (1 - 2 * θ) * euclideanSq (x - y)) / (4 * t)) with hB
  have hV : volume (ball x (Real.sqrt t)) = ENNReal.ofReal (t ^ ((d : ℝ) / 2) * ω) := by
    rw [volume_ball_eq_ofReal_pow_mul x hst, hω, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal (volume_ball_ne_top_l819 0 one_pos), Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 3
    ring
  have hVinv : (volume (ball x (Real.sqrt t)))⁻¹ =
      ENNReal.ofReal (t ^ (-(d : ℝ) / 2) * ω⁻¹) := by
    rw [hV, ← ENNReal.ofReal_inv_of_pos (by positivity), mul_inv, ← Real.rpow_neg ht.le]
    congr 3
    ring
  have hpt : ∀ r ∈ Ioi (1 : ℝ),
      ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) *
          ((volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t), F w) ≤
        ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * θ * r ^ 2) / 4)) *
          (ENNReal.ofReal B * ((volume (ball x (Real.sqrt t)))⁻¹ * ENNReal.ofReal M)) := by
    intro r hr
    have hr1 : (1 : ℝ) < r := hr
    by_cases hne : ∃ w ∈ ball x (r * Real.sqrt t), w ∈ ball y (Real.sqrt t / 4)
    · obtain ⟨w, hwx, hwy⟩ := hne
      have hwx' : euclideanNorm (w - x) < r * Real.sqrt t := hwx
      have hwy' : euclideanNorm (w - y) < Real.sqrt t / 4 := hwy
      have h1 : euclideanSq (x - w) ≤ r ^ 2 * t := by
        rw [euclideanSq_sub_comm_far, ← euclideanNorm_sq_fa,
          show r ^ 2 * t = (r * Real.sqrt t) ^ 2 by rw [mul_pow, Real.sq_sqrt ht.le]]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hwx'.le 2
      have h2 : euclideanSq (w - y) ≤ t / 16 := by
        rw [← euclideanNorm_sq_fa,
          show t / 16 = (Real.sqrt t / 4) ^ 2 by rw [div_pow, Real.sq_sqrt ht.le]; norm_num]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hwy'.le 2
      have key := euclideanSq_sub_le_div_mul_add (α := 1) (β := 1 + θ) one_pos (by linarith) x w y
      rw [div_one, show 1 + θ - 1 = θ by ring] at key
      have hS : euclideanSq (x - y) ≤ (1 + θ) * r ^ 2 * t + c * t := by
        have a1 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 + θ)
        have a2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (1 + θ) / θ)
        have e : (1 + θ) / θ * (t / 16) = c * t := by rw [hcdef]; field_simp
        nlinarith
      have hw := radialWeight_le_of_near_fa (d := d) hqα hθ hθ2 hc ht (by linarith) hS
      have hVle : (volume (ball x (r * Real.sqrt t)))⁻¹ ≤ (volume (ball x (Real.sqrt t)))⁻¹ :=
        ENNReal.inv_le_inv.2 (measure_mono fun v (hv : euclideanNorm (v - x) < Real.sqrt t) =>
          show euclideanNorm (v - x) < r * Real.sqrt t by nlinarith)
      have hI : ∫⁻ w in ball x (r * Real.sqrt t), F w ≤ ENNReal.ofReal M :=
        (setLIntegral_le_lintegral _ _).trans hFM
      calc ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) *
            ((volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t), F w)
          ≤ (ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * θ * r ^ 2) / 4)) *
              ENNReal.ofReal B) *
            ((volume (ball x (Real.sqrt t)))⁻¹ * ENNReal.ofReal M) := by
            refine mul_le_mul' ?_ (mul_le_mul' hVle hI)
            rw [← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal hw
        _ = _ := by ring
    · have h0 : ∫⁻ w in ball x (r * Real.sqrt t), F w = 0 := by
        refine (setLIntegral_congr_fun (measurableSet_ball_fg x _) fun w hw => ?_).trans
          (lintegral_zero)
        exact hF w fun hwy => hne ⟨w, hw, hwy⟩
      rw [h0, mul_zero, mul_zero]
      exact bot_le
  calc ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) *
        ((volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t), F w)
      ≤ ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) *
          Real.exp (-(q * α * θ * r ^ 2) / 4)) *
          (ENNReal.ofReal B * ((volume (ball x (Real.sqrt t)))⁻¹ * ENNReal.ofReal M)) :=
        setLIntegral_mono' measurableSet_Ioi hpt
    _ = (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) *
          Real.exp (-(q * α * θ * r ^ 2) / 4))) *
          (ENNReal.ofReal B * ((volume (ball x (Real.sqrt t)))⁻¹ * ENNReal.ofReal M)) :=
        lintegral_mul_const'' _ (measurable_radialWeight_far (d := d) (q * α * θ)).aemeasurable
    _ ≤ ENNReal.ofReal C₀ *
          (ENNReal.ofReal B * ((volume (ball x (Real.sqrt t)))⁻¹ * ENNReal.ofReal M)) :=
        mul_le_mul_left hrad _
    _ = _ := by
        rw [hVinv, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul hC₀.le, hB]
        congr 1
        ring

end NearRadial

/-! ## (iii): the mass near `y` -/

section NearMass

/-- ROUTE DEVIATION (erratum 8.19-g): **(iii) of the fill**: for `s ≥ X(y)²`, `s ≤ t`,
`q ∈ (0, 2]`, with `N = B_{√t/4}(y)` and
`h(w) = c Φ(s/α', y - w) t^{1/2} |∇_y P(t, x, w)| / Φ(t/β, x - w)`,
`∫_N h^q ≤ C s^{-(q-1)d/2} e^{-q(α₃-β₂)|x-y|²/(4t)}`.
On `N`, `Φ(t/β, x - ·)⁻¹ ≤ C Φ(t/β₂, x - y)⁻¹` ((8.63)); `Φ(s/α', y - ·)^q = C s^{-(q-1)d/2}
Φ(s/(qα'), y - ·)`; the layer cake (8.61) at the centre `y`, scale `s`; on each `B_{r√s}(y)`,
`r ≥ 1`, (8.52) at the centre `y` (`theorem_8_15_first_second`) on the radius `min(r√s, √t)`
(in `[X(y), √t]`) and Hölder `L̲^q ≤ L̲²`. -/
theorem lintegral_near_mass_fa_of_grad (d : ℕ) (Λ α' β β₂ α₃ α₁ K CL c q : ℝ) (hd : 2 ≤ d) (hΛ : 1
    ≤ Λ)
    (hα' : 0 < α') (hβ : 0 < β) (hββ₂ : β < β₂) (hβ₂α₃ : β₂ < α₃) (hα₃α₁ : α₃ < α₁)
    (hK : 0 < K) (hCL : 0 < CL) (hc : 0 ≤ c) (hq : 0 < q) (hq2 : q ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP →
      (∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y)) →
      (∀ t x, 0 < t → HasWeakGradient univ (fun y => P t x y) (fun y => DyP t x y)) →
      NashAronsonUpperBound P α₁ K → (∀ x, 1 ≤ X x) → ParabolicLipschitzEstimateAbove a X CL →
      ∀ (x y : Vec d) (t s : ℝ), 0 < t → X y ^ 2 ≤ s → s ≤ t →
        ∫⁻ w, (ball y (Real.sqrt t / 4)).indicator (fun w => ENNReal.ofReal
          (c * euclideanHeatKernel (s / α') (y - w) * (Real.sqrt t * euclideanNorm (DyP t x w)) /
            euclideanHeatKernel (t / β) (x - w)) ^ q) w ≤
        ENNReal.ofReal (C * s ^ (-((q - 1) * d) / 2) *
          Real.exp (-(q * (α₃ - β₂) * euclideanSq (x - y)) / (4 * t))) := by
  have hβ₂ : 0 < β₂ := hβ.trans hββ₂
  have hα₃ : 0 < α₃ := hβ₂.trans hβ₂α₃
  have hqα' : 0 < q * α' := mul_pos hq hα'
  obtain ⟨C52, hC52, h52⟩ := theorem_8_15_first_second_of_grad d Λ α₃ α₁ K CL hd hΛ hα₃ hα₃α₁ hK hCL
  obtain ⟨_Cl, Cl', _hCl, hCl', hlc⟩ := heatKernel_layerCake d (q * α') (by omega) hqα'
  obtain ⟨C₀, hC₀, hrad⟩ := lintegral_radialWeight_le_fa (d := d) (by omega) hqα'
  set K2 := lemma819StepTwoConst d β β₂ with hK2
  have hK20 : 0 < K2 := lemma819StepTwoConst_pos hβ hββ₂
  set Q := (4 * Real.pi / β₂) ^ ((d : ℝ) / 2) with hQ
  have hQ0 : 0 < Q := by positivity
  refine ⟨(c * K2 * C52 * Q) ^ q * q ^ (-(d : ℝ) / 2) *
      (4 * Real.pi / α') ^ (-((q - 1) * d) / 2) * Cl' * C₀ + 1, by positivity,
    fun a P DxP DyP X hP hDx hDy hNA hX1 hXL x y t s ht hs hst => ?_⟩
  have hX0 : 0 < X y := lt_of_lt_of_le one_pos (hX1 y)
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hsqt := Real.sqrt_pos.2 ht
  have hXs : X y ≤ Real.sqrt s := by
    have := Real.sqrt_le_sqrt hs
    rwa [Real.sqrt_sq hX0.le] at this
  have hsts : Real.sqrt s ≤ Real.sqrt t := Real.sqrt_le_sqrt hst
  set D : Vec d → ℝ := fun w => euclideanNorm (DyP t x w) with hD
  have hDm : AEMeasurable D volume :=
    continuous_euclideanNorm_fg.measurable.comp_aemeasurable
      (aemeasurable_greenDyP_of_grad hDy x ht)
  set G : ℝ := C52 * t ^ (-(d : ℝ) / 2 - 1 / 2) *
    Real.exp (-(α₃ * euclideanSq (x - y)) / (4 * t)) with hG
  have hG0 : 0 ≤ G := by positivity
  -- (8.52) at the centre `y`
  have hslice : ∀ ρ : ℝ, X y ≤ ρ → ρ ≤ Real.sqrt t →
      (volume (ball y ρ))⁻¹ * ∫⁻ w in ball y ρ, ENNReal.ofReal (D w) ^ q ≤
        ENNReal.ofReal G ^ q := by
    intro ρ hρ1 hρ2
    have hρ : 0 < ρ := hX0.trans_le hρ1
    have h := ((h52 a P DxP DyP X hP hDx hDy hNA hX1 hXL).2 x y t ht (hXs.trans hsts) ρ hρ1
      hρ2).2
    rw [← normalizedLqNorm_rpow_self _ hq]
    exact ENNReal.rpow_le_rpow ((normalizedLqNorm_le_two (volume_ball_ne_zero_l819 y hρ)
      (volume_ball_ne_top_l819 y hρ) hq hq2 hDm.ennreal_ofReal).trans
      ((normalizedLqNorm_two_le_setMeanLpNorm _ fun _ => Real.sqrt_nonneg _).trans h)) hq.le
  set f : Vec d → ℝ≥0∞ := (ball y (Real.sqrt t / 4)).indicator
    (fun w => ENNReal.ofReal (D w) ^ q) with hf
  have hfm : AEMeasurable f volume :=
    (hDm.ennreal_ofReal.pow_const q).indicator (measurableSet_ball_fg y _)
  have hNsub : ball y (Real.sqrt t / 4) ⊆ ball y (Real.sqrt t) :=
    fun w (hw : euclideanNorm (w - y) < Real.sqrt t / 4) =>
      show euclideanNorm (w - y) < Real.sqrt t by linarith
  have havg : ∀ r ∈ Ioi (1 : ℝ),
      (volume (ball y (r * Real.sqrt s)))⁻¹ * ∫⁻ w in ball y (r * Real.sqrt s), f w ≤
        ENNReal.ofReal G ^ q := by
    intro r hr
    have hr1 : (1 : ℝ) < r := hr
    by_cases hrt : r * Real.sqrt s ≤ Real.sqrt t
    · refine (mul_le_mul_right (lintegral_mono fun w => Set.indicator_le_self _ _ w) _).trans ?_
      exact hslice _ (hXs.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hr1.le)) hrt
    · have hlt : Real.sqrt t < r * Real.sqrt s := lt_of_not_ge hrt
      have hV : (volume (ball y (r * Real.sqrt s)))⁻¹ ≤ (volume (ball y (Real.sqrt t)))⁻¹ :=
        ENNReal.inv_le_inv.2 (measure_mono fun v (hv : euclideanNorm (v - y) < Real.sqrt t) =>
          show euclideanNorm (v - y) < r * Real.sqrt s by linarith)
      have hI : ∫⁻ w in ball y (r * Real.sqrt s), f w ≤
          ∫⁻ w in ball y (Real.sqrt t), ENNReal.ofReal (D w) ^ q := by
        calc ∫⁻ w in ball y (r * Real.sqrt s), f w ≤ ∫⁻ w, f w := setLIntegral_le_lintegral _ _
          _ = ∫⁻ w in ball y (Real.sqrt t / 4), ENNReal.ofReal (D w) ^ q :=
            lintegral_indicator (measurableSet_ball_fg y _) _
          _ ≤ _ := lintegral_mono_set hNsub
      exact (mul_le_mul' hV hI).trans (hslice _ (hXs.trans hsts) le_rfl)
  -- the layer cake at the centre `y`
  set f' := hfm.mk f with hf'
  have hf'm : Measurable f' := hfm.measurable_mk
  have hff' : f =ᵐ[volume] f' := hfm.ae_eq_mk
  have hL : ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (s / (q * α')) (y - w)) * f w ≤
      ENNReal.ofReal Cl' * (ENNReal.ofReal C₀ * ENNReal.ofReal G ^ q) := by
    have h1 := (hlc s hs0 f' hf'm y).2
    have e1 : ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (s / (q * α')) (y - w)) * f w =
        ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (s / (q * α')) (y - w)) * f' w :=
      lintegral_congr_ae (by filter_upwards [hff'] with w hw; rw [hw])
    have e2 : ∀ r : ℝ, ∫⁻ w in ball y (r * Real.sqrt s), f' w =
        ∫⁻ w in ball y (r * Real.sqrt s), f w := fun r =>
      lintegral_congr_ae (ae_restrict_of_ae (by filter_upwards [hff'] with w hw; rw [hw]))
    rw [e1]
    refine h1.trans (mul_le_mul_right ?_ _)
    calc ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α' * r ^ 2) / 4)) *
          ((volume (ball y (r * Real.sqrt s)))⁻¹ * ∫⁻ w in ball y (r * Real.sqrt s), f' w)
        ≤ ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) *
            Real.exp (-(q * α' * r ^ 2) / 4)) * ENNReal.ofReal G ^ q :=
          setLIntegral_mono' measurableSet_Ioi fun r hr => by
            rw [e2]
            exact mul_le_mul_right (havg r hr) _
      _ = (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) *
            Real.exp (-(q * α' * r ^ 2) / 4))) * ENNReal.ofReal G ^ q :=
          lintegral_mul_const'' _ (measurable_radialWeight_far (d := d) (q * α')).aemeasurable
      _ ≤ _ := mul_le_mul_left hrad _
  -- the pointwise bound on `N`
  set Φtxy := euclideanHeatKernel (t / β₂) (x - y) with hΦtxy
  have hΦtxy0 : 0 < Φtxy := euclideanHeatKernel_pos_far (div_pos ht hβ₂) _
  set k : ℝ := c * K2 * Real.sqrt t / Φtxy with hk
  have hk0 : 0 ≤ k := by positivity
  set A1 : ℝ := k ^ q * q ^ (-(d : ℝ) / 2) * (4 * Real.pi * (s / α')) ^ (-((q - 1) * d) / 2)
    with hA1
  have hA10 : 0 ≤ A1 := by positivity
  have hpt : ∀ w, (ball y (Real.sqrt t / 4)).indicator (fun w => ENNReal.ofReal
        (c * euclideanHeatKernel (s / α') (y - w) * (Real.sqrt t * D w) /
          euclideanHeatKernel (t / β) (x - w)) ^ q) w ≤
      ENNReal.ofReal A1 * (ENNReal.ofReal (euclideanHeatKernel (s / (q * α')) (y - w)) * f w) := by
    intro w
    by_cases hwN : w ∈ ball y (Real.sqrt t / 4)
    · rw [Set.indicator_of_mem hwN, hf, Set.indicator_of_mem hwN]
      have hwt : w ∈ ball y (Real.sqrt t) := hNsub hwN
      have hr := heatKernel_div_le_of_mem_ball_right hβ hββ₂ ht x y w hwt
      have hΦtw := euclideanHeatKernel_pos_far (d := d) (div_pos ht hβ) (x - w)
      have hΦ' := euclideanHeatKernel_nonneg (d := d) (div_pos hs0 hα').le (y - w)
      have hDw : 0 ≤ D w := Real.sqrt_nonneg _
      have h1 : 1 ≤ K2 * euclideanHeatKernel (t / β) (x - w) / Φtxy := (one_le_div hΦtxy0).2 hr
      have hreal : c * euclideanHeatKernel (s / α') (y - w) * (Real.sqrt t * D w) /
          euclideanHeatKernel (t / β) (x - w) ≤
          k * euclideanHeatKernel (s / α') (y - w) * D w := by
        rw [div_le_iff₀ hΦtw]
        calc c * euclideanHeatKernel (s / α') (y - w) * (Real.sqrt t * D w)
            = (c * Real.sqrt t * euclideanHeatKernel (s / α') (y - w) * D w) * 1 := by ring
          _ ≤ (c * Real.sqrt t * euclideanHeatKernel (s / α') (y - w) * D w) *
              (K2 * euclideanHeatKernel (t / β) (x - w) / Φtxy) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = k * euclideanHeatKernel (s / α') (y - w) * D w *
              euclideanHeatKernel (t / β) (x - w) := by rw [hk]; ring
      have h0 : 0 ≤ c * euclideanHeatKernel (s / α') (y - w) * (Real.sqrt t * D w) /
          euclideanHeatKernel (t / β) (x - w) := by positivity
      rw [ENNReal.ofReal_rpow_of_nonneg h0 hq.le, ENNReal.ofReal_rpow_of_nonneg hDw hq.le,
        ← ENNReal.ofReal_mul (euclideanHeatKernel_nonneg (by positivity) _),
        ← ENNReal.ofReal_mul hA10]
      refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow h0 hreal hq.le).trans (le_of_eq ?_))
      rw [Real.mul_rpow (mul_nonneg hk0 hΦ') hDw, Real.mul_rpow hk0 hΦ',
        euclideanHeatKernel_rpow_far hs0 hα' hq, hA1]
      ring
    · rw [Set.indicator_of_notMem hwN]
      exact bot_le
  -- the constants
  have hΦexp : Φtxy = (4 * Real.pi / β₂) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) *
      Real.exp (-(β₂ * euclideanSq (x - y)) / (4 * t)) := by
    rw [hΦtxy, euclideanHeatKernel_div_eq_rpow_far hβ₂ ht]
  have ht' : Real.sqrt t * t ^ (-(d : ℝ) / 2 - 1 / 2) = t ^ (-(d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht]
    congr 1
    ring
  have hQP : Q * (4 * Real.pi / β₂) ^ (-(d : ℝ) / 2) = 1 := by
    rw [hQ, ← Real.rpow_add (by positivity), show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring,
      Real.rpow_zero]
  have hE3 : Real.exp (-(α₃ * euclideanSq (x - y)) / (4 * t)) =
      Real.exp (-((α₃ - β₂) * euclideanSq (x - y)) / (4 * t)) *
        Real.exp (-(β₂ * euclideanSq (x - y)) / (4 * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hkG : k * G = c * K2 * C52 * Q *
      Real.exp (-((α₃ - β₂) * euclideanSq (x - y)) / (4 * t)) := by
    have hden : (4 * Real.pi / β₂) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) *
        Real.exp (-(β₂ * euclideanSq (x - y)) / (4 * t)) ≠ 0 := by positivity
    rw [hk, hG, hE3, hΦexp, div_mul_eq_mul_div, div_eq_iff hden]
    linear_combination (c * K2 * C52 * Real.exp (-((α₃ - β₂) * euclideanSq (x - y)) / (4 * t)) *
        Real.exp (-(β₂ * euclideanSq (x - y)) / (4 * t))) * ht' -
      (c * K2 * C52 * Real.exp (-((α₃ - β₂) * euclideanSq (x - y)) / (4 * t)) *
        Real.exp (-(β₂ * euclideanSq (x - y)) / (4 * t)) * t ^ (-(d : ℝ) / 2)) * hQP
  have hfinal : A1 * (Cl' * (C₀ * G ^ q)) =
      (c * K2 * C52 * Q) ^ q * q ^ (-(d : ℝ) / 2) * (4 * Real.pi / α') ^ (-((q - 1) * d) / 2) *
        Cl' * C₀ * s ^ (-((q - 1) * d) / 2) *
        Real.exp (-(q * (α₃ - β₂) * euclideanSq (x - y)) / (4 * t)) := by
    have e1 : k ^ q * G ^ q = (c * K2 * C52 * Q) ^ q *
        Real.exp (-(q * (α₃ - β₂) * euclideanSq (x - y)) / (4 * t)) := by
      rw [← Real.mul_rpow hk0 hG0, hkG, Real.mul_rpow (by positivity) (Real.exp_pos _).le,
        ← Real.exp_mul]
      congr 2
      ring
    have e2 : (4 * Real.pi * (s / α')) ^ (-((q - 1) * d) / 2) =
        (4 * Real.pi / α') ^ (-((q - 1) * d) / 2) * s ^ (-((q - 1) * d) / 2) := by
      rw [show 4 * Real.pi * (s / α') = (4 * Real.pi / α') * s by ring,
        Real.mul_rpow (by positivity) hs0.le]
    calc A1 * (Cl' * (C₀ * G ^ q))
        = (k ^ q * G ^ q) * q ^ (-(d : ℝ) / 2) *
            (4 * Real.pi * (s / α')) ^ (-((q - 1) * d) / 2) * Cl' * C₀ := by rw [hA1]; ring
      _ = _ := by rw [e1, e2]; ring
  calc ∫⁻ w, (ball y (Real.sqrt t / 4)).indicator (fun w => ENNReal.ofReal
        (c * euclideanHeatKernel (s / α') (y - w) * (Real.sqrt t * D w) /
          euclideanHeatKernel (t / β) (x - w)) ^ q) w
      ≤ ∫⁻ w, ENNReal.ofReal A1 *
          (ENNReal.ofReal (euclideanHeatKernel (s / (q * α')) (y - w)) * f w) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal A1 *
          ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (s / (q * α')) (y - w)) * f w :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal A1 * (ENNReal.ofReal Cl' * (ENNReal.ofReal C₀ * ENNReal.ofReal G ^ q)) :=
        mul_le_mul_right hL _
    _ = ENNReal.ofReal (A1 * (Cl' * (C₀ * G ^ q))) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hG0 hq.le, ← ENNReal.ofReal_mul hC₀.le,
          ← ENNReal.ofReal_mul hCl'.le, ← ENNReal.ofReal_mul hA10]
    _ ≤ _ := by
        rw [hfinal]
        refine ENNReal.ofReal_le_ofReal ?_
        have : 0 ≤ s ^ (-((q - 1) * d) / 2) *
            Real.exp (-(q * (α₃ - β₂) * euclideanSq (x - y)) / (4 * t)) := by positivity
        nlinarith

/-- `lintegral_near_mass_fa_of_grad` under `IsParabolicGreenRegular` (its first two clauses). -/
theorem lintegral_near_mass_fa (d : ℕ) (Λ α' β β₂ α₃ α₁ K CL c q : ℝ) (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    (hα' : 0 < α') (hβ : 0 < β) (hββ₂ : β < β₂) (hβ₂α₃ : β₂ < α₃) (hα₃α₁ : α₃ < α₁)
    (hK : 0 < K) (hCL : 0 < CL) (hc : 0 ≤ c) (hq : 0 < q) (hq2 : q ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenRegular a P DxP DyP DDP →
      NashAronsonUpperBound P α₁ K → (∀ x, 1 ≤ X x) → ParabolicLipschitzEstimateAbove a X CL →
      ∀ (x y : Vec d) (t s : ℝ), 0 < t → X y ^ 2 ≤ s → s ≤ t →
        ∫⁻ w, (ball y (Real.sqrt t / 4)).indicator (fun w => ENNReal.ofReal
          (c * euclideanHeatKernel (s / α') (y - w) * (Real.sqrt t * euclideanNorm (DyP t x w)) /
            euclideanHeatKernel (t / β) (x - w)) ^ q) w ≤
        ENNReal.ofReal (C * s ^ (-((q - 1) * d) / 2) *
          Real.exp (-(q * (α₃ - β₂) * euclideanSq (x - y)) / (4 * t))) := by
  obtain ⟨C, hC, h⟩ := lintegral_near_mass_fa_of_grad d Λ α' β β₂ α₃ α₁ K CL c q hd hΛ hα' hβ hββ₂
    hβ₂α₃ hα₃α₁ hK hCL hc hq hq2
  exact ⟨C, hC, fun a P DxP DyP _ X hP hR => h a P DxP DyP X hP hR.1 hR.2.1⟩

end NearMass

end QSH
