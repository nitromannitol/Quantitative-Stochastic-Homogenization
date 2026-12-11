import QuantitativeStochasticHomogenization.Ch08.Sec05.GreenEllipticBridgeTwo
import QuantitativeStochasticHomogenization.Ch04.Sec04.MultiscalePoincareWeight
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyBounds

/-!
# Section 8.5: the weak gradient of `G = ellipticGreenOf P` in `d = 2`

For `d = 2`, (8.50) defines `G(x, y)` as the limit as `T → ∞` of
`∫_0^T (P(t, x, y) - c(t, y)) dt`, `c(t, y) = ∫ P(t, z, y) Φ(1, -z) dz` (`greenRenorm`). Here:

* `P(t, x, y) - c(t, y) = ∫ (P(t, x, y) - P(t, z, y)) Φ(1, -z) dz`, and Nash's Hölder estimate
  (`NashHolderOscillation`) with the radius `|z - x| + 1` gives
  `|P(t, x, y) - c(t, y)| ≲ e^{|x|} t^{-γ'-d/2}`, `γ' = min(γ, 1/2)`; for `t ≤ 1` the bound (8.47)
  and `|c| ≤ (4π)^{-d/2}` give a constant on `|x - y| ≥ δ`. So the time integral converges
  absolutely, uniformly on the annuli around the pole, and `G(x, y) = ∫_0^∞ (P - c) dt`
  (`ellipticGreenOf_eq_integral_two`).
* The weak gradient of `G(·, y)` on `ℝ^d \ {y}` is `DG(·, y) = ∫_0^∞ ∇ₓP dt`
  (`hasWeakGradient_ellipticGreenOf_two`: Fubini dominated by the envelope of `P - c`,
  `∫ c(t, y) ∂_iφ = 0`, and the weak gradient of every slice `P(t, ·, y)`), and the `DG` clause of
  Theorem 8.16 for `d = 2` (`greenGradOf_theorem_8_16_clause_two`), with the oscillation on
  cylinders `NashHolderOscillationPar` as a named hypothesis.

Filled gap (ruling lc-coord 10 Dec 2026 09:24Z, option (1)): the print does not form
`DG = ∫_0^∞ ∇ₓP dt` for `d = 2` (AKM.txt 20217-20275 works with the oscillation of `G`); the step
"G is a solution with gradient DG" in `d = 2` is proved here.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace QSH

variable {d : ℕ}

/-- The renormalization of (8.50): `c(t, y) = ∫ P(t, z, y) Φ(1, 0 - z) dz`. -/
noncomputable def greenRenorm (P : ℝ → Vec d → Vec d → ℝ) (t : ℝ) (y : Vec d) : ℝ :=
  ∫ z, P t z y * euclideanHeatKernel 1 (0 - z)

theorem ellipticGreenOf_of_not_two_lt (hd : ¬ 2 < d) (P : ℝ → Vec d → Vec d → ℝ)
    (x y : Vec d) :
    ellipticGreenOf P x y = limUnder atTop
      (fun T : ℝ => ∫ t in (0 : ℝ)..T, (P t x y - greenRenorm P t y)) := by
  simp only [ellipticGreenOf, hd, ↓reduceIte, greenRenorm]

theorem euclideanHeatKernel_one_le (w : Vec d) :
    euclideanHeatKernel 1 w ≤ (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) := by
  unfold euclideanHeatKernel
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  have := euclideanSq_nonneg w
  rw [neg_div]
  exact neg_nonpos.2 (by positivity)

theorem euclideanHeatKernel_zero_sub (s : ℝ) (z : Vec d) :
    euclideanHeatKernel s (0 - z) = euclideanHeatKernel s z := by
  simp [euclideanHeatKernel, euclideanSq, dot]

private theorem euclideanNorm_neg_two (x : Vec d) : euclideanNorm (-x) = euclideanNorm x := by
  simp [euclideanNorm, euclideanSq, dot]

private theorem euclideanNorm_sub_le_add_two (z x : Vec d) :
    euclideanNorm (z - x) ≤ euclideanNorm z + euclideanNorm x := by
  have h := euclideanNorm_add_le z (-x)
  rwa [← sub_eq_add_neg, euclideanNorm_neg_two] at h

/-- `t^e e^{-c/t} ≤ n!/cⁿ` for `0 < t ≤ 1` and `e ≥ -n`. -/
theorem rpow_mul_exp_neg_div_le {c t e : ℝ} (hc : 0 < c) (ht : 0 < t) (ht1 : t ≤ 1) (n : ℕ)
    (he : -(n : ℝ) ≤ e) : t ^ e * Real.exp (-c / t) ≤ n.factorial / c ^ n := by
  have h1 := Real.pow_div_factorial_le_exp (c / t) (by positivity) n
  have hexp : Real.exp (-c / t) ≤ n.factorial * t ^ n / c ^ n := by
    rw [neg_div, Real.exp_neg]
    calc (Real.exp (c / t))⁻¹ ≤ ((c / t) ^ n / n.factorial)⁻¹ :=
          inv_anti₀ (by positivity) h1
      _ = n.factorial * t ^ n / c ^ n := by
          rw [inv_div, div_pow, div_div_eq_mul_div]
  have hpow : t ^ e * t ^ n ≤ 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ht]
    exact Real.rpow_le_one ht.le ht1 (by linarith)
  calc t ^ e * Real.exp (-c / t) ≤ t ^ e * (n.factorial * t ^ n / c ^ n) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = n.factorial / c ^ n * (t ^ e * t ^ n) := by ring
    _ ≤ n.factorial / c ^ n * 1 := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = n.factorial / c ^ n := mul_one _

section Green

variable {Λ : ℝ} {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
  {DxP DyP : ℝ → Vec d → Vec d → Vec d} {DDP : ℝ → Vec d → Vec d → Mat d}

/-! ## The renormalization `c(t, y)` -/

/-- (E.4): `P(t, ·, y)` is integrable with integral `1`. -/
theorem integral_green_slice_eq_one (hP : IsParabolicGreenFunction a P DxP DyP) {t : ℝ}
    (ht : 0 < t) (y : Vec d) : Integrable (fun z => P t z y) ∧ ∫ z, P t z y = 1 := by
  have hm := (continuous_green_slice hP ht y).aestronglyMeasurable (μ := volume)
  have hl : ∫⁻ z, ENNReal.ofReal (P t z y) = 1 := by
    rw [← hP.mass_fst t ht y]
    exact lintegral_congr fun z => by rw [abs_of_nonneg (hP.nonneg t ht z y)]
  have hint : Integrable (fun z => P t z y) := by
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => hP.nonneg t ht z y), hl]
    exact ENNReal.one_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => hP.nonneg t ht z y) hm, hl,
    ENNReal.toReal_one]

private theorem norm_green_mul_heat_le (hP : IsParabolicGreenFunction a P DxP DyP) {t : ℝ}
    (ht : 0 < t) (y z : Vec d) :
    ‖P t z y * euclideanHeatKernel 1 (0 - z)‖ ≤ P t z y * (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP.nonneg t ht z y),
    abs_of_nonneg (euclideanHeatKernel_nonneg zero_le_one _)]
  exact mul_le_mul_of_nonneg_left (euclideanHeatKernel_one_le _) (hP.nonneg t ht z y)

theorem integrable_green_mul_heat (hP : IsParabolicGreenFunction a P DxP DyP) {t : ℝ}
    (ht : 0 < t) (y : Vec d) :
    Integrable (fun z => P t z y * euclideanHeatKernel 1 (0 - z)) :=
  ((integral_green_slice_eq_one hP ht y).1.mul_const _).mono'
    ((continuous_green_slice hP ht y).mul ((continuous_euclideanHeatKernel 1).comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable
    (ae_of_all _ fun z => norm_green_mul_heat_le hP ht y z)

/-- `|c(t, y)| ≤ (4π)^{-d/2}`. -/
theorem abs_greenRenorm_le (hP : IsParabolicGreenFunction a P DxP DyP) {t : ℝ} (ht : 0 < t)
    (y : Vec d) : |greenRenorm P t y| ≤ (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) := by
  obtain ⟨h1, h2⟩ := integral_green_slice_eq_one hP ht y
  rw [greenRenorm, ← Real.norm_eq_abs]
  calc ‖∫ z, P t z y * euclideanHeatKernel 1 (0 - z)‖
      ≤ ∫ z, P t z y * (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) :=
        norm_integral_le_of_norm_le (h1.mul_const _)
          (ae_of_all _ fun z => norm_green_mul_heat_le hP ht y z)
    _ = _ := by rw [integral_mul_const, h2, one_mul]

/-- `P(t, x, y) - c(t, y) = ∫ (P(t, x, y) - P(t, z, y)) Φ(1, -z) dz`, since `∫ Φ(1, ·) = 1`. -/
theorem green_sub_greenRenorm_eq (hP : IsParabolicGreenFunction a P DxP DyP) {t : ℝ}
    (ht : 0 < t) (x y : Vec d) :
    P t x y - greenRenorm P t y = ∫ z, (P t x y - P t z y) * euclideanHeatKernel 1 (0 - z) := by
  have hΦ : Integrable (fun z : Vec d => euclideanHeatKernel 1 (0 - z)) := by
    simp only [euclideanHeatKernel_zero_sub]
    exact integrable_euclideanHeatKernel one_pos
  have hΦ1 : ∫ z : Vec d, euclideanHeatKernel 1 (0 - z) = 1 := by
    simp only [euclideanHeatKernel_zero_sub]
    exact integral_euclideanHeatKernel one_pos
  simp_rw [sub_mul]
  rw [integral_sub (hΦ.const_mul _) (integrable_green_mul_heat hP ht y), integral_const_mul, hΦ1,
    mul_one, greenRenorm]

theorem aestronglyMeasurable_greenRenorm (hP : IsParabolicGreenFunction a P DxP DyP)
    (y : Vec d) :
    AEStronglyMeasurable (fun t => greenRenorm P t y) (volume.restrict (Ioi (0 : ℝ))) := by
  have e := Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Vec d)))
    (Ioi 0) univ
  rw [Measure.restrict_univ, ← Measure.volume_eq_prod] at e
  have hc : ContinuousOn (fun p : ℝ × Vec d => P p.1 p.2 y * euclideanHeatKernel 1 (0 - p.2))
      (Ioi 0 ×ˢ univ) :=
    (hP.continuousOn.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
      fun p hp => ⟨hp.1, mem_univ _⟩).mul ((continuous_euclideanHeatKernel 1).comp
        (continuous_const.sub continuous_snd)).continuousOn
  have h : AEStronglyMeasurable (fun p : ℝ × Vec d => P p.1 p.2 y * euclideanHeatKernel 1 (0 - p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [e]
    exact hc.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
  exact h.integral_prod_right'

/-! ## The bounds on `P - c` -/

/-- **Nash's Hölder estimate at the radius `|z - x| + 1`**, with the bound (8.47) when
`(|z - x| + 1)² > t`: `|P(t, x, y) - P(t, z, y)| ≤ (K_H + 2K) e^{|z-x|+1} t^{-γ'} t^{-d/2}`,
`γ' = min(γ, 1/2)`. -/
theorem abs_green_sub_le_exp {α K γ KH : ℝ} (hNA : NashAronsonUpperBound P α K) (hK : 0 ≤ K)
    (hα : 0 ≤ α) (hH : NashHolderOscillation P γ KH) (hKH : 0 ≤ KH) (hγ : 0 ≤ γ) {t : ℝ}
    (ht : 0 < t) (x z y : Vec d) :
    |P t x y - P t z y| ≤ (KH + 2 * K) * Real.exp (euclideanNorm (z - x) + 1) *
      (t ^ (-min γ (1 / 2)) * t ^ (-(d : ℝ) / 2)) := by
  set r := euclideanNorm (z - x) + 1 with hr
  have hr1 : 1 ≤ r := by have := euclideanNorm_nonneg (z - x); linarith
  have hr0 : 0 < r := by linarith
  set γ' := min γ (1 / 2) with hγ'
  have hγ'0 : 0 ≤ γ' := le_min hγ (by norm_num)
  have hq0 : 0 < r ^ 2 / t := by positivity
  have htd : 0 ≤ t ^ (-(d : ℝ) / 2) := by positivity
  have hsup : ∀ w, |P t w y| ≤ K * t ^ (-(d : ℝ) / 2) := fun w => by
    refine (hNA t w y ht).trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_))
    have := euclideanSq_nonneg (w - y)
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
  have hq' : 0 ≤ (r ^ 2 / t) ^ γ' := by positivity
  have hmain : |P t x y - P t z y| ≤ (KH + 2 * K) * ((r ^ 2 / t) ^ γ' * t ^ (-(d : ℝ) / 2)) := by
    rcases le_or_gt (r ^ 2) t with h | h
    · have hq1 : r ^ 2 / t ≤ 1 := (div_le_one ht).2 h
      have hx : x ∈ ball x r := by
        show euclideanNorm (x - x) < r
        simpa [euclideanNorm, euclideanSq, dot] using hr0
      have hz : z ∈ ball x r := by
        show euclideanNorm (z - x) < r
        linarith
      have h1 := hH t r x y hr0 h x hx z hz
      have h2 : (r ^ 2 / t) ^ γ ≤ (r ^ 2 / t) ^ γ' :=
        Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (min_le_left _ _)
      calc |P t x y - P t z y| ≤ KH * (r ^ 2 / t) ^ γ * t ^ (-(d : ℝ) / 2) := h1
        _ ≤ KH * (r ^ 2 / t) ^ γ' * t ^ (-(d : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hKH) htd
        _ ≤ _ := by nlinarith [mul_nonneg hq' htd]
    · have hq1 : 1 ≤ r ^ 2 / t := (one_le_div ht).2 h.le
      have h1 : 1 ≤ (r ^ 2 / t) ^ γ' := Real.one_le_rpow hq1 hγ'0
      calc |P t x y - P t z y| ≤ |P t x y| + |P t z y| := abs_sub _ _
        _ ≤ 2 * K * t ^ (-(d : ℝ) / 2) := by linarith [hsup x, hsup z]
        _ ≤ 2 * K * ((r ^ 2 / t) ^ γ' * t ^ (-(d : ℝ) / 2)) := by
            nlinarith [mul_nonneg hK htd]
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hKH hq') htd]
  have hpow : (r ^ 2 / t) ^ γ' ≤ Real.exp r * t ^ (-γ') := by
    rw [Real.div_rpow (by positivity) ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have e : (r ^ 2) ^ γ' = r ^ (2 * γ') := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le]
      norm_num
    rw [e]
    calc r ^ (2 * γ') ≤ r ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hr1 (by linarith [min_le_right γ (1 / 2 : ℝ)])
      _ = r := Real.rpow_one r
      _ ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
  calc |P t x y - P t z y| ≤ (KH + 2 * K) * ((r ^ 2 / t) ^ γ' * t ^ (-(d : ℝ) / 2)) := hmain
    _ ≤ (KH + 2 * K) * ((Real.exp r * t ^ (-γ')) * t ^ (-(d : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow htd) (by linarith)
    _ = _ := by ring

/-- `|P(t, x, y) - c(t, y)| ≤ (K_H + 2K) e^{|x|+1} 2^{d/2} e² t^{-γ'} t^{-d/2}`. -/
theorem abs_green_sub_greenRenorm_le {α K γ KH : ℝ} (hP : IsParabolicGreenFunction a P DxP DyP)
    (hNA : NashAronsonUpperBound P α K) (hK : 0 ≤ K) (hα : 0 ≤ α)
    (hH : NashHolderOscillation P γ KH) (hKH : 0 ≤ KH) (hγ : 0 ≤ γ) {t : ℝ} (ht : 0 < t)
    (x y : Vec d) :
    |P t x y - greenRenorm P t y| ≤ (KH + 2 * K) * Real.exp (euclideanNorm x + 1) *
      (t ^ (-min γ (1 / 2)) * t ^ (-(d : ℝ) / 2)) *
        (2 ^ ((d : ℝ) / 2) * Real.exp (2 * 1 / 1 ^ 2)) := by
  rw [green_sub_greenRenorm_eq hP ht x y, ← Real.norm_eq_abs]
  set T := t ^ (-min γ (1 / 2)) * t ^ (-(d : ℝ) / 2) with hT
  have hT0 : 0 ≤ T := by positivity
  have hc0 : 0 ≤ KH + 2 * K := by linarith
  set A := (KH + 2 * K) * Real.exp (euclideanNorm x + 1) * T with hA
  have hA0 : 0 ≤ A := by positivity
  have hg : Integrable (fun z : Vec d => A * (euclideanHeatKernel 1 z *
      Real.exp (euclideanNorm z / 1))) :=
    (integrable_euclideanHeatKernel_mul_exp one_pos one_pos).const_mul A
  calc ‖∫ z, (P t x y - P t z y) * euclideanHeatKernel 1 (0 - z)‖
      ≤ ∫ z, A * (euclideanHeatKernel 1 z * Real.exp (euclideanNorm z / 1)) := by
        refine norm_integral_le_of_norm_le hg (ae_of_all _ fun z => ?_)
        have hΦ0 := euclideanHeatKernel_nonneg (d := d) zero_le_one z
        rw [Real.norm_eq_abs, abs_mul, euclideanHeatKernel_zero_sub,
          abs_of_nonneg hΦ0, div_one]
        have h1 := abs_green_sub_le_exp hNA hK hα hH hKH hγ ht x z y
        have h2 : Real.exp (euclideanNorm (z - x) + 1) ≤
            Real.exp (euclideanNorm x + 1) * Real.exp (euclideanNorm z) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith [euclideanNorm_sub_le_add_two z x])
        calc |P t x y - P t z y| * euclideanHeatKernel 1 z
            ≤ (KH + 2 * K) * Real.exp (euclideanNorm (z - x) + 1) * T *
                euclideanHeatKernel 1 z := mul_le_mul_of_nonneg_right h1 hΦ0
          _ ≤ (KH + 2 * K) * (Real.exp (euclideanNorm x + 1) * Real.exp (euclideanNorm z)) * T *
                euclideanHeatKernel 1 z :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h2 hc0) hT0) hΦ0
          _ = _ := by rw [hA]; ring
    _ = A * ∫ z, euclideanHeatKernel 1 z * Real.exp (euclideanNorm z / 1) :=
        integral_const_mul _ _
    _ ≤ A * (2 ^ ((d : ℝ) / 2) * Real.exp (2 * 1 / 1 ^ 2)) :=
        mul_le_mul_of_nonneg_left (integral_euclideanHeatKernel_mul_exp_le one_pos one_pos) hA0

/-- The time envelope of `P - c` on the annulus `{δ ≤ |x - y| ≤ M}`: the constant `B₀` on `(0, 1]`
and `B₁ t^{-γ'-d/2}` on `(1, ∞)`. -/
noncomputable def greenRenormEnvelope (B₀ B₁ e t : ℝ) : ℝ :=
  (Ioc (0 : ℝ) 1).indicator (fun _ => B₀) t + (Ioi (1 : ℝ)).indicator (fun t => B₁ * t ^ e) t

theorem integrableOn_greenRenormEnvelope (B₀ B₁ : ℝ) {e : ℝ} (he : e < -1) :
    IntegrableOn (greenRenormEnvelope B₀ B₁ e) (Ioi 0) := by
  have h1 : Integrable ((Ioc (0 : ℝ) 1).indicator fun _ => B₀) :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  have h2 : Integrable ((Ioi (1 : ℝ)).indicator fun t => B₁ * t ^ e) :=
    IntegrableOn.integrable_indicator ((integrableOn_Ioi_rpow_of_lt he one_pos).const_mul B₁)
      measurableSet_Ioi
  exact (h1.add h2).integrableOn

/-- **The domination of `P - c` on the annulus**, uniform in `x`. -/
theorem abs_green_sub_greenRenorm_le_envelope (hd : 2 ≤ d) {α K γ KH : ℝ}
    (hP : IsParabolicGreenFunction a P DxP DyP) (hNA : NashAronsonUpperBound P α K) (hK : 0 ≤ K)
    (hα : 0 < α) (hH : NashHolderOscillation P γ KH) (hKH : 0 ≤ KH) (hγ : 0 < γ) {y : Vec d}
    {δ M : ℝ} (hδ : 0 < δ) :
    ∃ B₀ B₁ e : ℝ, e < -1 ∧ ∀ t, 0 < t → ∀ x ∈ poleAnnulus y δ M,
      |P t x y - greenRenorm P t y| ≤ greenRenormEnvelope B₀ B₁ e t := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set γ' := min γ (1 / 2) with hγ'
  have hγ'0 : 0 < γ' := lt_min hγ (by norm_num)
  set c := α * δ ^ 2 / 4 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨K * (d.factorial / c ^ d) + (4 * Real.pi * 1) ^ (-(d : ℝ) / 2),
    (KH + 2 * K) * Real.exp (euclideanNorm y + |M| + 1) *
      (2 ^ ((d : ℝ) / 2) * Real.exp (2 * 1 / 1 ^ 2)), -γ' - (d : ℝ) / 2, by linarith,
    fun t ht x hx => ?_⟩
  unfold greenRenormEnvelope
  rcases le_or_gt t 1 with h1 | h1
  · rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht, h1⟩),
      indicator_of_notMem (show t ∉ Ioi (1 : ℝ) from fun h => absurd h (not_lt.2 h1)), add_zero]
    have hPx := abs_green_le_nashEnvelope hNA hK hα.le hδ.le ht hx.1
    have hnash : nashEnvelope d α K δ t ≤ K * (d.factorial / c ^ d) := by
      unfold nashEnvelope
      have e : -(α * δ ^ 2) / (4 * t) = -c / t := by rw [hc]; field_simp
      rw [e, mul_assoc]
      exact mul_le_mul_of_nonneg_left (rpow_mul_exp_neg_div_le hc0 ht h1 d (by linarith)) hK
    calc |P t x y - greenRenorm P t y| ≤ |P t x y| + |greenRenorm P t y| := abs_sub _ _
      _ ≤ _ := add_le_add (hPx.trans hnash) (abs_greenRenorm_le hP ht y)
  · rw [indicator_of_notMem (show t ∉ Ioc (0 : ℝ) 1 from fun h => absurd h.2 (not_le.2 h1)),
      indicator_of_mem (show t ∈ Ioi (1 : ℝ) from h1), zero_add]
    have h := abs_green_sub_greenRenorm_le hP hNA hK hα.le hH hKH hγ.le ht x y
    have hx' : euclideanNorm x ≤ euclideanNorm y + |M| := by
      have h1 := euclideanNorm_add_le (x - y) y
      rw [sub_add_cancel] at h1
      linarith [hx.2, le_abs_self M]
    have hexp : Real.exp (euclideanNorm x + 1) ≤ Real.exp (euclideanNorm y + |M| + 1) :=
      Real.exp_le_exp.2 (by linarith)
    have hpow : t ^ (-γ') * t ^ (-(d : ℝ) / 2) = t ^ (-γ' - (d : ℝ) / 2) := by
      rw [← Real.rpow_add ht]
      congr 1
      ring
    have hT0 : 0 ≤ t ^ (-γ') * t ^ (-(d : ℝ) / 2) := by positivity
    have hc0' : 0 ≤ KH + 2 * K := by linarith
    have hG : 0 ≤ 2 ^ ((d : ℝ) / 2) * Real.exp (2 * 1 / 1 ^ 2) := by positivity
    calc |P t x y - greenRenorm P t y|
        ≤ (KH + 2 * K) * Real.exp (euclideanNorm x + 1) * (t ^ (-γ') * t ^ (-(d : ℝ) / 2)) *
            (2 ^ ((d : ℝ) / 2) * Real.exp (2 * 1 / 1 ^ 2)) := h
      _ ≤ (KH + 2 * K) * Real.exp (euclideanNorm y + |M| + 1) *
            (t ^ (-γ') * t ^ (-(d : ℝ) / 2)) * (2 ^ ((d : ℝ) / 2) * Real.exp (2 * 1 / 1 ^ 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp hc0') hT0) hG
      _ = _ := by rw [← hpow]; try ring

/-! ## `G = ∫_0^∞ (P - c) dt` -/

theorem integrableOn_green_sub_greenRenorm (hP : IsParabolicGreenFunction a P DxP DyP)
    {B₀ B₁ e : ℝ} (he : e < -1) {x y : Vec d}
    (hb : ∀ t, 0 < t → |P t x y - greenRenorm P t y| ≤ greenRenormEnvelope B₀ B₁ e t) :
    IntegrableOn (fun t => P t x y - greenRenorm P t y) (Ioi 0) := by
  have hc : ContinuousOn (fun t => P t x y) (Ioi 0) :=
    hP.continuousOn.comp (f := fun t : ℝ => (t, x, y))
      (by fun_prop : Continuous fun t : ℝ => (t, x, y)).continuousOn
      fun t ht => ⟨ht, mem_univ _⟩
  have hm : AEStronglyMeasurable (fun t => P t x y) (volume.restrict (Ioi (0 : ℝ))) :=
    hc.aestronglyMeasurable measurableSet_Ioi
  refine (integrableOn_greenRenormEnvelope B₀ B₁ he).mono' (hm.sub
    (aestronglyMeasurable_greenRenorm hP y)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs]
  exact hb t ht

/-- **(8.50) for `d = 2` as an absolutely convergent integral**: `G(x, y) = ∫_0^∞ (P - c) dt`. -/
theorem ellipticGreenOf_eq_integral_two (hd : d = 2) (hP : IsParabolicGreenFunction a P DxP DyP)
    {B₀ B₁ e : ℝ} (he : e < -1) {x y : Vec d}
    (hb : ∀ t, 0 < t → |P t x y - greenRenorm P t y| ≤ greenRenormEnvelope B₀ B₁ e t) :
    ellipticGreenOf P x y = ∫ t in Ioi (0 : ℝ), (P t x y - greenRenorm P t y) := by
  rw [ellipticGreenOf_of_not_two_lt (by omega)]
  exact (intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_green_sub_greenRenorm hP he hb) tendsto_id).limUnder_eq


/-! ## The weak gradient of `G(·, y)` in `d = 2` -/

theorem aestronglyMeasurable_green_sub_greenRenorm_prod
    (hP : IsParabolicGreenFunction a P DxP DyP) (y : Vec d) (S : Set (Vec d)) :
    AEStronglyMeasurable (fun z : Vec d × ℝ => P z.2 z.1 y - greenRenorm P z.2 y)
      ((volume.restrict S).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have h2 : AEStronglyMeasurable (fun z : Vec d × ℝ => greenRenorm P z.2 y)
      ((volume.restrict S).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (aestronglyMeasurable_greenRenorm hP y).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  exact (aestronglyMeasurable_green_prod hP y S).sub h2

/-- `G(·, y)` is integrable on every annulus around `y` (`d = 2`). -/
theorem integrableOn_ellipticGreenOf_poleAnnulus_two (hd : d = 2) {α K γ KH : ℝ}
    (hP : IsParabolicGreenFunction a P DxP DyP) (hNA : NashAronsonUpperBound P α K) (hK : 0 ≤ K)
    (hα : 0 < α) (hH : NashHolderOscillation P γ KH) (hKH : 0 ≤ KH) (hγ : 0 < γ) {y : Vec d}
    {δ M : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun w => ellipticGreenOf P w y) (poleAnnulus y δ M) := by
  obtain ⟨B₀, B₁, e, he, hb⟩ :=
    abs_green_sub_greenRenorm_le_envelope hd.ge hP hNA hK hα hH hKH hγ (y := y) (M := M) hδ
  have hm : AEStronglyMeasurable (fun w => ∫ t in Ioi (0 : ℝ), (P t w y - greenRenorm P t y))
      (volume.restrict (poleAnnulus y δ M)) :=
    (aestronglyMeasurable_green_sub_greenRenorm_prod hP y _).integral_prod_right'
  have hF : IntegrableOn (fun w => ∫ t in Ioi (0 : ℝ), (P t w y - greenRenorm P t y))
      (poleAnnulus y δ M) := by
    refine IntegrableOn.of_bound (volume_poleAnnulus_lt_top y δ M) hm
      (∫ t in Ioi (0 : ℝ), greenRenormEnvelope B₀ B₁ e t) ?_
    filter_upwards [ae_restrict_mem (measurableSet_poleAnnulus y δ M)] with w hw
    refine norm_integral_le_of_norm_le (integrableOn_greenRenormEnvelope B₀ B₁ he) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]
    exact hb t ht w hw
  exact hF.congr_fun (fun w hw =>
    (ellipticGreenOf_eq_integral_two hd hP he (fun t ht => hb t ht w hw)).symm)
    (measurableSet_poleAnnulus y δ M)

/-- **The weak gradient of `G(·, y)` on `ℝ^d \ {y}` is `DG(·, y)`** (`d = 2`), given the weighted
time bound `GreenGradientTimeSq`: `G = ∫_0^∞ (P - c) dt` on the support of the test function, Fubini
in `(x, t)` dominated by the envelope of `P - c`, `∫ c(t, y) ∂_iφ = 0`, and the weak gradient of
every slice `P(t, ·, y)`. Filled gap (ruling lc-coord 10 Dec 2026 09:24Z, option (1)). Only the
weak gradients of the slices `P(t, ·, y)` are used. -/
theorem hasWeakGradient_ellipticGreenOf_two_of_weakGradient (hd : d = 2) {α K γ KH : ℝ}
    (hP : IsParabolicGreenFunction a P DxP DyP)
    (hRx : ∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y))
    (hNA : NashAronsonUpperBound P α K) (hK : 0 ≤ K) (hα : 0 < α)
    (hH : NashHolderOscillation P γ KH) (hKH : 0 ≤ KH) (hγ : 0 < γ) {y : Vec d}
    (hT : GreenGradientTimeSq DxP y) :
    HasWeakGradient {y}ᶜ (fun x => ellipticGreenOf P x y) (fun x => greenGradOf DxP x y) := by
  have hd0 : 0 < d := by omega
  intro i
  refine ⟨locallyIntegrableOn_compl_of_poleAnnulus fun δ M hδ =>
      integrableOn_ellipticGreenOf_poleAnnulus_two hd hP hNA hK hα hH hKH hγ hδ,
    locallyIntegrableOn_compl_of_poleAnnulus fun δ M hδ =>
      integrableOn_greenGradOf_poleAnnulus hP hT hδ i, fun φ hφ => ?_⟩
  set T := tsupport φ with hTdef
  have hTc : IsCompact T := hφ.2.1
  obtain ⟨δ, M, hδ, hsub⟩ := exists_poleAnnulus_of_isCompact hTc
    (fun h => hφ.2.2 h (mem_singleton y))
  obtain ⟨B₀, B₁, e, he, hb⟩ :=
    abs_green_sub_greenRenorm_le_envelope hd.ge hP hNA hK hα hH hKH hγ (y := y) (M := M) hδ
  -- the test function and its derivative
  have hφc : Continuous φ := hφ.1.continuous
  have hφ'c : Continuous fun x => coordinateDerivative i φ x := by
    have h1 : Continuous (fderiv ℝ φ) := hφ.1.continuous_fderiv (by simp)
    exact h1.clm_apply continuous_const
  have hφ'0 : ∀ x, x ∉ T → coordinateDerivative i φ x = 0 := by
    intro x hx
    have h0 : fderiv ℝ φ x = 0 := by
      by_contra h
      exact hx (support_fderiv_subset ℝ h)
    show fderiv ℝ φ x (unitVector i) = 0
    rw [h0, zero_apply]
  have hφ0 : ∀ x, x ∉ T → φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  obtain ⟨C₁, hC₁⟩ := hTc.exists_bound_of_continuousOn hφ'c.continuousOn
  obtain ⟨C₂, hC₂⟩ := hTc.exists_bound_of_continuousOn hφc.continuousOn
  have hb₁ : ∀ x ∈ T, |coordinateDerivative i φ x| ≤ max C₁ 0 := fun x hx =>
    le_max_of_le_left (by have := hC₁ x hx; rwa [Real.norm_eq_abs] at this)
  have hb₂ : ∀ x ∈ T, |φ x| ≤ max C₂ 0 := fun x hx =>
    le_max_of_le_left (by have := hC₂ x hx; rwa [Real.norm_eq_abs] at this)
  have hφ'C : ∀ x, |coordinateDerivative i φ x| ≤ max C₁ 0 := fun x => by
    by_cases hx : x ∈ T
    · exact hb₁ x hx
    · rw [hφ'0 x hx, abs_zero]
      exact le_max_right _ _
  have hprod : (volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ))) =
      (volume : Measure (Vec d × ℝ)).restrict (univ ×ˢ Ioi 0) := by
    have h := prod_restrict_Ioi_eq (d := d) univ
    rwa [Measure.restrict_univ] at h
  have hpos : ∀ᵐ z ∂((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))),
      z.2 ∈ Ioi (0 : ℝ) := by
    rw [hprod]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with z hz
    exact hz.2
  -- integrability of `(P - c)(t, x) ∂_iφ(x)` in `(x, t)`
  have hF1 : Integrable (fun z : Vec d × ℝ =>
      (P z.2 z.1 y - greenRenorm P z.2 y) * coordinateDerivative i φ z.1)
      ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hg : Integrable (fun z : Vec d × ℝ =>
        T.indicator (fun _ => max C₁ 0) z.1 * greenRenormEnvelope B₀ B₁ e z.2)
        ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      Integrable.mul_prod ((integrable_indicator_iff hTc.measurableSet).2
        (integrableOn_const hTc.measure_lt_top.ne)) (integrableOn_greenRenormEnvelope B₀ B₁ he)
    have hmeas : AEStronglyMeasurable
        (fun z : Vec d × ℝ => (P z.2 z.1 y - greenRenorm P z.2 y) * coordinateDerivative i φ z.1)
        ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have h := aestronglyMeasurable_green_sub_greenRenorm_prod hP y univ
      rw [Measure.restrict_univ] at h
      exact h.mul
        (hφ'c.comp continuous_fst).aestronglyMeasurable
    refine hg.mono' hmeas ?_
    filter_upwards [hpos] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hzT : z.1 ∈ T
    · rw [indicator_of_mem hzT, mul_comm (max C₁ 0)]
      have h1 := hb z.2 hz z.1 (hsub hzT)
      exact mul_le_mul h1 (hb₁ z.1 hzT) (abs_nonneg _) ((abs_nonneg _).trans h1)
    · rw [hφ'0 z.1 hzT, abs_zero, mul_zero, indicator_of_notMem hzT, zero_mul]
  have hφA : ∀ x, x ∉ poleAnnulus y δ M → φ x = 0 := fun x hx => hφ0 x fun h => hx (hsub h)
  have hφC : ∀ x, |φ x| ≤ max C₂ 0 := fun x => by
    by_cases hx : x ∈ T
    · exact hb₂ x hx
    · rw [hφ0 x hx, abs_zero]
      exact le_max_right _ _
  -- the slices
  have hφU : IsSpatialTest univ φ := ⟨hφ.1, hφ.2.1, subset_univ _⟩
  have hφ'int : Integrable fun x => coordinateDerivative i φ x :=
    hφ'c.integrable_of_hasCompactSupport (hφ.2.1.fderiv_apply ℝ (unitVector i))
  have hslice : ∀ t ∈ Ioi (0 : ℝ), ∫ x, (P t x y - greenRenorm P t y) *
      coordinateDerivative i φ x = -(∫ x, DxP t x y i * φ x) := by
    intro t ht
    have h := ((hRx t y ht) i).2.2 φ hφU
    simp only [Measure.restrict_univ] at h
    have hA : Integrable (fun x => P t x y * coordinateDerivative i φ x) :=
      ((integral_green_slice_eq_one hP ht y).1.mul_const (max C₁ 0)).mono'
        ((continuous_green_slice hP ht y).mul hφ'c).aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP.nonneg t ht x y)]
          exact mul_le_mul_of_nonneg_left (hφ'C x) (hP.nonneg t ht x y))
    simp_rw [sub_mul]
    rw [integral_sub hA (hφ'int.const_mul _), integral_const_mul,
      integral_coordinateDerivative_eq_zero hφU i, mul_zero, sub_zero, h]
  have hGT : ∀ x, ellipticGreenOf P x y * coordinateDerivative i φ x =
      (∫ t in Ioi (0 : ℝ), (P t x y - greenRenorm P t y)) * coordinateDerivative i φ x := by
    intro x
    by_cases hx : x ∈ T
    · rw [ellipticGreenOf_eq_integral_two hd hP he (fun t ht => hb t ht x (hsub hx))]
    · rw [hφ'0 x hx, mul_zero, mul_zero]
  rw [restrict_compl_singleton_vec hd0 y]
  simp only [greenGradOf]
  calc ∫ x, ellipticGreenOf P x y * coordinateDerivative i φ x
      = ∫ x, (∫ t in Ioi (0 : ℝ), (P t x y - greenRenorm P t y)) *
          coordinateDerivative i φ x := integral_congr_ae (ae_of_all _ hGT)
    _ = ∫ x, ∫ t in Ioi (0 : ℝ), (P t x y - greenRenorm P t y) * coordinateDerivative i φ x :=
        integral_congr_ae (ae_of_all _ fun x => (integral_mul_const _ _).symm)
    _ = ∫ t in Ioi (0 : ℝ), ∫ x, (P t x y - greenRenorm P t y) * coordinateDerivative i φ x :=
        integral_integral_swap
          (f := fun x t => (P t x y - greenRenorm P t y) * coordinateDerivative i φ x) hF1
    _ = ∫ t in Ioi (0 : ℝ), -(∫ x, DxP t x y i * φ x) :=
        setIntegral_congr_fun measurableSet_Ioi hslice
    _ = -(∫ t in Ioi (0 : ℝ), ∫ x, DxP t x y i * φ x) := integral_neg _
    _ = -(∫ x, (∫ t in Ioi (0 : ℝ), DxP t x y i) * φ x) :=
        congrArg Neg.neg
          (integral_greenGradOf_mul hP hT hδ i hφc.aestronglyMeasurable hφC hφA).symm

/-- **The weak gradient of `G(·, y)` on `ℝ^d \ {y}` is `DG(·, y)`** (`d = 2`)
(`hasWeakGradient_ellipticGreenOf_two_of_weakGradient` with the slice gradients of
`IsParabolicGreenRegular`). -/
theorem hasWeakGradient_ellipticGreenOf_two (hd : d = 2) {α K γ KH : ℝ}
    (hP : IsParabolicGreenFunction a P DxP DyP) (hR : IsParabolicGreenRegular a P DxP DyP DDP)
    (hNA : NashAronsonUpperBound P α K) (hK : 0 ≤ K) (hα : 0 < α)
    (hH : NashHolderOscillation P γ KH) (hKH : 0 ≤ KH) (hγ : 0 < γ) {y : Vec d}
    (hT : GreenGradientTimeSq DxP y) :
    HasWeakGradient {y}ᶜ (fun x => ellipticGreenOf P x y) (fun x => greenGradOf DxP x y) :=
  hasWeakGradient_ellipticGreenOf_two_of_weakGradient hd hP (fun t y ht => hR.1 t y ht) hNA hK hα
    hH hKH hγ hT

/-- **The `DG` clause of Theorem 8.16 for `G = ellipticGreenOf P` in `d = 2`**, with
`DG = ∫_0^∞ ∇ₓP dt` (`greenGradOf`): for every pole `y`, the weak gradient of `G(·, y)` on
`ℝ^d \ {y}` is `DG(·, y)`, `∇·(a DG(·, y)) = 0` weakly there, and `DG(·, y) ∈ L²(B_R(x))` for
`R < |x - y|`. Hypotheses: those of Theorem 8.16 on `P`, (E.8), and the oscillation on cylinders
`NashHolderOscillationPar` (team C's b24 with the symmetry (E.3)). Filled gap (ruling lc-coord
10 Dec 2026 09:24Z, option (1)). -/
theorem greenGradOf_theorem_8_16_clause_two (hd : d = 2) (hΛ : 1 ≤ Λ)
    {α K γ KH γp Kp α₁ K₁ : ℝ}
    (hP : IsParabolicGreenFunction a P DxP DyP) (hR : IsParabolicGreenRegular a P DxP DyP DDP)
    (hNA : NashAronsonUpperBound P α K) (hK : 0 ≤ K) (hα : 0 < α)
    (hH : NashHolderOscillation P γ KH) (hKH : 0 ≤ KH) (hγ : 0 < γ)
    (hHp : NashHolderOscillationPar P γp Kp) (hKp : 0 ≤ Kp) (hγp : 0 < γp)
    (hE8 : GreenGradientEnergyBound DxP DyP α₁ K₁) (hK₁ : 0 ≤ K₁) (hα₁ : 0 < α₁) :
    ∀ y, HasWeakGradient {y}ᶜ (fun x => ellipticGreenOf P x y) (fun x => greenGradOf DxP x y) ∧
      HasWeakDivergence {y}ᶜ (fun x => (a x).mulVec (greenGradOf DxP x y)) (fun _ => 0) ∧
      ∀ (x : Vec d) (R : ℝ), R < euclideanNorm (x - y) →
        ∀ i : Fin d, MemLp (fun x' => greenGradOf DxP x' y i) 2 (volume.restrict (ball x R)) := by
  intro y
  have hT := greenGradientTimeSq_of_holder hd.ge hΛ hK₁ hα₁ hγp hKp hP hR hE8 hHp y
  exact ⟨hasWeakGradient_ellipticGreenOf_two hd hP hR hNA hK hα hH hKH hγ hT,
    hasWeakDivergence_greenGradOf (by omega) hP hNA hK hα hT,
    fun x R hxR i => memLp_greenGradOf_ball hP hT hxR i⟩

end Green

end QSH
