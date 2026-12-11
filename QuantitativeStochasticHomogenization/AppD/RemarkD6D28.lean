import QuantitativeStochasticHomogenization.AppD.RemarkD6Fractional
import QuantitativeStochasticHomogenization.AppD.FractionalHardyGT1

/-!
# Remark D.6, (D.28): `p = 2`, every `α > 0` with `α - ⌊α⌋ ≠ 1/2`

Armstrong–Kuusi–Mourrat, Remark D.6 (AKM.txt 30074-30124), (D.28) (AKM.txt 30089-30094): "and,
finally, for `p = 2` and `α ∈ (0, ∞)`,
`‖u‖_{H^{-α}(B₁)} ≤ C (∫_0^1 t^α ‖u ∗ Φ(t, ·)‖²_{L²(Ψ)} dt/t)^{1/2}`".
The proof of the Remark (AKM.txt 30096-30124) is the proof of Proposition D.1 localized:
* `α ∉ ℕ`: (D.27) at `p = q = 2` (`enorm_integral_mul_le_heatFlow_Lp`,
  AppD/RemarkD6Fractional.lean);
  the exponent `(α - ⌊α⌋) q = 2(α - ⌊α⌋)` is `≠ 1` exactly when `α - ⌊α⌋ ≠ 1/2` (STATEMENT ERRATUM
  D6-frac), and the zero extension bound for `2(α - ⌊α⌋) > 1` is the hypothesis
  `ZeroExtensionBoundGT1` of `remarkD6_D28_of_zeroExtension`, proved in
  AppD/FractionalHardyGT1.lean (`zeroExtensionBoundGT1`), whence `remarkD6_D28`;
* `α = m ∈ ℕ`: Step 2 of Proposition D.1 for `α ∈ ℕ` (AKM.txt 29794-29913) at `p = 2`,
  with the steps
  of the `p > 2` proof of (D.26) (AppD/RemarkD6Local.lean), which use `p > 2` only to get
  `u ∈ L²(Ψ)` from `u ∈ L^p(Ψ)`; here `u ∈ L²(Ψ)` is the hypothesis
  (`enorm_integral_mul_le_heatSquare_two`). The derivatives of a test of `B₁` vanish off `B₁`, so
  no zero extension enters. Tonelli turns the square function into the right side of (D.28)
  (`lintegral_expWeight_heatSquare_swap`).
-/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The pathwise bound for `α = m ∈ ℕ`, `p = 2`** (Proposition D.1, `α ∈ ℕ`, Step 2, AKM.txt
29794-29913, localized as in Remark D.6, AKM.txt 30096-30124): for a test `ψ` in the unit ball of
`H^m(B₁)` (the norm (B.1) on `B₁`),
`|∫ F ψ| ≤ K ‖(∫_0^1 t^m |Φ(t) ∗ F|² dt/t)^{1/2}‖_{L²(Ψ)}`. The steps are those of
`enorm_integral_mul_le_heatSquare_Lp` (AppD/RemarkD6Local.lean) at `p = q = 2`: the Taylor formula
(D.21) of order `k = ⌊m/2⌋ + 1` (the print, AKM.txt 29806, takes `k − 1 ⩽ 2α < k`; any `k` with
`2k > α` works, since (D.3) is used for `∇^{2k}`, and the smallest is taken), the terms `j < k`
(D.24) with the time `τ = 3/8`
(`lintegral_expWeight_heatFlow_tau_le`, `lintegral_expWeight_heatFlow_half_le`),
the remainder (D.23)
(`lintegral_remainder_weighted_le`, `lintegral_remainder_test_weighted_le`). -/
theorem enorm_integral_mul_le_heatSquare_two (m : ℕ) (hm : 1 ≤ m) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ F : Vec d → ℝ, Measurable F →
      Integrable (fun x => Real.exp (-euclideanNorm x) * F x ^ 2) →
      ∀ ψ : Vec d → ℝ, IsSpatialTest (originBall d 1) ψ →
      sobolevNormOn (m : ℝ) 2 (originBall d 1) ψ ≤ 1 →
      ‖∫ x, F x * ψ x‖ₑ ≤ K *
        (∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
          (∫⁻ t in Ioc (0 : ℝ) 1,
            ENNReal.ofReal (t ^ m / t) * ‖heatSmooth t F x‖ₑ ^ (2 : ℝ)) ^ ((2 : ℝ) / 2)) ^
          (1 / (2 : ℝ)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hp1 : (1 : ℝ) < 2 := by norm_num
  have h2' : (0 : ℝ) ≤ 1 / 2 := by norm_num
  set P := (n + 1) / 2 with hPdef
  set e := 2 * P - n with hedef
  have hP : n + e = 2 * P := by omega
  have he : e + (n + 1) + 1 = 2 * (P + 1) := by omega
  obtain ⟨CR, hCR0, hR⟩ := lintegral_remainder_test_weighted_le (d := d) (n + 1) (P + 1) e he hp1
  have hB := fun k : ℕ => lintegral_boundary_test_weighted_le (d := d) ((n + 1 : ℕ) : ℝ) k hp1
  choose CB hCB0 hCB using hB
  set A0 : ℝ≥0∞ := ENNReal.ofReal (4 * 2 ^ ((d : ℝ) / 2)) ^ (2 : ℝ) *
    ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp 2) *
    ENNReal.ofReal (4 ^ (n + 1 - 1)) ^ ((2 : ℝ) / 2) with hA0
  set H0 : ℝ≥0∞ := ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp 2) with hH0
  have hHA : H0 * A0 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))
  refine ⟨(∑ k ∈ Finset.range (P + 1),
      (H0 * A0) ^ (1 / (2 : ℝ)) * ENNReal.ofReal (CB k) ^ (1 / (2 : ℝ))) +
    ENNReal.ofReal (2 ^ n * 2) ^ (1 / 2 : ℝ) * ENNReal.ofReal CR ^ (1 / (2 : ℝ)), ?_,
    fun F hFm hF2 ψ hψ hψn => ?_⟩
  · refine ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun k _ => ?_, ?_⟩
    · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg h2' hHA)
        (ENNReal.rpow_ne_top_of_nonneg h2' ENNReal.ofReal_ne_top)
    · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg h2' ENNReal.ofReal_ne_top)
        (ENNReal.rpow_ne_top_of_nonneg h2' ENNReal.ofReal_ne_top)
  set S : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
    (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (n + 1) / t) *
      ‖heatSmooth t F x‖ₑ ^ (2 : ℝ)) ^ ((2 : ℝ) / 2) with hS
  have hsupp : ∀ z ∈ tsupport ψ, ‖z‖ ≤ 1 := fun z hz =>
    (norm_lt_one_of_mem_originBall (hψ.2.2 hz)).le
  have hsm := iterLaplacian_smooth hψ.1 hψ.2.1
  have hsg : ∀ a b : ℝ, 0 < a → 0 < b → ∀ x,
      heatSmooth a (heatSmooth b F) x = heatSmooth (a + b) F x := fun a b ha hb x =>
    (heatSmooth_add_of_integrable ha hb hFm.aestronglyMeasurable x
      (integrable_euclideanHeatKernel_mul_of_weighted hFm.aestronglyMeasurable hF2
        (add_pos ha hb) x)).symm
  have hHUm : Measurable (fun z : ℝ × Vec d => heatSmooth z.1 F z.2) :=
    measurable_heatSmooth_comp hFm (tf := id) measurable_id
  have hhalf : ∫⁻ x, ENNReal.ofReal (expWeight x) * ‖heatSmooth (1 / 2) F x‖ₑ ^ (2 : ℝ) ≤
      H0 * A0 * S := by
    have h1 := lintegral_expWeight_heatFlow_half_le (U := fun t x => heatSmooth t F x) hp1 hsg
      (stronglyMeasurable_heatSmooth hFm _).measurable
    have h2 := lintegral_expWeight_heatFlow_tau_le (U := fun t x => heatSmooth t F x)
      (Nat.le_add_left 1 n) hp1 hsg hHUm (fun t _ x => rfl)
    have h3 : ∫⁻ x, ENNReal.ofReal (expWeight x) * (∫⁻ t in Ioc (0 : ℝ) 1,
        ENNReal.ofReal (t ^ (n + 1) / t) * ENNReal.ofReal (heatSmooth t F x ^ 2)) ^
          ((2 : ℝ) / 2) = S := by
      simp only [hS, expWeight, ofReal_sq_eq_enorm_rpow_two]
    rw [h3] at h2
    calc _ ≤ H0 * ∫⁻ x, ENNReal.ofReal (expWeight x) * ‖heatSmooth (3 / 8) F x‖ₑ ^ (2 : ℝ) := h1
      _ ≤ H0 * (A0 * S) := mul_le_mul' le_rfl h2
      _ = H0 * A0 * S := (mul_assoc _ _ _).symm
  rw [integral_mul_heatTaylor hFm.aestronglyMeasurable
    (integrable_mul_exp_norm_sq_of_weighted' hFm.aestronglyMeasurable hF2) hψ.1 hψ.2.1 hsupp P,
    add_mul, Finset.sum_mul]
  refine enorm_sub_le.trans (add_le_add ?_ ?_)
  · refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [enorm_mul]
    have hcoef : ‖(-1 : ℝ) ^ k / (Nat.factorial k : ℝ)‖ₑ ≤ 1 := by
      rw [Real.enorm_eq_ofReal_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (by positivity : (0 : ℝ) < Nat.factorial k), ENNReal.ofReal_le_one]
      exact div_le_one_of_le₀
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)) (by positivity)
    have hb := enorm_integral_mul_heatSmooth_one_le_Lp hpq hFm hF2 (hsm k).1.continuous (hsm k).2
    calc ‖(-1 : ℝ) ^ k / (Nat.factorial k : ℝ)‖ₑ *
          ‖∫ x, F x * heatSmooth 1 (iterLaplacian k ψ) x‖ₑ
        ≤ 1 * ((H0 * A0 * S) ^ (1 / (2 : ℝ)) * ENNReal.ofReal (CB k) ^ (1 / (2 : ℝ))) := by
          refine mul_le_mul' hcoef (hb.trans (mul_le_mul' ?_ ?_))
          · exact ENNReal.rpow_le_rpow hhalf h2'
          · exact ENNReal.rpow_le_rpow (hCB k ψ hψ hψn) h2'
      _ = _ := by
          rw [one_mul, ENNReal.mul_rpow_of_nonneg _ _ h2']
          ring
  · rw [intervalIntegral.integral_of_le zero_le_one]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have hX : ∫⁻ x, ENNReal.ofReal (expWeight x) * heatSquareDensityLoc n F x ^ ((2 : ℝ) / 2) =
        S := by
      simp only [hS, expWeight]
      refine lintegral_congr fun x => ?_
      congr 2
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      rw [pow_succ, mul_div_assoc, div_self ht.1.ne', mul_one]
    calc ∫⁻ s in Ioc (0 : ℝ) 1, ‖(-s) ^ P / (Nat.factorial P : ℝ) *
          ∫ x, F x * heatSmooth s (iterLaplacian (P + 1) ψ) x‖ₑ
        ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ P) *
            ‖∫ x, F x * heatSmooth s (iterLaplacian (P + 1) ψ) x‖ₑ := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
          rw [enorm_mul]
          gcongr
          rw [Real.enorm_eq_ofReal_abs]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [abs_div, abs_pow, abs_neg, abs_of_pos hs.1,
            abs_of_pos (by positivity : (0 : ℝ) < Nat.factorial P)]
          exact div_le_self (by have := hs.1; positivity)
            (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero P))
      _ ≤ _ := lintegral_remainder_weighted_le hpq hFm hF2 hP (hsm (P + 1)).1.continuous
            (hsm (P + 1)).2
      _ ≤ ENNReal.ofReal (2 ^ n * 2) ^ (1 / 2 : ℝ) *
            (S ^ (1 / (2 : ℝ)) * ENNReal.ofReal CR ^ (1 / (2 : ℝ))) := by
          rw [hX]
          exact mul_le_mul' le_rfl (mul_le_mul' le_rfl
            (ENNReal.rpow_le_rpow (hR ψ hψ hψn) h2'))
      _ = _ := by ring

/-- **Tonelli for the square function at `p = 2`**:
`∫ Ψ (∫_0^1 t^m |Φ(t) ∗ F|² dt/t) dx = ∫_0^1 t^m ‖Φ(t) ∗ F‖²_{L²(Ψ)} dt/t`. -/
theorem lintegral_expWeight_heatSquare_swap (m : ℕ) {F : Vec d → ℝ} (hFm : Measurable F) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
        (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ m / t) * ‖heatSmooth t F x‖ₑ ^ (2 : ℝ)) ^
          ((2 : ℝ) / 2) =
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ m / t) *
        ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖heatSmooth t F x‖ₑ ^ (2 : ℝ) := by
  have hm : Measurable fun z : Vec d × ℝ => ENNReal.ofReal (Real.exp (-euclideanNorm z.1)) *
      (ENNReal.ofReal (z.2 ^ m / z.2) * ‖heatSmooth z.2 F z.1‖ₑ ^ (2 : ℝ)) :=
    ((Real.continuous_exp.comp (continuous_euclideanNorm.comp continuous_fst).neg).measurable
      |>.ennreal_ofReal).mul ((((measurable_snd.pow_const m).div measurable_snd).ennreal_ofReal).mul
      (((measurable_heatSmooth_comp hFm (tf := id) measurable_id).comp
        measurable_swap).enorm.pow_const _))
  rw [show (2 : ℝ) / 2 = 1 by norm_num]
  simp_rw [ENNReal.rpow_one]
  calc _ = ∫⁻ x, ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
          (ENNReal.ofReal (t ^ m / t) * ‖heatSmooth t F x‖ₑ ^ (2 : ℝ)) :=
        lintegral_congr fun x => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
          (ENNReal.ofReal (t ^ m / t) * ‖heatSmooth t F x‖ₑ ^ (2 : ℝ)) :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
        refine lintegral_congr fun t => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun x => by ring

/-- **Remark D.6, (D.28)** (AKM.txt 30089-30094), from the zero extension bound for `βq > 1`: for
`α > 0` with `α - ⌊α⌋ ≠ 1/2`,
`‖u‖_{H^{-α}(B₁)} ≤ C (∫_0^1 t^α ‖u ∗ Φ(t, ·)‖²_{L²(Ψ)} dt/t)^{1/2}`. For `α ∈ ℕ` the proof is
`enorm_integral_mul_le_heatSquare_two` (no zero extension); for `α ∉ ℕ` it is (D.27) at `p = 2`,
`enorm_integral_mul_le_heatFlow_Lp`, where `ZeroExtensionBoundGT1` enters when `2(α - ⌊α⌋) > 1`. -/
theorem remarkD6_D28_of_zeroExtension (hZ : ZeroExtensionBoundGT1 d) :
    remarkD6_D28_statement d := by
  intro α hα hβ
  have h2 : (2 : ℝ) / (2 - 1) = 2 := by norm_num
  by_cases hαn : α = (⌊α⌋₊ : ℝ)
  · -- `α = m ∈ ℕ`
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, α = m := ⟨⌊α⌋₊, hαn⟩
    have hm : 0 < m := by exact_mod_cast hα
    obtain ⟨K, hK, hb⟩ := enorm_integral_mul_le_heatSquare_two (d := d) m hm
    refine ⟨K.toReal, ENNReal.toReal_nonneg, fun u hum hu => ?_⟩
    rw [ENNReal.ofReal_toReal hK]
    set u' := hum.mk u with hu'def
    have hu'm : Measurable u' := hum.stronglyMeasurable_mk.measurable
    have huu' : u =ᵐ[volume] u' := hum.ae_eq_mk
    have hu' : Integrable (fun x => Real.exp (-euclideanNorm x) * u' x ^ 2) :=
      hu.congr (by
        filter_upwards [huu'] with x hx
        rw [hx, Real.rpow_two, sq_abs])
    have hheat : ∀ t x, heatSmooth t u x = heatSmooth t u' x := fun t x => by
      show kconv _ u x = kconv _ u' x
      rw [kconv_apply, kconv_apply]
      exact integral_congr_ae (by filter_upwards [huu'] with y hy; rw [hy])
    simp_rw [hheat, Real.rpow_natCast]
    rw [← lintegral_expWeight_heatSquare_swap m hu'm]
    unfold negativeSobolevNormBall
    refine iSup_le fun g => ?_
    have hzero : ∀ x ∉ originBall d 1, u x * g.1 x = 0 := fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (g.2.1.2.2 h), mul_zero]
    have hint : ∫ x, u x * g.1 x = ∫ x, u' x * g.1 x :=
      integral_congr_ae (by filter_upwards [huu'] with x hx; rw [hx])
    have hg2 := g.2.2
    simp only [h2] at hg2
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero, hint, ← Real.enorm_eq_ofReal_abs]
    exact hb u' hu'm hu' g.1 g.2.1 hg2
  · -- `α ∉ ℕ`: (D.27) at `p = 2`
    have hfl : ((⌊α⌋ : ℤ) : ℝ) = ((⌊α⌋₊ : ℕ) : ℝ) := by
      have h : ⌊α⌋ = ((⌊α⌋₊ : ℕ) : ℤ) := by
        rw [Int.floor_eq_iff]
        constructor
        · push_cast
          exact Nat.floor_le hα.le
        · push_cast
          exact Nat.lt_floor_add_one α
      rw [h, Int.cast_natCast]
    have hβq : (α - ⌊α⌋₊) * (2 / (2 - 1)) ≠ 1 := by
      intro h
      apply hβ
      rw [hfl]
      rw [h2] at h
      linarith
    obtain ⟨K, hK, hb⟩ := enorm_integral_mul_le_heatFlow_Lp hZ hα hαn (by norm_num : (1 : ℝ) < 2)
      hβq
    have e : (2 : ℝ) * α / 2 = α := by ring
    simp only [e] at hb
    refine ⟨K.toReal, ENNReal.toReal_nonneg, fun u hum hu => ?_⟩
    rw [ENNReal.ofReal_toReal hK]
    set u' := hum.mk u with hu'def
    have hu'm : Measurable u' := hum.stronglyMeasurable_mk.measurable
    have huu' : u =ᵐ[volume] u' := hum.ae_eq_mk
    have hu' : Integrable (fun x => Real.exp (-euclideanNorm x) * |u' x| ^ (2 : ℝ)) :=
      hu.congr (by filter_upwards [huu'] with x hx; rw [hx])
    have hheat : ∀ t x, heatSmooth t u x = heatSmooth t u' x := fun t x => by
      show kconv _ u x = kconv _ u' x
      rw [kconv_apply, kconv_apply]
      exact integral_congr_ae (by filter_upwards [huu'] with y hy; rw [hy])
    simp_rw [hheat]
    unfold negativeSobolevNormBall
    refine iSup_le fun g => ?_
    have hzero : ∀ x ∉ originBall d 1, u x * g.1 x = 0 := fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (g.2.1.2.2 h), mul_zero]
    have hint : ∫ x, u x * g.1 x = ∫ x, u' x * g.1 x :=
      integral_congr_ae (by filter_upwards [huu'] with x hx; rw [hx])
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero, hint, ← Real.enorm_eq_ofReal_abs]
    exact hb u' hu'm hu' g.1 g.2.1 g.2.2

/-- **Remark D.6, (D.28)** (AKM.txt 30089-30094, proof 30096-30124):
`remarkD6_D28_of_zeroExtension` with the zero extension bound `zeroExtensionBoundGT1`. -/
theorem remarkD6_D28 : remarkD6_D28_statement d :=
  remarkD6_D28_of_zeroExtension (zeroExtensionBoundGT1 d)

end QSH
