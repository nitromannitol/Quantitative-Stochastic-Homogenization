import QuantitativeStochasticHomogenization.AppD.RemarkD6Local
import QuantitativeStochasticHomogenization.AppD.FractionalHardy
import QuantitativeStochasticHomogenization.AppD.PropositionD1Distribution

/-!
# Remark D.6, (D.27): the local version of Proposition D.1 for `α ∉ ℕ`

Armstrong–Kuusi–Mourrat, Remark D.6 (AKM.txt 30074-30124), (D.27) (AKM.txt 30083-30087), with the
printed proof of the first inequality of (D.2) (Proposition D.1 for `α ∉ ℕ`, Step 1, AKM.txt
29916-29966), localized as the proof of the Remark says (AKM.txt 30096-30124). The weight is
`Ψ(x) = exp(-|x|) = expWeight x`, `q = p/(p - 1)`, `m = ⌊α⌋`, `β = α - m`, and the Taylor order is
`k = ⌊m/2⌋ + 1` (`α = 2(k - 1) + β'` with `β' ∈ (0, 2)`, AKM.txt 29921).

## The steps
* `integral_mul_heatSmooth_add_eq_Lp`: (D.22), `ρ^{(j)}(t) = ∫ (u ∗ Φ(t/2)) (Δ^j g ∗ Φ(t/2))`, for
  `u ∈ L^p(Ψ)`; the Gaussian moments of `L^p(Ψ)` (`integrable_heatKernel_mul_of_weightedLp`)
  replace those of `L²(Ψ)` used for (D.26);
* `enorm_integral_mul_le_weighted`: Hölder's inequality in `x` with `Ψ^{1/p} Ψ^{-1/p}`;
* `lintegral_expWeight_heatSmooth_half_le`, `le_lintegral_weight_of_quarter`: the time
  `τ ∈ (1/4, 1/2)` of (D.24) in `L^p(Ψ)`;
* `lintegral_remainder_test_fractional_le`: the test side of the remainder, Proposition D.2 (D.4)
  near `B₂` and the Gaussian decay of the kernel away from `B₂` (AKM.txt 30098-30110);
* `ZeroExtensionBoundGT1`, `fractionalSobolevSeminorm_le_of_sobolevNormOn`: the zero extension
  bound that the localization needs (Filled gap, D6-frac);
* `enorm_integral_mul_le_heatFlow_Lp` (the pathwise bound) and `remarkD6_D27_of_zeroExtension`.
-/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Fields in `L^p(Ψ)` -/

/-- `Φ(c, w) ≤ (4πc)^{-d/2} e^c exp(-|w|)`, since `-|w|²/(4c) ≤ c - |w|`. -/
theorem euclideanHeatKernel_le_mul_expWeight {c : ℝ} (hc : 0 < c) (w : Vec d) :
    euclideanHeatKernel c w ≤
      (4 * Real.pi * c) ^ (-(d : ℝ) / 2) * Real.exp c * expWeight w := by
  have hA : 0 ≤ (4 * Real.pi * c) ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  have hK : euclideanHeatKernel c w =
      (4 * Real.pi * c) ^ (-(d : ℝ) / 2) * Real.exp (-(euclideanSq w) / (4 * c)) := rfl
  rw [hK, expWeight, mul_assoc ((4 * Real.pi * c) ^ (-(d : ℝ) / 2)), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA
  have h1 := sq_euclideanNorm w
  set r := euclideanNorm w
  have h4c : 0 < 4 * c := by positivity
  have h := div_nonneg (sq_nonneg (r - 2 * c)) h4c.le
  have e : (r - 2 * c) ^ 2 / (4 * c) = r ^ 2 / (4 * c) - r + c := by
    field_simp
    ring
  rw [← h1, neg_div]
  linarith

/-- **A field of `L^p(Ψ)` has Gaussian moments**: `z ↦ Φ(c, x - z) F(z)` is integrable, by
`|F| ≤ 1 + |F|^p` and `Φ(c, x - z) ≤ C e^{|x|} exp(-|z|)`. -/
theorem integrable_heatKernel_mul_of_weightedLp {p : ℝ} (hp : 1 ≤ p) {F : Vec d → ℝ}
    (hFm : AEStronglyMeasurable F volume)
    (hF : Integrable (fun x => Real.exp (-euclideanNorm x) * |F x| ^ p)) {c : ℝ} (hc : 0 < c)
    (x : Vec d) : Integrable (fun z => euclideanHeatKernel c (x - z) * F z) := by
  set M := (4 * Real.pi * c) ^ (-(d : ℝ) / 2) * Real.exp c * Real.exp (euclideanNorm x) with hM
  refine (((integrable_euclideanHeatKernel hc).comp_sub_left x).add (hF.const_mul M)).mono'
    (((continuous_euclideanHeatKernel c).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hFm)
    (Eventually.of_forall fun z => ?_)
  have hK0 := euclideanHeatKernel_nonneg hc.le (x - z)
  have hKle : euclideanHeatKernel c (x - z) ≤ M * Real.exp (-euclideanNorm z) := by
    have he : Real.exp (-euclideanNorm (x - z)) ≤
        Real.exp (euclideanNorm x) * Real.exp (-euclideanNorm z) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [euclideanNorm_le_add_sub x z])
    calc euclideanHeatKernel c (x - z)
        ≤ (4 * Real.pi * c) ^ (-(d : ℝ) / 2) * Real.exp c * Real.exp (-euclideanNorm (x - z)) :=
          euclideanHeatKernel_le_mul_expWeight hc (x - z)
      _ ≤ (4 * Real.pi * c) ^ (-(d : ℝ) / 2) * Real.exp c *
            (Real.exp (euclideanNorm x) * Real.exp (-euclideanNorm z)) := by gcongr
      _ = M * Real.exp (-euclideanNorm z) := by rw [hM]; ring
  have h1 := abs_le_one_add_abs_rpow hp (F z)
  have hFp := Real.rpow_nonneg (abs_nonneg (F z)) p
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK0]
  show euclideanHeatKernel c (x - z) * |F z| ≤
    euclideanHeatKernel c (x - z) + M * (Real.exp (-euclideanNorm z) * |F z| ^ p)
  calc euclideanHeatKernel c (x - z) * |F z|
      ≤ euclideanHeatKernel c (x - z) * (1 + |F z| ^ p) := by gcongr
    _ = euclideanHeatKernel c (x - z) + euclideanHeatKernel c (x - z) * |F z| ^ p := by ring
    _ ≤ euclideanHeatKernel c (x - z) + M * Real.exp (-euclideanNorm z) * |F z| ^ p := by
        gcongr
    _ = _ := by ring

theorem integrable_mul_heatKernel_of_weightedLp {p : ℝ} (hp : 1 ≤ p) {F : Vec d → ℝ}
    (hFm : AEStronglyMeasurable F volume)
    (hF : Integrable (fun x => Real.exp (-euclideanNorm x) * |F x| ^ p)) {c : ℝ} (hc : 0 < c) :
    Integrable (fun x => F x * euclideanHeatKernel c x) := by
  refine (integrable_heatKernel_mul_of_weightedLp hp hFm hF hc 0).congr
    (Eventually.of_forall fun z => ?_)
  simp only [zero_sub, euclideanHeatKernel_neg, mul_comm]

/-- `exp(-‖x‖²/16) ≤ e^{4d} exp(-|x|)` (`|x|² ≤ d ‖x‖²` for the sup norm `‖x‖`). -/
theorem exp_neg_norm_sq_le_expWeight (x : Vec d) :
    Real.exp (-(‖x‖ ^ 2) / 16) ≤ Real.exp (4 * d) * expWeight x := by
  rw [expWeight, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 := euclideanSq_le_card_mul_norm_sq x
  have h2 := sq_euclideanNorm x
  have hr := euclideanNorm_nonneg x
  set r := euclideanNorm x
  set a := ‖x‖
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have key : r ≤ a ^ 2 / 16 + 4 * d := by
    rcases hd.eq_or_lt with h0 | h0
    · rw [← h0] at h1
      have hr0 : r ≤ 0 := by nlinarith
      have ha0 : 0 ≤ a ^ 2 / 16 + 4 * (d : ℝ) := by positivity
      linarith
    · have h : 0 ≤ 16 * (d : ℝ) * (a ^ 2 / 16 + 4 * d - r) := by
        nlinarith [sq_nonneg (r - 8 * d)]
      have := (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < 16 * d)).mp h
      linarith
  linarith

/-- The Gaussian moment `∫ |F| exp(-‖x‖²/16) < ∞` of `integral_mul_heatTaylor`, for
`F ∈ L^p(Ψ)`. -/
theorem integrable_mul_exp_norm_sq_of_weightedLp {p : ℝ} (hp : 1 ≤ p) {F : Vec d → ℝ}
    (hFm : AEStronglyMeasurable F volume)
    (hF : Integrable (fun x => Real.exp (-euclideanNorm x) * |F x| ^ p)) :
    Integrable (fun x => F x * Real.exp (-(‖x‖ ^ 2) / 16)) := by
  have hc : Continuous fun x : Vec d => Real.exp (-(‖x‖ ^ 2) / 16) := by fun_prop
  refine ((integrable_expWeight.add hF).const_mul (Real.exp (4 * d))).mono'
    (hFm.mul hc.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  have h1 := abs_le_one_add_abs_rpow hp (F x)
  have h2 := exp_neg_norm_sq_le_expWeight x
  have he := (Real.exp_pos (-(‖x‖ ^ 2) / 16)).le
  have hFp := Real.rpow_nonneg (abs_nonneg (F x)) p
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg he]
  show |F x| * Real.exp (-(‖x‖ ^ 2) / 16) ≤
    Real.exp (4 * d) * (expWeight x + Real.exp (-euclideanNorm x) * |F x| ^ p)
  calc |F x| * Real.exp (-(‖x‖ ^ 2) / 16)
      ≤ (1 + |F x| ^ p) * (Real.exp (4 * d) * expWeight x) :=
        mul_le_mul h1 h2 he (by linarith)
    _ = _ := by rw [expWeight]; ring

/-- `∫ ‖Ψ |G|^p‖ₑ = ∫ Ψ ‖G‖ₑ^p`. -/
theorem lintegral_enorm_expWeight_rpow_eq {p : ℝ} (hp : 0 ≤ p) (G : Vec d → ℝ) :
    ∫⁻ x, ‖Real.exp (-euclideanNorm x) * |G x| ^ p‖ₑ =
      ∫⁻ x, ENNReal.ofReal (expWeight x) * ‖G x‖ₑ ^ p := by
  refine lintegral_congr fun x => ?_
  rw [expWeight, enorm_mul, Real.enorm_of_nonneg (Real.exp_pos _).le,
    Real.enorm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Real.enorm_eq_ofReal_abs,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp]

/-- The heat flow keeps `L^p(Ψ)` up to a constant: for `0 < a ≤ 1`,
`∫ Ψ |Φ(a) ∗ F|^p ≤ 2^{d/2} e² ∫ Ψ |F|^p` (`lintegral_expWeight_rpow_heatKernel_le`). -/
theorem lintegral_expWeight_heatSmooth_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {p : ℝ}
    (hp : 1 < p) {F : Vec d → ℝ} (hFm : Measurable F) :
    ∫⁻ x, ENNReal.ofReal (expWeight x) * ‖heatSmooth a F x‖ₑ ^ p ≤
      ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp 2) *
        ∫⁻ x, ENNReal.ofReal (expWeight x) * ‖F x‖ₑ ^ p :=
  (lintegral_mono fun x => mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
    (enorm_heatSmooth_le_lintegral a ha F x) (by linarith))).trans
    (lintegral_expWeight_rpow_heatKernel_le ha ha1 hp hFm.enorm)

theorem integrable_expWeight_rpow_heatSmooth {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {p : ℝ}
    (hp : 1 < p) {F : Vec d → ℝ} (hFm : Measurable F)
    (hF : Integrable (fun x => Real.exp (-euclideanNorm x) * |F x| ^ p)) :
    Integrable (fun x => Real.exp (-euclideanNorm x) * |heatSmooth a F x| ^ p) := by
  have hp0 : 0 ≤ p := by linarith
  refine ⟨((Real.continuous_exp.comp continuous_euclideanNorm.neg).measurable.mul
    ((continuous_abs.measurable.comp (stronglyMeasurable_heatSmooth hFm a).measurable).pow_const
      p)).aestronglyMeasurable, ?_⟩
  have hFi := hF.hasFiniteIntegral
  rw [HasFiniteIntegral, lintegral_enorm_expWeight_rpow_eq hp0] at hFi ⊢
  exact (lintegral_expWeight_heatSmooth_le ha ha1 hp hFm).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFi)

/-- **(D.22) for `F ∈ L^p(Ψ)`** (AKM.txt 29816-29832):
`∫ F (Φ(a + b) ∗ χ) = ∫ (Φ(a) ∗ F) (Φ(b) ∗ χ)` for `0 < a ≤ 1`, `b > 0`.
As `integral_mul_heatSmooth_add_eq` (AppD/RemarkD6Integer.lean), with the
Gaussian moments of `L^p(Ψ)` in place of those of `L²(Ψ)` (the class of (D.27) is `L^p(Ψ)`,
`p ∈ (1, ∞)`). -/
theorem integral_mul_heatSmooth_add_eq_Lp {p : ℝ} (hp : 1 < p) {F : Vec d → ℝ}
    (hFm : Measurable F) (hF : Integrable (fun x => Real.exp (-euclideanNorm x) * |F x| ^ p))
    {a b : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) {χ : Vec d → ℝ} (hχ : Continuous χ)
    (hcχ : HasCompactSupport χ) :
    ∫ x, F x * heatSmooth (a + b) χ x = ∫ x, heatSmooth a F x * heatSmooth b χ x := by
  have hab : 0 < a + b := add_pos ha hb
  rw [integral_mul_heatSmooth_comm hab hFm.aestronglyMeasurable
    (integrable_mul_heatKernel_of_weightedLp hp.le hFm.aestronglyMeasurable hF (by positivity))
    hχ hcχ]
  have hsg : ∀ y, heatSmooth (a + b) F y = heatSmooth b (heatSmooth a F) y := fun y => by
    rw [add_comm a b]
    exact heatSmooth_add_of_integrable hb ha hFm.aestronglyMeasurable y
      (integrable_heatKernel_mul_of_weightedLp hp.le hFm.aestronglyMeasurable hF (add_pos hb ha) y)
  simp_rw [hsg]
  rw [← integral_mul_heatSmooth_comm hb (stronglyMeasurable_heatSmooth hFm a).aestronglyMeasurable
    (integrable_mul_heatKernel_of_weightedLp hp.le
      (stronglyMeasurable_heatSmooth hFm a).aestronglyMeasurable
      (integrable_expWeight_rpow_heatSmooth ha ha1 hp hFm hF) (by positivity)) hχ hcχ]

/-- **Hölder's inequality with the weight** `Ψ^{1/p} Ψ^{-1/p}` (AKM.txt 29929-29937, localized):
`|∫ f g| ≤ ‖f‖_{L^p(Ψ)} ‖g‖_{L^q(Ψ^{1-q})}`. -/
theorem enorm_integral_mul_le_weighted {p q : ℝ} (hpq : p.HolderConjugate q) {f g : Vec d → ℝ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    ‖∫ x, f x * g x‖ₑ ≤
      (∫⁻ x, ENNReal.ofReal (expWeight x) * ‖f x‖ₑ ^ p) ^ (1 / p) *
        (∫⁻ x, ENNReal.ofReal (Real.exp ((q - 1) * euclideanNorm x)) * ‖g x‖ₑ ^ q) ^ (1 / q) := by
  have hp0 := hpq.pos
  have hq0 := hpq.symm.pos
  set wp : Vec d → ℝ≥0∞ := fun x => ENNReal.ofReal (expWeight x) with hwp
  set wq : Vec d → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp ((q - 1) * euclideanNorm x))
    with hwq
  have hwpm : Measurable wp := measurable_expWeight.ennreal_ofReal
  have hwqm : Measurable wq :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_euclideanNorm)).measurable
      |>.ennreal_ofReal
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
    ((hwpm.pow_const (1 / p)).aemeasurable.mul hf.enorm)
    ((hwqm.pow_const (1 / q)).aemeasurable.mul hg.enorm)
  have e0 : ∀ x, wp x ^ (1 / p) * ‖f x‖ₑ * (wq x ^ (1 / q) * ‖g x‖ₑ) = ‖f x‖ₑ * ‖g x‖ₑ :=
    fun x => by
      have := ofReal_expWeight_rpow_mul_rpow hpq x
      calc wp x ^ (1 / p) * ‖f x‖ₑ * (wq x ^ (1 / q) * ‖g x‖ₑ)
          = (wp x ^ (1 / p) * wq x ^ (1 / q)) * (‖f x‖ₑ * ‖g x‖ₑ) := by ring
        _ = _ := by rw [hwp, hwq, this, one_mul]
  have e1 : ∀ x, (wp x ^ (1 / p) * ‖f x‖ₑ) ^ p = wp x * ‖f x‖ₑ ^ p := fun x => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
  have e2 : ∀ x, (wq x ^ (1 / q) * ‖g x‖ₑ) ^ q = wq x * ‖g x‖ₑ ^ q := fun x => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
      ENNReal.rpow_one]
  simp only [Pi.mul_apply, e0, e1, e2] at h
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  simp_rw [enorm_mul]
  exact h

/-! ## The boundary terms `ρ^{(j)}(1)`, `j < k` -/

/-- **A boundary term** `ρ^{(j)}(1)` (AKM.txt 29960-29964, localized): `∫ F Φ(1) ∗ χ =
∫ (Φ(1/2) ∗ F) (Φ(1/2) ∗ χ)`, then Hölder's inequality with `Ψ^{1/p} Ψ^{-1/p}`. -/
theorem enorm_integral_mul_heatSmooth_one_le_weightedLp {p q : ℝ} (hpq : p.HolderConjugate q)
    {F : Vec d → ℝ} (hFm : Measurable F)
    (hF : Integrable (fun x => Real.exp (-euclideanNorm x) * |F x| ^ p)) {χ : Vec d → ℝ}
    (hχ : Continuous χ) (hcχ : HasCompactSupport χ) :
    ‖∫ x, F x * heatSmooth 1 χ x‖ₑ ≤
      (∫⁻ x, ENNReal.ofReal (expWeight x) * ‖heatSmooth (1 / 2) F x‖ₑ ^ p) ^ (1 / p) *
        (∫⁻ x, ENNReal.ofReal (Real.exp ((q - 1) * euclideanNorm x)) *
          ‖heatSmooth (1 / 2) χ x‖ₑ ^ q) ^ (1 / q) := by
  have h := integral_mul_heatSmooth_add_eq_Lp hpq.lt hFm hF (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) hχ hcχ
  rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at h
  rw [h]
  exact enorm_integral_mul_le_weighted hpq
    (stronglyMeasurable_heatSmooth hFm _).aestronglyMeasurable
    (stronglyMeasurable_heatSmooth hχ.measurable _).aestronglyMeasurable

/-- `∫ Ψ |Φ(1/2) ∗ F|^p ≤ 2^{d/2} e² ∫ Ψ |Φ(t) ∗ F|^p` for `t ∈ (1/4, 1/2)`:
`Φ(1/2) ∗ F = Φ(1/2 - t) ∗ (Φ(t) ∗ F)` and the contraction of `L^p(Ψ)`.

Filled gap (AKM.txt 29882-29891, "Since the heat kernel contracts L^p-norms"), in `L^p(Ψ)` as
Remark D.6 says (AKM.txt 30074-30076): the contraction holds there up to the constant
`2^{d/2} e²` (`lintegral_expWeight_rpow_heatKernel_le`, AppD/RemarkD6Local.lean). -/
theorem lintegral_expWeight_heatSmooth_half_le {p : ℝ} (hp : 1 < p) {F : Vec d → ℝ}
    (hFm : Measurable F) (hF : Integrable (fun x => Real.exp (-euclideanNorm x) * |F x| ^ p))
    {t : ℝ} (ht : t ∈ Ioo (1 / 4 : ℝ) (1 / 2)) :
    ∫⁻ x, ENNReal.ofReal (expWeight x) * ‖heatSmooth (1 / 2) F x‖ₑ ^ p ≤
      ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp 2) *
        ∫⁻ x, ENNReal.ofReal (expWeight x) * ‖heatSmooth t F x‖ₑ ^ p := by
  have ht0 : 0 < t := by linarith [ht.1]
  have hs : 0 < 1 / 2 - t := by linarith [ht.2]
  have h1 : ∀ x, heatSmooth (1 / 2) F x = heatSmooth (1 / 2 - t) (heatSmooth t F) x :=
    fun x => by
      have h := heatSmooth_add_of_integrable hs ht0 hFm.aestronglyMeasurable x
        (integrable_heatKernel_mul_of_weightedLp hp.le hFm.aestronglyMeasurable hF
          (add_pos hs ht0) x)
      rwa [sub_add_cancel] at h
  simp_rw [h1]
  exact lintegral_expWeight_heatSmooth_le hs (by linarith [ht.1]) hp
    (stronglyMeasurable_heatSmooth hFm t).measurable

/-- **The time `τ ∈ (1/4, 1/2)`** (AKM.txt 29871-29879): if `A₀ ≤ c A(t)` for every
`t ∈ (1/4, 1/2)`, then `A₀ ≤ 4^{a+1} c ∫_0^1 t^a A(t) dt/t` (the average over `(1/4, 1/2)`). -/
theorem le_lintegral_weight_of_quarter {A : ℝ → ℝ≥0∞} {A₀ c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hA : ∀ t ∈ Ioo (1 / 4 : ℝ) (1 / 2), A₀ ≤ c * A t) {a : ℝ} (ha : 0 < a) :
    A₀ ≤ ENNReal.ofReal (4 ^ (a + 1)) * c *
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ a / t) * A t := by
  have hw : ∀ t ∈ Ioo (1 / 4 : ℝ) (1 / 2),
      ENNReal.ofReal ((1 / 4) ^ a) ≤ ENNReal.ofReal (t ^ a / t) := by
    intro t ht
    refine ENNReal.ofReal_le_ofReal ?_
    have ht0 : 0 < t := by linarith [ht.1]
    calc (1 / 4 : ℝ) ^ a ≤ t ^ a := Real.rpow_le_rpow (by norm_num) ht.1.le ha.le
      _ ≤ t ^ a / t := le_div_self (by positivity) ht0 (by linarith [ht.2])
  have hint : ENNReal.ofReal ((1 / 4) ^ a) * A₀ * ENNReal.ofReal (1 / 4) ≤
      c * ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ a / t) * A t := by
    calc ENNReal.ofReal ((1 / 4) ^ a) * A₀ * ENNReal.ofReal (1 / 4)
        = ∫⁻ t in Ioo (1 / 4 : ℝ) (1 / 2), ENNReal.ofReal ((1 / 4) ^ a) * A₀ := by
          rw [setLIntegral_const, Real.volume_Ioo]
          norm_num
      _ ≤ ∫⁻ t in Ioo (1 / 4 : ℝ) (1 / 2), ENNReal.ofReal (t ^ a / t) * (c * A t) :=
          setLIntegral_mono' measurableSet_Ioo fun t ht => mul_le_mul' (hw t ht) (hA t ht)
      _ = c * ∫⁻ t in Ioo (1 / 4 : ℝ) (1 / 2), ENNReal.ofReal (t ^ a / t) * A t := by
          rw [← lintegral_const_mul' _ _ hc]
          exact lintegral_congr fun t => by ring
      _ ≤ c * ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ a / t) * A t :=
          mul_le_mul' le_rfl (lintegral_mono_set fun t ht =>
            ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hk : (4 : ℝ) ^ (a + 1) * (1 / 4) ^ a * (1 / 4) = 1 := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
    have h4 : (4 : ℝ) ^ a * (1 / 4) ^ a = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    linear_combination h4
  calc A₀ = ENNReal.ofReal (4 ^ (a + 1) * (1 / 4) ^ a * (1 / 4)) * A₀ := by
        rw [hk, ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal (4 ^ (a + 1)) *
          (ENNReal.ofReal ((1 / 4) ^ a) * A₀ * ENNReal.ofReal (1 / 4)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        ring
    _ ≤ ENNReal.ofReal (4 ^ (a + 1)) *
          (c * ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ a / t) * A t) :=
        mul_le_mul' le_rfl hint
    _ = _ := by ring

/-! ## The test side of the remainder -/

/-- **The test side of the remainder** (AKM.txt 29944-29958 and 30098-30110), in
`L^q(Ψ^{1-q})`: `∫_0^{1/2} t^b ∫ exp((q - 1)|x|) |Φ(t) ∗ Δ^K ψ|^q dx dt/t ≤ T`,
`b = q(2K - (m + β))/2`, for the tests with `‖ψ‖_{L¹} ≤ V` and `[ψ]_{W^{m+β,q}(ℝ^d)} ≤ Z`:
Proposition D.2, (D.4) (`propositionD2_fractional`, with `2K > m` derivatives) where the weight is
at most `exp(2(q - 1))`, and the Gaussian decay of the kernel away from `B₂`
(`abs_heatSmooth_iterLaplacian_le_far_of_L1`). -/
theorem lintegral_remainder_test_fractional_le (m K : ℕ) (hmK : m < 2 * K) {β q : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1) (hq : 1 < q) (V : ℝ) (hV0 : 0 ≤ V) (Z : ℝ≥0∞) (hZ : Z ≠ ⊤) :
    ∃ T : ℝ≥0∞, T ≠ ⊤ ∧ ∀ ψ : Vec d → ℝ, IsSpatialTest (originBall d 1) ψ →
      ∫ y, ‖ψ y‖ ≤ V →
      fractionalSobolevSeminorm m β q (fun l => l.foldr coordinateDerivative ψ) ≤ Z →
      ∫⁻ t in Ioc (0 : ℝ) (1 / 2),
        ENNReal.ofReal (t ^ (q * (((2 * K : ℕ) : ℝ) - (m + β)) / 2) / t) *
          ∫⁻ x, ENNReal.ofReal (Real.exp ((q - 1) * euclideanNorm x)) *
            ‖heatSmooth t (iterLaplacian K ψ) x‖ₑ ^ q ≤ T := by
  have hq0 : 0 < q := by linarith
  obtain ⟨C₂, hC₂, hD2q⟩ := propositionD2_fractional (d := d) m hβ hβ1 (k := 2 * K) hmK
  have hD2 := hD2q q hq
  obtain ⟨D, hD0, hfar⟩ := abs_heatSmooth_iterLaplacian_le_far_of_L1 (d := d) K
  set b : ℝ := q * (((2 * K : ℕ) : ℝ) - (m + β)) / 2 with hb
  have hb0 : 0 < b := by
    have h1 : m + 1 ≤ 2 * K := hmK
    have h2 : (m : ℝ) + 1 ≤ ((2 * K : ℕ) : ℝ) := by exact_mod_cast h1
    exact div_pos (mul_pos hq0 (by linarith)) two_pos
  have hTw : ∫⁻ t in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (t ^ b / t) ≠ ⊤ := by
    have hi : IntegrableOn (fun t : ℝ => t ^ (b - 1)) (Ioc 0 (1 / 2)) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).1
    refine (lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_)
      hi.lintegral_lt_top).ne
    rw [Real.rpow_sub_one ht.1.ne']
  set E : ℝ := ∫ x : Vec d, Real.exp (-(euclideanSq x) / (4 * (16 / q))) with hE
  have hEi : Integrable (fun x : Vec d => Real.exp (-(euclideanSq x) / (4 * (16 / q)))) :=
    integrable_exp_neg_euclideanSq_div (by positivity)
  have hE0 : 0 ≤ E := integral_nonneg fun x => (Real.exp_pos _).le
  set Kf : ℝ := (D * V) ^ q * Real.exp (16 * (q - 1) ^ 2 / q) with hKf
  have hKf0 : 0 ≤ Kf := mul_nonneg (Real.rpow_nonneg (mul_nonneg hD0 hV0) _) (Real.exp_pos _).le
  set c₀ : ℝ≥0∞ := ENNReal.ofReal (Real.exp (2 * (q - 1))) * ENNReal.ofReal ((d : ℝ) ^ K) ^ q
    with hc₀
  have hc₀t : c₀ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top)
  refine ⟨c₀ * (ENNReal.ofReal C₂ * Z) ^ q +
    (∫⁻ t in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (t ^ b / t)) * ENNReal.ofReal (Kf * E),
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hc₀t (ENNReal.rpow_ne_top_of_nonneg hq0.le
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ)), ENNReal.mul_ne_top hTw ENNReal.ofReal_ne_top⟩,
    fun ψ hψ hL1 hψZ => ?_⟩
  set G : ℝ → ℝ≥0∞ := fun t => ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq (2 * K) t ψ x)) ^ q
    with hG
  have hgm : Measurable fun x : Vec d =>
      ENNReal.ofReal (Kf * Real.exp (-(euclideanSq x) / (4 * (16 / q)))) :=
    (measurable_const.mul (Real.continuous_exp.comp
      (continuous_euclideanSq.neg.div_const _)).measurable).ennreal_ofReal
  have hgauss : ∫⁻ x : Vec d, ENNReal.ofReal (Kf * Real.exp (-(euclideanSq x) / (4 * (16 / q)))) =
      ENNReal.ofReal (Kf * E) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hEi.const_mul Kf)
      (Eventually.of_forall fun x => mul_nonneg hKf0 (Real.exp_pos _).le), integral_const_mul, hE]
  have hpt : ∀ t ∈ Ioc (0 : ℝ) (1 / 2),
      ∫⁻ x, ENNReal.ofReal (Real.exp ((q - 1) * euclideanNorm x)) *
        ‖heatSmooth t (iterLaplacian K ψ) x‖ₑ ^ q ≤ c₀ * G t + ENNReal.ofReal (Kf * E) := by
    intro t ht
    have hxpt : ∀ x, ENNReal.ofReal (Real.exp ((q - 1) * euclideanNorm x)) *
        ‖heatSmooth t (iterLaplacian K ψ) x‖ₑ ^ q ≤
        c₀ * ENNReal.ofReal (Real.sqrt (heatGradSq (2 * K) t ψ x)) ^ q +
          ENNReal.ofReal (Kf * Real.exp (-(euclideanSq x) / (4 * (16 / q)))) := by
      intro x
      set h := heatSmooth t (iterLaplacian K ψ) x with hh
      by_cases hx : 4 ≤ euclideanSq x
      · refine le_add_left ?_
        have hb' := hfar ψ hψ V hV0 hL1 t ht.1 (by linarith [ht.2]) x hx
        have h2 : |h| ^ q ≤ ((D * V) ^ 2 * Real.exp (-(euclideanSq x) / 16)) ^ (q / 2) := by
          rw [show |h| ^ q = (|h| ^ 2) ^ (q / 2) by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; congr 1; push_cast; ring]
          refine Real.rpow_le_rpow (sq_nonneg _) ?_ (by positivity)
          calc |h| ^ 2 ≤ (D * V * Real.exp (-(euclideanSq x) / 32)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hb' 2
            _ = _ := by
                rw [mul_pow, sq (Real.exp _), ← Real.exp_add,
                  show -(euclideanSq x) / 32 + -(euclideanSq x) / 32 = -(euclideanSq x) / 16 by
                    ring]
        rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        calc Real.exp ((q - 1) * euclideanNorm x) * |h| ^ q
            ≤ Real.exp ((q - 1) * euclideanNorm x) *
                ((D * V) ^ 2 * Real.exp (-(euclideanSq x) / 16)) ^ (q / 2) :=
              mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
          _ ≤ _ := by rw [hKf]; exact exp_mul_rpow_le_of_far hq (mul_nonneg hD0 hV0) x
      · refine le_add_right ?_
        push Not at hx
        have hx2 : euclideanNorm x < 2 := by
          have h := sq_euclideanNorm x
          nlinarith [euclideanNorm_nonneg x]
        have h1 : Real.exp ((q - 1) * euclideanNorm x) ≤ Real.exp (2 * (q - 1)) :=
          Real.exp_le_exp.2 (by nlinarith)
        have hn : ‖h‖ₑ ≤ ENNReal.ofReal ((d : ℝ) ^ K) *
            ENNReal.ofReal (Real.sqrt (heatGradSq (2 * K) t ψ x)) := by
          rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (abs_heatSmooth_iterLaplacian_le hψ.1 hψ.2.1 ht.1 K x)
        calc ENNReal.ofReal (Real.exp ((q - 1) * euclideanNorm x)) * ‖h‖ₑ ^ q
            ≤ ENNReal.ofReal (Real.exp (2 * (q - 1))) * (ENNReal.ofReal ((d : ℝ) ^ K) *
                ENNReal.ofReal (Real.sqrt (heatGradSq (2 * K) t ψ x))) ^ q :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal h1) (ENNReal.rpow_le_rpow hn hq0.le)
          _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, hc₀, mul_assoc]
    calc _ ≤ ∫⁻ x, (c₀ * ENNReal.ofReal (Real.sqrt (heatGradSq (2 * K) t ψ x)) ^ q +
          ENNReal.ofReal (Kf * Real.exp (-(euclideanSq x) / (4 * (16 / q))))) :=
          lintegral_mono hxpt
      _ = c₀ * G t + ENNReal.ofReal (Kf * E) := by
          rw [lintegral_add_right _ hgm, lintegral_const_mul' _ _ hc₀t, hgauss]
  have hwm : Measurable fun t : ℝ => ENNReal.ofReal (t ^ b / t) :=
    ((measurable_id.pow_const b).div measurable_id).ennreal_ofReal
  have hGq : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ b / t) * G t ≤
      (ENNReal.ofReal C₂ * Z) ^ q := by
    have h := (hD2 ψ _ (isSobolevFamilyLp_of_smooth q m hψ.1 hψ.2.1)).trans
      (mul_le_mul' le_rfl hψZ)
    calc _ = ((∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ b / t) * G t) ^ (1 / q)) ^ q := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
      _ ≤ _ := ENNReal.rpow_le_rpow h hq0.le
  calc _ ≤ ∫⁻ t in Ioc (0 : ℝ) (1 / 2), (c₀ * (ENNReal.ofReal (t ^ b / t) * G t) +
          ENNReal.ofReal (t ^ b / t) * ENNReal.ofReal (Kf * E)) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
        calc _ ≤ ENNReal.ofReal (t ^ b / t) * (c₀ * G t + ENNReal.ofReal (Kf * E)) :=
              mul_le_mul' le_rfl (hpt t ht)
          _ = _ := by ring
    _ = c₀ * (∫⁻ t in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (t ^ b / t) * G t) +
          (∫⁻ t in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (t ^ b / t)) *
            ENNReal.ofReal (Kf * E) := by
        rw [lintegral_add_right _ (hwm.mul_const _), lintegral_const_mul' _ _ hc₀t,
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by
        gcongr
        exact (lintegral_mono_set Ioc_subset_Ioi_self).trans hGq

/-! ## The zero extension from `B₁` -/

/-- **The zero extension bound for `βq > 1`**, worded as
`fractionalSeminorm_rpow_le_of_test_of_lt_one` (AppD/FractionalHardy.lean):
for `β ∈ (0, 1)`, `q > 1`, `βq > 1` there is `C < ∞` with
`[h]^q_{W^{β,q}(ℝ^d)} ≤ C (‖h‖^q_{L^q(B₁)} + [h]^q_{W^{β,q}(B₁)})` for every `h ∈ C_c^∞(B₁)`.

Filled gap (AKM.txt 30096-30097): the zero extension bound behind "localize in (D.22)", proved for
`βq < 1` in FractionalHardy.lean, and for `βq > 1` in FractionalHardyGT1.lean (`zeroExtensionBoundGT1`).
At `βq = 1` it does not hold (STATEMENT ERRATUM D6-frac, AppD/RemarkD6Statements.lean). -/
def ZeroExtensionBoundGT1 (d : ℕ) : Prop :=
  1 ≤ d → ∀ β q : ℝ, 0 < β → β < 1 → 1 < q → 1 < β * q →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ h : Vec d → ℝ, IsSpatialTest (originBall d 1) h →
      fractionalSeminorm β q h ^ q ≤
        C * ((∫⁻ x in originBall d 1, ENNReal.ofReal (|h x| ^ q)) +
          fractionalSeminormOn β (ENNReal.ofReal q) (originBall d 1) h ^ q)

/-- The zero extension bound for every `βq ≠ 1`: `βq < 1` is
`fractionalSeminorm_rpow_le_of_test_of_lt_one`, `βq > 1` is the hypothesis; in `d = 0` the
seminorm vanishes. -/
theorem fractionalSeminorm_rpow_le_of_test (hZ : ZeroExtensionBoundGT1 d) {β q : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hq : 1 < q) (hβq : β * q ≠ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ h : Vec d → ℝ, IsSpatialTest (originBall d 1) h →
      fractionalSeminorm β q h ^ q ≤
        C * ((∫⁻ x in originBall d 1, ENNReal.ofReal (|h x| ^ q)) +
          fractionalSeminormOn β (ENNReal.ofReal q) (originBall d 1) h ^ q) := by
  have hq0 : 0 < q := by linarith
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, ENNReal.zero_ne_top, fun h _ => ?_⟩
    have h0 : ∀ x y : Vec 0, |h x - h y| ^ q = 0 := fun x y => by
      rw [Subsingleton.elim x y, sub_self, abs_zero, Real.zero_rpow hq0.ne']
    have hs : fractionalSeminorm β q h = 0 := by
      unfold fractionalSeminorm
      simp only [h0, zero_div, ENNReal.ofReal_zero, lintegral_zero, mul_zero]
      exact ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq0)
    rw [hs, ENNReal.zero_rpow_of_pos hq0, zero_mul]
  · rcases lt_or_gt_of_ne hβq with hlt | hgt
    · exact fractionalSeminorm_rpow_le_of_test_of_lt_one hd hβ0 hβ1 hq hlt
    · exact hZ hd β q hβ0 hβ1 hq hgt

/-- A derivative of the top order in (B.3): `‖∂_w g‖_{L^q(U)} ≤ ‖g‖_{W^{α,q}(U)}`, `|w| = ⌊α⌋`. -/
theorem eLpNorm_foldr_floor_le_sobolevNormOn (α q : ℝ) (U : Set (Vec d)) (g : Vec d → ℝ)
    (w : Fin ⌊α⌋₊ → Fin d) :
    eLpNorm ((List.ofFn w).foldr coordinateDerivative g) (ENNReal.ofReal q) (volume.restrict U) ≤
      sobolevNormOn α q U g := by
  unfold sobolevNormOn
  refine le_trans ?_ le_self_add
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ w : Fin j → Fin d,
    eLpNorm ((List.ofFn w).foldr coordinateDerivative g) (ENNReal.ofReal q) (volume.restrict U))
    (fun _ _ => bot_le) (Finset.self_mem_range_succ ⌊α⌋₊))
  exact Finset.single_le_sum (f := fun w : Fin ⌊α⌋₊ → Fin d =>
    eLpNorm ((List.ofFn w).foldr coordinateDerivative g) (ENNReal.ofReal q) (volume.restrict U))
    (fun _ _ => bot_le) (Finset.mem_univ w)

/-- The seminorm term of (B.3): `[∂_w g]_{W^{α-⌊α⌋,q}(U)} ≤ ‖g‖_{W^{α,q}(U)}` for `α ∉ ℕ`. -/
theorem fractionalSeminormOn_le_sobolevNormOn {α : ℝ} (hαn : α ≠ (⌊α⌋₊ : ℝ)) (q : ℝ)
    (U : Set (Vec d)) (g : Vec d → ℝ) (w : Fin ⌊α⌋₊ → Fin d) :
    fractionalSeminormOn (α - ⌊α⌋₊) (ENNReal.ofReal q) U
        ((List.ofFn w).foldr coordinateDerivative g) ≤ sobolevNormOn α q U g := by
  unfold sobolevNormOn
  rw [ite_eq_right hαn]
  refine le_trans ?_ le_add_self
  exact Finset.single_le_sum (f := fun w : Fin ⌊α⌋₊ → Fin d => fractionalSeminormOn (α - ⌊α⌋₊)
    (ENNReal.ofReal q) U ((List.ofFn w).foldr coordinateDerivative g)) (fun _ _ => bot_le)
    (Finset.mem_univ w)

/-- **The seminorm of (D.4) on `ℝ^d` of the tests** (the localization, AKM.txt 30096-30097):
for `ψ ∈ C_c^∞(B₁)` in the unit ball of `W^{α,q}(B₁)`, `α = m + β ∉ ℕ`, `βq ≠ 1`,
`∑_{|w| = m} [∂_w ψ]_{W^{β,q}(ℝ^d)} ≤ Z`, by the zero extension bound for each `∂_w ψ`. -/
theorem fractionalSobolevSeminorm_le_of_sobolevNormOn (hZ : ZeroExtensionBoundGT1 d) {α : ℝ}
    (hα : 0 < α) (hαn : α ≠ (⌊α⌋₊ : ℝ)) {q : ℝ} (hq : 1 < q) (hβq : (α - ⌊α⌋₊) * q ≠ 1) :
    ∃ Z : ℝ≥0∞, Z ≠ ⊤ ∧ ∀ ψ : Vec d → ℝ, IsSpatialTest (originBall d 1) ψ →
      sobolevNormOn α q (originBall d 1) ψ ≤ 1 →
      fractionalSobolevSeminorm ⌊α⌋₊ (α - ⌊α⌋₊) q
        (fun l => l.foldr coordinateDerivative ψ) ≤ Z := by
  have hq0 : 0 < q := by linarith
  have hβ0 : 0 < α - ⌊α⌋₊ := sub_pos.mpr (lt_of_le_of_ne (Nat.floor_le hα.le) (Ne.symm hαn))
  have hβ1 : α - ⌊α⌋₊ < 1 := by linarith [Nat.lt_floor_add_one α]
  obtain ⟨C, hC, hb⟩ := fractionalSeminorm_rpow_le_of_test hZ hβ0 hβ1 hq hβq
  refine ⟨(d : ℝ≥0∞) ^ ⌊α⌋₊ * (C * 2) ^ (1 / q), ENNReal.mul_ne_top
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top d)) (ENNReal.rpow_ne_top_of_nonneg
      (one_div_pos.mpr hq0).le (ENNReal.mul_ne_top hC ENNReal.ofNat_ne_top)), fun ψ hψ hψn => ?_⟩
  unfold fractionalSobolevSeminorm
  refine (Finset.sum_le_sum (g := fun _ => (C * 2) ^ (1 / q)) fun w _ => ?_).trans
    (le_of_eq ?_)
  swap
  · simp [Finset.card_univ]
  show fractionalSeminorm (α - ⌊α⌋₊) q ((List.ofFn w).foldr coordinateDerivative ψ) ≤
    (C * 2) ^ (1 / q)
  set h := (List.ofFn w).foldr coordinateDerivative ψ with hh
  have hht : IsSpatialTest (originBall d 1) h :=
    ⟨foldr_coordinateDerivative_contDiff hψ.1 _,
      hasCompactSupport_foldr_coordinateDerivative hψ.2.1 _,
      (tsupport_foldr_coordinateDerivative_subset ψ _).trans hψ.2.2⟩
  have hL : ∫⁻ x in originBall d 1, ENNReal.ofReal (|h x| ^ q) ≤ 1 := by
    have he := (eLpNorm_foldr_floor_le_sobolevNormOn α q (originBall d 1) ψ w).trans hψn
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
      ENNReal.ofReal_ne_top hht.1.continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le] at he
    have he2 := ENNReal.rpow_le_rpow he hq0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
      ENNReal.one_rpow] at he2
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) he2
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
  have hS : fractionalSeminormOn (α - ⌊α⌋₊) (ENNReal.ofReal q) (originBall d 1) h ^ q ≤ 1 :=
    ENNReal.rpow_le_one ((fractionalSeminormOn_le_sobolevNormOn hαn q _ ψ w).trans hψn) hq0.le
  have h2 : fractionalSeminorm (α - ⌊α⌋₊) q h ^ q ≤ C * 2 :=
    (hb h hht).trans (mul_le_mul' le_rfl ((add_le_add hL hS).trans_eq one_add_one_eq_two))
  calc fractionalSeminorm (α - ⌊α⌋₊) q h
      = (fractionalSeminorm (α - ⌊α⌋₊) q h ^ q) ^ (1 / q) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
    _ ≤ _ := ENNReal.rpow_le_rpow h2 (one_div_pos.mpr hq0).le

/-! ## Remark D.6, (D.27) -/

/-- **The pathwise bound of the pairing** (Proposition D.1 for `α ∉ ℕ`, Step 1, AKM.txt
29916-29966, localized as in Remark D.6, AKM.txt 30096-30124): for a test `ψ` in the unit ball of
`W^{α,q}(B₁)`, `q = p/(p - 1)`, `|∫ F ψ| ≤ K (∫_0^1 t^{pα/2} ‖Φ(t) ∗ F‖^p_{L^p(Ψ)} dt/t)^{1/p}`.
The Taylor formula (D.21) has the order `k = ⌊m/2⌋ + 1` (AKM.txt 29921); the terms `j < k`
(AKM.txt 29960-29964) are `enorm_integral_mul_heatSmooth_one_le_weightedLp` with the time
`τ ∈ (1/4, 1/2)`; the remainder (AKM.txt 29923-29958) is (D.22), Hölder in `x` with the weight,
Hölder in `t` (`lintegral_Ioc_mul_rpow_le`) and `lintegral_remainder_test_fractional_le`. -/
theorem enorm_integral_mul_le_heatFlow_Lp (hZ : ZeroExtensionBoundGT1 d) {α : ℝ} (hα : 0 < α)
    (hαn : α ≠ (⌊α⌋₊ : ℝ)) {p : ℝ} (hp : 1 < p) (hβq : (α - ⌊α⌋₊) * (p / (p - 1)) ≠ 1) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ F : Vec d → ℝ, Measurable F →
      Integrable (fun x => Real.exp (-euclideanNorm x) * |F x| ^ p) →
      ∀ ψ : Vec d → ℝ, IsSpatialTest (originBall d 1) ψ →
      sobolevNormOn α (p / (p - 1)) (originBall d 1) ψ ≤ 1 →
      ‖∫ x, F x * ψ x‖ₑ ≤ K *
        (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (p * α / 2) / t) *
          ∫⁻ x, ENNReal.ofReal (expWeight x) * ‖heatSmooth t F x‖ₑ ^ p) ^ (1 / p) := by
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  set q := p / (p - 1) with hqdef
  have hq : 1 < q := hpq.symm.lt
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hpne : p ≠ 0 := hp0.ne'
  have hqne : q ≠ 0 := hq0.ne'
  have hp' : (0 : ℝ) ≤ 1 / p := hpq.one_div_nonneg
  have hq' : (0 : ℝ) ≤ 1 / q := hpq.symm.one_div_nonneg
  have hβ0 : 0 < α - ⌊α⌋₊ := sub_pos.mpr (lt_of_le_of_ne (Nat.floor_le hα.le) (Ne.symm hαn))
  have hβ1 : α - ⌊α⌋₊ < 1 := by linarith [Nat.lt_floor_add_one α]
  set m := ⌊α⌋₊ with hm
  set β := α - m with hβ
  set n := m / 2 with hn
  have hmn : m < 2 * (n + 1) := by omega
  have hαmβ : α = m + β := by rw [hβ]; ring
  obtain ⟨Z, hZt, hZb⟩ := fractionalSobolevSeminorm_le_of_sobolevNormOn hZ hα hαn hq hβq
  set V : ℝ := (volume (originBall d 1) ^ (1 - 1 / q)).toReal with hV
  obtain ⟨T, hT, hTb⟩ := lintegral_remainder_test_fractional_le (d := d) m (n + 1) hmn hβ0 hβ1 hq
    V ENNReal.toReal_nonneg Z hZt
  have hB := fun k : ℕ => lintegral_boundary_test_weighted_le (d := d) α k hq
  choose CB hCB0 hCB using hB
  set a : ℝ := p * α / 2 with ha
  set b : ℝ := q * (((2 * (n + 1) : ℕ) : ℝ) - (m + β)) / 2 with hb
  have ha0 : 0 < a := div_pos (mul_pos hp0 hα) two_pos
  have hab : a / p + b / q = (n : ℝ) + 1 := by
    have e1 : a / p = α / 2 := by rw [ha, div_eq_iff hpne]; ring
    have e2 : b / q = (((2 * (n + 1) : ℕ) : ℝ) - (m + β)) / 2 := by
      rw [hb, div_eq_iff hqne]; ring
    rw [e1, e2, hαmβ]
    push_cast
    ring
  set H0 : ℝ≥0∞ := ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp 2) with hH0
  set W : ℝ≥0∞ := ENNReal.ofReal (4 ^ (a + 1)) * H0 with hW
  have hWt : W ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine ⟨(∑ k ∈ Finset.range (n + 1), W ^ (1 / p) * ENNReal.ofReal (CB k) ^ (1 / q)) +
    ENNReal.ofReal (2 ^ a) ^ (1 / p) * (ENNReal.ofReal (2 ^ b) * T) ^ (1 / q), ?_,
    fun F hFm hF ψ hψ hψn => ?_⟩
  · refine ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun k _ => ?_, ?_⟩
    · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp' hWt)
        (ENNReal.rpow_ne_top_of_nonneg hq' ENNReal.ofReal_ne_top)
    · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp' ENNReal.ofReal_ne_top)
        (ENNReal.rpow_ne_top_of_nonneg hq' (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT))
  set S : ℝ≥0∞ := ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ a / t) *
    ∫⁻ x, ENNReal.ofReal (expWeight x) * ‖heatSmooth t F x‖ₑ ^ p with hS
  have hhalf : ∫⁻ x, ENNReal.ofReal (expWeight x) * ‖heatSmooth (1 / 2) F x‖ₑ ^ p ≤ W * S :=
    le_lintegral_weight_of_quarter (A := fun t => ∫⁻ x, ENNReal.ofReal (expWeight x) *
      ‖heatSmooth t F x‖ₑ ^ p) ENNReal.ofReal_ne_top
      (fun t ht => lintegral_expWeight_heatSmooth_half_le hp hFm hF ht) ha0
  have hsupp : ∀ z ∈ tsupport ψ, ‖z‖ ≤ 1 := fun z hz =>
    (norm_lt_one_of_mem_originBall (hψ.2.2 hz)).le
  have hsm := iterLaplacian_smooth hψ.1 hψ.2.1
  have hL1 := integral_norm_le_of_sobolevNormOn hq hψ hψn
  rw [integral_mul_heatTaylor hFm.aestronglyMeasurable
    (integrable_mul_exp_norm_sq_of_weightedLp hp.le hFm.aestronglyMeasurable hF) hψ.1 hψ.2.1
    hsupp n, add_mul, Finset.sum_mul]
  refine enorm_sub_le.trans (add_le_add ?_ ?_)
  · -- the terms `ρ^{(j)}(1)`, `j < k`
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [enorm_mul]
    have hcoef : ‖(-1 : ℝ) ^ k / (Nat.factorial k : ℝ)‖ₑ ≤ 1 := by
      rw [Real.enorm_eq_ofReal_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (by positivity : (0 : ℝ) < Nat.factorial k), ENNReal.ofReal_le_one]
      exact div_le_one_of_le₀
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)) (by positivity)
    have hb' := enorm_integral_mul_heatSmooth_one_le_weightedLp hpq hFm hF (hsm k).1.continuous
      (hsm k).2
    calc ‖(-1 : ℝ) ^ k / (Nat.factorial k : ℝ)‖ₑ *
          ‖∫ x, F x * heatSmooth 1 (iterLaplacian k ψ) x‖ₑ
        ≤ 1 * ((W * S) ^ (1 / p) * ENNReal.ofReal (CB k) ^ (1 / q)) := by
          refine mul_le_mul' hcoef (hb'.trans (mul_le_mul' ?_ ?_))
          · exact ENNReal.rpow_le_rpow hhalf hp'
          · exact ENNReal.rpow_le_rpow (hCB k ψ hψ hψn) hq'
      _ = _ := by
          rw [one_mul, ENNReal.mul_rpow_of_nonneg _ _ hp']
          ring
  · -- the remainder `∫_0^1 s^n ρ^{(n+1)}(s) ds`
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    set A : ℝ → ℝ≥0∞ := fun r => ∫⁻ x, ENNReal.ofReal (expWeight x) * ‖heatSmooth r F x‖ₑ ^ p
      with hA
    set Bf : ℝ → ℝ≥0∞ := fun r => ∫⁻ x, ENNReal.ofReal (Real.exp ((q - 1) * euclideanNorm x)) *
      ‖heatSmooth r (iterLaplacian (n + 1) ψ) x‖ₑ ^ q with hBf
    set B : ℝ → ℝ≥0∞ := (Ioc (0 : ℝ) (1 / 2)).indicator Bf with hB
    have hAm : AEMeasurable (fun s => A (s / 2)) (volume.restrict (Ioc (0 : ℝ) 1)) := by
      have hf : Measurable fun z : ℝ × Vec d => ENNReal.ofReal (expWeight z.2) *
          ‖heatSmooth (z.1 / 2) F z.2‖ₑ ^ p :=
        (measurable_expWeight.comp measurable_snd).ennreal_ofReal.mul
          ((measurable_heatSmooth_comp hFm (tf := fun s : ℝ => s / 2)
            (measurable_id.div_const 2)).enorm.pow_const p)
      exact hf.lintegral_prod_right'.aemeasurable
    have hBfm : Measurable Bf := by
      have hf : Measurable fun z : ℝ × Vec d => ENNReal.ofReal (Real.exp ((q - 1) *
          euclideanNorm z.2)) * ‖heatSmooth z.1 (iterLaplacian (n + 1) ψ) z.2‖ₑ ^ q :=
        ((Real.continuous_exp.comp (continuous_const.mul
          (continuous_euclideanNorm.comp continuous_snd))).measurable.ennreal_ofReal).mul
          ((measurable_heatSmooth_comp (hsm (n + 1)).1.continuous.measurable (tf := id)
            measurable_id).enorm.pow_const q)
      exact hf.lintegral_prod_right'
    have hBm : AEMeasurable (fun s => B (s / 2)) (volume.restrict (Ioc (0 : ℝ) 1)) :=
      ((hBfm.indicator measurableSet_Ioc).comp (measurable_id.div_const 2)).aemeasurable
    have hpt : ∀ s ∈ Ioc (0 : ℝ) 1, ‖(-s) ^ n / (Nat.factorial n : ℝ) *
        ∫ x, F x * heatSmooth s (iterLaplacian (n + 1) ψ) x‖ₑ ≤
        ENNReal.ofReal (s ^ n) * A (s / 2) ^ (1 / p) * B (s / 2) ^ (1 / q) := by
      intro s hs
      have hs2 : 0 < s / 2 := half_pos hs.1
      have hcoef : ‖(-s) ^ n / (Nat.factorial n : ℝ)‖ₑ ≤ ENNReal.ofReal (s ^ n) := by
        rw [Real.enorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_div, abs_pow, abs_neg, abs_of_pos hs.1,
          abs_of_pos (by positivity : (0 : ℝ) < Nat.factorial n)]
        exact div_le_self (by have := hs.1; positivity)
          (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n))
      have hsplit := integral_mul_heatSmooth_add_eq_Lp hp hFm hF hs2 (by linarith [hs.2]) hs2
        (hsm (n + 1)).1.continuous (hsm (n + 1)).2
      rw [add_halves] at hsplit
      have hBs : B (s / 2) = Bf (s / 2) :=
        indicator_of_mem (show s / 2 ∈ Ioc (0 : ℝ) (1 / 2) from ⟨hs2, by linarith [hs.2]⟩) Bf
      rw [enorm_mul, hsplit, hBs, mul_assoc]
      exact mul_le_mul' hcoef (enorm_integral_mul_le_weighted hpq
        (stronglyMeasurable_heatSmooth hFm _).aestronglyMeasurable
        (stronglyMeasurable_heatSmooth (hsm (n + 1)).1.continuous.measurable
          _).aestronglyMeasurable)
    have hBT : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ b / t) * B t ≤ T := by
      have hBi : (fun t => ENNReal.ofReal (t ^ b / t) * B t) =
          (Ioc (0 : ℝ) (1 / 2)).indicator (fun t => ENNReal.ofReal (t ^ b / t) * Bf t) := by
        funext t
        simp only [hB, indicator_mul_right]
      calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ b / t) * B t
          ≤ ∫⁻ t, ENNReal.ofReal (t ^ b / t) * B t := setLIntegral_le_lintegral _ _
        _ = ∫⁻ t in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (t ^ b / t) * Bf t := by
            rw [hBi, lintegral_indicator measurableSet_Ioc]
        _ ≤ T := hTb ψ hψ hL1 (hZb ψ hψ hψn)
    calc ∫⁻ s in Ioc (0 : ℝ) 1, ‖(-s) ^ n / (Nat.factorial n : ℝ) *
          ∫ x, F x * heatSmooth s (iterLaplacian (n + 1) ψ) x‖ₑ
        ≤ ∫⁻ s in Ioc (0 : ℝ) 1,
            ENNReal.ofReal (s ^ n) * A (s / 2) ^ (1 / p) * B (s / 2) ^ (1 / q) :=
          setLIntegral_mono' measurableSet_Ioc hpt
      _ ≤ (ENNReal.ofReal (2 ^ a) * S) ^ (1 / p) * (ENNReal.ofReal (2 ^ b) *
            ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ b / t) * B t) ^ (1 / q) :=
          lintegral_Ioc_mul_rpow_le hpq hab hAm hBm
      _ ≤ (ENNReal.ofReal (2 ^ a) * S) ^ (1 / p) * (ENNReal.ofReal (2 ^ b) * T) ^ (1 / q) :=
          mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl hBT) hq')
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal (2 ^ a)) S hp']
          ring

/-- **Remark D.6, (D.27)** (AKM.txt 30083-30087), from the zero extension bound for `βq > 1`: for
`α ∈ (0, ∞) \ ℕ`, `p ∈ (1, ∞)` with `(α - ⌊α⌋) p/(p - 1) ≠ 1`,
`‖u‖_{W^{-α,p}(B₁)} ≤ C/|α - [α]| (∫_0^1 (t^{α/2} ‖u ∗ Φ(t, ·)‖_{L^p(Ψ)})^p dt/t)^{1/p}`.
The proof is the printed one (AKM.txt 30096-30124 with 29916-29966); the one input the book does
not state is the zero extension bound (`ZeroExtensionBoundGT1`, Filled gap, AKM.txt 30096-30097),
proved for `βq < 1`; for `βq > 1` a hypothesis here, discharged by `zeroExtensionBoundGT1` in
`remarkD6_D27`. -/
theorem remarkD6_D27_of_zeroExtension (hZ : ZeroExtensionBoundGT1 d) :
    remarkD6_D27_statement d := by
  intro α hα hαN p hp hβq
  have hαn : α ≠ (⌊α⌋₊ : ℝ) := hαN ⌊α⌋₊
  have hfl : ((⌊α⌋ : ℤ) : ℝ) = ((⌊α⌋₊ : ℕ) : ℝ) := by
    have h : ⌊α⌋ = ((⌊α⌋₊ : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff]
      constructor
      · push_cast
        exact Nat.floor_le hα.le
      · push_cast
        exact Nat.lt_floor_add_one α
    rw [h, Int.cast_natCast]
  have hβq' : (α - ⌊α⌋₊) * (p / (p - 1)) ≠ 1 := by rw [← hfl]; exact hβq
  obtain ⟨K, hK, hb⟩ := enorm_integral_mul_le_heatFlow_Lp hZ hα hαn hp hβq'
  have hpos : 0 < |α - ⌊α⌋| := abs_pos.mpr (sub_ne_zero.mpr (by rw [hfl]; exact hαn))
  refine ⟨K.toReal * |α - ⌊α⌋|, mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _),
    fun u hum hu => ?_⟩
  rw [mul_div_assoc, div_self hpos.ne', mul_one, ENNReal.ofReal_toReal hK]
  set u' := hum.mk u with hu'def
  have hu'm : Measurable u' := hum.stronglyMeasurable_mk.measurable
  have huu' : u =ᵐ[volume] u' := hum.ae_eq_mk
  have hu' : Integrable (fun x => Real.exp (-euclideanNorm x) * |u' x| ^ p) :=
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

end QSH
