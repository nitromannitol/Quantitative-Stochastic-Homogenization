import QuantitativeStochasticHomogenization.AppD.RemarkD6Integer
import QuantitativeStochasticHomogenization.Ch04.Sec06.RescaledGaussianAverages
import QuantitativeStochasticHomogenization.Ch04.Sec06.MeyersGaussianInputs

/-!
# Section 4.6: from the square function (D.28) to (4.126)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 4.24, (4.126), for `p = 2` and the integer orders `m = n + 1`.

By Remark D.6 (`vectorNegativeIntegerSobolevNorm_le_heatSquareFunction`), the norm
`‖G(·/ε)‖_{H^{-m}(B_1)}` is bounded by the weighted heat square function
`∫ exp(-|x|) ∫₀¹ t^{m-1} |Φ(t) ∗ G(·/ε)|²(x) dt dx` of (D.26), (D.28). This file bounds that square
function stochastically:

* **Rescaling.** `Φ(t) ∗ G(·/ε) (x) = ∫ Φ_{x/ε, √t/ε} G = (Φ(t/ε²) ∗ G)(x/ε)`
  (`heatSmooth_comp_smul_eq_integral`, `heatSmooth_comp_smul`).
* **Large heat times, (4.142).** A bound `|∫ Φ_{z,r} G| ≤ O_σ(A r^{-b})` for the radii
  `1 ≤ r ≤ ε⁻¹` gives `|Φ(t) ∗ G(·/ε)| ≤ O_σ(A (ε²/t)^{b/2})` for `t ∈ (ε², 1]`; Lemma A.4
  (`osBound_integral`, `osBound_integral_of_lt_one`) integrates the squares against
  `exp(-|x|) t^{m-1} dx dt` (`exists_osBound_lintegral_weighted_sq`).
* **Small heat times, (4.143) for `p = 2`.** By Jensen's inequality and Young's inequality with the
  weight `exp(-|x|)`, the times `t ∈ (0, ε²]` contribute at most `C ε^{2m}/m ∫ exp(-|y|) G(y/ε)²`
  (`lintegral_small_time_le`); the weighted `L²` norm is assumed to be `O_{σ/2}(B)`.
* **Time integrals.** `∫_{ε²}^1 t^{m-1} (ε²/t)^b dt ≤ ε^{2m}/(b - m)` for `m < b`, and
  `= 2 ε^{2m} |log ε|` for `m = b` (`integral_Ioc_pow_mul_rpow_le`,
  `integral_Ioc_pow_mul_pow_succ_eq`).
* **Assembly.** `exists_osBound_vectorNegativeSobolev_below` and
  `exists_osBound_vectorNegativeSobolev_critical` give `O_σ(C ε^m)` and `O_σ(C ε^m |log ε|^{1/2})`;
  `negativeSobolevCorrector_below_of_scales` and `negativeSobolevCorrector_critical_of_scales`
  give, for the corrector gradient and the flux, the inner statements of
  `NegativeSobolevCorrectorBelow` and `NegativeSobolevCorrectorCritical`. The flux is replaced by
  the jointly measurable version `fluxVersion` (with `coefficientVersion`), which agrees with it
  almost everywhere in space for every coefficient field, so the negative norms agree.

The stochastic integrability exponents `s < 1` are allowed throughout: sums use the
quasi-triangle inequality `osBound_add_quasi` with the constant `2 · 2^{1/s}`.
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

universe u

namespace QSH

variable {d : ℕ}

/-! ## Rescaling -/

theorem heatSmooth_eq_integral_heatKernel {t : ℝ} (ht : 0 < t) (F : Vec d → ℝ) (x : Vec d) :
    heatSmooth t F x = ∫ y, heatKernel x (Real.sqrt t) y * F y := by
  simp only [heatSmooth_eq_integral_kernel_sub, heatKernel, Real.sq_sqrt ht.le]

/-- **Rescaling** (proof of Theorem 4.24, (4.142)): `Φ(t) ∗ G(·/ε) (x) = ∫ Φ_{x/ε, √t/ε} G`. -/
theorem heatSmooth_comp_smul_eq_integral {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (G : Vec d → ℝ)
    (x : Vec d) :
    heatSmooth t (fun y => G (ε⁻¹ • y)) x =
      ∫ y, heatKernel (ε⁻¹ • x) (Real.sqrt t / ε) y * G y := by
  rw [heatSmooth_eq_integral_heatKernel ht]
  have h := integral_heatKernel_rescale G x hε (Real.sqrt_pos.mpr ht)
  simp only [smul_eq_mul] at h
  rw [h, inv_mul_eq_div]

/-- **Rescaling** (proof of Theorem 4.24): `Φ(t) ∗ G(·/ε) (x) = (Φ(t/ε²) ∗ G)(x/ε)`. -/
theorem heatSmooth_comp_smul {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (G : Vec d → ℝ) (x : Vec d) :
    heatSmooth t (fun y => G (ε⁻¹ • y)) x = heatSmooth (t / ε ^ 2) G (ε⁻¹ • x) := by
  rw [heatSmooth_comp_smul_eq_integral hε ht, heatSmooth_eq_integral_heatKernel (by positivity),
    Real.sqrt_div' t (sq_nonneg ε), Real.sqrt_sq hε.le]

/-! ## The time integrals -/

theorem integral_Ioc_zero_pow (n : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ t in Ioc (0 : ℝ) τ, t ^ n = τ ^ (n + 1) / (n + 1) := by
  rw [← intervalIntegral.integral_of_le hτ, integral_pow]
  simp

/-- `t^n (τ/t)^b = τ^b t^{n-b}`, for the time integrals of (4.126). -/
theorem pow_mul_div_rpow_eq {n : ℕ} {τ b t : ℝ} (hτ : 0 < τ) (ht : 0 < t) :
    t ^ n * (τ / t) ^ b = τ ^ b * t ^ ((n : ℝ) - b) := by
  rw [Real.div_rpow hτ.le ht.le, Real.rpow_sub ht, Real.rpow_natCast]
  field_simp

/-- **The time integral of (4.126) for `m < b`**: `∫_τ^1 t^n (τ/t)^b dt ≤ τ^{n+1}/(b - (n+1))`. -/
theorem integral_Ioc_pow_mul_rpow_le {n : ℕ} {τ b : ℝ} (hb : (n : ℝ) + 1 < b) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) :
    ∫ t in Ioc τ 1, t ^ n * (τ / t) ^ b ≤ τ ^ (n + 1) / (b - (n + 1)) := by
  have he : ∫ t in Ioc τ 1, t ^ n * (τ / t) ^ b = ∫ t in Ioc τ 1, τ ^ b * t ^ ((n : ℝ) - b) :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht =>
      pow_mul_div_rpow_eq hτ (hτ.trans ht.1)
  have hne : (n : ℝ) - b ≠ -1 := by intro h; linarith
  have h0 : (0 : ℝ) ∉ uIcc τ 1 := by
    rw [uIcc_of_le hτ1]
    exact fun h => absurd h.1 (not_le.mpr hτ)
  rw [he, integral_const_mul, ← intervalIntegral.integral_of_le hτ1,
    integral_rpow (Or.inr ⟨hne, h0⟩), Real.one_rpow]
  have hsub : (n : ℝ) - b + 1 = -(b - (n + 1)) := by ring
  have hpos : 0 < b - (n + 1) := by linarith
  rw [hsub, Real.rpow_neg hτ.le, div_neg, ← neg_div, neg_sub]
  have e2 : τ ^ b * ((τ ^ (b - (n + 1)))⁻¹ - 1) = τ ^ (n + 1) - τ ^ b := by
    rw [mul_sub, mul_one, ← Real.rpow_neg hτ.le, ← Real.rpow_add hτ, show b + -(b - (n + 1)) =
      ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [← mul_div_assoc, e2]
  gcongr
  linarith [Real.rpow_pos_of_pos hτ b]

/-- **The time integral of (4.126) at the critical exponent**:
`∫_τ^1 t^n (τ/t)^{n+1} dt = τ^{n+1} log(1/τ)`. -/
theorem integral_Ioc_pow_mul_pow_succ_eq (n : ℕ) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∫ t in Ioc τ 1, t ^ n * (τ / t) ^ ((n : ℝ) + 1) = τ ^ (n + 1) * (-Real.log τ) := by
  have he : ∫ t in Ioc τ 1, t ^ n * (τ / t) ^ ((n : ℝ) + 1) =
      ∫ t in Ioc τ 1, τ ^ (n + 1) * (1 / t) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have ht0 : 0 < t := hτ.trans ht.1
    rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, div_pow,
      pow_succ t n]
    field_simp
  rw [he, integral_const_mul, ← intervalIntegral.integral_of_le hτ1,
    integral_one_div_of_pos hτ one_pos, Real.log_div one_ne_zero hτ.ne', Real.log_one, zero_sub]

/-! ## Sums of stochastic bounds for every exponent -/

section Sums

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The constant `2 · 2^{1/s}` of the triangle inequality for `O_s`, valid for every `s > 0`. -/
def quasiTriangleConst (s : ℝ) : ℝ := 2 * 2 ^ s⁻¹

/-- The constant of the quasi-triangle inequality for `O_s` (Lemma A.4) is at least `2`. -/
theorem two_le_quasiTriangleConst {s : ℝ} (hs : 0 < s) : 2 ≤ quasiTriangleConst s := by
  unfold quasiTriangleConst
  have : 1 ≤ (2 : ℝ) ^ s⁻¹ := Real.one_le_rpow (by norm_num) (inv_nonneg.mpr hs.le)
  linarith

/-- **The triangle inequality for `O_s` at every exponent**: `X + Y ≤ O_s(2 · 2^{1/s} (θ₁ + θ₂))`,
from `X + Y ≤ 2 max(X, Y)` and the bound of a maximum. -/
theorem osBound_add_quasi {X Y : Ω → ℝ} {s θ₁ θ₂ : ℝ} (hX : OsBound P X s θ₁)
    (hY : OsBound P Y s θ₂) :
    OsBound P (fun ω => X ω + Y ω) s (quasiTriangleConst s * (θ₁ + θ₂)) := by
  have h2 := (osBound_max hX hY).const_mul two_pos
  refine (h2.of_le (hX.1.add hY.1) fun ω => ?_).mono_scale ?_
  · show X ω + Y ω ≤ 2 * max (X ω) (Y ω)
    linarith [le_max_left (X ω) (Y ω), le_max_right (X ω) (Y ω)]
  · have h1 := hX.scale_pos
    have h2 := hY.scale_pos
    have hmax : max θ₁ θ₂ ≤ θ₁ + θ₂ := max_le (by linarith) (by linarith)
    have h2s : 0 < (2 : ℝ) ^ s⁻¹ := Real.rpow_pos_of_pos two_pos _
    unfold quasiTriangleConst
    calc 2 * ((2 : ℝ) ^ s⁻¹ * max θ₁ θ₂) ≤ 2 * ((2 : ℝ) ^ s⁻¹ * (θ₁ + θ₂)) := by gcongr
      _ = 2 * 2 ^ s⁻¹ * (θ₁ + θ₂) := by ring

/-- **Finite sums at every exponent**: `k + 1` variables `X_i ≤ O_s(θ)` have
`∑ X_i ≤ O_s((2 · 2 · 2^{1/s})^k θ)`. -/
theorem osBound_sum_fin_quasi {k : ℕ} {X : Fin (k + 1) → Ω → ℝ} {s θ : ℝ}
    (hX : ∀ i, OsBound P (X i) s θ) :
    OsBound P (fun ω => ∑ i, X i ω) s ((2 * quasiTriangleConst s) ^ k * θ) := by
  induction k with
  | zero => simpa using hX 0
  | succ k ih =>
    have hs := (hX 0).exponent_pos
    have hθ := (hX 0).scale_pos
    have h1 := ih (X := fun i => X i.succ) (fun i => hX i.succ)
    have h2 := osBound_add_quasi (hX 0) h1
    have hq := two_le_quasiTriangleConst hs
    have hck : 1 ≤ (2 * quasiTriangleConst s) ^ k := one_le_pow₀ (by linarith)
    have e : (fun ω => ∑ i, X i ω) = fun ω => X 0 ω + ∑ i : Fin (k + 1), X i.succ ω :=
      funext fun ω => Fin.sum_univ_succ _
    rw [e]
    refine h2.mono_scale ?_
    calc quasiTriangleConst s * (θ + (2 * quasiTriangleConst s) ^ k * θ)
        ≤ quasiTriangleConst s * ((2 * quasiTriangleConst s) ^ k * θ +
            (2 * quasiTriangleConst s) ^ k * θ) := by gcongr; nlinarith
      _ = (2 * quasiTriangleConst s) ^ (k + 1) * θ := by ring

/-- The constant of Lemma A.4: `1` for `s ≥ 1` and `(1 + (1 - s)/(s log 2))^{1/s}` for `s < 1`. -/
def lemmaA4Const (s : ℝ) : ℝ := if 1 ≤ s then 1 else (1 + (1 - s) / (s * Real.log 2)) ^ s⁻¹

/-- The constant of Lemma A.4 is at least `1`. -/
theorem one_le_lemmaA4Const {s : ℝ} (hs : 0 < s) : 1 ≤ lemmaA4Const s := by
  unfold lemmaA4Const
  split_ifs with h
  · exact le_rfl
  · have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1 : 0 ≤ (1 - s) / (s * Real.log 2) :=
      div_nonneg (by linarith [not_le.mp h]) (by positivity)
    exact Real.one_le_rpow (by linarith) (inv_nonneg.mpr hs.le)

/-- **Lemma A.4** at every exponent `s > 0`, with the constant `lemmaA4Const s`. -/
theorem osBound_integral_lemmaA4 [IsProbabilityMeasure P] {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [SFinite μ] {X : E → Ω → ℝ} {θ : E → ℝ} {s : ℝ}
    (hXm : Measurable (Function.uncurry X)) (hX0 : ∀ x ω, 0 ≤ X x ω) (hθm : Measurable θ)
    (hθi : Integrable θ μ) (hθ : 0 < ∫ x, θ x ∂μ) (hX : ∀ x, OsBound P (X x) s (θ x)) :
    (∀ᵐ ω ∂P, Integrable (fun x => X x ω) μ) ∧
      OsBound P (fun ω => ∫ x, X x ω ∂μ) s (lemmaA4Const s * ∫ x, θ x ∂μ) := by
  by_cases h1 : 1 ≤ s
  · have h := osBound_integral (P := P) h1 hXm hX0 hθm hθi hθ hX
    simpa [lemmaA4Const, h1] using h
  · have h := osBound_integral_of_lt_one (P := P) (not_le.mp h1) hXm hX0 hθm hθi hθ hX
    simpa [lemmaA4Const, h1] using h

end Sums

/-! ## The weight `exp(-|x|)` -/

/-- The mass `∫ exp(-|x|) dx` of the weight of (D.26). -/
def expWeightMass (d : ℕ) : ℝ := ∫ x : Vec d, Real.exp (-euclideanNorm x)

/-- The total mass of the weight `exp(-|x|)` of (D.26) is positive. -/
theorem expWeightMass_pos : 0 < expWeightMass d :=
  integral_expWeight_pos

/-! ## Lemma A.4 for the weighted square function -/

section LemmaA4

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Lemma A.4 for the square function of (D.26)**: if `|X(x, t)| ≤ O_σ(K(t))` for every `x` and
every `t ∈ T ⊆ (0, ∞)`, then
`∫ exp(-|x|) ∫_T t^n X(x, t)² dt dx ≤ O_{σ/2}(C_{σ/2} ∫ exp(-|x|) dx ∫_T t^n K(t)² dt)`. -/
theorem exists_osBound_lintegral_weighted_sq [IsProbabilityMeasure P] (n : ℕ) {T : Set ℝ}
    (hT : MeasurableSet T) (hT0 : T ⊆ Ioi 0) (hTv : 0 < volume T) {σ : ℝ} (hσ : 0 < σ)
    {X : Ω → Vec d → ℝ → ℝ} (hXm : Measurable (fun p : Ω × (Vec d × ℝ) => X p.1 p.2.1 p.2.2))
    {K : ℝ → ℝ} (hKm : Measurable K) (hKi : IntegrableOn (fun t => t ^ n * K t ^ 2) T)
    (hX : ∀ x, ∀ t ∈ T, OsBound P (fun a => |X a x t|) σ (K t)) :
    ∃ Z : Ω → ℝ, Measurable Z ∧ (∀ a, 0 ≤ Z a) ∧
      OsBound P Z (σ / 2)
        (lemmaA4Const (σ / 2) * expWeightMass d * ∫ t in T, t ^ n * K t ^ 2) ∧
      ∀ᵐ a ∂P, ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
          ∫⁻ t in T, ENNReal.ofReal (t ^ n * X a x t ^ 2) ≤ ENNReal.ofReal (Z a) := by
  classical
  set μ : Measure (Vec d × ℝ) := (volume : Measure (Vec d)).prod (volume.restrict T) with hμ
  set Y : Vec d × ℝ → Ω → ℝ := fun p a =>
    if p.2 ∈ T then Real.exp (-euclideanNorm p.1) * (p.2 ^ n * X a p.1 p.2 ^ 2) else 0 with hY
  set w : ℝ → ℝ := fun t => if t ∈ T then t ^ n * K t ^ 2 else 1 with hw
  set θ : Vec d × ℝ → ℝ := fun p => Real.exp (-euclideanNorm p.1) * w p.2 with hθ
  have hexpm := measurable_expWeight (d := d)
  have hYm : Measurable (Function.uncurry Y) := by
    change Measurable (fun q : (Vec d × ℝ) × Ω => if q.1.2 ∈ T then
      Real.exp (-euclideanNorm q.1.1) * (q.1.2 ^ n * X q.2 q.1.1 q.1.2 ^ 2) else 0)
    refine Measurable.ite ((measurable_snd.comp measurable_fst) hT) ?_ measurable_const
    exact (hexpm.comp (measurable_fst.comp measurable_fst)).mul
      (((measurable_snd.comp measurable_fst).pow_const n).mul
        ((hXm.comp (measurable_snd.prodMk measurable_fst)).pow_const 2))
  have hY0 : ∀ p a, 0 ≤ Y p a := fun p a => by
    simp only [hY]
    split_ifs with h
    · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (pow_nonneg (hT0 h).le n) (sq_nonneg _))
    · exact le_rfl
  have hwm : Measurable w :=
    Measurable.ite hT ((measurable_id.pow_const n).mul (hKm.pow_const 2)) measurable_const
  have hθm : Measurable θ := (hexpm.comp measurable_fst).mul (hwm.comp measurable_snd)
  have hwi : Integrable w (volume.restrict T) :=
    hKi.congr_fun (fun t ht => by simp only [hw, ht, ↓reduceIte]) hT
  have hθi : Integrable θ μ := integrable_expWeight.mul_prod hwi
  have hwT : ∫ t in T, w t = ∫ t in T, t ^ n * K t ^ 2 :=
    setIntegral_congr_fun hT fun t ht => by simp only [hw, ht, ↓reduceIte]
  have hθint : ∫ p, θ p ∂μ = expWeightMass d * ∫ t in T, t ^ n * K t ^ 2 := by
    rw [hμ, integral_prod_mul (fun x : Vec d => Real.exp (-euclideanNorm x)) w, hwT]
    rfl
  obtain ⟨x₀⟩ : Nonempty (Vec d) := ⟨0⟩
  have hpos : ∀ t ∈ T, 0 < t ^ n * K t ^ 2 := fun t ht =>
    mul_pos (pow_pos (hT0 ht) n) (pow_pos (hX x₀ t ht).scale_pos 2)
  have hIpos : 0 < ∫ t in T, t ^ n * K t ^ 2 := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hKi).2 ?_
    · filter_upwards [ae_restrict_mem hT] with t ht using (hpos t ht).le
    · have hsub : T ⊆ Function.support (fun t => t ^ n * K t ^ 2) ∩ T :=
        fun t ht => ⟨(hpos t ht).ne', ht⟩
      exact hTv.trans_le (measure_mono hsub)
  have hθpos : 0 < ∫ p, θ p ∂μ := by
    rw [hθint]
    exact mul_pos expWeightMass_pos hIpos
  have hYos : ∀ p : Vec d × ℝ, OsBound P (Y p) (σ / 2) (θ p) := by
    rintro ⟨x, t⟩
    by_cases ht : t ∈ T
    · have ht0 : 0 < t := hT0 ht
      have h2 := (hX x t ht).rpow (fun a => abs_nonneg _) two_pos
      have hc : 0 < Real.exp (-euclideanNorm x) * t ^ n := by positivity
      convert h2.const_mul hc using 1
      · funext a
        simp only [hY, ht, ↓reduceIte, Real.rpow_two, sq_abs]
        ring
      · simp only [hθ, hw, ht, ↓reduceIte, Real.rpow_two]
        ring
    · have e1 : Y (x, t) = fun _ => 0 := by
        funext a
        simp only [hY, ht, ↓reduceIte]
      rw [e1]
      refine osBound_zero (half_pos hσ) ?_
      simp only [hθ, hw, ht, ↓reduceIte, mul_one]
      exact Real.exp_pos _
  obtain ⟨hint, hZ⟩ := osBound_integral_lemmaA4 (P := P) (μ := μ) hYm hY0 hθm hθi hθpos hYos
  refine ⟨fun a => ∫ p, Y p a ∂μ, hZ.1, fun a => integral_nonneg fun p => hY0 p a, ?_, ?_⟩
  · rw [hθint, ← mul_assoc] at hZ
    exact hZ
  · filter_upwards [hint] with a ha
    rw [ofReal_integral_eq_lintegral_ofReal ha (Eventually.of_forall fun p => hY0 p a), hμ,
      lintegral_prod (fun p => ENNReal.ofReal (Y p a))
        (hYm.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal.aemeasurable]
    refine le_of_eq (lintegral_congr fun x => ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun hT fun t ht => ?_
    simp only [hY, ht, ↓reduceIte]
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]

end LemmaA4

/-! ## The small heat times: Jensen's inequality and Young's inequality with the weight -/

/-- The constant `2^{d/2} e²` of the weighted Young inequality. -/
def heatYoungConst (d : ℕ) : ℝ := 2 ^ ((d : ℝ) / 2) * Real.exp 2

/-- The constant of the weighted Young inequality (proof of (4.143)) is positive. -/
theorem heatYoungConst_pos (d : ℕ) : 0 < heatYoungConst d := by
  unfold heatYoungConst
  positivity

/-- **The small heat times of the square function**: for `0 ≤ τ ≤ 1`,
`∫ exp(-|x|) ∫₀^τ t^n (Φ(t) ∗ F)(x)² dt dx ≤ C τ^{n+1}/(n+1) ∫ exp(-|y|) F(y)² dy`. -/
theorem lintegral_small_time_le (n : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) {F : Vec d → ℝ}
    (hF : Measurable F) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
        ∫⁻ t in Ioc (0 : ℝ) τ, ENNReal.ofReal (t ^ n * heatSmooth t F x ^ 2) ≤
      ENNReal.ofReal (heatYoungConst d * (τ ^ (n + 1) / (n + 1))) *
        ∫⁻ y, ENNReal.ofReal (Real.exp (-euclideanNorm y)) * ‖F y‖ₑ ^ 2 := by
  rcases hτ.eq_or_lt with rfl | hτ0
  · simp
  have e1 : ∀ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
      ∫⁻ t in Ioc (0 : ℝ) τ, ENNReal.ofReal (t ^ n * heatSmooth t F x ^ 2) =
      ENNReal.ofReal (expWeight x) * ∫⁻ t in Ioc 0 τ,
        ENNReal.ofReal (t ^ (n + 1 - 1)) * ENNReal.ofReal (heatSmooth t F x ^ 2) := fun x => by
    rw [Nat.add_sub_cancel, expWeight]
    congr 1
    exact setLIntegral_congr_fun measurableSet_Ioc fun t ht =>
      ENNReal.ofReal_mul (pow_nonneg ht.1.le n)
  have e2 : ∫⁻ y, ENNReal.ofReal (expWeight y) * ENNReal.ofReal (F y ^ 2) =
      ∫⁻ y, ENNReal.ofReal (Real.exp (-euclideanNorm y)) * ‖F y‖ₑ ^ 2 :=
    lintegral_congr fun y => by rw [ofReal_sq_eq_enorm_sq, expWeight]
  have e3 : 2 ^ ((d : ℝ) / 2) * Real.exp 2 * (τ ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) =
      heatYoungConst d * (τ ^ (n + 1) / (n + 1)) := by
    rw [heatYoungConst]
    push_cast
    ring
  rw [lintegral_congr e1, ← e2, ← e3]
  exact lintegral_expWeight_smallScales_le n.succ_pos hτ0 hτ1 hF.aestronglyMeasurable


/-! ## The square function of a rescaled random field -/

section Assembly

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `(√t/ε)^{-b} = (ε²/t)^{b/2}`, the radius `√t/ε` of the rescaling in (4.142). -/
theorem div_rpow_neg_eq_sqfn {ε t b : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    (Real.sqrt t / ε) ^ (-b) = (ε ^ 2 / t) ^ (b / 2) := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  rw [Real.rpow_neg (div_nonneg hst.le hε.le), ← Real.inv_rpow (div_nonneg hst.le hε.le),
    inv_div, show ε ^ 2 / t = (ε / Real.sqrt t) ^ 2 by rw [div_pow, Real.sq_sqrt ht.le],
    ← Real.rpow_natCast (ε / Real.sqrt t) 2, ← Real.rpow_mul (div_nonneg hε.le hst.le),
    show ((2 : ℕ) : ℝ) * (b / 2) = b by push_cast; ring]

/-- `(x^{b/2})² = x^b`, for the squares in (D.26). -/
theorem rpow_half_sq_sqfn {x b : ℝ} (hx : 0 ≤ x) : (x ^ (b / 2)) ^ 2 = x ^ b := by
  rw [← Real.rpow_natCast (x ^ (b / 2)) 2, ← Real.rpow_mul hx,
    show b / 2 * ((2 : ℕ) : ℝ) = b by push_cast; ring]

/-- **(4.142) for the rescaled field**: (4.2) in the form `|∫ Φ_{z,r} F| ≤ O_σ(A r^{-b})` at the
radii `1 ≤ r ≤ ε⁻¹` gives `|(Φ(t) ∗ F(·/ε))(x)| ≤ O_σ(A (ε²/t)^{b/2})` for `t ∈ (ε², 1]`. -/
theorem osBound_abs_heatSmooth_rescaled {F : Ω → Vec d → ℝ}
    (hFm : Measurable (Function.uncurry F)) {ε σ A b : ℝ} (hε : 0 < ε)
    (hlarge : ∀ (z : Vec d) (r : ℝ), 1 ≤ r → r ≤ ε⁻¹ →
      AEOsBound P (fun a => |∫ y, heatKernel z r y * F a y|) σ (A * r ^ (-b)))
    (x : Vec d) {t : ℝ} (ht : t ∈ Ioc (ε ^ 2) 1) :
    OsBound P (fun a => |heatSmooth t (fun y => F a (ε⁻¹ • y)) x|) σ
      (A * (ε ^ 2 / t) ^ (b / 2)) := by
  have ht0 : 0 < t := (pow_pos hε 2).trans ht.1
  have hr1 : 1 ≤ Real.sqrt t / ε := by
    rw [le_div_iff₀ hε, one_mul, ← Real.sqrt_sq hε.le]
    exact Real.sqrt_le_sqrt ht.1.le
  have hr2 : Real.sqrt t / ε ≤ ε⁻¹ := by
    rw [div_le_iff₀ hε, inv_mul_cancel₀ hε.ne']
    exact (Real.sqrt_le_sqrt ht.2).trans_eq Real.sqrt_one
  have h := hlarge (ε⁻¹ • x) _ hr1 hr2
  have heq : (fun a => |∫ y, heatKernel (ε⁻¹ • x) (Real.sqrt t / ε) y * F a y|) =
      fun a => |heatSmooth t (fun y => F a (ε⁻¹ • y)) x| := by
    funext a
    rw [heatSmooth_comp_smul_eq_integral hε ht0]
  rw [heq, div_rpow_neg_eq_sqfn hε ht0] at h
  have hG : Measurable (Function.uncurry fun a (y : Vec d) => F a (ε⁻¹ • y)) :=
    hFm.comp (measurable_fst.prodMk (measurable_snd.const_smul ε⁻¹))
  have hm0 := (measurable_heatSmooth_uncurry hG).comp
    (measurable_id.prodMk (measurable_const (a := ((t, x) : ℝ × Vec d))))
  have hm : Measurable fun a => heatSmooth t (fun y => F a (ε⁻¹ • y)) x := hm0
  exact h.osBound_of_measurable hm.abs

/-- The splitting `(0, 1] = (0, τ] ∪ (τ, 1]` of the times of the square function. -/
theorem heatSquareFunction_eq_add {f : Vec d → ℝ} (hf : Measurable f) (n : ℕ) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    heatSquareFunction n f =
      (∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
          ∫⁻ t in Ioc (0 : ℝ) τ, ENNReal.ofReal (t ^ n * heatSmooth t f x ^ 2)) +
        ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
          ∫⁻ t in Ioc τ 1, ENNReal.ofReal (t ^ n * heatSmooth t f x ^ 2) := by
  have hm : Measurable (fun p : Vec d × ℝ => ENNReal.ofReal (p.2 ^ n * heatSmooth p.2 f p.1 ^ 2)) :=
    ((measurable_snd.pow_const n).mul
      ((stronglyMeasurable_heatSmooth_uncurry hf).measurable.pow_const 2)).ennreal_ofReal
  have hm1 : Measurable (fun x : Vec d => ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
      ∫⁻ t in Ioc (0 : ℝ) τ, ENNReal.ofReal (t ^ n * heatSmooth t f x ^ 2)) :=
    measurable_expWeight.ennreal_ofReal.mul hm.lintegral_prod_right'
  unfold heatSquareFunction
  rw [← lintegral_add_left hm1]
  refine lintegral_congr fun x => ?_
  rw [← mul_add, ← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
    Ioc_union_Ioc_eq_Ioc hτ hτ1]

/-- The scale of the square function in `exists_osBound_heatSquareFunction_rescaled`. -/
def squareScale (d n : ℕ) (σ A b B ε : ℝ) : ℝ :=
  quasiTriangleConst (σ / 2) *
    (lemmaA4Const (σ / 2) * expWeightMass d *
        (A ^ 2 * ∫ t in Ioc (ε ^ 2) 1, t ^ n * (ε ^ 2 / t) ^ b) +
      heatYoungConst d * ((ε ^ 2) ^ (n + 1) / (n + 1)) * B)

/-- **The large heat times**, (4.142) and Lemma A.4. -/
theorem exists_osBound_large_times [IsProbabilityMeasure P] (n : ℕ) {F : Ω → Vec d → ℝ}
    (hFm : Measurable (Function.uncurry F)) {ε σ A b : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hσ : 0 < σ)
    (hlarge : ∀ (z : Vec d) (r : ℝ), 1 ≤ r → r ≤ ε⁻¹ →
      AEOsBound P (fun a => |∫ y, heatKernel z r y * F a y|) σ (A * r ^ (-b))) :
    ∃ Z : Ω → ℝ, Measurable Z ∧
      OsBound P Z (σ / 2) (lemmaA4Const (σ / 2) * expWeightMass d *
        (A ^ 2 * ∫ t in Ioc (ε ^ 2) 1, t ^ n * (ε ^ 2 / t) ^ b)) ∧
      ∀ᵐ a ∂P, ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
          ∫⁻ t in Ioc (ε ^ 2) 1,
            ENNReal.ofReal (t ^ n * heatSmooth t (fun y => F a (ε⁻¹ • y)) x ^ 2) ≤
        ENNReal.ofReal (Z a) := by
  have hfm : Measurable (Function.uncurry fun a (x : Vec d) => F a (ε⁻¹ • x)) :=
    hFm.comp (measurable_fst.prodMk (measurable_snd.const_smul ε⁻¹))
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε21 : ε ^ 2 < 1 := by nlinarith
  have hKm : Measurable (fun t : ℝ => A * (ε ^ 2 / t) ^ (b / 2)) :=
    measurable_const.mul ((measurable_const.div measurable_id).pow_const _)
  have hK2 : ∀ t ∈ Ioc (ε ^ 2) (1 : ℝ), t ^ n * (A * (ε ^ 2 / t) ^ (b / 2)) ^ 2 =
      A ^ 2 * (t ^ n * (ε ^ 2 / t) ^ b) := fun t ht => by
    rw [mul_pow, rpow_half_sq_sqfn (div_pos hε2 (hε2.trans ht.1)).le]
    ring
  have hcont : ContinuousOn (fun t : ℝ => t ^ n * (ε ^ 2 / t) ^ b) (Icc (ε ^ 2) 1) :=
    (continuousOn_pow n).mul ((continuousOn_const.div continuousOn_id fun t ht =>
      (hε2.trans_le ht.1).ne').rpow_const fun t ht =>
        Or.inl (div_pos hε2 (hε2.trans_le ht.1)).ne')
  have hIi : IntegrableOn (fun t : ℝ => t ^ n * (ε ^ 2 / t) ^ b) (Ioc (ε ^ 2) 1) :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hKi : IntegrableOn (fun t => t ^ n * (A * (ε ^ 2 / t) ^ (b / 2)) ^ 2) (Ioc (ε ^ 2) 1) :=
    IntegrableOn.congr_fun (hIi.const_mul (A ^ 2)) (fun t ht => (hK2 t ht).symm)
      measurableSet_Ioc
  have hTv : 0 < volume (Ioc (ε ^ 2) (1 : ℝ)) := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have hXm0 := (measurable_heatSmooth_uncurry hfm).comp (measurable_fst.prodMk
    ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)) :
      Measurable fun p : Ω × (Vec d × ℝ) => (p.1, p.2.2, p.2.1))
  have hXm : Measurable fun p : Ω × (Vec d × ℝ) =>
      heatSmooth p.2.2 (fun y => F p.1 (ε⁻¹ • y)) p.2.1 := hXm0
  obtain ⟨Z, hZm, -, hZ, hZle⟩ := exists_osBound_lintegral_weighted_sq (P := P)
    (X := fun a x t => heatSmooth t (fun y => F a (ε⁻¹ • y)) x) (T := Ioc (ε ^ 2) 1)
    (K := fun t => A * (ε ^ 2 / t) ^ (b / 2)) n measurableSet_Ioc (fun t ht => hε2.trans ht.1)
    hTv hσ hXm hKm hKi
    (fun x t ht => osBound_abs_heatSmooth_rescaled hFm hε hlarge x ht)
  have hIK : ∫ t in Ioc (ε ^ 2) 1, t ^ n * (A * (ε ^ 2 / t) ^ (b / 2)) ^ 2 =
      A ^ 2 * ∫ t in Ioc (ε ^ 2) 1, t ^ n * (ε ^ 2 / t) ^ b := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc hK2
  rw [hIK] at hZ
  exact ⟨Z, hZm, hZ, hZle⟩

/-- **The square function of (D.26) for a rescaled random field**, (4.142), (4.143) and
Lemma A.4 (AKM, proof of Theorem 4.24): let `F` be a jointly measurable random field and
`0 < ε < 1`.
* (large heat times, (4.142)) If `|∫ Φ_{z,r} F| ≤ O_σ(A r^{-b})` for every center `z` and every
  radius `1 ≤ r ≤ ε⁻¹`, then, by the rescaling `Φ(t) ∗ F(·/ε) (x) = ∫ Φ_{x/ε, √t/ε} F`, the heat
  averages of `F(·/ε)` at the times `t ∈ (ε², 1]` are `O_σ(A (ε²/t)^{b/2})`;
* (small heat times, (4.143) for `p = 2`) if `∫ exp(-|x|) F(x/ε)² dx ≤ W` with `W ≤ O_{σ/2}(B)`,
  then Jensen's and Young's inequalities bound the times `t ∈ (0, ε²]`.
Then the square function `∫ exp(-|x|) ∫₀¹ t^n (Φ(t) ∗ F(·/ε))(x)² dt dx` is at most a nonnegative
`Z ≤ O_{σ/2}(squareScale d n σ A b B ε)`. -/
theorem exists_osBound_heatSquareFunction_rescaled [IsProbabilityMeasure P] (n : ℕ)
    {F : Ω → Vec d → ℝ} (hFm : Measurable (Function.uncurry F)) {ε σ A b B : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hσ : 0 < σ)
    (hlarge : ∀ (z : Vec d) (r : ℝ), 1 ≤ r → r ≤ ε⁻¹ →
      AEOsBound P (fun a => |∫ y, heatKernel z r y * F a y|) σ (A * r ^ (-b)))
    {W : Ω → ℝ} (hW : OsBound P W (σ / 2) B)
    (hsmall : ∀ᵐ a ∂P, ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
      ‖F a (ε⁻¹ • x)‖ₑ ^ 2 ≤ ENNReal.ofReal (W a)) :
    ∃ Z : Ω → ℝ, Measurable Z ∧ (∀ a, 0 ≤ Z a) ∧
      OsBound P Z (σ / 2) (squareScale d n σ A b B ε) ∧
      ∀ᵐ a ∂P, heatSquareFunction n (fun x => F a (ε⁻¹ • x)) ≤ ENNReal.ofReal (Z a) := by
  have hfm : Measurable (Function.uncurry fun a (x : Vec d) => F a (ε⁻¹ • x)) :=
    hFm.comp (measurable_fst.prodMk (measurable_snd.const_smul ε⁻¹))
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε21 : ε ^ 2 < 1 := by nlinarith
  obtain ⟨Z₁, hZ₁m, hZ₁, hZ₁le⟩ := exists_osBound_large_times (P := P) n hFm hε hε1 hσ hlarge
  set c : ℝ := heatYoungConst d * ((ε ^ 2) ^ (n + 1) / (n + 1)) with hc
  have hc0 : 0 < c := mul_pos (heatYoungConst_pos d) (by positivity)
  refine ⟨fun a => max (Z₁ a) 0 + c * max (W a) 0,
    (hZ₁m.max measurable_const).add (measurable_const.mul (hW.1.max measurable_const)),
    fun a => add_nonneg (le_max_right _ _) (mul_nonneg hc0.le (le_max_right _ _)), ?_, ?_⟩
  · refine (osBound_add_quasi hZ₁.max_zero (hW.max_zero.const_mul hc0)).mono_scale
      (le_of_eq ?_)
    rw [squareScale, hc]
  · filter_upwards [hZ₁le, hsmall] with a ha1 ha2
    have hfa : Measurable (fun x : Vec d => F a (ε⁻¹ • x)) :=
      hfm.comp (measurable_const.prodMk measurable_id)
    have hsm := lintegral_small_time_le n hε2.le hε21.le hfa
    rw [heatSquareFunction_eq_add hfa n hε2.le hε21.le]
    have h1 : ENNReal.ofReal c * ENNReal.ofReal (W a) ≤ ENNReal.ofReal (c * max (W a) 0) := by
      rw [← ENNReal.ofReal_mul hc0.le]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_left _ _) hc0.le)
    calc _ ≤ ENNReal.ofReal c * ENNReal.ofReal (W a) + ENNReal.ofReal (Z₁ a) :=
          add_le_add (hsm.trans (mul_le_mul_of_nonneg_left ha2 zero_le)) ha1
      _ ≤ ENNReal.ofReal (c * max (W a) 0) + ENNReal.ofReal (max (Z₁ a) 0) :=
          add_le_add h1 (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      _ = _ := by
        rw [add_comm, ← ENNReal.ofReal_add (le_max_right _ _)
          (mul_nonneg hc0.le (le_max_right _ _))]

end Assembly

/-! ## The negative Sobolev norm of a rescaled random vector field -/

section Vector

/-- The `H^{-m}(U)` norm of (D.28) depends only on the class of the function up to null sets. -/
theorem negativeIntegerSobolevNorm_congr_ae {m : ℕ} {U : Set (Vec d)} {f g : Vec d → ℝ}
    (h : f =ᵐ[volume] g) :
    negativeIntegerSobolevNorm m U f = negativeIntegerSobolevNorm m U g := by
  unfold negativeIntegerSobolevNorm
  refine iSup_congr fun ψ => ?_
  have e : (fun x => f x * ψ.1 x) =ᵐ[volume.restrict U] fun x => g x * ψ.1 x :=
    ae_restrict_of_ae (h.mono fun x hx => by simp only [hx])
  rw [setAverage_eq, setAverage_eq, integral_congr_ae e]

/-- A finite weighted `L²` bound, as in (4.143), gives the integrability hypothesis of
Remark D.6. -/
theorem integrable_weighted_sq_of_lintegral_le {f : Vec d → ℝ} (hf : Measurable f) {w : ℝ}
    (h : ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖f x‖ₑ ^ 2 ≤ ENNReal.ofReal w) :
    Integrable (fun x => Real.exp (-euclideanNorm x) * f x ^ 2) := by
  refine ⟨(measurable_expWeight.mul (hf.pow_const 2)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x => ?_)) (h.trans_lt ENNReal.ofReal_lt_top)
  rw [enorm_mul, enorm_pow, Real.enorm_eq_ofReal (Real.exp_pos _).le]

/-- **The vector form**: under the hypotheses of `exists_osBound_heatSquareFunction_rescaled` for
the components of a jointly measurable random vector field `G`, with (4.142) stated in the form of
(4.2) for `G` itself, `‖G(·/ε)‖_{H^{-(n+1)}(B_1)}` (sum over the components) is at most
`Z ≤ O_σ(D (2 c_σ)^{d-1} θ^{1/2})`, `θ` the scale of the square function. The constant `D` comes
from
Remark D.6 and depends on `d` and `n` only. -/
theorem exists_osBound_vectorNegativeSobolev_rescaled (hd : 1 ≤ d) (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (G : Ω → Vec d → Vec d), Measurable (fun p : Ω × Vec d => G p.1 p.2) →
      ∀ ε σ A b B : ℝ, 0 < ε → ε < 1 → 0 < σ →
      (∀ (z : Vec d) (r : ℝ), 1 ≤ r → r ≤ ε⁻¹ →
        (∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y • G a y)) ∧
        AEOsBound P (fun a => euclideanNorm (∫ y, heatKernel z r y • G a y)) σ (A * r ^ (-b))) →
      (∀ j : Fin d, ∃ W : Ω → ℝ, OsBound P W (σ / 2) B ∧ ∀ᵐ a ∂P,
        ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖G a (ε⁻¹ • x) j‖ₑ ^ 2 ≤
          ENNReal.ofReal (W a)) →
      ∃ Z : Ω → ℝ, Measurable Z ∧
        OsBound P Z σ (D * (2 * quasiTriangleConst σ) ^ (d - 1) *
          squareScale d n σ A b B ε ^ (1 / 2 : ℝ)) ∧
        ∀ᵐ a ∂P, vectorNegativeIntegerSobolevNorm (n + 1) (originBall d 1)
          (fun x => G a (ε⁻¹ • x)) ≤ ENNReal.ofReal (Z a) := by
  obtain ⟨C, hC0, hC⟩ := vectorNegativeIntegerSobolevNorm_le_heatSquareFunction hd n
  refine ⟨C + 1, by linarith, ?_⟩
  intro Ω _ P _ G hGm ε σ A b B hε hε1 hσ hlarge hsmall
  set θ : ℝ := squareScale d n σ A b B ε with hθ
  have hcomp : ∀ j : Fin d, ∃ Zj : Ω → ℝ, (∀ a, 0 ≤ Zj a) ∧ OsBound P Zj (σ / 2) θ ∧
      ∀ᵐ a ∂P, heatSquareFunction n (fun x => G a (ε⁻¹ • x) j) ≤ ENNReal.ofReal (Zj a) ∧
        Integrable (fun x => Real.exp (-euclideanNorm x) * G a (ε⁻¹ • x) j ^ 2) := by
    intro j
    have hFm : Measurable (Function.uncurry fun a y => G a y j) :=
      (measurable_pi_apply j).comp hGm
    have hl : ∀ (z : Vec d) (r : ℝ), 1 ≤ r → r ≤ ε⁻¹ →
        AEOsBound P (fun a => |∫ y, heatKernel z r y * G a y j|) σ (A * r ^ (-b)) := by
      intro z r hr1 hr2
      obtain ⟨hint, hos⟩ := hlarge z r hr1 hr2
      have hm : Measurable (fun a => |∫ y, heatKernel z r y * G a y j|) :=
        (StronglyMeasurable.integral_prod_right (f := fun a y => heatKernel z r y * G a y j)
          ((((measurable_heatKernel z r).comp measurable_snd).mul
            hFm).stronglyMeasurable)).measurable.abs
      exact hos.of_le_ae hm.aemeasurable (by
        filter_upwards [hint] with a ha
        have h4 := ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin d => ℝ) j) ha
        simp only [ContinuousLinearMap.proj_apply] at h4
        have e : ∫ y, heatKernel z r y * G a y j = (∫ y, heatKernel z r y • G a y) j := by
          rw [← h4]
          rfl
        rw [e]
        exact abs_apply_le_euclideanNorm _ j)
    obtain ⟨W, hW, hWle⟩ := hsmall j
    obtain ⟨Z, -, hZ0, hZ, hZle⟩ := exists_osBound_heatSquareFunction_rescaled (P := P)
      (F := fun a y => G a y j) n hFm hε hε1 hσ hl hW hWle
    refine ⟨Z, hZ0, hZ, ?_⟩
    filter_upwards [hZle, hWle] with a ha hwa
    exact ⟨ha, integrable_weighted_sq_of_lintegral_le
      (hFm.comp (measurable_const.prodMk (measurable_id.const_smul ε⁻¹))) hwa⟩
  choose Zc hZc0 hZcos hZcle using hcomp
  have hall : ∀ᵐ a ∂P, ∀ j, heatSquareFunction n (fun x => G a (ε⁻¹ • x) j) ≤
      ENNReal.ofReal (Zc j a) ∧
        Integrable (fun x => Real.exp (-euclideanNorm x) * G a (ε⁻¹ • x) j ^ 2) :=
    ae_all_iff.2 hZcle
  have hσ2 : σ / 2 / (1 / 2) = σ := by ring
  have hhalf : ∀ j, OsBound P (fun a => Zc j a ^ (1 / 2 : ℝ)) σ (θ ^ (1 / 2 : ℝ)) := fun j => by
    have h := (hZcos j).rpow (hZc0 j) (by norm_num : (0 : ℝ) < 1 / 2)
    rwa [hσ2] at h
  obtain ⟨k, hk⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  subst hk
  have hsum := osBound_sum_fin_quasi hhalf
  have hC1 : (0 : ℝ) < C + 1 := by linarith
  refine ⟨fun a => (C + 1) * ∑ j, Zc j a ^ (1 / 2 : ℝ), (hsum.const_mul hC1).1, ?_, ?_⟩
  · refine (hsum.const_mul hC1).mono_scale (le_of_eq ?_)
    rw [Nat.add_sub_cancel]
    ring
  · filter_upwards [hall] with a ha
    have hFa : ∀ j, Measurable (fun x : Vec (k + 1) => G a (ε⁻¹ • x) j) := fun j =>
      ((measurable_pi_apply j).comp hGm).comp
        (measurable_const.prodMk (measurable_id.const_smul ε⁻¹))
    refine (hC (fun x => G a (ε⁻¹ • x)) (fun j => (hFa j).aestronglyMeasurable)
      (fun j => (ha j).2)).trans ?_
    rw [ENNReal.ofReal_mul hC1.le,
      ENNReal.ofReal_sum_of_nonneg (fun j _ => Real.rpow_nonneg (hZc0 j a) _)]
    gcongr ?_ * ?_
    · exact ENNReal.ofReal_le_ofReal (by linarith)
    · refine Finset.sum_le_sum fun j _ => ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg (hZc0 j a) (by norm_num)]
      exact ENNReal.rpow_le_rpow (ha j).1 (by norm_num)

end Vector


/-! ## The two regimes of (4.126): `m < b` and `m = b = d/2` -/

section Regimes

/-- `(κ x²)^{1/2} = κ^{1/2} x`, for the square roots in (4.126). -/
theorem rpow_half_mul_sq_sqfn {κ x : ℝ} (hκ : 0 ≤ κ) (hx : 0 ≤ x) :
    (κ * x ^ 2) ^ (1 / 2 : ℝ) = κ ^ (1 / 2 : ℝ) * x := by
  rw [Real.mul_rpow hκ (sq_nonneg x), ← Real.sqrt_eq_rpow (x ^ 2), Real.sqrt_sq hx]

/-- The time integral `∫_τ^1 t^n (τ/t)^b dt` of (4.126) is nonnegative. -/
theorem integral_Ioc_pow_mul_rpow_nonneg (n : ℕ) {τ b : ℝ} (hτ : 0 < τ) :
    0 ≤ ∫ t in Ioc τ 1, t ^ n * (τ / t) ^ b :=
  setIntegral_nonneg measurableSet_Ioc fun _ ht =>
    mul_nonneg (pow_nonneg (hτ.trans ht.1).le n)
      (Real.rpow_nonneg (div_nonneg hτ.le (hτ.trans ht.1).le) _)

/-- **(4.126) for `m < b`** (the case `α < d/2` of the proof of Theorem 4.24, with the decay
exponent `b` of (4.142) after the interpolation of Lemma A.3(ii)): the large heat times give
`∫_{ε²}^1 t^{m-1} (ε²/t)^b dt ≤ ε^{2m}/(b - m)` and the small ones `ε^{2m}/m`, so that
`‖G(·/ε)‖_{H^{-m}(B_1)} ≤ O_σ(C ε^m)`, `m = n + 1`. -/
theorem exists_osBound_vectorNegativeSobolev_below (hd : 1 ≤ d) (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (G : Ω → Vec d → Vec d), Measurable (fun p : Ω × Vec d => G p.1 p.2) →
      ∀ ε σ A b B : ℝ, 0 < ε → ε < 1 → 0 < σ → 0 < B → (n : ℝ) + 1 < b →
      (∀ (z : Vec d) (r : ℝ), 1 ≤ r → r ≤ ε⁻¹ →
        (∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y • G a y)) ∧
        AEOsBound P (fun a => euclideanNorm (∫ y, heatKernel z r y • G a y)) σ (A * r ^ (-b))) →
      (∀ j : Fin d, ∃ W : Ω → ℝ, OsBound P W (σ / 2) B ∧ ∀ᵐ a ∂P,
        ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖G a (ε⁻¹ • x) j‖ₑ ^ 2 ≤
          ENNReal.ofReal (W a)) →
      ∃ Z : Ω → ℝ, Measurable Z ∧
        OsBound P Z σ (D * (2 * quasiTriangleConst σ) ^ (d - 1) *
          (quasiTriangleConst (σ / 2) * (lemmaA4Const (σ / 2) * expWeightMass d * A ^ 2 /
            (b - (n + 1)) + heatYoungConst d * B / (n + 1))) ^ (1 / 2 : ℝ) * ε ^ (n + 1)) ∧
        ∀ᵐ a ∂P, vectorNegativeIntegerSobolevNorm (n + 1) (originBall d 1)
          (fun x => G a (ε⁻¹ • x)) ≤ ENNReal.ofReal (Z a) := by
  obtain ⟨D, hD, hmain⟩ := exists_osBound_vectorNegativeSobolev_rescaled.{u} hd n
  refine ⟨D, hD, ?_⟩
  intro Ω _ P _ G hGm ε σ A b B hε hε1 hσ hB hb hlarge hsmall
  obtain ⟨Z, hZm, hZ, hZle⟩ := hmain P G hGm ε σ A b B hε hε1 hσ hlarge hsmall
  refine ⟨Z, hZm, hZ.mono_scale ?_, hZle⟩
  rw [squareScale]
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε21 : ε ^ 2 ≤ 1 := by nlinarith
  have hq := two_le_quasiTriangleConst (half_pos hσ)
  have hq' := two_le_quasiTriangleConst hσ
  have hL := one_le_lemmaA4Const (half_pos hσ)
  have hM := expWeightMass_pos (d := d)
  have hY := heatYoungConst_pos d
  have hI := integral_Ioc_pow_mul_rpow_le hb hε2 hε21
  have hI0 := integral_Ioc_pow_mul_rpow_nonneg n (b := b) hε2
  have hbn : 0 < b - (n + 1) := by linarith
  have hLM : 0 ≤ lemmaA4Const (σ / 2) * expWeightMass d := mul_nonneg (by linarith) hM.le
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  set κ := quasiTriangleConst (σ / 2) * (lemmaA4Const (σ / 2) * expWeightMass d * A ^ 2 /
    (b - (n + 1)) + heatYoungConst d * B / (n + 1)) with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg (by linarith) (add_nonneg
    (div_nonneg (mul_nonneg hLM (sq_nonneg A)) hbn.le) (div_nonneg (mul_nonneg hY.le hB.le) hn1.le))
  set θ := quasiTriangleConst (σ / 2) * (lemmaA4Const (σ / 2) * expWeightMass d *
      (A ^ 2 * ∫ t in Ioc (ε ^ 2) 1, t ^ n * (ε ^ 2 / t) ^ b) +
    heatYoungConst d * ((ε ^ 2) ^ (n + 1) / (n + 1)) * B) with hθ
  have hθ0 : 0 ≤ θ := mul_nonneg (by linarith) (add_nonneg
    (mul_nonneg hLM (mul_nonneg (sq_nonneg A) hI0))
    (mul_nonneg (mul_nonneg hY.le (by positivity)) hB.le))
  have hθle : θ ≤ κ * (ε ^ (n + 1)) ^ 2 := by
    have h1 : lemmaA4Const (σ / 2) * expWeightMass d *
        (A ^ 2 * ∫ t in Ioc (ε ^ 2) 1, t ^ n * (ε ^ 2 / t) ^ b) ≤
        lemmaA4Const (σ / 2) * expWeightMass d * (A ^ 2 * ((ε ^ 2) ^ (n + 1) / (b - (n + 1)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI (sq_nonneg A)) hLM
    calc θ ≤ quasiTriangleConst (σ / 2) * (lemmaA4Const (σ / 2) * expWeightMass d *
          (A ^ 2 * ((ε ^ 2) ^ (n + 1) / (b - (n + 1)))) +
          heatYoungConst d * ((ε ^ 2) ^ (n + 1) / (n + 1)) * B) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) (by linarith)
      _ = κ * (ε ^ (n + 1)) ^ 2 := by
        rw [hκ]
        field_simp
        ring
  have hDq : 0 ≤ D * (2 * quasiTriangleConst σ) ^ (d - 1) :=
    mul_nonneg hD.le (pow_nonneg (by linarith) _)
  calc D * (2 * quasiTriangleConst σ) ^ (d - 1) * θ ^ (1 / 2 : ℝ)
      ≤ D * (2 * quasiTriangleConst σ) ^ (d - 1) * (κ * (ε ^ (n + 1)) ^ 2) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hθ0 hθle (by norm_num)) hDq
    _ = D * (2 * quasiTriangleConst σ) ^ (d - 1) * κ ^ (1 / 2 : ℝ) * ε ^ (n + 1) := by
        rw [rpow_half_mul_sq_sqfn hκ0 (pow_nonneg hε.le _)]
        ring

/-- **(4.126) at the critical exponent `m = b`** (the case `α = d/2` of the proof of Theorem 4.24):
for `ε < 1/2`, `∫_{ε²}^1 t^{m-1} (ε²/t)^m dt = 2 ε^{2m} |log ε|` and the small heat times give
`ε^{2m}/m ≤ ε^{2m} |log ε|/(m log 2)`, so that
`‖G(·/ε)‖_{H^{-m}(B_1)} ≤ O_σ(C ε^m |log ε|^{1/2})`, `m = n + 1`. -/
theorem exists_osBound_vectorNegativeSobolev_critical (hd : 1 ≤ d) (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (G : Ω → Vec d → Vec d), Measurable (fun p : Ω × Vec d => G p.1 p.2) →
      ∀ ε σ A B : ℝ, 0 < ε → ε < 1 / 2 → 0 < σ → 0 < B →
      (∀ (z : Vec d) (r : ℝ), 1 ≤ r → r ≤ ε⁻¹ →
        (∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y • G a y)) ∧
        AEOsBound P (fun a => euclideanNorm (∫ y, heatKernel z r y • G a y)) σ
          (A * r ^ (-((n : ℝ) + 1)))) →
      (∀ j : Fin d, ∃ W : Ω → ℝ, OsBound P W (σ / 2) B ∧ ∀ᵐ a ∂P,
        ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖G a (ε⁻¹ • x) j‖ₑ ^ 2 ≤
          ENNReal.ofReal (W a)) →
      ∃ Z : Ω → ℝ, Measurable Z ∧
        OsBound P Z σ (D * (2 * quasiTriangleConst σ) ^ (d - 1) *
          (quasiTriangleConst (σ / 2) * (2 * (lemmaA4Const (σ / 2) * expWeightMass d * A ^ 2) +
            heatYoungConst d * B / ((n + 1) * Real.log 2))) ^ (1 / 2 : ℝ) * ε ^ (n + 1) *
          |Real.log ε| ^ (1 / 2 : ℝ)) ∧
        ∀ᵐ a ∂P, vectorNegativeIntegerSobolevNorm (n + 1) (originBall d 1)
          (fun x => G a (ε⁻¹ • x)) ≤ ENNReal.ofReal (Z a) := by
  obtain ⟨D, hD, hmain⟩ := exists_osBound_vectorNegativeSobolev_rescaled.{u} hd n
  refine ⟨D, hD, ?_⟩
  intro Ω _ P _ G hGm ε σ A B hε hε1 hσ hB hlarge hsmall
  obtain ⟨Z, hZm, hZ, hZle⟩ := hmain P G hGm ε σ A ((n : ℝ) + 1) B hε (by linarith) hσ
    hlarge hsmall
  refine ⟨Z, hZm, hZ.mono_scale ?_, hZle⟩
  rw [squareScale]
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε21 : ε ^ 2 ≤ 1 := by nlinarith
  have hq := two_le_quasiTriangleConst (half_pos hσ)
  have hq' := two_le_quasiTriangleConst hσ
  have hL := one_le_lemmaA4Const (half_pos hσ)
  have hM := expWeightMass_pos (d := d)
  have hY := heatYoungConst_pos d
  have hLM : 0 ≤ lemmaA4Const (σ / 2) * expWeightMass d := mul_nonneg (by linarith) hM.le
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogε : Real.log ε < -Real.log 2 := by
    have h := Real.log_lt_log hε hε1
    rwa [one_div, Real.log_inv] at h
  have hℓ : |Real.log ε| = -Real.log ε := abs_of_neg (by linarith)
  have hℓ2 : Real.log 2 ≤ |Real.log ε| := by rw [hℓ]; linarith
  have hτlog : -Real.log (ε ^ 2) = 2 * |Real.log ε| := by
    rw [Real.log_pow, hℓ]
    push_cast
    ring
  have hI := integral_Ioc_pow_mul_pow_succ_eq n hε2 hε21
  set ℓ := |Real.log ε| with hℓdef
  set κ := quasiTriangleConst (σ / 2) * (2 * (lemmaA4Const (σ / 2) * expWeightMass d * A ^ 2) +
    heatYoungConst d * B / ((n + 1) * Real.log 2)) with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg (by linarith) (add_nonneg
    (mul_nonneg zero_le_two (mul_nonneg hLM (sq_nonneg A)))
    (div_nonneg (mul_nonneg hY.le hB.le) (mul_pos hn1 hlog2).le))
  have hℓ0 : 0 ≤ ℓ := abs_nonneg _
  set θ := quasiTriangleConst (σ / 2) * (lemmaA4Const (σ / 2) * expWeightMass d *
      (A ^ 2 * ∫ t in Ioc (ε ^ 2) 1, t ^ n * (ε ^ 2 / t) ^ ((n : ℝ) + 1)) +
    heatYoungConst d * ((ε ^ 2) ^ (n + 1) / (n + 1)) * B) with hθ
  have hsmallle : (ε ^ 2) ^ (n + 1) / (n + 1) ≤
      (ε ^ 2) ^ (n + 1) * ℓ / ((n + 1) * Real.log 2) := by
    rw [div_le_div_iff₀ hn1 (mul_pos hn1 hlog2)]
    have hp : 0 ≤ (ε ^ 2) ^ (n + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hℓ2 (mul_nonneg hp hn1.le)]
  have hθle : θ ≤ κ * ℓ * (ε ^ (n + 1)) ^ 2 := by
    rw [hθ, hI, hτlog]
    calc quasiTriangleConst (σ / 2) * (lemmaA4Const (σ / 2) * expWeightMass d *
          (A ^ 2 * ((ε ^ 2) ^ (n + 1) * (2 * ℓ))) +
          heatYoungConst d * ((ε ^ 2) ^ (n + 1) / (n + 1)) * B)
        ≤ quasiTriangleConst (σ / 2) * (lemmaA4Const (σ / 2) * expWeightMass d *
          (A ^ 2 * ((ε ^ 2) ^ (n + 1) * (2 * ℓ))) +
          heatYoungConst d * ((ε ^ 2) ^ (n + 1) * ℓ / ((n + 1) * Real.log 2)) * B) := by
          refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by linarith)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmallle hY.le) hB.le
      _ = κ * ℓ * (ε ^ (n + 1)) ^ 2 := by
        rw [hκ]
        field_simp
        ring
  have hθ0 : 0 ≤ θ := by
    have hI0 := integral_Ioc_pow_mul_rpow_nonneg n (b := (n : ℝ) + 1) hε2
    exact mul_nonneg (by linarith) (add_nonneg
      (mul_nonneg hLM (mul_nonneg (sq_nonneg A) hI0))
      (mul_nonneg (mul_nonneg hY.le (by positivity)) hB.le))
  have hDq : 0 ≤ D * (2 * quasiTriangleConst σ) ^ (d - 1) :=
    mul_nonneg hD.le (pow_nonneg (by linarith) _)
  calc D * (2 * quasiTriangleConst σ) ^ (d - 1) * θ ^ (1 / 2 : ℝ)
      ≤ D * (2 * quasiTriangleConst σ) ^ (d - 1) * (κ * ℓ * (ε ^ (n + 1)) ^ 2) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hθ0 hθle (by norm_num)) hDq
    _ = D * (2 * quasiTriangleConst σ) ^ (d - 1) * κ ^ (1 / 2 : ℝ) * ε ^ (n + 1) *
          ℓ ^ (1 / 2 : ℝ) := by
        rw [rpow_half_mul_sq_sqfn (mul_nonneg hκ0 hℓ0) (pow_nonneg hε.le _),
          Real.mul_rpow hκ0 hℓ0]
        ring

end Regimes

/-! ## The corrector gradient and the flux -/

section Corrector

variable {Λ : ℝ}

/-- The jointly measurable version `ã(e + ∇φ_e) - ā e` of the flux, with the jointly measurable
version `ã = coefficientVersion` of the coefficient field. -/
def fluxVersion {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P) (e : Vec d)
    (a : CoefficientField d Λ) (y : Vec d) : Vec d :=
  (coefficientVersion a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e

/-- Joint measurability of the version `ã(e + ∇φ_e) - ā e` of the flux in (4.126). -/
theorem measurable_fluxVersion {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P)
    (e : Vec d) :
    Measurable (fun p : CoefficientField d Λ × Vec d => fluxVersion S e p.1 p.2) := by
  refine Measurable.sub (measurable_pi_iff.mpr fun i => ?_) measurable_const
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.measurable_sum _ fun j _ => Measurable.mul ?_ ?_
  · exact measurable_coefficientVersionEntry i j
  · exact (measurable_pi_apply j).comp (measurable_const.add (S.corrector e).measurable_grad)

/-- For every coefficient field `a`, the version of the flux in (4.126) agrees almost everywhere
with `a(e + ∇φ_e) - ā e`. -/
theorem ae_fluxVersion_eq {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P)
    (e : Vec d) (a : CoefficientField d Λ) :
    ∀ᵐ y ∂(volume : Measure (Vec d)), fluxVersion S e a y =
      (a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e := by
  filter_upwards [ae_coefficientVersion_eq a] with y hy
  simp only [fluxVersion, hy]

/-- The rescaled version `ã(·/ε)(e + ∇φ_e(·/ε)) - ā e` of the flux in (4.126) agrees almost
everywhere with the rescaled flux. -/
theorem ae_fluxVersion_rescaled_eq {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) (e : Vec d) (a : CoefficientField d Λ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), fluxVersion S e a (ε⁻¹ • x) =
      (a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) - S.homogenized.mulVec e :=
  (Measure.quasiMeasurePreserving_smul (μ := (volume : Measure (Vec d)))
    (inv_ne_zero hε.ne')).ae (ae_fluxVersion_eq S e a)

/-- (4.142) for the flux passes to its jointly measurable version. -/
theorem fluxVersion_large_of_flux {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) (e : Vec d) {σ θ : ℝ} {z : Vec d} {r : ℝ}
    (h : (∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y •
        ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e))) ∧
      AEOsBound P (fun a => euclideanNorm (∫ y, heatKernel z r y •
        ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e))) σ θ) :
    (∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y • fluxVersion S e a y)) ∧
      AEOsBound P (fun a => euclideanNorm (∫ y, heatKernel z r y • fluxVersion S e a y)) σ θ := by
  obtain ⟨hint, hos⟩ := h
  have heq : ∀ a : CoefficientField d Λ,
      (fun y => heatKernel z r y • fluxVersion S e a y) =ᵐ[volume]
      fun y => heatKernel z r y •
        ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e) := fun a => by
    filter_upwards [ae_fluxVersion_eq S e a] with y hy
    rw [hy]
  refine ⟨?_, ?_⟩
  · filter_upwards [hint] with a ha
    exact ha.congr (heq a).symm
  · have hfun : (fun a => euclideanNorm (∫ y, heatKernel z r y • fluxVersion S e a y)) =
        fun a => euclideanNorm (∫ y, heatKernel z r y •
          ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e)) := by
      funext a
      rw [integral_congr_ae (heq a)]
    rw [hfun]
    exact hos

/-- (4.143) for the flux passes to its jointly measurable version. -/
theorem fluxVersion_small_of_flux {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) (e : Vec d) {ε : ℝ} (hε : 0 < ε) {W : CoefficientField d Λ → ℝ}
    (j : Fin d)
    (h : ∀ᵐ a ∂P, ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
      ‖((a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) -
        S.homogenized.mulVec e) j‖ₑ ^ 2 ≤ ENNReal.ofReal (W a)) :
    ∀ᵐ a ∂P, ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
      ‖fluxVersion S e a (ε⁻¹ • x) j‖ₑ ^ 2 ≤ ENNReal.ofReal (W a) := by
  filter_upwards [h] with a ha
  refine le_of_eq_of_le (lintegral_congr_ae ?_) ha
  filter_upwards [ae_fluxVersion_rescaled_eq S e a hε] with x hx
  rw [hx]

/-- **The gradient and the flux together**: bounds `O_σ(s)` of the `H^{-m}(B_1)` norms of the
rescaled corrector gradient and of the rescaled version of the flux give a bound `O_σ(2 c_σ s)` of
the sum of the norms of the rescaled gradient and flux, the form of the conclusion of (4.126). -/
theorem exists_osBound_corrector_flux_of_vector {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) (e : Vec d) {ε σ s : ℝ} (hε : 0 < ε) (m : ℕ)
    (h1 : ∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧ OsBound P Z σ s ∧ ∀ᵐ a ∂P,
      vectorNegativeIntegerSobolevNorm m (originBall d 1)
        (fun x => (S.corrector e).grad a (ε⁻¹ • x)) ≤ ENNReal.ofReal (Z a))
    (h2 : ∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧ OsBound P Z σ s ∧ ∀ᵐ a ∂P,
      vectorNegativeIntegerSobolevNorm m (originBall d 1)
        (fun x => fluxVersion S e a (ε⁻¹ • x)) ≤ ENNReal.ofReal (Z a)) :
    ∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧
      OsBound P Z σ (2 * quasiTriangleConst σ * s) ∧
      ∀ᵐ a ∂P,
        vectorNegativeIntegerSobolevNorm m (originBall d 1)
          (fun x => (S.corrector e).grad a (ε⁻¹ • x)) +
        vectorNegativeIntegerSobolevNorm m (originBall d 1)
          (fun x => (a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) -
            S.homogenized.mulVec e) ≤
        ENNReal.ofReal (Z a) := by
  obtain ⟨Z₁, -, hZ₁, hZ₁le⟩ := h1
  obtain ⟨Z₂, -, hZ₂, hZ₂le⟩ := h2
  have h := osBound_add_quasi hZ₁.max_zero hZ₂.max_zero
  refine ⟨fun a => max (Z₁ a) 0 + max (Z₂ a) 0, h.1, h.mono_scale (le_of_eq (by ring)), ?_⟩
  filter_upwards [hZ₁le, hZ₂le] with a ha1 ha2
  have hcongr : vectorNegativeIntegerSobolevNorm m (originBall d 1)
      (fun x => fluxVersion S e a (ε⁻¹ • x)) =
      vectorNegativeIntegerSobolevNorm m (originBall d 1)
        (fun x => (a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) -
          S.homogenized.mulVec e) := by
    unfold vectorNegativeIntegerSobolevNorm
    refine Finset.sum_congr rfl fun j _ => negativeIntegerSobolevNorm_congr_ae ?_
    filter_upwards [ae_fluxVersion_rescaled_eq S e a hε] with x hx
    rw [hx]
  rw [← hcongr, ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
  exact add_le_add (ha1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    (ha2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))

/-- **(4.126) for `m < b`**, the inner statement of `NegativeSobolevCorrectorBelow` (with
`m = n + 1` and `Z ≤ O_σ(C ε^m)`), from (4.142) with the decay `r^{-b}`, `b > m`, at the radii
`1 ≤ r ≤ ε⁻¹`, and (4.143) for `p = 2`, for the corrector gradient and the flux. `D` depends on
`d` and `n`. -/
theorem negativeSobolevCorrector_below_of_scales (hd : 1 ≤ d) (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (P : Measure (CoefficientField d Λ)) [IsProbabilityMeasure P]
      (S : HomogenizationData P) (e : Vec d) (ε σ A b B : ℝ), 0 < ε → ε < 1 → 0 < σ → 0 < B →
      (n : ℝ) + 1 < b →
      (∀ (z : Vec d) (r : ℝ), 1 ≤ r → r ≤ ε⁻¹ →
        (∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y • (S.corrector e).grad a y)) ∧
        AEOsBound P (fun a => euclideanNorm (∫ y, heatKernel z r y • (S.corrector e).grad a y))
          σ (A * r ^ (-b))) →
      (∀ (z : Vec d) (r : ℝ), 1 ≤ r → r ≤ ε⁻¹ →
        (∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y •
          ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e))) ∧
        AEOsBound P (fun a => euclideanNorm (∫ y, heatKernel z r y •
          ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e)))
          σ (A * r ^ (-b))) →
      (∀ j : Fin d, ∃ W : CoefficientField d Λ → ℝ, OsBound P W (σ / 2) B ∧ ∀ᵐ a ∂P,
        ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
          ‖(S.corrector e).grad a (ε⁻¹ • x) j‖ₑ ^ 2 ≤ ENNReal.ofReal (W a)) →
      (∀ j : Fin d, ∃ W : CoefficientField d Λ → ℝ, OsBound P W (σ / 2) B ∧ ∀ᵐ a ∂P,
        ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
          ‖((a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) -
            S.homogenized.mulVec e) j‖ₑ ^ 2 ≤ ENNReal.ofReal (W a)) →
      ∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧
        OsBound P Z σ (2 * quasiTriangleConst σ * (D * (2 * quasiTriangleConst σ) ^ (d - 1) *
          (quasiTriangleConst (σ / 2) * (lemmaA4Const (σ / 2) * expWeightMass d * A ^ 2 /
            (b - (n + 1)) + heatYoungConst d * B / (n + 1))) ^ (1 / 2 : ℝ) * ε ^ (n + 1))) ∧
        ∀ᵐ a ∂P,
          vectorNegativeIntegerSobolevNorm (n + 1) (originBall d 1)
            (fun x => (S.corrector e).grad a (ε⁻¹ • x)) +
          vectorNegativeIntegerSobolevNorm (n + 1) (originBall d 1)
            (fun x => (a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) -
              S.homogenized.mulVec e) ≤
          ENNReal.ofReal (Z a) := by
  obtain ⟨D, hD, hb⟩ := exists_osBound_vectorNegativeSobolev_below.{0} hd n
  refine ⟨D, hD, fun P _ S e ε σ A b B hε hε1 hσ hB hbn hlg hlf hsg hsf => ?_⟩
  refine exists_osBound_corrector_flux_of_vector S e hε (n + 1) ?_ ?_
  · exact hb P (S.corrector e).grad (S.corrector e).measurable_grad ε σ A b B hε hε1 hσ hB hbn
      hlg hsg
  · refine hb P (fluxVersion S e) (measurable_fluxVersion S e) ε σ A b B hε hε1 hσ hB hbn
      (fun z r hr1 hr2 => fluxVersion_large_of_flux S e (hlf z r hr1 hr2)) fun j => ?_
    obtain ⟨W, hW, hWle⟩ := hsf j
    exact ⟨W, hW, fluxVersion_small_of_flux S e hε j hWle⟩

/-- **(4.126) at the critical exponent `m = d/2`**, the inner statement of
`NegativeSobolevCorrectorCritical` (with `m = n + 1` and `Z ≤ O_σ(C ε^m |log ε|^{1/2})`), from
(4.142) with the decay `r^{-m}` at the radii `1 ≤ r ≤ ε⁻¹` and (4.143) for `p = 2`, for the
corrector gradient and the flux. -/
theorem negativeSobolevCorrector_critical_of_scales (hd : 1 ≤ d) (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (P : Measure (CoefficientField d Λ)) [IsProbabilityMeasure P]
      (S : HomogenizationData P) (e : Vec d) (ε σ A B : ℝ), 0 < ε → ε < 1 / 2 → 0 < σ →
      0 < B →
      (∀ (z : Vec d) (r : ℝ), 1 ≤ r → r ≤ ε⁻¹ →
        (∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y • (S.corrector e).grad a y)) ∧
        AEOsBound P (fun a => euclideanNorm (∫ y, heatKernel z r y • (S.corrector e).grad a y))
          σ (A * r ^ (-((n : ℝ) + 1)))) →
      (∀ (z : Vec d) (r : ℝ), 1 ≤ r → r ≤ ε⁻¹ →
        (∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y •
          ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e))) ∧
        AEOsBound P (fun a => euclideanNorm (∫ y, heatKernel z r y •
          ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e)))
          σ (A * r ^ (-((n : ℝ) + 1)))) →
      (∀ j : Fin d, ∃ W : CoefficientField d Λ → ℝ, OsBound P W (σ / 2) B ∧ ∀ᵐ a ∂P,
        ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
          ‖(S.corrector e).grad a (ε⁻¹ • x) j‖ₑ ^ 2 ≤ ENNReal.ofReal (W a)) →
      (∀ j : Fin d, ∃ W : CoefficientField d Λ → ℝ, OsBound P W (σ / 2) B ∧ ∀ᵐ a ∂P,
        ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
          ‖((a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) -
            S.homogenized.mulVec e) j‖ₑ ^ 2 ≤ ENNReal.ofReal (W a)) →
      ∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧
        OsBound P Z σ (2 * quasiTriangleConst σ * (D * (2 * quasiTriangleConst σ) ^ (d - 1) *
          (quasiTriangleConst (σ / 2) * (2 * (lemmaA4Const (σ / 2) * expWeightMass d * A ^ 2) +
            heatYoungConst d * B / ((n + 1) * Real.log 2))) ^ (1 / 2 : ℝ) * ε ^ (n + 1) *
          |Real.log ε| ^ (1 / 2 : ℝ))) ∧
        ∀ᵐ a ∂P,
          vectorNegativeIntegerSobolevNorm (n + 1) (originBall d 1)
            (fun x => (S.corrector e).grad a (ε⁻¹ • x)) +
          vectorNegativeIntegerSobolevNorm (n + 1) (originBall d 1)
            (fun x => (a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) -
              S.homogenized.mulVec e) ≤
          ENNReal.ofReal (Z a) := by
  obtain ⟨D, hD, hb⟩ := exists_osBound_vectorNegativeSobolev_critical.{0} hd n
  refine ⟨D, hD, fun P _ S e ε σ A B hε hε1 hσ hB hlg hlf hsg hsf => ?_⟩
  refine exists_osBound_corrector_flux_of_vector S e hε (n + 1) ?_ ?_
  · exact hb P (S.corrector e).grad (S.corrector e).measurable_grad ε σ A B hε hε1 hσ hB
      hlg hsg
  · refine hb P (fluxVersion S e) (measurable_fluxVersion S e) ε σ A B hε hε1 hσ hB
      (fun z r hr1 hr2 => fluxVersion_large_of_flux S e (hlf z r hr1 hr2)) fun j => ?_
    obtain ⟨W, hW, hWle⟩ := hsf j
    exact ⟨W, hW, fluxVersion_small_of_flux S e hε j hWle⟩

end Corrector

end QSH
