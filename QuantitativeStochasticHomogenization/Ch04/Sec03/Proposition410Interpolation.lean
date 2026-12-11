import QuantitativeStochasticHomogenization.Ch04.Sec03.Proposition410Printed

/-!
# Proposition 4.10 by the printed route: the interpolation (4.68)-(4.69)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.3, proof of Proposition 4.10 (AKM 9596-9696), second part: `Add(s/2, 2α)` and the base
case Proposition 4.3 give `Add(s, α + η)`.

With `Y` the minimal scale of Proposition 4.3 and `b(x) = 1{Y(x) ≥ r}`, the additivity defect
`Δ = ∫ Φ_{z,ρ}(x) (J₁(Φ_{z,R}) − J₁(Φ_{x,r})) dx` splits into the part on the good centers,
`I = ∫ Φ_{z,ρ}(x) (J₁(Φ_{z,R}) − J₁(Φ_{x,r})) (1 − b(x)) dx`, and the part on the bad centers, which
is at most `M ∫ Φ_{z,ρ} b` when `|J₁(Φ_{z,R}) − J₁(Φ_{x,r})| ≤ M` ((4.15) and (4.69)):
`abs_integral_sub_le_good_add_bad`.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The split of the defect into good and bad centers** (AKM 9605-9622, (4.68)-(4.69)): for a
probability density `Φ`, an integrable bounded `g` with `|g| ≤ M` and a weight `b ∈ [0, 1]`,
`∫ Φ g = ∫ Φ g (1 − b) + ∫ Φ g b` and `|∫ Φ g b| ≤ M ∫ Φ b`. -/
theorem integral_split_good_bad {Φ g b : Vec d → ℝ} {M : ℝ} (hΦ0 : ∀ x, 0 ≤ Φ x)
    (hΦi : Integrable Φ) (hg : AEStronglyMeasurable g volume) (hgM : ∀ x, |g x| ≤ M)
    (hb : AEStronglyMeasurable b volume) (hb0 : ∀ x, 0 ≤ b x) (hb1 : ∀ x, b x ≤ 1) :
    Integrable (fun x => Φ x * (g x * (1 - b x))) ∧
      Integrable (fun x => Φ x * g x) ∧ Integrable (fun x => Φ x * b x) ∧
      (∫ x, Φ x * g x) = (∫ x, Φ x * (g x * (1 - b x))) + ∫ x, Φ x * (g x * b x) ∧
      |∫ x, Φ x * (g x * b x)| ≤ M * ∫ x, Φ x * b x := by
  have hM : ∀ x, 0 ≤ M := fun x => (abs_nonneg _).trans (hgM x)
  have hΦg : Integrable fun x => Φ x * g x :=
    hΦi.mul_bdd hg (c := M) (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hgM x)
  have hΦb : Integrable fun x => Φ x * b x :=
    hΦi.mul_bdd hb (c := 1) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb0 x)]; exact hb1 x)
  have hgb : AEStronglyMeasurable (fun x => g x * b x) volume := hg.mul hb
  have hΦgb : Integrable fun x => Φ x * (g x * b x) :=
    hΦi.mul_bdd hgb (c := M) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb0 x)]
      nlinarith [hgM x, hb0 x, hb1 x, abs_nonneg (g x)])
  have hΦg1 : Integrable fun x => Φ x * (g x * (1 - b x)) := by
    refine (hΦg.sub hΦgb).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]
    ring
  refine ⟨hΦg1, hΦg, hΦb, ?_, ?_⟩
  · rw [← integral_add hΦg1 hΦgb]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  · have h1 : |∫ x, Φ x * (g x * b x)| ≤ ∫ x, |Φ x * (g x * b x)| :=
      abs_integral_le_integral_abs
    have h2 : ∫ x, |Φ x * (g x * b x)| ≤ ∫ x, M * (Φ x * b x) := by
      refine integral_mono hΦgb.abs (hΦb.const_mul M) fun x => ?_
      have hx := hgM x
      show |Φ x * (g x * b x)| ≤ M * (Φ x * b x)
      rw [abs_mul, abs_mul, abs_of_nonneg (hΦ0 x), abs_of_nonneg (hb0 x)]
      have := mul_le_mul_of_nonneg_right hx (mul_nonneg (hΦ0 x) (hb0 x))
      nlinarith [abs_nonneg (g x), hΦ0 x, hb0 x]
    rw [integral_const_mul] at h2
    linarith

/-- **The real inequalities of the interpolation** (AKM 9626-9671): with `Δ = I + B`, `|B| ≤ m`,
`|Δ| ≤ M` and an indicator value `e ∈ [0, 1]` of `{Y(z) ≥ R}`,
`|Δ| ≤ |I| (1 − e) + m + M e` and `|I| (1 − e) ≤ |Δ| + m`. -/
theorem abs_le_good_add_bad {Δ I B m M e : ℝ} (hΔ : Δ = I + B) (hB : |B| ≤ m) (hM : |Δ| ≤ M)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    |Δ| ≤ |I| * (1 - e) + m + M * e ∧ |I| * (1 - e) ≤ |Δ| + m := by
  have hI : |I| ≤ |Δ| + |B| := by
    have := abs_sub (Δ) B
    rw [show Δ - B = I by rw [hΔ]; ring] at this
    exact this
  have hΔle : |Δ| ≤ |I| + |B| := by rw [hΔ]; exact abs_add_le I B
  have hm0 : 0 ≤ m := (abs_nonneg _).trans hB
  have hI0 := abs_nonneg I
  have hΔ0 := abs_nonneg Δ
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hM he0, mul_le_mul_of_nonneg_right hΔle
      (sub_nonneg.mpr he1)]
  · nlinarith [mul_le_mul_of_nonneg_right hI (sub_nonneg.mpr he1)]

/-- **Lemma A.3 (i) applied to the good part** (AKM 9639-9654): if `0 ≤ W ≤ δ` almost surely and
`W ≤ O_{s/2}(θ)`, then `W ≤ O_s(δ (θ/δ)^{1/2})`. Lemma A.3 (i) (`OsBound.of_mem_Icc`) is applied,
with `s/2 < s`, to `X = min(W/δ, 1)` (fill: the minimum makes `X ∈ [0, 1]` everywhere; it equals
`W/δ` almost surely). -/
theorem osBound_of_ae_le_of_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → ℝ}
    {s θ δ : ℝ} (hW : Measurable W) (hW0 : ∀ ω, 0 ≤ W ω) (hδ : 0 < δ)
    (hWδ : ∀ᵐ ω ∂P, W ω ≤ δ) (h : OsBound P W (s / 2) θ) :
    OsBound P W s (δ * (δ⁻¹ * θ) ^ (1 / 2 : ℝ)) := by
  have hs : 0 < s := by have := h.exponent_pos; linarith
  have hδi : 0 < δ⁻¹ := inv_pos.mpr hδ
  set X : Ω → ℝ := fun ω => min (δ⁻¹ * W ω) 1 with hXdef
  have hXm : Measurable X := (measurable_const.mul hW).min measurable_const
  have hX0 : ∀ ω, 0 ≤ X ω := fun ω => le_min (mul_nonneg hδi.le (hW0 ω)) zero_le_one
  have hX1 : ∀ ω, X ω ≤ 1 := fun ω => min_le_right _ _
  have hXos : OsBound P X (s / 2) (δ⁻¹ * θ) :=
    (h.const_mul hδi).of_le hXm fun ω => min_le_left _ _
  have hA3 := hXos.of_mem_Icc hX0 hX1 (by linarith : s / 2 < s)
  rw [show s / 2 / s = (1 / 2 : ℝ) by field_simp] at hA3
  refine (hA3.const_mul hδ).of_le_ae hW ?_
  filter_upwards [hWδ] with ω hω
  have h1 : δ⁻¹ * W ω ≤ 1 := by
    rw [← div_eq_inv_mul, div_le_one hδ]; exact hω
  show W ω ≤ δ * min (δ⁻¹ * W ω) 1
  rw [min_eq_left h1, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]

/-- The indicator `1{y ≥ r}` of a bad center (AKM 9605, (4.68)). -/
def badIndicator (r y : ℝ) : ℝ := if r ≤ y then 1 else 0

theorem badIndicator_of_le {r y : ℝ} (h : r ≤ y) : badIndicator r y = 1 := by
  unfold badIndicator; simp [h]

theorem badIndicator_of_not_le {r y : ℝ} (h : ¬ r ≤ y) : badIndicator r y = 0 := by
  unfold badIndicator; simp [h]

theorem badIndicator_nonneg (r y : ℝ) : 0 ≤ badIndicator r y := by
  unfold badIndicator; split_ifs <;> norm_num

theorem badIndicator_le_one (r y : ℝ) : badIndicator r y ≤ 1 := by
  unfold badIndicator; split_ifs <;> norm_num

/-- (4.24): `1{y ≥ r} ≤ (y/r)^k` for `y ≥ 0`, `r > 0`, `k ≥ 0`. -/
theorem badIndicator_le_rpow {r y k : ℝ} (hr : 0 < r) (hy : 0 ≤ y) (hk : 0 ≤ k) :
    badIndicator r y ≤ (r⁻¹ * y) ^ k := by
  unfold badIndicator
  split_ifs with h
  · refine Real.one_le_rpow ?_ hk
    rw [← div_eq_inv_mul, one_le_div hr]
    exact h
  · exact Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr hr.le) hy) _

theorem measurable_badIndicator {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : Measurable f)
    (r : ℝ) : Measurable fun x => badIndicator r (f x) := by
  unfold badIndicator
  exact Measurable.ite (measurableSet_le measurable_const hf) measurable_const measurable_const

/-- **(4.68)-(4.69) at a fixed coefficient field** (AKM 9596-9671). Let `Φ` be a probability
density, `f(x) = J₁(Φ_{x,r})`, `J_R = J₁(Φ_{z,R})`, `Y` the minimal scales with `Y ≥ 1`, and
`|J_R − f| ≤ M` ((4.15)). Suppose Proposition 4.3 holds at the good centers: `|f(x) − c| ≤ δ/2` for
almost every `x` with `Y(x) < r`, and `|J_R − c| ≤ δ/2` if `Y(z) < R`. With
`I = ∫ Φ (J_R − f)(1 − 1{Y ≥ r})` and `W = |I| (1 − 1{Y(z) ≥ R})`:
`|J_R − ∫ Φ f| ≤ W + M (∫ Φ (Y/r)^κ + (Y(z)/R)^κ)`, `W ≤ |J_R − ∫ Φ f| + M ∫ Φ (Y/r)^{2κ}`
((4.69) with (4.24)), and `W ≤ δ` ((4.68)). -/
theorem defect_bounds_good_bad {Φ f Xf : Vec d → ℝ} {JR Xz c δ M κ r R : ℝ}
    (hΦ0 : ∀ x, 0 ≤ Φ x) (hΦi : Integrable Φ) (hΦ1 : ∫ x, Φ x = 1)
    (hf : AEStronglyMeasurable f volume) (hXf : Measurable Xf) (hX1 : ∀ x, 1 ≤ Xf x)
    (hXz : 1 ≤ Xz) (hfM : ∀ x, |JR - f x| ≤ M) (hδ : 0 ≤ δ) (hr : 0 < r) (hR : 0 < R)
    (hκ : 0 ≤ κ) (hgood : ∀ᵐ x, Xf x < r → |f x - c| ≤ δ / 2)
    (hgoodR : Xz < R → |JR - c| ≤ δ / 2)
    (hF : Integrable fun x => Φ x * (r⁻¹ * Xf x) ^ κ)
    (hF2 : Integrable fun x => Φ x * (r⁻¹ * Xf x) ^ (2 * κ)) :
    |JR - ∫ x, Φ x * f x| ≤
        |∫ x, Φ x * ((JR - f x) * (1 - badIndicator r (Xf x)))| * (1 - badIndicator R Xz) +
          M * ((∫ x, Φ x * (r⁻¹ * Xf x) ^ κ) + (R⁻¹ * Xz) ^ κ) ∧
      |∫ x, Φ x * ((JR - f x) * (1 - badIndicator r (Xf x)))| * (1 - badIndicator R Xz) ≤
        |JR - ∫ x, Φ x * f x| + M * ∫ x, Φ x * (r⁻¹ * Xf x) ^ (2 * κ) ∧
      |∫ x, Φ x * ((JR - f x) * (1 - badIndicator r (Xf x)))| * (1 - badIndicator R Xz) ≤
        δ := by
  have hbm : Measurable fun x => badIndicator r (Xf x) := measurable_badIndicator hXf r
  obtain ⟨hΦg1, hΦg, hΦb, hsplit, hB⟩ := integral_split_good_bad (g := fun x => JR - f x)
    hΦ0 hΦi (aestronglyMeasurable_const.sub hf) hfM hbm.aestronglyMeasurable
    (fun x => badIndicator_nonneg _ _) (fun x => badIndicator_le_one _ _)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hfM 0)
  have hΦf : Integrable fun x => Φ x * f x := by
    refine ((hΦi.mul_const JR).sub hΦg).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]
    ring
  have hΔ : ∫ x, Φ x * (JR - f x) = JR - ∫ x, Φ x * f x := by
    rw [show (fun x => Φ x * (JR - f x)) = fun x => Φ x * JR - Φ x * f x from
      funext fun x => by ring, integral_sub (hΦi.mul_const JR) hΦf, integral_mul_const, hΦ1,
      one_mul]
  have hΔM : |JR - ∫ x, Φ x * f x| ≤ M := by
    rw [← hΔ]
    calc |∫ x, Φ x * (JR - f x)| ≤ ∫ x, |Φ x * (JR - f x)| := abs_integral_le_integral_abs
      _ ≤ ∫ x, Φ x * M := by
          refine integral_mono hΦg.abs (hΦi.mul_const M) fun x => ?_
          show |Φ x * (JR - f x)| ≤ Φ x * M
          rw [abs_mul, abs_of_nonneg (hΦ0 x)]
          exact mul_le_mul_of_nonneg_left (hfM x) (hΦ0 x)
      _ = M := by rw [integral_mul_const, hΦ1, one_mul]
  have hbF : ∫ x, Φ x * badIndicator r (Xf x) ≤ ∫ x, Φ x * (r⁻¹ * Xf x) ^ κ :=
    integral_mono hΦb hF fun x => mul_le_mul_of_nonneg_left
      (badIndicator_le_rpow hr (zero_le_one.trans (hX1 x)) hκ) (hΦ0 x)
  have hbF2 : ∫ x, Φ x * badIndicator r (Xf x) ≤ ∫ x, Φ x * (r⁻¹ * Xf x) ^ (2 * κ) :=
    integral_mono hΦb hF2 fun x => mul_le_mul_of_nonneg_left
      (badIndicator_le_rpow hr (zero_le_one.trans (hX1 x)) (by linarith)) (hΦ0 x)
  have heF : badIndicator R Xz ≤ (R⁻¹ * Xz) ^ κ :=
    badIndicator_le_rpow hR (zero_le_one.trans hXz) hκ
  obtain ⟨h1, h2⟩ := abs_le_good_add_bad (hΔ.symm.trans hsplit) hB hΔM
    (badIndicator_nonneg R Xz) (badIndicator_le_one R Xz)
  have h3 := mul_le_mul_of_nonneg_left hbF hM0
  have h4 := mul_le_mul_of_nonneg_left hbF2 hM0
  have h5 := mul_le_mul_of_nonneg_left heF hM0
  refine ⟨by linarith, by linarith, ?_⟩
  by_cases hz : R ≤ Xz
  · rw [badIndicator_of_le hz, sub_self, mul_zero]
    exact hδ
  · rw [badIndicator_of_not_le hz, sub_zero, mul_one]
    have hcR := hgoodR (not_le.mp hz)
    calc |∫ x, Φ x * ((JR - f x) * (1 - badIndicator r (Xf x)))|
        ≤ ∫ x, |Φ x * ((JR - f x) * (1 - badIndicator r (Xf x)))| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, Φ x * δ := by
          refine integral_mono_ae hΦg1.abs (hΦi.mul_const δ) ?_
          filter_upwards [hgood] with x hx
          show |Φ x * ((JR - f x) * (1 - badIndicator r (Xf x)))| ≤ Φ x * δ
          rw [abs_mul, abs_of_nonneg (hΦ0 x)]
          refine mul_le_mul_of_nonneg_left ?_ (hΦ0 x)
          by_cases hb : r ≤ Xf x
          · rw [badIndicator_of_le hb, sub_self, mul_zero, abs_zero]
            exact hδ
          · rw [badIndicator_of_not_le hb, sub_zero, mul_one]
            have hfx := hx (not_le.mp hb)
            have h6 := abs_sub_le JR c (f x)
            rw [abs_sub_comm c (f x)] at h6
            linarith
      _ = δ := by rw [integral_mul_const, hΦ1, one_mul]

/-- `(C'/r)^k ≤ C'^k r^{-β}` for `r ≥ 1` and `β ≤ k`. -/
theorem inv_mul_rpow_le_rpow_neg {r C' k β : ℝ} (hr : 1 ≤ r) (hC' : 0 < C') (hβk : β ≤ k) :
    (r⁻¹ * C') ^ k ≤ C' ^ k * r ^ (-β) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rw [Real.mul_rpow (inv_nonneg.mpr hr0.le) hC'.le, Real.inv_rpow hr0.le, ← Real.rpow_neg hr0.le,
    mul_comm]
  exact mul_le_mul_of_nonneg_left (rpow_neg_le_rpow_neg hr hβk) (Real.rpow_nonneg hC'.le _)

/-- `δ (θ/δ)^{1/2} = √δ θ^{1/2}`. -/
theorem mul_inv_mul_rpow_half {δ θ : ℝ} (hδ : 0 < δ) (hθ : 0 ≤ θ) :
    δ * (δ⁻¹ * θ) ^ (1 / 2 : ℝ) = Real.sqrt δ * (1 * θ) ^ (1 / 2 : ℝ) := by
  have hs : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  rw [one_mul, Real.mul_rpow (inv_nonneg.mpr hδ.le) hθ, Real.inv_rpow hδ.le,
    ← Real.sqrt_eq_rpow]
  calc δ * ((Real.sqrt δ)⁻¹ * θ ^ (1 / 2 : ℝ))
      = (Real.sqrt δ * Real.sqrt δ) * (Real.sqrt δ)⁻¹ * θ ^ (1 / 2 : ℝ) := by
        rw [Real.mul_self_sqrt hδ.le]; ring
    _ = Real.sqrt δ * (Real.sqrt δ * (Real.sqrt δ)⁻¹) * θ ^ (1 / 2 : ℝ) := by ring
    _ = Real.sqrt δ * θ ^ (1 / 2 : ℝ) := by rw [mul_inv_cancel₀ hs, mul_one]

section Improvement

variable {Λ : ℝ}

open BaseExponent

/-- **The stochastic combination of (4.66)-(4.69) at fixed parameters** (AKM 9626-9696): from
`Add(s/2, 2α)` at `(z, r, R, p, q)`, the minimal scales `Y` of Proposition 4.3 with their
`O_t` bounds and the heat kernel averages of `(Y/r)^{κ}`, `(Y/r)^{2κ}` (Lemma A.4), the additivity
defect is `O_s(D r^{-(α+η)})` (`addEstimateAt_improved_of_lemma_4_17`). -/
theorem addEstimateAt_improved_core {P : Measure (CoefficientField d Λ)} [IsProbabilityMeasure P]
    {S : HomogenizationData P} {J : CoefficientField d Λ → Vec d → ℝ → Vec d → Vec d → ℝ}
    (hJ : IsBoundedJointVersion P J) {X : CoefficientField d Λ → Vec d → ℝ}
    (hXm : Measurable (Function.uncurry X)) (hX1 : ∀ a z, 1 ≤ X a z) {t C C' μ : ℝ}
    (hX : ∀ z, OsBound P (fun a => X a z) t C' ∧ ∀ᵐ a ∂P, ∀ r, X a z ≤ r → ∀ p q,
      |J1Heat a z r p q - homogenizedJ1 S.homogenized p q| ≤
        7 * (C * r ^ (-μ)) * (euclideanNorm p ^ 2 + euclideanNorm q ^ 2))
    {z : Vec d} {r R : ℝ} (hr : 1 ≤ r) (hrR : r < R) {p q : Vec d} (hp : euclideanNorm p < 1)
    (hq : euclideanNorm q < 1) (hC : 0 < C) (hC' : 0 < C') (hμ : 0 < μ)
    {κ M s α D₂ η C₂ c₁ c₂ : ℝ}
    (hκ0 : 0 < κ) (hM : 0 < M) (hMdef : M = 2 * (|Λ| + 1)) (hακ : α ≤ κ)
    (hadd : OsBound P (fun a => |J a z R p q -
      ∫ x, heatKernel z (Real.sqrt (R ^ 2 - r ^ 2)) x * J a x r p q|) (s / 2)
      (D₂ * r ^ (-(2 * α))))
    (hFi : ∀ᵐ a ∂P, Integrable fun y =>
      heatKernel z (Real.sqrt (R ^ 2 - r ^ 2)) y * (r⁻¹ * X a y) ^ κ)
    (hFint : OsBound P (fun a => ∫ y, heatKernel z (Real.sqrt (R ^ 2 - r ^ 2)) y *
      (r⁻¹ * X a y) ^ κ) s (averageConstant s * (r⁻¹ * C') ^ κ))
    (hF2i : ∀ᵐ a ∂P, Integrable fun y =>
      heatKernel z (Real.sqrt (R ^ 2 - r ^ 2)) y * (r⁻¹ * X a y) ^ (2 * κ))
    (hF2int : OsBound P (fun a => ∫ y, heatKernel z (Real.sqrt (R ^ 2 - r ^ 2)) y *
      (r⁻¹ * X a y) ^ (2 * κ)) (s / 2) (averageConstant (s / 2) * (r⁻¹ * C') ^ (2 * κ)))
    (hBz : OsBound P (fun a => (R⁻¹ * X a z) ^ κ) s ((r⁻¹ * C') ^ κ))
    (hημ : η ≤ μ / 2) (hηκ : α + η ≤ κ) (hC₂0 : 0 < C₂)
    (hC₂ : C₂ = 2 * (2 : ℝ) ^ (s / 2)⁻¹ * (D₂ + M * (averageConstant (s / 2) * C' ^ (2 * κ))))
    (hc₁ : c₁ = Real.sqrt (28 * C) * (1 * C₂) ^ (1 / 2 : ℝ))
    (hc₂ : c₂ = M * (2 * ((2 : ℝ) ^ s⁻¹ * (averageConstant s * C' ^ κ)))) :
    OsBound P (fun a => |J a z R p q -
      ∫ x, heatKernel z (Real.sqrt (R ^ 2 - r ^ 2)) x * J a x r p q|) s
      (2 * ((2 : ℝ) ^ s⁻¹ * (c₁ + c₂)) * r ^ (-(α + η))) := by
  set ρ := Real.sqrt (R ^ 2 - r ^ 2) with hρdef
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hR : 0 < R := hr0.trans hrR
  have hρ : 0 < ρ := sqrt_sq_sub_sq_pos hrR hr0.le
  have hJy : ∀ a : CoefficientField d Λ, Measurable fun y => J a y r p q := fun a =>
    (hJ.measurable_slice r p q).comp (measurable_const.prodMk measurable_id)
  have hp2 : euclideanSq p ≤ 1 := by
    rw [← euclideanNorm_sq]; nlinarith [euclideanNorm_nonneg p]
  have hq2 : euclideanSq q ≤ 1 := by
    rw [← euclideanNorm_sq]; nlinarith [euclideanNorm_nonneg q]
  have hpq2 : euclideanNorm p ^ 2 + euclideanNorm q ^ 2 ≤ 2 := by
    rw [euclideanNorm_sq, euclideanNorm_sq]; linarith
  have hδ0 : 0 < 2 * (14 * C * r ^ (-μ)) := by positivity
  -- Proposition 4.3 at the good scales `r' ≥ r` (the bound of (4.68))
  have hbδ : ∀ r', r ≤ r' → 7 * (C * r' ^ (-μ)) * (euclideanNorm p ^ 2 + euclideanNorm q ^ 2) ≤
      2 * (14 * C * r ^ (-μ)) / 2 := by
    intro r' hrr'
    have h2 : r' ^ (-μ) ≤ r ^ (-μ) := Real.rpow_le_rpow_of_nonpos hr0 hrr' (by linarith)
    have h5 : 7 * (C * r' ^ (-μ)) * (euclideanNorm p ^ 2 + euclideanNorm q ^ 2) ≤
        7 * (C * r ^ (-μ)) * 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hC.le)
        (by norm_num)) hpq2 (by positivity)
        (mul_nonneg (by norm_num) (mul_nonneg hC.le (Real.rpow_nonneg hr0.le _)))
    linarith
  have hset : MeasurableSet {w : CoefficientField d Λ × Vec d | X w.1 w.2 ≤ r →
      |J w.1 w.2 r p q - homogenizedJ1 S.homogenized p q| ≤
        7 * (C * r ^ (-μ)) * (euclideanNorm p ^ 2 + euclideanNorm q ^ 2)} := by
    have h1 : MeasurableSet {w : CoefficientField d Λ × Vec d | X w.1 w.2 ≤ r} :=
      measurableSet_le hXm measurable_const
    have h2 : MeasurableSet {w : CoefficientField d Λ × Vec d |
        |J w.1 w.2 r p q - homogenizedJ1 S.homogenized p q| ≤
          7 * (C * r ^ (-μ)) * (euclideanNorm p ^ 2 + euclideanNorm q ^ 2)} :=
      measurableSet_le (continuous_abs.measurable.comp
        ((hJ.measurable_slice r p q).sub measurable_const)) measurable_const
    have e : {w : CoefficientField d Λ × Vec d | X w.1 w.2 ≤ r →
        |J w.1 w.2 r p q - homogenizedJ1 S.homogenized p q| ≤
          7 * (C * r ^ (-μ)) * (euclideanNorm p ^ 2 + euclideanNorm q ^ 2)} =
        {w : CoefficientField d Λ × Vec d | X w.1 w.2 ≤ r}ᶜ ∪
          {w : CoefficientField d Λ × Vec d |
            |J w.1 w.2 r p q - homogenizedJ1 S.homogenized p q| ≤
              7 * (C * r ^ (-μ)) * (euclideanNorm p ^ 2 + euclideanNorm q ^ 2)} :=
      Set.ext fun w => imp_iff_not_or
    rw [e]
    exact h1.compl.union h2
  have hgoodY : ∀ᵐ a ∂P, ∀ᵐ y ∂(volume : Measure (Vec d)), X a y ≤ r →
      |J a y r p q - homogenizedJ1 S.homogenized p q| ≤
        7 * (C * r ^ (-μ)) * (euclideanNorm p ^ 2 + euclideanNorm q ^ 2) :=
    (Measure.ae_ae_comm hset).mpr (Eventually.of_forall fun y => by
      filter_upwards [(hX y).2, hJ.2.2] with a ha hJa h
      rw [hJa]
      exact ha r h p q)
  -- the good part `W` of the defect
  have hΦm : Measurable fun y : Vec d => heatKernel z ρ y :=
    ((continuous_heatKernel_uncurry ρ).comp (continuous_const.prodMk continuous_id)).measurable
  have hmR : Measurable fun a : CoefficientField d Λ => J a z R p q :=
    (hJ.measurable_slice R p q).comp (measurable_id.prodMk measurable_const)
  set W : CoefficientField d Λ → ℝ := fun a =>
    |∫ x, heatKernel z ρ x * ((J a z R p q - J a x r p q) * (1 - badIndicator r (X a x)))| *
      (1 - badIndicator R (X a z)) with hWdef
  have hWm : Measurable W := by
    have hsm : StronglyMeasurable (Function.uncurry fun (a : CoefficientField d Λ) (x : Vec d) =>
        heatKernel z ρ x * ((J a z R p q - J a x r p q) * (1 - badIndicator r (X a x)))) :=
      ((hΦm.comp measurable_snd).mul (((hmR.comp measurable_fst).sub
        (hJ.measurable_slice r p q)).mul
          (measurable_const.sub (measurable_badIndicator hXm r)))).stronglyMeasurable
    exact (continuous_abs.measurable.comp hsm.integral_prod_right.measurable).mul
      (measurable_const.sub (measurable_badIndicator
        (hXm.comp (measurable_id.prodMk measurable_const)) R))
  have hW0 : ∀ a, 0 ≤ W a := fun a =>
    mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (badIndicator_le_one _ _))
  have hmI : Measurable fun a : CoefficientField d Λ =>
      ∫ x, heatKernel z ρ x * J a x r p q := by
    have hsm : StronglyMeasurable (Function.uncurry fun (a : CoefficientField d Λ) (x : Vec d) =>
        heatKernel z ρ x * J a x r p q) :=
      ((hΦm.comp measurable_snd).mul (hJ.measurable_slice r p q)).stronglyMeasurable
    exact hsm.integral_prod_right.measurable
  have hmY : Measurable fun a : CoefficientField d Λ =>
      |J a z R p q - ∫ x, heatKernel z ρ x * J a x r p q| :=
    continuous_abs.measurable.comp (hmR.sub hmI)
  -- (4.68) and (4.69) at almost every coefficient field
  have hpath : ∀ᵐ a ∂P,
      |J a z R p q - ∫ x, heatKernel z ρ x * J a x r p q| ≤
        W a + M * ((∫ y, heatKernel z ρ y * (r⁻¹ * X a y) ^ κ) + (R⁻¹ * X a z) ^ κ) ∧
      W a ≤ |J a z R p q - ∫ x, heatKernel z ρ x * J a x r p q| +
        M * ∫ y, heatKernel z ρ y * (r⁻¹ * X a y) ^ (2 * κ) ∧
      W a ≤ 2 * (14 * C * r ^ (-μ)) := by
    filter_upwards [(hX z).2, hgoodY, hFi, hF2i, hJ.2.2] with a hgz hgy hFa hF2a hJa
    have hfM : ∀ x, |J a z R p q - J a x r p q| ≤ M := fun x => by
      have h1 := hJ.2.1 a z R p q hp hq
      have h2 := hJ.2.1 a x r p q hp hq
      have h3 := abs_sub (J a z R p q) (J a x r p q)
      rw [hMdef]; linarith
    have hgx : ∀ᵐ x ∂(volume : Measure (Vec d)), X a x < r →
        |J a x r p q - homogenizedJ1 S.homogenized p q| ≤ 2 * (14 * C * r ^ (-μ)) / 2 := by
      filter_upwards [hgy] with x hx hxr
      exact (hx hxr.le).trans (hbδ r le_rfl)
    have hgR : X a z < R →
        |J a z R p q - homogenizedJ1 S.homogenized p q| ≤ 2 * (14 * C * r ^ (-μ)) / 2 := by
      intro hz
      rw [hJa]
      exact (hgz R hz.le p q).trans (hbδ R hrR.le)
    have hXa : Measurable fun x => X a x := hXm.comp (measurable_const.prodMk measurable_id)
    exact defect_bounds_good_bad (Φ := heatKernel z ρ) (f := fun x => J a x r p q)
      (Xf := fun x => X a x) (JR := J a z R p q) (Xz := X a z)
      (fun x => heatKernel_nonneg z ρ x) (integrable_heatKernel z hρ) (integral_heatKernel z hρ)
      (hJy a).aestronglyMeasurable hXa (fun x => hX1 a x) (hX1 a z) hfM hδ0.le hr0 hR hκ0.le
      hgx hgR hFa hF2a
  -- `Add(s/2, 2α)` and (4.69) give `W ≤ O_{s/2}(C₂ r^{-2α})`
  have hWhalf : OsBound P W (s / 2) (C₂ * r ^ (-(2 * α))) := by
    refine ((osBound_add_le_sum hadd (hF2int.const_mul hM)).of_le_ae hWm ?_).mono_scale ?_
    · filter_upwards [hpath] with a ha
      exact ha.2.1
    · have h1 := inv_mul_rpow_le_rpow_neg (β := 2 * α) hr hC' (by linarith : 2 * α ≤ 2 * κ)
      have hA := (zero_lt_one.trans_le (one_le_averageConstant (s / 2))).le
      have h2s : 0 ≤ 2 * (2 : ℝ) ^ (s / 2)⁻¹ := by positivity
      rw [hC₂]
      calc 2 * (2 : ℝ) ^ (s / 2)⁻¹ * (D₂ * r ^ (-(2 * α)) +
            M * (averageConstant (s / 2) * (r⁻¹ * C') ^ (2 * κ)))
          ≤ 2 * (2 : ℝ) ^ (s / 2)⁻¹ * (D₂ * r ^ (-(2 * α)) +
            M * (averageConstant (s / 2) * (C' ^ (2 * κ) * r ^ (-(2 * α))))) := by gcongr
        _ = 2 * (2 : ℝ) ^ (s / 2)⁻¹ * (D₂ + M * (averageConstant (s / 2) * C' ^ (2 * κ))) *
            r ^ (-(2 * α)) := by ring
  -- Lemma A.3 (i): `W ≤ O_s(√δ (C₂ r^{-2α})^{1/2})`
  have hWs := osBound_of_ae_le_of_half hWm hW0 hδ0 (hpath.mono fun a ha => ha.2.2) hWhalf
  rw [mul_inv_mul_rpow_half hδ0 (by positivity)] at hWs
  have hT2 := (osBound_add_of_pos hFint hBz).const_mul hM
  have hT := osBound_add_of_pos hWs hT2
  refine (hT.of_le_ae hmY ?_).mono_scale ?_
  · filter_upwards [hpath] with a ha
    exact ha.1
  · have hθ₁ := improved_scale_first (α := α) hr hC one_pos hC₂0 hημ
    have hθ₂ := improved_scale_second (s := s) hr hM.le (one_le_averageConstant s) hC' hηκ
    rw [← hc₁] at hθ₁
    rw [← hc₂] at hθ₂
    have hθ₁0 : 0 ≤ Real.sqrt (2 * (14 * C * r ^ (-μ))) *
        (1 * (C₂ * r ^ (-(2 * α)))) ^ (1 / 2 : ℝ) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by positivity) _)
    have hθ₂0 : 0 ≤ M * (2 * ((2 : ℝ) ^ s⁻¹ * max (averageConstant s * (r⁻¹ * C') ^ κ)
        ((r⁻¹ * C') ^ κ))) := by
      have : 0 ≤ (r⁻¹ * C') ^ κ := Real.rpow_nonneg (by positivity) _
      have : 0 ≤ (2 : ℝ) ^ s⁻¹ := Real.rpow_nonneg (by norm_num) _
      have : 0 ≤ max (averageConstant s * (r⁻¹ * C') ^ κ) ((r⁻¹ * C') ^ κ) :=
        le_max_of_le_right (by assumption)
      positivity
    have hmax := max_le_add_of_nonneg hθ₁0 hθ₂0
    have h2s : 0 < (2 : ℝ) ^ s⁻¹ := Real.rpow_pos_of_pos two_pos _
    calc 2 * ((2 : ℝ) ^ s⁻¹ * max (Real.sqrt (2 * (14 * C * r ^ (-μ))) *
          (1 * (C₂ * r ^ (-(2 * α)))) ^ (1 / 2 : ℝ))
          (M * (2 * ((2 : ℝ) ^ s⁻¹ * max (averageConstant s * (r⁻¹ * C') ^ κ)
            ((r⁻¹ * C') ^ κ)))))
        ≤ 2 * ((2 : ℝ) ^ s⁻¹ * (c₁ * r ^ (-(α + η)) + c₂ * r ^ (-(α + η)))) := by
          gcongr
          exact hmax.trans (add_le_add hθ₁ hθ₂)
      _ = 2 * ((2 : ℝ) ^ s⁻¹ * (c₁ + c₂)) * r ^ (-(α + η)) := by ring

/-- **Proposition 4.10, `Add(s, α + η)`, by the printed interpolation** (AKM 9596-9696): with
`t = d(2 + s)/4` and the rate `μ` of Proposition 4.3 at the exponent `t` (the `β` of (4.68)),
`Fluc(s, α)` gives `Add(s, α + η)` with `η = ½ min(μ, (2 − s)/4)` and a constant chosen before the
law. Steps: `Add(s/2, 2α)` (`addEstimateAt_half_of_lemma_4_17`); the good part `W` of the defect
is at most `δ = 28 C r^{-μ}` by Proposition 4.3 ((4.68)) and at most `|Δ| + M ∫ Φ (Y/r)^{2t/s}`
((4.69) with `s' = s`), so `W ≤ O_{s/2}(C r^{-2α})` since `2t/s ≥ 2α`; Lemma A.3 (i)
(`osBound_of_ae_le_of_half`) gives `W ≤ O_s(C r^{-α-μ/2})`; then `|Δ| ≤ W + M (∫ Φ (Y/r)^{t/s} +
(Y(z)/R)^{t/s})` ((4.69) with `s' = 2s`, and (4.24) with (4.15) on `{Y(z) ≥ R}`), and
`t/s − α ≥ (2 − s)/4`. -/
theorem addEstimateAt_improved_of_lemma_4_17 (hd : 2 ≤ d) (hΛ : 1 < Λ) {s α CF C μ : ℝ}
    (hs0 : 0 < s) (hs2 : s < 2) (hα0 : 0 < α) (hα : α ≤ (d : ℝ) / 2) (hCF : 0 < CF)
    (hC : 0 < C) (hμ : 0 < μ) :
    ∃ D : ℝ, 0 < D ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, HomogenizedMatrixBounds S.homogenized Λ →
      (∀ᵐ a ∂P, GradientsOfA1AreCorrected S a) →
      GaussianCorrectorRate P S ((d : ℝ) * (2 + s) / 4) C μ →
      ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        AddEstimateAt P J s (α + min μ ((2 - s) / 4) / 2) D := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set t : ℝ := (d : ℝ) * (2 + s) / 4 with ht
  have ht0 : 0 < t := by rw [ht]; nlinarith
  obtain ⟨D₂, hD₂, h2⟩ := addEstimateAt_half_of_lemma_4_17 hd hΛ hs0 hs2 hα0 hα hCF
  obtain ⟨C', hC'def⟩ : ∃ c : ℝ,
      c = (2 : ℝ) ^ t⁻¹ * max C (max 1 ((5 * C) ^ μ⁻¹) / Real.log 2 ^ t⁻¹) := ⟨_, rfl⟩
  have hC' : 0 < C' := by
    rw [hC'def]; exact mul_pos (Real.rpow_pos_of_pos two_pos _) (lt_max_of_lt_left hC)
  set κ : ℝ := t / s with hκ
  have hκ0 : 0 < κ := div_pos ht0 hs0
  have hκα : (2 - s) / 4 + α ≤ κ := by
    rw [hκ, le_div_iff₀ hs0, ht]
    nlinarith [mul_le_mul_of_nonneg_left hα hs0.le,
      mul_le_mul_of_nonneg_right (by linarith : s ≤ (d : ℝ)) (by linarith : (0 : ℝ) ≤ 2 - s)]
  set η : ℝ := min μ ((2 - s) / 4) / 2 with hη
  have hημ : η ≤ μ / 2 := by rw [hη]; linarith [min_le_left μ ((2 - s) / 4)]
  have hηκ : α + η ≤ κ := by
    rw [hη]; linarith [min_le_right μ ((2 - s) / 4)]
  set M : ℝ := 2 * (|Λ| + 1) with hMdef
  have hM : 0 < M := by positivity
  set A₂ : ℝ := averageConstant (s / 2)
  set A₁ : ℝ := averageConstant s
  have hA₂ : 1 ≤ A₂ := one_le_averageConstant _
  have hA₁ : 1 ≤ A₁ := one_le_averageConstant _
  set C₂ : ℝ := 2 * (2 : ℝ) ^ (s / 2)⁻¹ * (D₂ + M * (A₂ * C' ^ (2 * κ))) with hC₂
  have hC₂0 : 0 < C₂ := mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos two_pos _)) (by
    have := mul_pos hM (mul_pos (zero_lt_one.trans_le hA₂) (Real.rpow_pos_of_pos hC' (2 * κ)))
    linarith)
  set c₁ : ℝ := Real.sqrt (28 * C) * (1 * C₂) ^ (1 / 2 : ℝ) with hc₁
  set c₂ : ℝ := M * (2 * ((2 : ℝ) ^ s⁻¹ * (A₁ * C' ^ κ))) with hc₂
  have hc₁0 : 0 < c₁ := mul_pos (Real.sqrt_pos.mpr (by positivity))
    (Real.rpow_pos_of_pos (mul_pos one_pos hC₂0) _)
  have hc₂0 : 0 < c₂ := mul_pos hM (mul_pos two_pos (mul_pos (Real.rpow_pos_of_pos two_pos _)
    (mul_pos (zero_lt_one.trans_le hA₁) (Real.rpow_pos_of_pos hC' _))))
  refine ⟨2 * ((2 : ℝ) ^ s⁻¹ * (c₁ + c₂)),
    mul_pos two_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) (add_pos hc₁0 hc₂0)), ?_⟩
  intro P hP S hA hspan hrate J hJ hF
  have := hP.1
  obtain ⟨X, hXm, hX1, hX⟩ := proposition43_at S hA hspan ht0 hμ hrate
  rw [← hC'def] at hX
  intro z r R hr hrR p q hp hq
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hR : 0 < R := hr0.trans hrR
  obtain ⟨-, hadd⟩ := h2 P hP S hspan J hJ hF z r R hr hrR p q hp hq
  set ρ := Real.sqrt (R ^ 2 - r ^ 2) with hρdef
  have hρ : 0 < ρ := sqrt_sq_sub_sq_pos hrR hr0.le
  have hJy : ∀ a : CoefficientField d Λ, Measurable fun y => J a y r p q := fun a =>
    (hJ.measurable_slice r p q).comp (measurable_const.prodMk measurable_id)
  have hint : ∀ a : CoefficientField d Λ,
      Integrable fun x => heatKernel z ρ x * J a x r p q := by
    intro a
    refine (integrable_heatKernel z hρ).mul_bdd (hJy a).aestronglyMeasurable
      (c := |Λ| + 1) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
    exact hJ.2.1 a y r p q hp hq
  refine ⟨Eventually.of_forall hint, ?_⟩
  -- the minimal scales: (4.24) and Lemma A.4
  have hXr0 : ∀ a y, 0 ≤ r⁻¹ * X a y := fun a y =>
    mul_nonneg (inv_nonneg.mpr hr0.le) (zero_le_one.trans (hX1 a y))
  have hFm : Measurable (Function.uncurry fun y a => (r⁻¹ * X a y) ^ κ) :=
    (measurable_const.mul (hXm.comp measurable_swap)).pow_const κ
  have hF2m : Measurable (Function.uncurry fun y a => (r⁻¹ * X a y) ^ (2 * κ)) :=
    (measurable_const.mul (hXm.comp measurable_swap)).pow_const (2 * κ)
  have hFos : ∀ y, OsBound P (fun a => (r⁻¹ * X a y) ^ κ) s ((r⁻¹ * C') ^ κ) := by
    intro y
    have h := ((hX y).1.const_mul (inv_pos.mpr hr0)).rpow (fun a => hXr0 a y) hκ0
    rwa [show t / κ = s by rw [hκ]; field_simp] at h
  have hF2os : ∀ y, OsBound P (fun a => (r⁻¹ * X a y) ^ (2 * κ)) (s / 2)
      ((r⁻¹ * C') ^ (2 * κ)) := by
    intro y
    have h := ((hX y).1.const_mul (inv_pos.mpr hr0)).rpow (fun a => hXr0 a y)
      (by positivity : (0 : ℝ) < 2 * κ)
    rwa [show t / (2 * κ) = s / 2 by rw [hκ]; field_simp] at h
  obtain ⟨hFi, hFint⟩ := osBound_integral_heatKernel_mul hFm
    (fun y a => Real.rpow_nonneg (hXr0 a y) _) hFos z hρ
  obtain ⟨hF2i, hF2int⟩ := osBound_integral_heatKernel_mul hF2m
    (fun y a => Real.rpow_nonneg (hXr0 a y) _) hF2os z hρ
  have hBz : OsBound P (fun a => (R⁻¹ * X a z) ^ κ) s ((r⁻¹ * C') ^ κ) := by
    have h := ((hX z).1.const_mul (inv_pos.mpr hR)).rpow
      (fun a => mul_nonneg (inv_nonneg.mpr hR.le) (zero_le_one.trans (hX1 a z))) hκ0
    rw [show t / κ = s by rw [hκ]; field_simp] at h
    refine h.mono_scale (Real.rpow_le_rpow (by positivity) ?_ hκ0.le)
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hr0 hrR.le) hC'.le
  exact addEstimateAt_improved_core hJ hXm hX1 hX hr hrR hp hq hC hC' hμ hκ0 hM hMdef
    (by linarith : α ≤ κ) hadd hFi hFint hF2i hF2int hBz hημ hηκ hC₂0 hC₂ hc₁ hc₂

end Improvement

end QSH
