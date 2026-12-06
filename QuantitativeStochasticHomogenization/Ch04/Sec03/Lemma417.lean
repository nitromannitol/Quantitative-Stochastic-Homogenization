import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma417Average
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma417Slope
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma417Measurable

/-!
# Lemma 4.17: Steps 2–4, with (4.63) as a hypothesis

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.3, proof of Lemma 4.17, Steps 2–4. Notation: `Φ = Φ_{x,r}`, `‖f‖ = ‖f‖_{L²(Φ)}`,
`G_ξ = ξ + ∇φ_ξ` (`correctedField`), `v = v(·, Φ_{x,r}, p, q)` the maximizer of `J₁`,
`L = L_{x,r}(p, q) = E[∫ Φ ∇v]`, `ξ* = -p + ā⁻¹q` and `𝒴 = 𝒴_{sd/2}` the minimal scale
(Definition 4.5). The estimate (4.63), `|∫ Φ ∇v - L| ≤ O_s(C r^{-α})` with `|L| ≤ K`, is a
hypothesis of `lemma_4_17_of_fluctuation`.

* Pathwise, by (4.12), `∇v = G_η` for some `η`, so `∇v - G_ξ = G_{η - ξ}`; (3.103) bounds
  `‖G_ξ‖ ≤ (Λ + 2C)^{1/2} (max(𝒴, r)/r)^{d/2} |ξ|` (`sqrt_integral_correctedField_le_l417`), and
  above the minimal scale (3.101) gives `‖G_ξ‖ ≤ 2 (Λ + 2C)^{1/2} |(G_ξ)_{x,r}|`
  (`sqrt_integral_correctedField_le_average_l417`). The triangle inequality in `L²(Φ)` is used with
  the factor `√2` (`sqrt_integral_heatKernel_add_le_l417`).
* (4.62) (`lemma_4_17_near_average`): on `{𝒴(x) ≤ r}`, `‖∇v - G_L‖ ≤ C |(∇v)_{x,r} - (G_L)_{x,r}|`
  and `|(∇v)_{x,r} - (G_L)_{x,r}| ≤ |∫ Φ ∇v - L| + |L| |∫ Φ ∇φ_e|` with `L = |L| e`, which is
  (4.63) and (4.61); this is (4.64). On `{r < 𝒴(x)}`, `‖∇v - G_L‖ ≤ √2 (‖∇v‖ + ‖G_L‖) ≤
  C (𝒴(x)/r)^{d/2} = O_s(C r^{-d/2})` by (4.15) and (4.25).
* Step 3 (`lemma_4_17_slope_bound`), (4.65): `|L - ξ*| ≤ C r^{-α}`, from `lemma_4_17_slope` and the
  mean of the square of (4.62).
* Step 4 (`lemma_4_17_of_fluctuation`), (4.59): `‖∇v - G_{ξ*}‖ ≤ √2 (‖∇v - G_L‖ + ‖G_{L - ξ*}‖)`
  and `sup_{|e| = 1} ‖G_e‖ ≤ O_s(C)` (`lemma_4_17_corrected_energy`). For `1 ≤ r` below the
  threshold `r₀` of Steps 2–3, `‖∇v - G_{ξ*}‖ ≤ √2 (‖∇v‖ + ‖G_{ξ*}‖) ≤ O_s(C) ≤ O_s(C' r^{-α})`.

All the corrected fields of homogenization data agree almost everywhere, almost surely
(`ae_correctedField_ae_eq_l417`, from the uniqueness of corrector gradients), so the pathwise
arguments are made with the datum of the minimal scale.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

/-! ## Deterministic facts -/

section Deterministic

variable {P : Measure (CoefficientField d Λ)}

/-- `G_{ξ - η} = G_ξ - G_η`. -/
theorem correctedField_sub_l417 (S : HomogenizationData P) (a : CoefficientField d Λ)
    (ξ η y : Vec d) :
    correctedField S a (ξ - η) y = correctedField S a ξ y - correctedField S a η y := by
  simp only [correctedField, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- `G_{-ξ} = -G_ξ`. -/
theorem correctedField_neg_l417 (S : HomogenizationData P) (a : CoefficientField d Λ)
    (ξ y : Vec d) : correctedField S a (-ξ) y = -correctedField S a ξ y := by
  simp only [correctedField, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

/-- **The triangle inequality in `L²(Φ_{x,r})`**, with the factor `√2`:
`‖f + g‖ ≤ √2 (‖f‖ + ‖g‖)` when `‖f‖, ‖g‖ < ∞`. -/
theorem sqrt_integral_heatKernel_add_le_l417 (x : Vec d) (r : ℝ) {f g : Vec d → Vec d}
    (hf : Integrable fun y => heatKernel x r y * euclideanNorm (f y) ^ 2)
    (hg : Integrable fun y => heatKernel x r y * euclideanNorm (g y) ^ 2) :
    Real.sqrt (∫ y, heatKernel x r y * euclideanNorm (f y + g y) ^ 2) ≤
      Real.sqrt 2 * (Real.sqrt (∫ y, heatKernel x r y * euclideanNorm (f y) ^ 2) +
        Real.sqrt (∫ y, heatKernel x r y * euclideanNorm (g y) ^ 2)) := by
  set Ef := ∫ y, heatKernel x r y * euclideanNorm (f y) ^ 2 with hEfdef
  set Eg := ∫ y, heatKernel x r y * euclideanNorm (g y) ^ 2 with hEgdef
  have hEf : 0 ≤ Ef := integral_nonneg fun y => mul_nonneg (heatKernel_nonneg x r y) (sq_nonneg _)
  have hEg : 0 ≤ Eg := integral_nonneg fun y => mul_nonneg (heatKernel_nonneg x r y) (sq_nonneg _)
  have hpt : ∀ y, heatKernel x r y * euclideanNorm (f y + g y) ^ 2 ≤
      2 * (heatKernel x r y * euclideanNorm (f y) ^ 2) +
        2 * (heatKernel x r y * euclideanNorm (g y) ^ 2) := by
    intro y
    have h1 := BaseExponent.euclideanNorm_add_le (f y) (g y)
    have h0 := euclideanNorm_nonneg (f y + g y)
    have hf0 := euclideanNorm_nonneg (f y)
    have hg0 := euclideanNorm_nonneg (g y)
    have h2 : euclideanNorm (f y + g y) ^ 2 ≤
        2 * euclideanNorm (f y) ^ 2 + 2 * euclideanNorm (g y) ^ 2 := by
      nlinarith [sq_nonneg (euclideanNorm (f y) - euclideanNorm (g y))]
    nlinarith [mul_le_mul_of_nonneg_left h2 (heatKernel_nonneg x r y)]
  have hsum : Integrable fun y => 2 * (heatKernel x r y * euclideanNorm (f y) ^ 2) +
      2 * (heatKernel x r y * euclideanNorm (g y) ^ 2) := (hf.const_mul 2).add (hg.const_mul 2)
  have hle : ∫ y, heatKernel x r y * euclideanNorm (f y + g y) ^ 2 ≤ 2 * Ef + 2 * Eg := by
    have h := integral_mono_of_nonneg
      (Eventually.of_forall fun y => mul_nonneg (heatKernel_nonneg x r y) (sq_nonneg _)) hsum
      (Eventually.of_forall hpt)
    rwa [integral_add (hf.const_mul 2) (hg.const_mul 2), integral_const_mul,
      integral_const_mul] at h
  have hsq : Real.sqrt (Ef + Eg) ≤ Real.sqrt Ef + Real.sqrt Eg := by
    have h1 := Real.sq_sqrt hEf
    have h2 := Real.sq_sqrt hEg
    have h3 := Real.sqrt_nonneg Ef
    have h4 := Real.sqrt_nonneg Eg
    calc Real.sqrt (Ef + Eg) ≤ Real.sqrt ((Real.sqrt Ef + Real.sqrt Eg) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = Real.sqrt Ef + Real.sqrt Eg := Real.sqrt_sq (add_nonneg h3 h4)
  calc Real.sqrt (∫ y, heatKernel x r y * euclideanNorm (f y + g y) ^ 2)
      ≤ Real.sqrt (2 * (Ef + Eg)) := Real.sqrt_le_sqrt (by linarith)
    _ = Real.sqrt 2 * Real.sqrt (Ef + Eg) := Real.sqrt_mul (by norm_num) _
    _ ≤ Real.sqrt 2 * (Real.sqrt Ef + Real.sqrt Eg) :=
        mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)

/-- `√(m^d) = m^{d/2}` for `m ≥ 0`. -/
theorem sqrt_pow_eq_rpow_l417 {m : ℝ} (hm : 0 ≤ m) : Real.sqrt (m ^ d) = m ^ ((d : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hm]
  congr 1
  ring

/-- The factor `(max(𝒴, r)/r)^{d/2}` is at most `𝒴^{d/2}` when `r, 𝒴 ≥ 1`. -/
theorem sqrt_max_div_pow_le_l417 {Y₀ r : ℝ} (hY : 1 ≤ Y₀) (hr : 1 ≤ r) :
    Real.sqrt ((max Y₀ r / r) ^ d) ≤ Y₀ ^ ((d : ℝ) / 2) := by
  have hr0 : 0 < r := by linarith
  have hm : 0 ≤ max Y₀ r / r := div_nonneg (by positivity) hr0.le
  rw [sqrt_pow_eq_rpow_l417 hm]
  refine Real.rpow_le_rpow hm ?_ (by positivity)
  rw [div_le_iff₀ hr0]
  refine max_le ?_ ?_ <;> nlinarith

/-- **(3.103) in norm form**: under (3.101)–(3.103) above `Y₀ ≥ 1`, for every `r > 0`, the
Gaussian energy of `G_ξ` is finite and `‖G_ξ‖ ≤ (Λ + 2C)^{1/2} (max(Y₀, r)/r)^{d/2} |ξ|`. -/
theorem sqrt_integral_correctedField_le_l417 (S : HomogenizationData P)
    (a : CoefficientField d Λ) (x : Vec d) {Y₀ CY μ : ℝ} (hΛ : 0 ≤ Λ) (hY₁ : 1 ≤ Y₀)
    (hCY : 0 ≤ CY) (hμ : 0 ≤ μ) (hA : HomogenizedMatrixBounds S.homogenized Λ)
    (hb : ∀ ρ : ℝ, Y₀ ≤ ρ →
      GaussianAverageBounds a S.homogenized (correctedField S a) x ρ (CY * ρ ^ (-μ)))
    (ξ : Vec d) {r : ℝ} (hr : 0 < r) :
    (Integrable fun z => heatKernel x r z * euclideanNorm (correctedField S a ξ z) ^ 2) ∧
      Real.sqrt (∫ z, heatKernel x r z * euclideanNorm (correctedField S a ξ z) ^ 2) ≤
        Real.sqrt (Λ + 2 * CY) * Real.sqrt ((max Y₀ r / r) ^ d) * euclideanNorm ξ := by
  obtain ⟨hi, hle⟩ := integral_heatKernel_mul_euclideanSq_correctedField_le S a x hY₁ hCY hμ hA
    hb ξ hr
  simp only [← euclideanNorm_sq] at hi hle
  refine ⟨hi, ?_⟩
  have hm : 0 ≤ (max Y₀ r / r) ^ d := pow_nonneg (div_nonneg (by positivity) hr.le) d
  calc Real.sqrt (∫ z, heatKernel x r z * euclideanNorm (correctedField S a ξ z) ^ 2)
      ≤ Real.sqrt ((max Y₀ r / r) ^ d * ((Λ + 2 * CY) * euclideanNorm ξ ^ 2)) :=
        Real.sqrt_le_sqrt hle
    _ = Real.sqrt (Λ + 2 * CY) * Real.sqrt ((max Y₀ r / r) ^ d) * euclideanNorm ξ := by
        rw [Real.sqrt_mul hm, Real.sqrt_mul (by linarith), Real.sqrt_sq (euclideanNorm_nonneg ξ)]
        ring

/-- **(3.101) above the minimal scale**: if `Y₀ ≤ r` and the error `C r^{-μ}` is at most `1/2`,
then `‖G_ξ‖ ≤ 2 (Λ + 2C)^{1/2} |(G_ξ)_{x,r}|`. -/
theorem sqrt_integral_correctedField_le_average_l417 (S : HomogenizationData P)
    (a : CoefficientField d Λ) (x : Vec d) {Y₀ CY μ r : ℝ} (hΛ : 0 ≤ Λ) (hY₁ : 1 ≤ Y₀)
    (hCY : 0 ≤ CY) (hμ : 0 ≤ μ) (hA : HomogenizedMatrixBounds S.homogenized Λ)
    (hb : ∀ ρ : ℝ, Y₀ ≤ ρ →
      GaussianAverageBounds a S.homogenized (correctedField S a) x ρ (CY * ρ ^ (-μ)))
    (hYr : Y₀ ≤ r) (hε : CY * r ^ (-μ) ≤ 1 / 2) (ξ : Vec d) :
    Real.sqrt (∫ z, heatKernel x r z * euclideanNorm (correctedField S a ξ z) ^ 2) ≤
      2 * Real.sqrt (Λ + 2 * CY) *
        euclideanNorm (∫ z, heatKernel x r z • correctedField S a ξ z) := by
  have hr0 : 0 < r := by linarith
  obtain ⟨-, hE⟩ := sqrt_integral_correctedField_le_l417 S a x hΛ hY₁ hCY hμ hA hb ξ hr0
  rw [max_eq_right hYr, div_self hr0.ne', one_pow, Real.sqrt_one, mul_one] at hE
  obtain ⟨-, -, -, h101, -, -⟩ := hb r hYr ξ
  set m := ∫ z, heatKernel x r z • correctedField S a ξ z with hm
  have hξm : euclideanNorm ξ ≤ 2 * euclideanNorm m := by
    have e : ξ = m - (m - ξ) := by abel
    have h1 : euclideanNorm ξ ≤ euclideanNorm m + euclideanNorm (m - ξ) := by
      calc euclideanNorm ξ = euclideanNorm (m - (m - ξ)) := by rw [← e]
        _ ≤ _ := euclideanNorm_sub_le _ _
    have h2 : CY * r ^ (-μ) * euclideanNorm ξ ≤ 1 / 2 * euclideanNorm ξ :=
      mul_le_mul_of_nonneg_right hε (euclideanNorm_nonneg _)
    linarith
  calc _ ≤ Real.sqrt (Λ + 2 * CY) * euclideanNorm ξ := hE
    _ ≤ Real.sqrt (Λ + 2 * CY) * (2 * euclideanNorm m) :=
        mul_le_mul_of_nonneg_left hξm (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt (Λ + 2 * CY) * euclideanNorm m := by ring

/-- `∫ Φ G_{t e} - t e = t ∫ Φ ∇φ_e`, where `∇φ_e = G_e - e` is the corrector of the linearized
datum, when `Φ G_e` is integrable. -/
theorem integral_heatKernel_smul_correctedField_sub_l417 (S : HomogenizationData P)
    (a : CoefficientField d Λ) (x : Vec d) {r : ℝ} (hr : 0 < r) (t : ℝ) (e : Vec d)
    (he : Integrable fun z => heatKernel x r z • correctedField S a e z) :
    (∫ z, heatKernel x r z • correctedField S a (t • e) z) - t • e =
      t • ∫ z, heatKernel x r z • (S.linearize.corrector e).grad a z := by
  have hlin : ∀ z, (S.linearize.corrector e).grad a z = correctedField S a e z - e := fun z => by
    rw [correctedField_eq_linearize]
    abel
  have hc : Integrable fun z => heatKernel x r z • e := (integrable_heatKernel x hr).smul_const e
  simp_rw [hlin, smul_sub]
  rw [integral_sub he hc, integral_smul_const, integral_heatKernel x hr, one_smul]
  simp_rw [correctedField_smul_l417, smul_comm (heatKernel x r _) t]
  rw [integral_smul, smul_sub]

/-- **(4.15) in norm form**: at a maximizer with `|p|, |q| ≤ 1`,
`‖∇v‖_{L²(Φ_{x,r})} ≤ (2(Λ + 1))^{1/2}`. -/
theorem sqrt_integral_maximizer_le_l417 (S : HomogenizationData P) {a : CoefficientField d Λ}
    {x : Vec d} {r : ℝ} {p q : Vec d} {v : HarmonicA1 a} (hΛ : 0 ≤ Λ)
    (hv : IsJ1Maximizer a (heatKernel x r) p q v) (hS : J1Structure S a)
    (hΨ : J1Mask S a (heatKernel x r)) (hp : euclideanNorm p ≤ 1) (hq : euclideanNorm q ≤ 1) :
    (Integrable fun y => heatKernel x r y * euclideanNorm (v.grad y) ^ 2) ∧
      Real.sqrt (∫ y, heatKernel x r y * euclideanNorm (v.grad y) ^ 2) ≤
        Real.sqrt (2 * (Λ + 1)) := by
  obtain ⟨hi, h1, h2⟩ := hv.bounds hS hΨ
  simp only [← euclideanNorm_sq] at hi h1 h2
  refine ⟨hi, Real.sqrt_le_sqrt ?_⟩
  have hp2 : euclideanNorm p ^ 2 ≤ 1 := by nlinarith [euclideanNorm_nonneg p]
  have hq2 : euclideanNorm q ^ 2 ≤ 1 := by nlinarith [euclideanNorm_nonneg q]
  nlinarith [mul_le_mul_of_nonneg_left hp2 hΛ]

/-- **(4.62), pathwise**: if `g = G_η` almost everywhere with `‖g‖ ≤ B`, then for `L = t e`
(`|e| = 1`) and `r ≥ 1` with the error `C r^{-μ}` of (3.101) at most `1/2`,
`‖g - G_L‖ ≤ 2 (Λ + 2C)^{1/2} (|(g)_{x,r} - L| + |t| |∫ Φ ∇φ_e|) +
√2 (B + (Λ + 2C)^{1/2} |L|) (Y₀/r)^{d/2}`: the first term bounds `‖g - G_L‖` on `{Y₀ ≤ r}`
((3.101), this is (4.64)) and the second on `{r < Y₀}` ((4.15), (4.25)). -/
theorem sqrt_integral_sub_correctedField_le_l417 (S : HomogenizationData P)
    (a : CoefficientField d Λ) (x : Vec d) {Y₀ CY μ r B : ℝ} (hΛ : 0 ≤ Λ) (hY₁ : 1 ≤ Y₀)
    (hCY : 0 ≤ CY) (hμ : 0 ≤ μ) (hA : HomogenizedMatrixBounds S.homogenized Λ)
    (hb : ∀ ρ : ℝ, Y₀ ≤ ρ →
      GaussianAverageBounds a S.homogenized (correctedField S a) x ρ (CY * ρ ^ (-μ)))
    (hr : 1 ≤ r) (hε : CY * r ^ (-μ) ≤ 1 / 2) {g : Vec d → Vec d} {η : Vec d}
    (hg : g =ᵐ[volume] correctedField S a η)
    (hgB : Real.sqrt (∫ y, heatKernel x r y * euclideanNorm (g y) ^ 2) ≤ B) (t : ℝ) (e : Vec d) :
    (Integrable fun y => heatKernel x r y * euclideanNorm (g y - correctedField S a (t • e) y) ^ 2) ∧
    Real.sqrt (∫ y, heatKernel x r y * euclideanNorm (g y - correctedField S a (t • e) y) ^ 2) ≤
      2 * Real.sqrt (Λ + 2 * CY) * (euclideanNorm ((∫ y, heatKernel x r y • g y) - t • e) +
        |t| * euclideanNorm (∫ y, heatKernel x r y • (S.linearize.corrector e).grad a y)) +
      Real.sqrt 2 * (B + Real.sqrt (Λ + 2 * CY) * euclideanNorm (t • e)) *
        (Y₀ / r) ^ ((d : ℝ) / 2) := by
  set L := t • e with hL
  have hr0 : 0 < r := by linarith
  have hK0 : 0 ≤ Real.sqrt (Λ + 2 * CY) := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hgB
  have hY0 : 0 ≤ (Y₀ / r) ^ ((d : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  have heqv : (fun y => heatKernel x r y * euclideanNorm (g y - correctedField S a L y) ^ 2) =ᵐ[volume]
      fun y => heatKernel x r y * euclideanNorm (correctedField S a (η - L) y) ^ 2 := by
    filter_upwards [hg] with y hy
    rw [hy, correctedField_sub_l417]
  obtain ⟨hiE, -⟩ := sqrt_integral_correctedField_le_l417 S a x hΛ hY₁ hCY hμ hA hb (η - L) hr0
  refine ⟨hiE.congr heqv.symm, ?_⟩
  rw [integral_congr_ae heqv]
  have hfirst : 0 ≤ 2 * Real.sqrt (Λ + 2 * CY) *
      (euclideanNorm ((∫ y, heatKernel x r y • g y) - L) +
        |t| * euclideanNorm (∫ y, heatKernel x r y • (S.linearize.corrector e).grad a y)) := by
    have := euclideanNorm_nonneg ((∫ y, heatKernel x r y • g y) - L)
    have := euclideanNorm_nonneg (∫ y, heatKernel x r y • (S.linearize.corrector e).grad a y)
    positivity
  have hsecond : 0 ≤ Real.sqrt 2 * (B + Real.sqrt (Λ + 2 * CY) * euclideanNorm L) *
      (Y₀ / r) ^ ((d : ℝ) / 2) := by
    have := euclideanNorm_nonneg L
    positivity
  by_cases hYr : Y₀ ≤ r
  · -- above the minimal scale: (3.101), (4.63) and (4.61)
    refine (le_add_of_le_of_nonneg ?_ hsecond)
    refine (sqrt_integral_correctedField_le_average_l417 S a x hΛ hY₁ hCY hμ hA hb hYr hε
      (η - L)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have iη := (hb r hYr η).1
    have iL := (hb r hYr L).1
    have ie := (hb r hYr e).1
    have h1 : (∫ y, heatKernel x r y • correctedField S a (η - L) y) =
        (∫ y, heatKernel x r y • g y) - ∫ y, heatKernel x r y • correctedField S a L y := by
      have hgη : (∫ y, heatKernel x r y • g y) =
          ∫ y, heatKernel x r y • correctedField S a η y :=
        integral_congr_ae (hg.mono fun y hy => by simp only [hy])
      rw [hgη, ← integral_sub iη iL]
      simp_rw [correctedField_sub_l417, smul_sub]
    have h2 := integral_heatKernel_smul_correctedField_sub_l417 S a x hr0 t e ie
    rw [h1]
    have e3 : (∫ y, heatKernel x r y • g y) - ∫ y, heatKernel x r y • correctedField S a L y =
        ((∫ y, heatKernel x r y • g y) - L) -
          ((∫ y, heatKernel x r y • correctedField S a L y) - L) := by abel
    rw [e3, h2]
    refine (euclideanNorm_sub_le _ _).trans ?_
    rw [euclideanNorm_smul_abs]
  · -- below the minimal scale: (4.15) and (4.25)
    replace hYr := (not_le.mp hYr).le
    refine (le_add_of_nonneg_of_le hfirst ?_)
    have e1 : (fun y => heatKernel x r y * euclideanNorm (correctedField S a (η - L) y) ^ 2) =
        fun y => heatKernel x r y *
          euclideanNorm (correctedField S a η y + -correctedField S a L y) ^ 2 := by
      funext y
      rw [correctedField_sub_l417, sub_eq_add_neg]
    obtain ⟨iη, -⟩ := sqrt_integral_correctedField_le_l417 S a x hΛ hY₁ hCY hμ hA hb η hr0
    obtain ⟨iL, hEL⟩ := sqrt_integral_correctedField_le_l417 S a x hΛ hY₁ hCY hμ hA hb L hr0
    have iL' : Integrable fun y => heatKernel x r y * euclideanNorm (-correctedField S a L y) ^ 2 := by
      simpa only [euclideanNorm_neg] using iL
    have hT := sqrt_integral_heatKernel_add_le_l417 x r iη iL'
    rw [← e1] at hT
    simp only [euclideanNorm_neg] at hT
    have hEη : Real.sqrt (∫ y, heatKernel x r y * euclideanNorm (correctedField S a η y) ^ 2) ≤ B := by
      have : (∫ y, heatKernel x r y * euclideanNorm (g y) ^ 2) =
          ∫ y, heatKernel x r y * euclideanNorm (correctedField S a η y) ^ 2 :=
        integral_congr_ae (hg.mono fun y hy => by simp only [hy])
      rw [← this]
      exact hgB
    rw [max_eq_left hYr, sqrt_pow_eq_rpow_l417 (by positivity)] at hEL
    have hY1 : 1 ≤ (Y₀ / r) ^ ((d : ℝ) / 2) :=
      Real.one_le_rpow (by rw [le_div_iff₀ hr0, one_mul]; exact hYr) (by positivity)
    have hLn := euclideanNorm_nonneg L
    calc _ ≤ _ := hT
      _ ≤ Real.sqrt 2 * (B * (Y₀ / r) ^ ((d : ℝ) / 2) +
            Real.sqrt (Λ + 2 * CY) * (Y₀ / r) ^ ((d : ℝ) / 2) * euclideanNorm L) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ hEL) (Real.sqrt_nonneg _)
          exact hEη.trans (le_mul_of_one_le_right hB0 hY1)
      _ = _ := by ring

end Deterministic

/-! ## Corrected fields of two data -/

/-- The corrected fields of two homogenization data agree almost everywhere, almost surely, at
every slope (uniqueness of corrector gradients, `Corrector.ae_grad_eq`). -/
theorem ae_correctedField_ae_eq_l417 (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) (S S' : HomogenizationData P) :
    ∀ᵐ a ∂P, ∀ ξ : Vec d, correctedField S a ξ =ᵐ[volume] correctedField S' a ξ := by
  have h : ∀ᵐ a ∂P, ∀ i : Fin d,
      (S.corrector (unitVector i)).grad a =ᵐ[volume] (S'.corrector (unitVector i)).grad a :=
    ae_all_iff.mpr fun i => Corrector.ae_grad_eq hd hΛ.le hP _ _
  filter_upwards [h] with a ha ξ
  have h' : ∀ᵐ y ∂(volume : Measure (Vec d)), ∀ i : Fin d,
      (S.corrector (unitVector i)).grad a y = (S'.corrector (unitVector i)).grad a y :=
    ae_all_iff.mpr ha
  filter_upwards [h'] with y hy
  simp only [correctedField, correctedCoordinate, hy]

/-- `ξ + ∇φ_ξ = G_ξ` almost everywhere, almost surely, with the corrector `φ_ξ` of `S` and the
corrected field of `S'`. -/
theorem ae_corrector_ae_eq_correctedField_l417 (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) (S S' : HomogenizationData P)
    (ξ : Vec d) :
    ∀ᵐ a ∂P, (fun y => ξ + (S.corrector ξ).grad a y) =ᵐ[volume] correctedField S' a ξ := by
  filter_upwards [Corrector.ae_grad_eq hd hΛ.le hP (S.corrector ξ) (S.linearize.corrector ξ),
    ae_correctedField_ae_eq_l417 hd hΛ hP S S'] with a ha hb
  filter_upwards [ha, hb ξ] with y hy hy'
  rw [← hy', correctedField_eq_linearize, hy]

/-! ## Two `O_s` facts -/

section Os

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A positive constant `c` is `O_s(c / (log 2)^{1/s})`. -/
theorem osBound_const_of_pos_l417 [IsProbabilityMeasure P] {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    OsBound P (fun _ => c) s (c / Real.log 2 ^ s⁻¹) := by
  have hL : 0 < Real.log 2 ^ s⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  refine ⟨measurable_const, hs, div_pos hc hL, ?_⟩
  rw [lintegral_const, measure_univ, mul_one, max_eq_left hc.le, inv_div, div_mul_cancel₀ _ hc.ne',
    Real.rpow_inv_rpow (Real.log_pos one_lt_two).le hs.ne', Real.exp_log two_pos]
  norm_num

/-- `(Y/r)^{d/2} ≤ O_s(C^{d/2} r^{-α})` for `Y ≤ O_{sd/2}(C)`, `Y ≥ 0`, `r ≥ 1` and `α ≤ d/2`
(as in (4.24)). -/
theorem OsBound.div_rpow_l417 {Y : Ω → ℝ} {s CY r α : ℝ} {n : ℕ} (h : OsBound P Y (s * n / 2) CY)
    (hY0 : ∀ ω, 0 ≤ Y ω) (hn : 0 < n) (hr : 1 ≤ r) (hα : α ≤ (n : ℝ) / 2) :
    OsBound P (fun ω => (Y ω / r) ^ ((n : ℝ) / 2)) s (CY ^ ((n : ℝ) / 2) * r ^ (-α)) := by
  have hr0 : 0 < r := by linarith
  have hn0 : (0 : ℝ) < n / 2 := by positivity
  have h1 := (h.const_mul (inv_pos.mpr hr0)).rpow (fun ω => mul_nonneg (inv_nonneg.mpr hr0.le)
    (hY0 ω)) hn0
  rw [show s * n / 2 / (n / 2) = s by field_simp] at h1
  have hC0 : 0 < CY := h.scale_pos
  simp only [← div_eq_inv_mul] at h1
  refine h1.mono_scale ?_
  rw [Real.div_rpow hC0.le hr0.le, div_eq_mul_inv, ← Real.rpow_neg hr0.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr (by linarith))
    (by positivity)

end Os

/-- `exp(-c r²) ≤ C r^{-2α}` for `r ≥ 1`. -/
theorem exists_exp_neg_mul_sq_le_l417 {c : ℝ} (hc : 0 < c) (α : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → Real.exp (-(c * r ^ 2)) ≤ C * (r ^ (-α)) ^ 2 := by
  obtain ⟨n, hn⟩ := exists_nat_ge α
  refine ⟨(n.factorial : ℝ) / c ^ n, by positivity, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have hy : 0 < c * r ^ 2 := by positivity
  have h1 : (c * r ^ 2) ^ n / n.factorial ≤ Real.exp (c * r ^ 2) :=
    Real.pow_div_factorial_le_exp _ hy.le n
  have h2 : Real.exp (-(c * r ^ 2)) ≤ n.factorial / (c * r ^ 2) ^ n := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    exact h1
  have h4 : ((r ^ 2) ^ n)⁻¹ ≤ (r ^ (-α)) ^ 2 := by
    have e1 : ((r ^ 2) ^ n)⁻¹ = r ^ (-(2 * (n : ℝ))) := by
      rw [Real.rpow_neg hr0.le, ← pow_mul, ← Real.rpow_natCast]
      push_cast
      ring_nf
    have e2 : (r ^ (-α)) ^ 2 = r ^ (-(2 * α)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
      push_cast
      ring_nf
    rw [e1, e2]
    exact Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  refine h2.trans ?_
  calc (n.factorial : ℝ) / (c * r ^ 2) ^ n = n.factorial / c ^ n * ((r ^ 2) ^ n)⁻¹ := by
        rw [mul_pow]
        field_simp
    _ ≤ n.factorial / c ^ n * (r ^ (-α)) ^ 2 :=
        mul_le_mul_of_nonneg_left h4 (by positivity)

end QSH

end
