import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma417Average
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma417Slope
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma417Measurable
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma417Fluctuation
import QuantitativeStochasticHomogenization.Ch04.Sec05.BlockFields
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma316Liouville
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma413Inputs

/-!
# Lemma 4.17: Steps 2–4 and the lemma

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.3, proof of Lemma 4.17, Steps 2–4. Notation: `Φ = Φ_{x,r}`, `‖f‖ = ‖f‖_{L²(Φ)}`,
`G_ξ = ξ + ∇φ_ξ` (`correctedField`), `v = v(·, Φ_{x,r}, p, q)` the maximizer of `J₁`,
`L = L_{x,r}(p, q) = E[∫ Φ ∇v]`, `ξ* = -p + ā⁻¹q` and `𝒴 = 𝒴_{sd/2}` the minimal scale
(Definition 4.5). The estimate (4.63), `|∫ Φ ∇v - L| ≤ O_s(C r^{-α})` with `|L| ≤ K`, is a
hypothesis of `lemma_4_17_of_fluctuation`; it is proved in `Lemma417Fluctuation.lean`, which gives
`lemma_4_17`.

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

/-- **(4.62), pathwise**, with the term `(Y₀/r)^m`, `m ≥ d/2` (Proposition 4.11 extension):
on `{r < Y₀}`, `1 ≤ (Y₀/r)^{d/2} ≤ (Y₀/r)^m`; on `{Y₀ ≤ r}` nothing changes. -/
theorem sqrt_integral_sub_correctedField_le_rpow_l417 (S : HomogenizationData P)
    (a : CoefficientField d Λ) (x : Vec d) {Y₀ CY μ r B : ℝ} (hΛ : 0 ≤ Λ) (hY₁ : 1 ≤ Y₀)
    (hCY : 0 ≤ CY) (hμ : 0 ≤ μ) (hA : HomogenizedMatrixBounds S.homogenized Λ)
    (hb : ∀ ρ : ℝ, Y₀ ≤ ρ →
      GaussianAverageBounds a S.homogenized (correctedField S a) x ρ (CY * ρ ^ (-μ)))
    (hr : 1 ≤ r) (hε : CY * r ^ (-μ) ≤ 1 / 2) {m : ℝ} (hm : (d : ℝ) / 2 ≤ m)
    {g : Vec d → Vec d} {η : Vec d}
    (hg : g =ᵐ[volume] correctedField S a η)
    (hgB : Real.sqrt (∫ y, heatKernel x r y * euclideanNorm (g y) ^ 2) ≤ B) (t : ℝ) (e : Vec d) :
    (Integrable fun y =>
      heatKernel x r y * euclideanNorm (g y - correctedField S a (t • e) y) ^ 2) ∧
    Real.sqrt (∫ y, heatKernel x r y * euclideanNorm (g y - correctedField S a (t • e) y) ^ 2) ≤
      2 * Real.sqrt (Λ + 2 * CY) * (euclideanNorm ((∫ y, heatKernel x r y • g y) - t • e) +
        |t| * euclideanNorm (∫ y, heatKernel x r y • (S.linearize.corrector e).grad a y)) +
      Real.sqrt 2 * (B + Real.sqrt (Λ + 2 * CY) * euclideanNorm (t • e)) *
        (Y₀ / r) ^ m := by
  set L := t • e with hL
  have hr0 : 0 < r := by linarith
  have hK0 : 0 ≤ Real.sqrt (Λ + 2 * CY) := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hgB
  have hY0 : 0 ≤ (Y₀ / r) ^ m := Real.rpow_nonneg (by positivity) _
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
      (Y₀ / r) ^ m := by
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
    have hdm : (Y₀ / r) ^ ((d : ℝ) / 2) ≤ (Y₀ / r) ^ m :=
      Real.rpow_le_rpow_of_exponent_le (by rw [le_div_iff₀ hr0, one_mul]; exact hYr) hm
    have hLn := euclideanNorm_nonneg L
    calc _ ≤ _ := hT
      _ ≤ Real.sqrt 2 * (B * (Y₀ / r) ^ m +
            Real.sqrt (Λ + 2 * CY) * (Y₀ / r) ^ m * euclideanNorm L) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ (hEL.trans ?_)) (Real.sqrt_nonneg _)
          · exact hEη.trans (le_mul_of_one_le_right hB0 (hY1.trans hdm))
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdm (Real.sqrt_nonneg _))
              hLn
      _ = _ := by ring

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
        (Y₀ / r) ^ ((d : ℝ) / 2) :=
  sqrt_integral_sub_correctedField_le_rpow_l417 S a x hΛ hY₁ hCY hμ hA hb hr hε le_rfl hg hgB t e

end Deterministic

/-! ## Corrected fields of two data -/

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

/-! ## An `O_s` fact -/

section Os

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `(Y/r)^m ≤ O_s(C^m r^{-α})` for `Y ≤ O_{sm}(C)`, `Y ≥ 0`, `r ≥ 1` and `α ≤ m`, `m > 0` real
((4.24) at `(sm, m)`; Proposition 4.11 extension). -/
theorem OsBound.div_rpow_real_l417 {Y : Ω → ℝ} {s CY r α m : ℝ} (h : OsBound P Y (s * m) CY)
    (hY0 : ∀ ω, 0 ≤ Y ω) (hm : 0 < m) (hr : 1 ≤ r) (hα : α ≤ m) :
    OsBound P (fun ω => (Y ω / r) ^ m) s (CY ^ m * r ^ (-α)) := by
  have hr0 : 0 < r := by linarith
  have h1 := (h.const_mul (inv_pos.mpr hr0)).rpow (fun ω => mul_nonneg (inv_nonneg.mpr hr0.le)
    (hY0 ω)) hm
  rw [show s * m / m = s by field_simp] at h1
  have hC0 : 0 < CY := h.scale_pos
  simp only [← div_eq_inv_mul] at h1
  refine h1.mono_scale ?_
  rw [Real.div_rpow hC0.le hr0.le, div_eq_mul_inv, ← Real.rpow_neg hr0.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr (by linarith))
    (by positivity)

/-- `(Y/r)^{d/2} ≤ O_s(C^{d/2} r^{-α})` for `Y ≤ O_{sd/2}(C)`, `Y ≥ 0`, `r ≥ 1` and `α ≤ d/2`
(as in (4.24)). -/
theorem OsBound.div_rpow_l417 {Y : Ω → ℝ} {s CY r α : ℝ} {n : ℕ} (h : OsBound P Y (s * n / 2) CY)
    (hY0 : ∀ ω, 0 ≤ Y ω) (hn : 0 < n) (hr : 1 ≤ r) (hα : α ≤ (n : ℝ) / 2) :
    OsBound P (fun ω => (Y ω / r) ^ ((n : ℝ) / 2)) s (CY ^ ((n : ℝ) / 2) * r ^ (-α)) :=
  OsBound.div_rpow_real_l417 (by rwa [mul_div_assoc] at h) hY0 (div_pos (Nat.cast_pos.mpr hn)
      two_pos)
    hr hα

end Os

/-! ## (4.62) -/

/-- **(4.62)**, given (4.63), for `α < d/s` (Proposition 4.11 extension): Steps 1-2 with the minimal
scale `Y_t`, `t = s·max(α, d/2)`, in place of `Y_{sd/2}`, and the bad-event bound by (4.24)
at `(t, max(α, d/2))` (Filled gap, Lemma 4.17). -/
theorem lemma_4_17_near_average_ext (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s α CF : ℝ} (hs0 : 0 < s)
    (hs2 : s < 2) (hα0 : 0 < α) (hαs : α < (d : ℝ) / s) (hCF : 0 < CF)
    (h463 : ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ (x : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d, euclideanNorm p < 1 → euclideanNorm q < 1 →
          ∀ v : (a : CoefficientField d Λ) → HarmonicA1 a,
            (∀ᵐ a ∂P, IsJ1Maximizer a (heatKernel x r) p q (v a)) →
            Integrable (fun a => ∫ y, heatKernel x r y • (v a).grad y) P ∧
            euclideanNorm (∫ a, (∫ y, heatKernel x r y • (v a).grad y) ∂P) ≤ K ∧
            AEOsBound P (fun a => euclideanNorm ((∫ y, heatKernel x r y • (v a).grad y) -
              ∫ a', (∫ y, heatKernel x r y • (v a').grad y) ∂P)) s (C * r ^ (-α))) :
    ∃ r₀ C K : ℝ, Real.sqrt 2 ≤ r₀ ∧ 0 < C ∧ 0 < K ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ (x : Vec d) (r : ℝ), r₀ ≤ r → ∀ p q : Vec d, euclideanNorm p < 1 → euclideanNorm q < 1 →
          ∀ v : (a : CoefficientField d Λ) → HarmonicA1 a,
            (∀ᵐ a ∂P, IsJ1Maximizer a (heatKernel x r) p q (v a)) →
            ∀ L : Vec d, L = ∫ a, (∫ y, heatKernel x r y • (v a).grad y) ∂P →
            euclideanNorm L ≤ K ∧
            ∃ X : CoefficientField d Λ → ℝ, OsBound P X s (C * r ^ (-α)) ∧ (∀ a, 0 ≤ X a) ∧
              ∀ᵐ a ∂P,
                (Integrable fun y => heatKernel x r y *
                  euclideanNorm ((v a).grad y - correctedField S a L y) ^ 2) ∧
                Real.sqrt (∫ y, heatKernel x r y *
                  euclideanNorm ((v a).grad y - correctedField S a L y) ^ 2) ≤ X a := by
  obtain ⟨Cf, K, hCf, hK, hfl⟩ := h463
  obtain ⟨C61, hC61, h461⟩ := lemma_4_17_corrector_average_ext hd hΛ hs0 hs2 hα0 hαs hCF
  have hdn : 0 < d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hdn
  -- the minimal scale at `t = s m`, `m = max(α, d/2)` (at `α ≤ d/2`, `t = sd/2`)
  set m := max α ((d : ℝ) / 2) with hm
  have hm0 : 0 < m := lt_max_of_lt_right (by positivity)
  have hαm : α ≤ m := le_max_left _ _
  have hsd0 : 0 < s * m := by positivity
  have hsd : s * m < d := by
    rw [hm, mul_max_of_nonneg _ _ hs0.le]
    exact max_lt ((lt_div_iff₀' hs0).mp hαs) (by nlinarith)
  obtain ⟨δ, μ, CY, -, -, hμ, hCY, hex⟩ := exists_isMinimalScale hd hΛ hsd0 hsd
  have hΛ0 : 0 ≤ Λ := by linarith
  have hsq : 0 < Real.sqrt (Λ + 2 * CY) := Real.sqrt_pos.mpr (by linarith)
  have hs21 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = 2 * Real.sqrt (Λ + 2 * CY) := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ,
      K₂ = Real.sqrt 2 * (Real.sqrt (2 * (Λ + 1)) + Real.sqrt (Λ + 2 * CY) * K) := ⟨_, rfl⟩
  have hK₁0 : 0 < K₁ := by rw [hK₁]; positivity
  have hK₂0 : 0 < K₂ := by
    rw [hK₂]
    exact mul_pos (by positivity) (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (mul_pos hsq hK))
  have hcs : 0 < 2 * (2 : ℝ) ^ s⁻¹ := by positivity
  refine ⟨max (Real.sqrt 2) ((2 * CY) ^ μ⁻¹),
    2 * (2 : ℝ) ^ s⁻¹ * (K₁ * (2 * (2 : ℝ) ^ s⁻¹ * (Cf + K * C61)) + K₂ * CY ^ m), K,
    le_max_left _ _, by positivity, hK, ?_⟩
  intro P hP S J hJ hF x r hr p q hp hq v hv L hL
  have : IsProbabilityMeasure P := hP.1
  have hs2r : Real.sqrt 2 ≤ r := (le_max_left _ _).trans hr
  have hr1 : 1 ≤ r := hs21.le.trans hs2r
  have hr0 : 0 < r := by linarith
  obtain ⟨-, hLK, hD⟩ := hfl P hP J hJ hF x r hr1 p q hp hq v hv
  rw [← hL] at hLK hD
  refine ⟨hLK, ?_⟩
  obtain ⟨S', Y, hY⟩ := hex P hP
  obtain ⟨Dm, hDm, hDos⟩ := hD.exists_osBound
  obtain ⟨t, e, he, hLte, -⟩ := exists_eq_smul_unit_l417 hdn L
  have hA61 := h461 P hP S'.linearize J hJ hF e he.le x r hs2r
  have hYos : OsBound P (fun a => (Y a x / r) ^ m) s (CY ^ m * r ^ (-α)) :=
    (hY.osBound x).div_rpow_real_l417 (fun a => zero_le_one.trans (hY.one_le a x)) hm0 hr1 hαm
  have hX := osBound_add_le_sum
    ((osBound_add_le_sum hDos.sup_zero (hA61.const_mul hK)).const_mul hK₁0) (hYos.const_mul hK₂0)
  refine ⟨_, hX.mono_scale (le_of_eq (by ring)), fun a => ?_, ?_⟩
  · have h1 : 0 ≤ (Y a x / r) ^ m :=
      Real.rpow_nonneg (div_nonneg (zero_le_one.trans (hY.one_le a x)) hr0.le) _
    have h2 := euclideanNorm_nonneg (∫ y, heatKernel x r y • (S'.linearize.corrector e).grad a y)
    have h3 := le_max_right (Dm a) 0
    positivity
  -- the error of (3.101)–(3.103) at `r ≥ r₀` is at most `1/2`
  have hεr : CY * r ^ (-μ) ≤ 1 / 2 := by
    have h1 : (2 * CY) ^ μ⁻¹ ≤ r := (le_max_right _ _).trans hr
    have h2 : 2 * CY ≤ r ^ μ := by
      calc 2 * CY = ((2 * CY) ^ μ⁻¹) ^ μ := (Real.rpow_inv_rpow (by linarith) hμ.ne').symm
        _ ≤ r ^ μ := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) h1 hμ.le
    have h3 : 0 < r ^ μ := Real.rpow_pos_of_pos hr0 _
    rw [Real.rpow_neg hr0.le, ← div_eq_mul_inv, div_le_iff₀ h3]
    linarith
  have hA := S'.homogenizedMatrixBounds hΛ0
  have ht : |t| ≤ K := by
    have h : euclideanNorm L = |t| := by rw [hLte, euclideanNorm_smul_abs, he, mul_one]
    rw [← h]
    exact hLK
  filter_upwards [hv, hDm, ae_gradientsOfA1AreCorrected_of_liouville firstOrderLiouville_printed hd hΛ hP S',
    hY.prop321 x, ae_j1Structure hd hΛ hP S', ae_j1Mask_heatKernel hd hΛ hP S',
    ae_correctedField_ae_eq_l417 hd hΛ hP S S'] with a hva hDa hA1 hb hS hΨ hGG
  obtain ⟨η, hη⟩ := hA1.1 (v a)
  obtain ⟨-, hvB⟩ := sqrt_integral_maximizer_le_l417 S' hΛ0 hva hS (hΨ x r hr0) hp.le hq.le
  obtain ⟨hi, hle⟩ := sqrt_integral_sub_correctedField_le_rpow_l417 S' a x hΛ0 (hY.one_le a x)
      hCY.le
    hμ.le hA hb hr1 hεr (le_max_right _ _) hη hvB t e
  rw [← hLte] at hi hle
  have heq : (fun y => heatKernel x r y *
      euclideanNorm ((v a).grad y - correctedField S a L y) ^ 2) =ᵐ[volume]
      fun y => heatKernel x r y * euclideanNorm ((v a).grad y - correctedField S' a L y) ^ 2 := by
    filter_upwards [hGG L] with y hy
    rw [hy]
  refine ⟨hi.congr heq.symm, ?_⟩
  rw [integral_congr_ae heq]
  refine hle.trans ?_
  have hDa' : euclideanNorm ((∫ y, heatKernel x r y • (v a).grad y) - L) ≤ max (Dm a) 0 := by
    rw [← hDa]
    exact le_max_left _ _
  have hA0 := euclideanNorm_nonneg (∫ y, heatKernel x r y • (S'.linearize.corrector e).grad a y)
  have hY0 : 0 ≤ (Y a x / r) ^ m :=
    Real.rpow_nonneg (div_nonneg (zero_le_one.trans (hY.one_le a x)) hr0.le) _
  rw [hK₁, hK₂]
  refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add hDa'
    (mul_le_mul_of_nonneg_right ht hA0)) (by positivity)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hLK hsq.le))
      (Real.sqrt_nonneg _)) hY0)

/-- **(4.62)**, given (4.63): with `L = L_{x,r}(p, q) = E[∫ Φ_{x,r} ∇v]`, there are `r₀`, `C`, `K`
such that `|L| ≤ K` and, for `r ≥ r₀`, `‖∇v - G_L‖_{L²(Φ_{x,r})} ≤ X = O_s(C r^{-α})`
almost surely, with a measurable `X ≥ 0`; the Gaussian energy of `∇v - G_L` is finite. -/
theorem lemma_4_17_near_average (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s α CF : ℝ} (hs0 : 0 < s)
    (hs2 : s < 2) (hα0 : 0 < α) (hα : α ≤ (d : ℝ) / 2) (hCF : 0 < CF)
    (h463 : ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ (x : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d, euclideanNorm p < 1 → euclideanNorm q < 1 →
          ∀ v : (a : CoefficientField d Λ) → HarmonicA1 a, (∀ᵐ a ∂P, IsJ1Maximizer a (heatKernel x r) p q (v a)) →
            Integrable (fun a => ∫ y, heatKernel x r y • (v a).grad y) P ∧
            euclideanNorm (∫ a, (∫ y, heatKernel x r y • (v a).grad y) ∂P) ≤ K ∧
            AEOsBound P (fun a => euclideanNorm ((∫ y, heatKernel x r y • (v a).grad y) -
              ∫ a', (∫ y, heatKernel x r y • (v a').grad y) ∂P)) s (C * r ^ (-α))) :
    ∃ r₀ C K : ℝ, Real.sqrt 2 ≤ r₀ ∧ 0 < C ∧ 0 < K ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ (x : Vec d) (r : ℝ), r₀ ≤ r → ∀ p q : Vec d, euclideanNorm p < 1 → euclideanNorm q < 1 →
          ∀ v : (a : CoefficientField d Λ) → HarmonicA1 a,
            (∀ᵐ a ∂P, IsJ1Maximizer a (heatKernel x r) p q (v a)) →
            ∀ L : Vec d, L = ∫ a, (∫ y, heatKernel x r y • (v a).grad y) ∂P →
            euclideanNorm L ≤ K ∧
            ∃ X : CoefficientField d Λ → ℝ, OsBound P X s (C * r ^ (-α)) ∧ (∀ a, 0 ≤ X a) ∧
              ∀ᵐ a ∂P,
                (Integrable fun y => heatKernel x r y *
                  euclideanNorm ((v a).grad y - correctedField S a L y) ^ 2) ∧
                Real.sqrt (∫ y, heatKernel x r y *
                  euclideanNorm ((v a).grad y - correctedField S a L y) ^ 2) ≤ X a :=
  lemma_4_17_near_average_ext hd hΛ hs0 hs2 hα0 (lt_div_of_le_half_l411 (by omega) hs0 hs2 hα) hCF
      h463

/-! ## Step 3: (4.65) -/

/-- **Step 3, (4.65)**, given (4.63), for `α < d/s` (Proposition 4.11 extension). -/
theorem lemma_4_17_slope_bound_ext (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s α CF : ℝ} (hs0 : 0 < s)
    (hs2 : s < 2) (hα0 : 0 < α) (hαs : α < (d : ℝ) / s) (hCF : 0 < CF)
    (h463 : ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ (x : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d, euclideanNorm p < 1 → euclideanNorm q < 1 →
          ∀ v : (a : CoefficientField d Λ) → HarmonicA1 a,
            (∀ᵐ a ∂P, IsJ1Maximizer a (heatKernel x r) p q (v a)) →
            Integrable (fun a => ∫ y, heatKernel x r y • (v a).grad y) P ∧
            euclideanNorm (∫ a, (∫ y, heatKernel x r y • (v a).grad y) ∂P) ≤ K ∧
            AEOsBound P (fun a => euclideanNorm ((∫ y, heatKernel x r y • (v a).grad y) -
              ∫ a', (∫ y, heatKernel x r y • (v a').grad y) ∂P)) s (C * r ^ (-α))) :
    ∃ r₀ C : ℝ, 1 ≤ r₀ ∧ 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ (x : Vec d) (r : ℝ), r₀ ≤ r → ∀ p q : Vec d, euclideanNorm p < 1 → euclideanNorm q < 1 →
          ∀ v : (a : CoefficientField d Λ) → HarmonicA1 a,
            (∀ᵐ a ∂P, IsJ1Maximizer a (heatKernel x r) p q (v a)) →
            euclideanNorm ((∫ a, (∫ y, heatKernel x r y • (v a).grad y) ∂P) -
              homogenizedSlope S.homogenized p q) ≤ C * r ^ (-α) := by
  obtain ⟨r₀, C₁, K, hr₀, hC₁, hK, h462⟩ :=
    lemma_4_17_near_average_ext hd hΛ hs0 hs2 hα0 hαs hCF h463
  obtain ⟨c, Csl, hc, hCsl, hsl⟩ := lemma_4_17_slope hd hΛ
  obtain ⟨Ce, hCe, hexp⟩ := exists_exp_neg_rpow_le hc two_pos (2 * α)
  have hs21 : 1 ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hΛ0 : 0 < Λ := by linarith
  have hM := momentConstant_pos (s / 2)
  refine ⟨r₀, Real.sqrt (Λ * (momentConstant (s / 2) * C₁ ^ 2) + Csl * (3 + K ^ 2) * Ce),
    hs21.trans hr₀, Real.sqrt_pos.mpr (by positivity), ?_⟩
  intro P hP S J hJ hF x r hr p q hp hq v hv
  have : IsProbabilityMeasure P := hP.1
  have hr1 : 1 ≤ r := (hs21.trans hr₀).trans hr
  have hr0 : 0 < r := by linarith
  set L := ∫ a, (∫ y, heatKernel x r y • (v a).grad y) ∂P with hL
  obtain ⟨hLK, X, hX, hX0, hae⟩ := h462 P hP S J hJ hF x r hr p q hp hq v hv L rfl
  obtain ⟨hX2i, hX2⟩ := hX.integral_sq_le hX0
  set W : CoefficientField d Λ → ℝ := fun a => ∫ y, heatKernel x r y *
    euclideanNorm ((v a).grad y - correctedField S a L y) ^ 2 with hW
  have hW0 : ∀ a, 0 ≤ W a := fun a =>
    integral_nonneg fun y => mul_nonneg (heatKernel_nonneg x r y) (sq_nonneg _)
  have hWm : AEStronglyMeasurable W P := by
    have hm := (aemeasurable_sqrt_integral_maximizer_sub hd hΛ hP S x hr0 p q L v hv).pow_const 2
    refine (hm.congr ?_).aestronglyMeasurable
    filter_upwards [ae_corrector_ae_eq_correctedField_l417 hd hΛ hP S S L] with a ha
    rw [Real.sq_sqrt (integral_nonneg fun y => mul_nonneg (heatKernel_nonneg x r y) (sq_nonneg _))]
    refine integral_congr_ae ?_
    filter_upwards [ha] with y hy
    rw [hy]
  have hWle : ∀ᵐ a ∂P, W a ≤ X a ^ 2 := by
    filter_upwards [hae] with a ha
    have h3 : Real.sqrt (W a) ≤ X a := ha.2
    calc W a = Real.sqrt (W a) ^ 2 := (Real.sq_sqrt (hW0 a)).symm
      _ ≤ X a ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
  have hWi : Integrable W P := hX2i.mono' hWm (by
    filter_upwards [hWle] with a ha
    rw [Real.norm_eq_abs, abs_of_nonneg (hW0 a)]
    exact ha)
  have hEW : ∫ a, W a ∂P ≤ momentConstant (s / 2) * (C₁ * r ^ (-α)) ^ 2 :=
    (integral_mono_ae hWi hX2i hWle).trans hX2
  have hsl' : euclideanSq (L - homogenizedSlope S.homogenized p q) ≤
      Λ * ∫ a, W a ∂P + Csl * (1 + euclideanSq L + euclideanSq p + euclideanSq q) *
        Real.exp (-(c * r ^ 2)) := hsl P hP S x r hr1 p q v hv L hWi
  have hex : Real.exp (-(c * r ^ 2)) ≤ Ce * (r ^ (-α)) ^ 2 := by
    have h := hexp r hr1
    rw [Real.rpow_two] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    push_cast
    ring_nf
  have hL2 : euclideanSq L ≤ K ^ 2 := by
    rw [← euclideanNorm_sq]
    exact pow_le_pow_left₀ (euclideanNorm_nonneg _) hLK 2
  have hp2 : euclideanSq p ≤ 1 := by
    rw [← euclideanNorm_sq]
    nlinarith [euclideanNorm_nonneg p]
  have hq2 : euclideanSq q ≤ 1 := by
    rw [← euclideanNorm_sq]
    nlinarith [euclideanNorm_nonneg q]
  set ρ := r ^ (-α) with hρ
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hr0.le _
  have hbound : euclideanSq (L - homogenizedSlope S.homogenized p q) ≤
      (Λ * (momentConstant (s / 2) * C₁ ^ 2) + Csl * (3 + K ^ 2) * Ce) * ρ ^ 2 := by
    have e1 : Λ * ∫ a, W a ∂P ≤ Λ * (momentConstant (s / 2) * C₁ ^ 2) * ρ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hEW hΛ0.le
      nlinarith
    have hs0' : 0 ≤ 1 + euclideanSq L + euclideanSq p + euclideanSq q := by
      have := euclideanSq_nonneg L
      have := euclideanSq_nonneg p
      have := euclideanSq_nonneg q
      linarith
    have e2 : Csl * (1 + euclideanSq L + euclideanSq p + euclideanSq q) * Real.exp (-(c * r ^ 2)) ≤
        Csl * (3 + K ^ 2) * (Ce * ρ ^ 2) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hCsl.le) hex
        (Real.exp_pos _).le (by positivity)
    nlinarith
  have hC0 : 0 ≤ Λ * (momentConstant (s / 2) * C₁ ^ 2) + Csl * (3 + K ^ 2) * Ce := by positivity
  calc euclideanNorm (L - homogenizedSlope S.homogenized p q)
      = Real.sqrt (euclideanSq (L - homogenizedSlope S.homogenized p q)) := rfl
    _ ≤ Real.sqrt ((Λ * (momentConstant (s / 2) * C₁ ^ 2) + Csl * (3 + K ^ 2) * Ce) * ρ ^ 2) :=
        Real.sqrt_le_sqrt hbound
    _ = _ := by rw [Real.sqrt_mul hC0, Real.sqrt_sq hρ0]

/-- **Step 3, (4.65)**, given (4.63): for `r ≥ r₀`, `|L_{x,r}(p, q) - ξ*| ≤ C r^{-α}`, from
`lemma_4_17_slope` and the mean of the square of (4.62). -/
theorem lemma_4_17_slope_bound (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s α CF : ℝ} (hs0 : 0 < s)
    (hs2 : s < 2) (hα0 : 0 < α) (hα : α ≤ (d : ℝ) / 2) (hCF : 0 < CF)
    (h463 : ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ (x : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d, euclideanNorm p < 1 → euclideanNorm q < 1 →
          ∀ v : (a : CoefficientField d Λ) → HarmonicA1 a, (∀ᵐ a ∂P, IsJ1Maximizer a (heatKernel x r) p q (v a)) →
            Integrable (fun a => ∫ y, heatKernel x r y • (v a).grad y) P ∧
            euclideanNorm (∫ a, (∫ y, heatKernel x r y • (v a).grad y) ∂P) ≤ K ∧
            AEOsBound P (fun a => euclideanNorm ((∫ y, heatKernel x r y • (v a).grad y) -
              ∫ a', (∫ y, heatKernel x r y • (v a').grad y) ∂P)) s (C * r ^ (-α))) :
    ∃ r₀ C : ℝ, 1 ≤ r₀ ∧ 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ (x : Vec d) (r : ℝ), r₀ ≤ r → ∀ p q : Vec d, euclideanNorm p < 1 → euclideanNorm q < 1 →
          ∀ v : (a : CoefficientField d Λ) → HarmonicA1 a,
            (∀ᵐ a ∂P, IsJ1Maximizer a (heatKernel x r) p q (v a)) →
            euclideanNorm ((∫ a, (∫ y, heatKernel x r y • (v a).grad y) ∂P) -
              homogenizedSlope S.homogenized p q) ≤ C * r ^ (-α) :=
  lemma_4_17_slope_bound_ext hd hΛ hs0 hs2 hα0 (lt_div_of_le_half_l411 (by omega) hs0 hs2 hα) hCF
      h463

/-! ## Step 4: Lemma 4.17 -/

/-- Lemma 4.17 given (4.63), for `α < d/s` (Proposition 4.11 extension). -/
theorem lemma_4_17_of_fluctuation_ext (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s α CF : ℝ} (hs0 : 0 < s)
    (hs2 : s < 2)
    (hα0 : 0 < α) (hαs : α < (d : ℝ) / s) (hCF : 0 < CF)
    (h463 : ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ (x : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d, euclideanNorm p < 1 → euclideanNorm q < 1 →
          ∀ v : (a : CoefficientField d Λ) → HarmonicA1 a,
            (∀ᵐ a ∂P, IsJ1Maximizer a (heatKernel x r) p q (v a)) →
            Integrable (fun a => ∫ y, heatKernel x r y • (v a).grad y) P ∧
            euclideanNorm (∫ a, (∫ y, heatKernel x r y • (v a).grad y) ∂P) ≤ K ∧
            AEOsBound P (fun a => euclideanNorm ((∫ y, heatKernel x r y • (v a).grad y) -
              ∫ a', (∫ y, heatKernel x r y • (v a').grad y) ∂P)) s (C * r ^ (-α))) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ (x : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d, euclideanNorm p < 1 → euclideanNorm q < 1 →
          ∀ v : (a : CoefficientField d Λ) → HarmonicA1 a,
            (∀ᵐ a ∂P, IsJ1Maximizer a (heatKernel x r) p q (v a)) →
            AEOsBound P (fun a => Real.sqrt (∫ y, heatKernel x r y *
                euclideanNorm ((v a).grad y -
                  (homogenizedSlope S.homogenized p q +
                    (S.corrector (homogenizedSlope S.homogenized p q)).grad a y)) ^ 2))
              s (C * r ^ (-α)) := by
  obtain ⟨r₁, C₁, K, hr₁, hC₁, hK, h462⟩ :=
    lemma_4_17_near_average_ext hd hΛ hs0 hs2 hα0 hαs hCF h463
  obtain ⟨r₂, CB, hr₂, hCB, h465⟩ := lemma_4_17_slope_bound_ext hd hΛ hs0 hs2 hα0 hαs hCF h463
  obtain ⟨C₃, hC₃, hE⟩ := lemma_4_17_corrected_energy hd hΛ hs0 hs2
  have hΛ0 : 0 ≤ Λ := by linarith
  have hs2p : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hB : 0 < Real.sqrt (2 * (Λ + 1)) := Real.sqrt_pos.mpr (by linarith)
  have hL : 0 < Real.log 2 ^ s⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  have hcs : 0 < 2 * (2 : ℝ) ^ s⁻¹ := by positivity
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ = max r₁ r₂ := ⟨_, rfl⟩
  have hr₀1 : 1 ≤ r₀ := hr₀ ▸ hr₂.trans (le_max_right _ _)
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ, Cb = Real.sqrt 2 * (2 * (2 : ℝ) ^ s⁻¹ * (C₁ + CB * C₃)) :=
    ⟨_, rfl⟩
  obtain ⟨Cs, hCs⟩ : ∃ Cs : ℝ, Cs = 2 * (2 : ℝ) ^ s⁻¹ *
      (Real.sqrt 2 * Real.sqrt (2 * (Λ + 1)) / Real.log 2 ^ s⁻¹ + 2 * Real.sqrt 2 * C₃) *
        r₀ ^ α := ⟨_, rfl⟩
  have hCb0 : 0 < Cb := by rw [hCb]; positivity
  have hCs0 : 0 < Cs := by rw [hCs]; have := zero_lt_one.trans_le hr₀1; positivity
  refine ⟨Cb + Cs, by linarith, ?_⟩
  intro P hP S J hJ hF x r hr p q hp hq v hv
  have : IsProbabilityMeasure P := hP.1
  have hr0 : 0 < r := by linarith
  have hρ : 0 < r ^ (-α) := Real.rpow_pos_of_pos hr0 _
  have hm := aemeasurable_lemma_4_17_lhs hd hΛ hP S x hr0 p q v hv
  set ξs := homogenizedSlope S.homogenized p q with hξs
  obtain ⟨X₃, hX₃, hX₃0, hX₃ae⟩ := hE P hP S x
  have hconv : ∀ᵐ a ∂P, (∫ y, heatKernel x r y *
      euclideanNorm ((v a).grad y - (ξs + (S.corrector ξs).grad a y)) ^ 2) =
      ∫ y, heatKernel x r y * euclideanNorm ((v a).grad y - correctedField S a ξs y) ^ 2 := by
    filter_upwards [ae_corrector_ae_eq_correctedField_l417 hd hΛ hP S S ξs] with a ha
    refine integral_congr_ae ?_
    filter_upwards [ha] with y hy
    rw [hy]
  by_cases hrr : r₀ ≤ r
  · -- `r ≥ r₀`: (4.62), (4.65) and `sup_e ‖G_e‖ = O_s(C)`
    set L := ∫ a, (∫ y, heatKernel x r y • (v a).grad y) ∂P with hLdef
    have hr₁r : r₁ ≤ r := (hr₀ ▸ le_max_left r₁ r₂).trans hrr
    have hr₂r : r₂ ≤ r := (hr₀ ▸ le_max_right r₁ r₂).trans hrr
    obtain ⟨-, X₁, hX₁, -, hae⟩ := h462 P hP S J hJ hF x r hr₁r p q hp hq v hv L rfl
    have hLξ := h465 P hP S J hJ hF x r hr₂r p q hp hq v hv
    have hXos := (osBound_add_le_sum hX₁ (hX₃.const_mul (mul_pos hCB hρ))).const_mul hs2p
    refine ((hXos.mono_scale (?_ : _ ≤ (Cb + Cs) * r ^ (-α))).aeOsBound_of_ae_eq
      EventuallyEq.rfl).of_le_ae hm ?_
    · rw [hCb]
      have : 0 ≤ Cs * r ^ (-α) := by positivity
      nlinarith
    filter_upwards [hconv, hae, hX₃ae] with a hc ha h3
    rw [hc]
    have e1 : (fun y => heatKernel x r y *
        euclideanNorm ((v a).grad y - correctedField S a ξs y) ^ 2) =
        fun y => heatKernel x r y * euclideanNorm (((v a).grad y - correctedField S a L y) +
          correctedField S a (L - ξs) y) ^ 2 := by
      funext y
      rw [correctedField_sub_l417]
      congr 3
      abel
    rw [e1]
    obtain ⟨i3, b3⟩ := h3 r hr (L - ξs)
    refine (sqrt_integral_heatKernel_add_le_l417 x r ha.1 i3).trans ?_
    refine mul_le_mul_of_nonneg_left (add_le_add ha.2 (b3.trans ?_)) hs2p.le
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hLξ (hX₃0 a)
  · -- `1 ≤ r < r₀`: (4.15) and `‖G_{ξ*}‖ = O_s(C)`
    replace hrr := not_le.mp hrr
    have hkey : 1 ≤ r₀ ^ α * r ^ (-α) := by
      rw [Real.rpow_neg hr0.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hr0 _)]
      exact Real.rpow_le_rpow hr0.le hrr.le hα0.le
    have hXos := osBound_add_le_sum (osBound_of_le_const (P := P) (X := fun _ => _) measurable_const hs0
      (mul_pos hs2p hB) (ae_of_all _ fun _ => le_rfl))
      (hX₃.const_mul (by positivity : (0 : ℝ) < 2 * Real.sqrt 2))
    refine ((hXos.mono_scale (?_ : _ ≤ (Cb + Cs) * r ^ (-α))).aeOsBound_of_ae_eq
      EventuallyEq.rfl).of_le_ae hm ?_
    · rw [hCs]
      have h1 : 0 ≤ Cb * r ^ (-α) := by positivity
      have h2 : 0 ≤ 2 * (2 : ℝ) ^ s⁻¹ *
          (Real.sqrt 2 * Real.sqrt (2 * (Λ + 1)) / Real.log 2 ^ s⁻¹ + 2 * Real.sqrt 2 * C₃) := by
        positivity
      nlinarith [mul_le_mul_of_nonneg_left hkey h2]
    have hA := S.homogenizedMatrixBounds hΛ0
    have hξ2 : euclideanNorm ξs ≤ 2 := by
      rw [hξs, homogenizedSlope]
      have h1 := euclideanNorm_inv_mulVec_le (fun ξ => (hA ξ).1) q
      have h2 := euclideanNorm_sub_le (S.homogenized⁻¹.mulVec q) p
      linarith
    filter_upwards [hconv, hv, ae_j1Structure hd hΛ hP S, ae_j1Mask_heatKernel hd hΛ hP S, hX₃ae]
      with a hc hva hS hΨ h3
    rw [hc]
    obtain ⟨iv, hvB⟩ := sqrt_integral_maximizer_le_l417 S hΛ0 hva hS (hΨ x r hr0) hp.le hq.le
    obtain ⟨i3, b3⟩ := h3 r hr (-ξs)
    have e1 : (fun y => heatKernel x r y *
        euclideanNorm ((v a).grad y - correctedField S a ξs y) ^ 2) =
        fun y => heatKernel x r y * euclideanNorm ((v a).grad y + correctedField S a (-ξs) y) ^ 2 := by
      funext y
      rw [correctedField_neg_l417, sub_eq_add_neg]
    rw [e1]
    refine (sqrt_integral_heatKernel_add_le_l417 x r iv i3).trans ?_
    rw [euclideanNorm_neg] at b3
    have hX := hX₃0 a
    have h4 : X₃ a * euclideanNorm ξs ≤ X₃ a * 2 := mul_le_mul_of_nonneg_left hξ2 hX
    have h5 := mul_le_mul_of_nonneg_left (add_le_add hvB (b3.trans h4)) hs2p.le
    refine h5.trans (le_of_eq ?_)
    ring

/-- Lemma 4.17 given (4.63) (the hypothesis `h463`, proved as `lemma_4_17_fluctuation` in
`Lemma417Fluctuation.lean`); `lemma_4_17` below is this with `h463` discharged. -/
theorem lemma_4_17_of_fluctuation (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s α CF : ℝ} (hs0 : 0 < s) (hs2 : s < 2)
    (hα0 : 0 < α) (hα : α ≤ (d : ℝ) / 2) (hCF : 0 < CF)
    (h463 : ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ (x : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d, euclideanNorm p < 1 → euclideanNorm q < 1 →
          ∀ v : (a : CoefficientField d Λ) → HarmonicA1 a, (∀ᵐ a ∂P, IsJ1Maximizer a (heatKernel x r) p q (v a)) →
            Integrable (fun a => ∫ y, heatKernel x r y • (v a).grad y) P ∧
            euclideanNorm (∫ a, (∫ y, heatKernel x r y • (v a).grad y) ∂P) ≤ K ∧
            AEOsBound P (fun a => euclideanNorm ((∫ y, heatKernel x r y • (v a).grad y) -
              ∫ a', (∫ y, heatKernel x r y • (v a').grad y) ∂P)) s (C * r ^ (-α))) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ (x : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d, euclideanNorm p < 1 → euclideanNorm q < 1 →
          ∀ v : (a : CoefficientField d Λ) → HarmonicA1 a,
            (∀ᵐ a ∂P, IsJ1Maximizer a (heatKernel x r) p q (v a)) →
            AEOsBound P (fun a => Real.sqrt (∫ y, heatKernel x r y *
                euclideanNorm ((v a).grad y -
                  (homogenizedSlope S.homogenized p q +
                    (S.corrector (homogenizedSlope S.homogenized p q)).grad a y)) ^ 2))
              s (C * r ^ (-α)) :=
  lemma_4_17_of_fluctuation_ext hd hΛ hs0 hs2 hα0 (lt_div_of_le_half_l411 (by omega) hs0 hs2 hα) hCF
      h463

/-- **Lemma 4.17** (4.59): under `Fluc(s, α)`, for every `x`, `r ≥ 1` and `p, q ∈ B₁`, the maximizer
`v(·, Φ_{x,r}, p, q)` of `J₁` satisfies
`‖∇v − ∇φ_{(−p + ā⁻¹q)}‖_{L²(Φ_{x,r})} = O_s(C r^{-α})`, where `∇φ_ξ = ξ + ∇φ_ξ`. -/
theorem lemma_4_17 (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s α CF : ℝ} (hs0 : 0 < s) (hs2 : s < 2)
    (hα0 : 0 < α) (hα : α ≤ (d : ℝ) / 2) (hCF : 0 < CF) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ (x : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d, euclideanNorm p < 1 → euclideanNorm q < 1 →
          ∀ v : (a : CoefficientField d Λ) → HarmonicA1 a,
            (∀ᵐ a ∂P, IsJ1Maximizer a (heatKernel x r) p q (v a)) →
            AEOsBound P (fun a => Real.sqrt (∫ y, heatKernel x r y *
                euclideanNorm ((v a).grad y -
                  (homogenizedSlope S.homogenized p q +
                    (S.corrector (homogenizedSlope S.homogenized p q)).grad a y)) ^ 2))
              s (C * r ^ (-α)) :=
  lemma_4_17_of_fluctuation hd hΛ hs0 hs2 hα0 hα hCF (lemma_4_17_fluctuation hd hΛ hs0 hCF)

/-- **Lemma 4.17** (4.59) for `α < d/s` (Proposition 4.11 extension). -/
theorem lemma_4_17_ext (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s α CF : ℝ} (hs0 : 0 < s) (hs2 : s < 2)
    (hα0 : 0 < α) (hαs : α < (d : ℝ) / s) (hCF : 0 < CF) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ (x : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d, euclideanNorm p < 1 → euclideanNorm q < 1 →
          ∀ v : (a : CoefficientField d Λ) → HarmonicA1 a,
            (∀ᵐ a ∂P, IsJ1Maximizer a (heatKernel x r) p q (v a)) →
            AEOsBound P (fun a => Real.sqrt (∫ y, heatKernel x r y *
                euclideanNorm ((v a).grad y -
                  (homogenizedSlope S.homogenized p q +
                    (S.corrector (homogenizedSlope S.homogenized p q)).grad a y)) ^ 2))
              s (C * r ^ (-α)) :=
  lemma_4_17_of_fluctuation_ext hd hΛ hs0 hs2 hα0 hαs hCF (lemma_4_17_fluctuation hd hΛ hs0 hCF)

end QSH

end
