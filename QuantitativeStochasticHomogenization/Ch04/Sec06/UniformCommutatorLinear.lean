import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma413Printed
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma413Step4Energy
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma413Statement
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma414Bound
import QuantitativeStochasticHomogenization.Ch04.Sec03.EnergyFromRate
import QuantitativeStochasticHomogenization.Ch04.Sec03.AEOsBoundSum
import QuantitativeStochasticHomogenization.Ch04.Sec06.UniformCorrectorEstimates

/-!
# The commutator estimate for the corrected coordinates from Lemma 4.13

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.3, Lemma 4.13, (4.34) (AKM 8821-8826), with Lemma 3.17, (3.86) (as in Step 4,
AKM 8957-8960).

`exists_uniform_commutatorEstimateAt_of_lemma_4_13`: the commutator estimate for the corrected
coordinates `eⱼ + ∇φ_{eⱼ}` (`CommutatorEstimateAt`, not normalized in `L²(Φ_{z,r})`) with a
constant chosen before the law, from Lemma 4.13 (`lemma_4_13`, the supremum over `A₁(z, r)`).

Filled gap (the book uses (4.34) for the corrected coordinates without comment). With
`G = eⱼ + ∇φ_{eⱼ}`, the gradient of an element of `A₁` (4.12), and `H = H_r(z)` the supremum of
(4.34), the scaling bound gives `|∫ Φ_{z,r} (a - ā) G| ≤ ‖G‖_{L²(Φ_{z,r})} H`. By (3.86)
(`integral_heatKernel_mul_sq_correctedField_le_l413`, at `σ = s d/2`), `‖G‖²_{L²(Φ_{z,ρ})} ≤ K`
for `ρ ≥ Y`, `Y = O_σ(C)`:
* for `r ≥ Y`, the commutator is at most `√K H`;
* for `r < Y`, `Φ_{z,r} ≤ (Y/r)^d Φ_{z,Y}` (`heatKernel_le_mul`) and `H ≤ 2Λ` (4.15) give at most
  `2Λ √K (Y/r)^{d/2} ≤ 2Λ √K Y^{d/2} r^{-α}` (`r ≥ 1`, `α ≤ d/2`), and
  `Y^{d/2} = O_s(C^{d/2})`.
Lemma 4.13 is stated for a bounded jointly measurable version of `J₁`; `Fluc(s, α)` passes from
one jointly measurable version to another (`FlucEstimateAt.of_ae_eq_ucl`).

With the heat identity (H) this gives, with constants chosen before the law:
* `exists_uniform_commutator_linear`: for `0 < s < 2`, `α ∈ (0, d/2]` and `τ > 0` with
  `s ≤ τ/(d/2)`, the constants of `Fluc(s, α)` (for a jointly measurable version of `J₁`), of
  Proposition 3.21 at `τ` and of the heat identity (H) determine the constants of the
  commutator estimate (4.34) and of the linear estimate, for every law satisfying the assumptions;
* under the Gaussian inputs (`UniformGaussianInputs`) and Propositions 4.10 and 4.11, the two
  estimates at `(s, d/2)` (`exists_uniform_commutator_linear_half_dim`), hence
  `QSH.Frozen.negativeSobolevCorrector` (`negativeSobolevCorrector_of_uniform_inputs`),
  `QSH.Frozen.averagedCorrectorGradient` (`averagedCorrectorGradient_of_uniform_inputs`) and
  `UniformLinearAverageEstimate` (`uniformLinearAverageEstimate_of_uniform_inputs`).
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

/-- `Fluc(s, α)` with constant `C` passes to a version of `J` with measurable slices that agrees
with it almost surely at all parameters. -/
theorem FlucEstimateAt.of_ae_eq_ucl {P : Measure (CoefficientField d Λ)}
    {J J' : CoefficientField d Λ → Vec d → ℝ → Vec d → Vec d → ℝ} {s α C : ℝ}
    (hF : FlucEstimateAt P J s α C)
    (hJ'm : ∀ (r : ℝ) (p q : Vec d),
      Measurable fun w : CoefficientField d Λ × Vec d => J' w.1 w.2 r p q)
    (hJJ' : ∀ᵐ a ∂P, ∀ z r p q, J a z r p q = J' a z r p q) : FlucEstimateAt P J' s α C := by
  intro z r hr p q hp hq
  obtain ⟨hi, hos⟩ := hF z r hr p q hp hq
  have he : (fun a => J a z r p q) =ᵐ[P] fun a => J' a z r p q :=
    hJJ'.mono fun a ha => ha z r p q
  have hm : Measurable fun a => J' a z r p q :=
    (hJ'm r p q).comp (measurable_id.prodMk measurable_const)
  refine ⟨hi.congr he, ?_⟩
  rw [← integral_congr_ae he]
  refine hos.of_le_ae (continuous_abs.measurable.comp (hm.sub_const _)) ?_
  filter_upwards [he] with a ha
  simp only [ha, le_refl]

/-- The commutator of the corrected field of slope `ξ` is `∫ Φ_{z,r} (a - A)∇w` for an element
`w` of `A₁` whose gradient is that corrected field. -/
theorem fluxAverage_sub_mulVec_eq_ucl {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) (hΛ : 1 ≤ Λ) {a : CoefficientField d Λ} (A : Mat d) (z : Vec d)
    {r : ℝ} (hr : 0 < r) (ξ : Vec d) (w : HarmonicA1 a)
    (hw : w.grad =ᵐ[volume] correctedField S a ξ) :
    fluxAverage S a z r ξ - A.mulVec (gradientAverage S a z r ξ) =
      ∫ x, heatKernel z r x • ((a x - A).mulVec (w.grad x)) := by
  have h0 := heatKernel_nonneg z r
  have hΦ := integrable_heatKernel z hr
  have hm := w.aemeasurable_grad
  have hG2 := w.integrable_heatKernel_mul_euclideanSq_grad hΛ z hr
  have h1 : Integrable (fun x => heatKernel z r x • w.grad x) :=
    integrable_mask_smul h0 hΦ hm hG2
  have h2 : Integrable (fun x => heatKernel z r x • (a x).mulVec (w.grad x)) :=
    integrable_mask_smul h0 hΦ (aemeasurable_mulVec a hm)
      (integrable_mask_mul_euclideanSq_mulVec a h0 hΦ hm hG2)
  set L : Vec d →L[ℝ] Vec d := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A) with hL
  have hLx : ∀ v, L v = A.mulVec v := fun v => rfl
  have h3 : Integrable (fun x => A.mulVec (heatKernel z r x • w.grad x)) := L.integrable_comp h1
  have hF : fluxAverage S a z r ξ = ∫ x, heatKernel z r x • (a x).mulVec (w.grad x) :=
    integral_congr_ae (hw.mono fun x hx => by simp only [hx])
  have hG : gradientAverage S a z r ξ = ∫ x, heatKernel z r x • w.grad x :=
    integral_congr_ae (hw.mono fun x hx => by simp only [hx])
  have heq : (fun x => heatKernel z r x • ((a x - A).mulVec (w.grad x))) =
      fun x => heatKernel z r x • (a x).mulVec (w.grad x) -
        A.mulVec (heatKernel z r x • w.grad x) := by
    funext x
    rw [Matrix.sub_mulVec, smul_sub, Matrix.mulVec_smul]
  have h4 : (∫ x, A.mulVec (heatKernel z r x • w.grad x)) =
      A.mulVec (∫ x, heatKernel z r x • w.grad x) := by
    simpa only [hLx] using L.integral_comp_comm h1
  rw [heq, integral_sub h2 h3, h4, hF, hG]

/-- `√((Y/r)^d) ≤ Y^{d/2} r^{-α}` for `1 ≤ r ≤ Y` and `α ≤ d/2`. -/
theorem sqrt_div_pow_le_rpow_mul_ucl {Y r α : ℝ} (hr : 1 ≤ r) (hY : 0 ≤ Y)
    (hα : α ≤ (d : ℝ) / 2) :
    Real.sqrt ((Y / r) ^ d) ≤ Y ^ ((d : ℝ) / 2) * r ^ (-α) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hY hr0.le),
    show (d : ℝ) * (1 / 2) = (d : ℝ) / 2 by ring, Real.div_rpow hY hr0.le, div_eq_mul_inv,
    ← Real.rpow_neg hr0.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr (neg_le_neg hα))
    (Real.rpow_nonneg hY _)

/-- **The commutator estimate for the corrected coordinates from Lemma 4.13**, with a constant
chosen before the law: under `Fluc(s, α)` with constant `C_F` for a jointly measurable version of
`J₁`, `0 < s < 2` and `0 < α ≤ d/2`,
`|∫ Φ_{z,r} a (eⱼ + ∇φ_{eⱼ}) - ā ∫ Φ_{z,r} (eⱼ + ∇φ_{eⱼ})| = O_s(C r^{-α})` for `r ≥ 1`.

Filled gap (see the module docstring): Lemma 4.13 (`lemma_4_13`), the scaling bound
(`HarmonicA1.euclideanNorm_integral_sub_mulVec_le`) and (3.86)
(`integral_heatKernel_mul_sq_correctedField_le_l413`) at `σ = s d/2`. -/
theorem exists_uniform_commutatorEstimateAt_of_lemma_4_13 (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {s α CF : ℝ} (hs0 : 0 < s) (hs2 : s < 2) (hα0 : 0 < α) (hα : α ≤ (d : ℝ) / 2)
    (hCF : 0 < CF) :
    ∃ Cc : ℝ, 0 < Cc ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) (J : CoefficientField d Λ → Vec d → ℝ → Vec d → Vec d → ℝ),
      (∀ (r : ℝ) (p q : Vec d),
        Measurable fun w : CoefficientField d Λ × Vec d => J w.1 w.2 r p q) →
      (∀ᵐ a ∂P, ∀ z r p q, J a z r p q = J1Heat a z r p q) →
      FlucEstimateAt P J s α CF → CommutatorEstimateAt P S s α Cc := by
  have hΛ0 : 0 < Λ := by linarith
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hb2 : 0 < (d : ℝ) / 2 := by linarith
  obtain ⟨C, hC, h413⟩ := lemma_4_13 hd hΛ hs0 hs2 hα0 hα hCF
  obtain ⟨K, hK, hKσ⟩ := integral_heatKernel_mul_sq_correctedField_le_l413 hd hΛ
  set σ : ℝ := s * ((d : ℝ) / 2) with hσ
  have hσ0 : 0 < σ := mul_pos hs0 hb2
  have hσd : σ < d := by rw [hσ]; nlinarith
  obtain ⟨Cσ, hCσ, hY⟩ := hKσ σ hσ0 hσd
  have hσs : σ / ((d : ℝ) / 2) = s := by rw [hσ]; field_simp
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  refine ⟨2 * (2 : ℝ) ^ s⁻¹ * (Real.sqrt K * C + 2 * Λ * Real.sqrt K * Cσ ^ ((d : ℝ) / 2)),
    by positivity, fun P hP S J hJm hJ hF z r hr j => ?_⟩
  have := hP.1
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hA := S.homogenizedMatrixBounds hΛ0.le
  -- Lemma 4.13 for a bounded jointly measurable version of `J₁`
  obtain ⟨J', hJ'⟩ :=
    (hasJointHeatVersion_of_lawHypotheses hd hΛ hP S).exists_isBoundedJointVersion (by omega)
  have hF' : FlucEstimateAt P J' s α CF := hF.of_ae_eq_ucl hJ'.measurable_slice (by
    filter_upwards [hJ, hJ'.2.2] with a h1 h2
    exact fun z r p q => (h1 z r p q).trans (h2 z r p q).symm)
  have hH := h413 P hP J' hJ' hF' z r hr
  rw [← S.homogenized_eq_homogenizedMatrix hP hΛ0.le] at hH
  -- the scale of (3.86) at `z`
  obtain ⟨Y, hYos, hY1, hYK⟩ := hY P hP S z
  have hY0 : ∀ a, 0 ≤ Y a := fun a => zero_le_one.trans (hY1 a)
  have hYd := (hYos.rpow hY0 hb2).const_mul
    (by positivity : 0 < 2 * Λ * Real.sqrt K * r ^ (-α))
  rw [hσs] at hYd
  have hsum := (hH.const_mul hsK).add_le_sum (hYd.aeOsBound_of_ae_eq (EventuallyEq.refl _ _))
  have hscale : 2 * (2 : ℝ) ^ s⁻¹ * (Real.sqrt K * (C * r ^ (-α)) +
      2 * Λ * Real.sqrt K * r ^ (-α) * Cσ ^ ((d : ℝ) / 2)) =
      2 * (2 : ℝ) ^ s⁻¹ * (Real.sqrt K * C + 2 * Λ * Real.sqrt K * Cσ ^ ((d : ℝ) / 2)) *
        r ^ (-α) := by ring
  rw [hscale] at hsum
  have hmeas := measurable_commutator S.homogenized
    (measurable_gradientAverage S z r (unitVector j))
    (measurable_fluxAverage_of S (measurable_fluxAverage_uncurry S) z r (unitVector j))
  refine (hsum.of_le_ae hmeas.aemeasurable ?_).osBound_of_measurable hmeas
  have hspan := ae_gradientsOfA1AreCorrected_of_liouville firstOrderLiouville_printed hd hΛ hP S
  filter_upwards [hspan, hYK (unitVector j) (euclideanNorm_unitVector j)] with a hsp hYa
  obtain ⟨w, hw⟩ := hsp.2 (unitVector j)
  have hE : ∀ ρ : ℝ, (∫ y, heatKernel z ρ y * euclideanSq (w.grad y)) =
      ∫ y, heatKernel z ρ y * euclideanNorm (correctedField S a (unitVector j) y) ^ 2 := fun ρ =>
    integral_congr_ae (hw.mono fun y hy => by simp only [hy, euclideanNorm_sq])
  set H := commutatorSup a S.homogenized z r with hHdef
  have hH0 : 0 ≤ H := commutatorSup_nonneg a S.homogenized z r
  have hYd0 : 0 ≤ 2 * Λ * Real.sqrt K * r ^ (-α) * Y a ^ ((d : ℝ) / 2) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (hY0 a) _)
  rw [fluxAverage_sub_mulVec_eq_ucl S hΛ.le S.homogenized z hr0 (unitVector j) w hw]
  refine (w.euclideanNorm_integral_sub_mulVec_le hΛ.le S.symmetric hA z hr0).trans ?_
  rw [← hHdef, hE r]
  by_cases hYr : Y a ≤ r
  · -- `r ≥ Y`: the energy is at most `K`
    have hle : Real.sqrt (∫ y, heatKernel z r y *
        euclideanNorm (correctedField S a (unitVector j) y) ^ 2) ≤ Real.sqrt K :=
      Real.sqrt_le_sqrt (hYa r hYr)
    calc _ ≤ Real.sqrt K * H := mul_le_mul_of_nonneg_right hle hH0
      _ ≤ _ := le_add_of_nonneg_right hYd0
  · -- `r < Y`: the mask at the scale `Y` and the deterministic bound (4.15)
    have hrY : r ≤ Y a := (not_le.mp hYr).le
    have hYpos : 0 < Y a := hr0.trans_le hrY
    have hint := w.integrable_heatKernel_mul_euclideanSq_grad hΛ.le z hr0
    have hintY := w.integrable_heatKernel_mul_euclideanSq_grad hΛ.le z hYpos
    have hmono : (∫ y, heatKernel z r y * euclideanSq (w.grad y)) ≤ (Y a / r) ^ d * K := by
      calc (∫ y, heatKernel z r y * euclideanSq (w.grad y))
          ≤ ∫ y, (Y a / r) ^ d * (heatKernel z (Y a) y * euclideanSq (w.grad y)) :=
            integral_mono hint (hintY.const_mul _) fun y => by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right (heatKernel_le_mul z hr0 hrY y)
                (euclideanSq_nonneg _)
        _ = (Y a / r) ^ d * ∫ y, heatKernel z (Y a) y * euclideanSq (w.grad y) :=
            integral_const_mul _ _
        _ ≤ (Y a / r) ^ d * K := by
            rw [hE (Y a)]
            exact mul_le_mul_of_nonneg_left (hYa (Y a) le_rfl)
              (pow_nonneg (div_nonneg (hY0 a) hr0.le) _)
    have hsq : Real.sqrt (∫ y, heatKernel z r y *
        euclideanNorm (correctedField S a (unitVector j) y) ^ 2) ≤
        Real.sqrt K * (Y a ^ ((d : ℝ) / 2) * r ^ (-α)) := by
      rw [← hE r]
      calc _ ≤ Real.sqrt ((Y a / r) ^ d * K) := Real.sqrt_le_sqrt hmono
        _ = Real.sqrt ((Y a / r) ^ d) * Real.sqrt K := Real.sqrt_mul (by positivity) _
        _ ≤ (Y a ^ ((d : ℝ) / 2) * r ^ (-α)) * Real.sqrt K :=
            mul_le_mul_of_nonneg_right (sqrt_div_pow_le_rpow_mul_ucl hr (hY0 a) hα)
              (Real.sqrt_nonneg _)
        _ = _ := mul_comm _ _
    have hcap : H ≤ 2 * Λ := commutatorSup_le a S.symmetric hA hΛ0.le z hr0
    calc _ ≤ Real.sqrt K * (Y a ^ ((d : ℝ) / 2) * r ^ (-α)) * (2 * Λ) :=
          mul_le_mul hsq hcap hH0
            (mul_nonneg hsK.le (mul_nonneg (Real.rpow_nonneg (hY0 a) _) (by positivity)))
      _ = 2 * Λ * Real.sqrt K * r ^ (-α) * Y a ^ ((d : ℝ) / 2) := by ring
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hsK.le hH0)

/-- **Lemma 4.13 and the linear estimate with constants chosen before the law**: the constants
`C_F` of `Fluc(s, α)` for a jointly measurable version of `J₁`, `C_R, μ` of Proposition 3.21 at
`τ` and `C_k` of the heat identity (H) determine the constants of the commutator estimate (4.34)
and of the linear estimate at `(s, α)`, for every law satisfying the assumptions and every
homogenization data. The commutator estimate is Lemma 4.13
(`exists_uniform_commutatorEstimateAt_of_lemma_4_13`), hence `s < 2`. The constant `C_E` of the
expectations (1) and the expectations hypothesis are kept in the statement and not used. -/
theorem exists_uniform_commutator_linear (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {s α CF τ CR μ CE Ck : ℝ} (hs0 : 0 < s) (hs2 : s < 2) (hα0 : 0 < α)
    (hα : α ≤ (d : ℝ) / 2) (hCF : 0 < CF) (hτ : 0 < τ) (hCR : 0 < CR) (hμ : 0 < μ)
    (_hCE : 0 < CE) (hτs : s ≤ τ / ((d : ℝ) / 2)) :
    ∃ Cc Cl : ℝ, 0 < Cc ∧ 0 < Cl ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) (J : CoefficientField d Λ → Vec d → ℝ → Vec d → Vec d → ℝ),
      (∀ (r : ℝ) (p q : Vec d),
        Measurable fun w : CoefficientField d Λ × Vec d => J w.1 w.2 r p q) →
      (∀ᵐ a ∂P, ∀ z r p q, J a z r p q = J1Heat a z r p q) →
      FlucEstimateAt P J s α CF → GaussianCorrectorRate P S τ CR μ →
      ExpectedAveragesEstimateAt P S α CE → HeatIdentityBound P S Ck →
      CommutatorEstimateAt P S s α Cc ∧ LinearAverageEstimateAt P S s α Cl := by
  have hd1 : 1 ≤ d := by omega
  have hΛ0 : 0 < Λ := by linarith
  have hCN : 0 < gaussianRateEnergyScale τ CR Λ :=
    lt_max_of_lt_left (mul_pos (Real.rpow_pos_of_pos two_pos _) (lt_max_of_lt_left hCR))
  obtain ⟨Cc, hCc, hC⟩ :=
    exists_uniform_commutatorEstimateAt_of_lemma_4_13 hd hΛ hs0 hs2 hα0 hα hCF
  obtain ⟨Cl, hCl, hL⟩ := exists_uniform_linear_of_heat (Ck := Ck) hd1 hΛ0.le hs0 hα0 hCc hCN
    hτs
  refine ⟨Cc, Cl, hCc, hCl, fun P hP S J hJm hJ hF hrate _ hH => ?_⟩
  have := hP.1
  have hA := S.homogenizedMatrixBounds hΛ0.le
  have hN := (gaussianEnergyBound_of_rate_at S (fun ξ => (hA ξ).2) hτ hμ.le hrate).2
  have hint := averagesIntegrable_of_lawHypotheses hd hΛ hP S
  have hc := hC P hP S J hJm hJ hF
  exact ⟨hc, hL P S hc hH (measurable_commutatorNorm_uncurry S)
    (fun z r ξ => measurable_gradientAverage S z r ξ) hN hint⟩

/-- **The commutator and linear estimates at `(s, d/2)` with constants chosen before the law**,
from the Gaussian inputs and Propositions 4.10 and 4.11 with constants chosen before the law:
the bootstrap gives `Fluc(s, d/2)` with one constant for the jointly measurable versions of `J₁`
(`exists_uniform_flucEstimateAt_half_dim`), and Lemma 4.13 and the heat identity give the two
estimates (`exists_uniform_commutator_linear`, at `τ = (s d/2 + d)/2`). -/
theorem exists_uniform_commutator_linear_half_dim (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hG : UniformGaussianInputs d Λ) (h410 : UniformImprovementOfAdditivity d Λ)
    (h411 : UniformLocalizationEstimates d Λ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ Cc Cl : ℝ, 0 < Cc ∧ 0 < Cl ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, CommutatorEstimateAt P S s ((d : ℝ) / 2) Cc ∧
        LinearAverageEstimateAt P S s ((d : ℝ) / 2) Cl := by
  have hbase := hG.uniformBaseFluctuation hd hΛ
  obtain ⟨C, μ, CE, Ck, hCE, hCμ, hG⟩ := hG
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hb2 : 0 < (d : ℝ) / 2 := by linarith
  obtain ⟨CF, hCF, hF⟩ := exists_uniform_flucEstimateAt_half_dim hd hbase h410 h411 hs0 hs2
  set τ : ℝ := (s * ((d : ℝ) / 2) + d) / 2 with hτ
  have hτ1 : s * ((d : ℝ) / 2) ≤ τ := by rw [hτ]; nlinarith
  have hτ2 : τ < d := by rw [hτ]; nlinarith
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτ1
  have hτs : s ≤ τ / ((d : ℝ) / 2) := by rw [le_div_iff₀ hb2]; exact hτ1
  obtain ⟨hCτ, hμτ⟩ := hCμ τ hτ0 hτ2
  obtain ⟨Cc, Cl, hCc, hCl, h⟩ := exists_uniform_commutator_linear (Ck := Ck) hd hΛ
    hs0 hs2 hb2 le_rfl hCF hτ0 hCτ hμτ hCE hτs
  refine ⟨Cc, Cl, hCc, hCl, fun P hP => ?_⟩
  obtain ⟨S, hH, hE, hr⟩ := hG P hP
  obtain ⟨J, hJ⟩ := (hasJointHeatVersion_of_lawHypotheses hd hΛ hP S).exists_isBoundedJointVersion
    (by omega)
  exact ⟨S, h P hP S J hJ.measurable_slice hJ.2.2 (hF P hP J hJ) (hr τ hτ0 hτ2)
    (hE.mono hCE.le (by linarith)) hH⟩

theorem uniformLinearAverageEstimate_of_uniform_inputs
    (h : ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → UniformGaussianInputs d Λ ∧
      UniformImprovementOfAdditivity d Λ ∧ UniformLocalizationEstimates d Λ) :
    UniformLinearAverageEstimate := by
  intro d hd Λ s hΛ hs0 hs2
  obtain ⟨hG, h410, h411⟩ := h d hd Λ hΛ
  obtain ⟨_, Cl, _, hCl, hP⟩ :=
    exists_uniform_commutator_linear_half_dim hd hΛ hG h410 h411 hs0 hs2
  exact ⟨Cl, hCl, fun P hPl => (hP P hPl).imp fun _ hS => hS.2⟩

/-- **(4.126), `QSH.Frozen.negativeSobolevCorrector`**, from the Gaussian inputs and
Propositions 4.10 and 4.11 with constants chosen before the law. -/
theorem negativeSobolevCorrector_of_uniform_inputs
    (h : ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → UniformGaussianInputs d Λ ∧
      UniformImprovementOfAdditivity d Λ ∧ UniformLocalizationEstimates d Λ) :
    QSH.Frozen.negativeSobolevCorrector := by
  refine negativeSobolevCorrector_of_commutator_linear fun d hd Λ hΛ => ?_
  obtain ⟨hG, h410, h411⟩ := h d hd Λ hΛ
  obtain ⟨Cc, Cl, hCc, hCl, hP⟩ :=
    exists_uniform_commutator_linear_half_dim hd hΛ hG h410 h411 one_pos one_lt_two
  exact ⟨Cc, Cl, hCc, hCl, hP⟩

/-- **Theorem 4.1, `QSH.Frozen.averagedCorrectorGradient`**, from the Gaussian inputs and
Propositions 4.10 and 4.11 with constants chosen before the law. -/
theorem averagedCorrectorGradient_of_uniform_inputs
    (h : ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → UniformGaussianInputs d Λ ∧
      UniformImprovementOfAdditivity d Λ ∧ UniformLocalizationEstimates d Λ) :
    QSH.Frozen.averagedCorrectorGradient := by
  refine averagedCorrectorGradient_of_linearAverage_uniform fun d hd Λ hΛ => ?_
  obtain ⟨hG, h410, h411⟩ := h d hd Λ hΛ
  obtain ⟨_, Cl, _, hCl, hP⟩ :=
    exists_uniform_commutator_linear_half_dim hd hΛ hG h410 h411 one_pos one_lt_two
  exact ⟨1, Cl, le_rfl, hCl, fun P hPl => (hP P hPl).imp fun _ hS => hS.2⟩

end QSH
