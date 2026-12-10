import QuantitativeStochasticHomogenization.Ch05.Sec03.CoarsenedCoefficientEstimatesLiouville
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41Gradient
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem46Localization
import QuantitativeStochasticHomogenization.Ch03.Sec03.QuarterExcessStep
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximationProof
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma316Liouville

/-!
# Lemma 5.24 for every `s ∈ (0, 2)`, and `H_r(z) ≤ C`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 5.3, Lemma 5.24, (5.63)–(5.64), at every exponent `s ∈ (0, 2)`, and the deterministic
half of (5.131) in Section 5.5.

* `lemma_5_24`: the proof of the case `s = 1` (`coarsenedCoefficient_aeOsBound`) run with the
  estimate (4.127) of `J₁` at the exponent `max s 1 ∈ [1, 2)` (`J1Heat_sub_homogenizedJ1`), through
  `coarsenedCoefficient_aeOsBound_exponent`: the polarization bounds are deterministic, the sum of
  the five errors is `O_{max s 1}`, and its square `O_{max s 1 / 2}`. For `s < 1` the exponent is
  then lowered to `s` (`AEOsBound.mono_exponent`). The bound `|ā| ≤ 2Λd²` comes from (5.58) with
  `s = 1` (`uniformEnergyEstimate_holds`).
* `coarseFluxDefect_le_const`: for every element `u` of the set defining `H_r(z)`,
  `|∫ Φ a∇u| ≤ Λ`, `|∫ Φ ∇u| ≤ 1`, `|ā| ≤ 2Λd²` and `|b_r(z)| ≤ d²(4Λ + |ā|²)` from
  `0 ≤ J₁(Φ, p, q) ≤ Λ|p|² + |q|²` (4.15).
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## The inputs of the proof -/

/-- Under `LawHypotheses`, for every homogenization datum: `J₁(Φ_{z,r}, p, q)` and the flux defect
are almost surely measurable, and almost surely the gradients of `A₁` form a linear family against
`Φ_{z,r}` ((4.12), from the first-order Liouville theorem). -/
private theorem lemma524_inputs (hd : 2 ≤ d) (hΛ : 1 < Λ) {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) (S : HomogenizationData P) :
    (∀ (z : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d,
      AEMeasurable (fun a => J1Heat a z r p q) P) ∧
    (∀ (z : Vec d) (r : ℝ), 1 ≤ r → ∀ᵐ a ∂P, LinearA1Gradients a (heatKernel z r)) ∧
    (∀ (z : Vec d) (r : ℝ), 1 ≤ r →
      AEMeasurable (fun a => coarseFluxDefect a S.homogenized z r) P) := by
  have := hP.1
  have hJm : ∀ (z : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d,
      AEMeasurable (fun a => J1Heat a z r p q) P := fun z r hr p q =>
    (aestronglyMeasurable_J1Heat (by linarith) P z r (by linarith) p q).aemeasurable
  have hcorr := ae_gradientsOfA1AreCorrected_of_liouville firstOrderLiouville_printed hd hΛ hP S
  have hen := hasGaussianCorrectorEnergy_of_lawHypotheses hd hΛ hP S
  refine ⟨hJm, fun z r hr => ?_, fun z r hr =>
    aemeasurable_coarseFluxDefect S S.homogenized z (by linarith) (hJm z r hr) hcorr hen⟩
  filter_upwards [hcorr, hen] with a h1 h2
  exact linearA1Gradients_of_corrected S h1 h2 z (by linarith)

/-- **The deterministic bound on the flux defect**: if `|A| ≤ δ`, then
`0 ≤ H_r(z) ≤ Λ + δ + d²(4Λ + δ²) + 1`, for every coefficient field. -/
private theorem coarseFluxDefect_bounds {δ : ℝ} (hΛ0 : 0 ≤ Λ) (a : CoefficientField d Λ)
    {A : Mat d} {z : Vec d} {r : ℝ} (hr0 : 0 < r)
    (hA : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ δ) :
    0 ≤ coarseFluxDefect a A z r ∧
      coarseFluxDefect a A z r ≤ Λ + δ + (d : ℝ) ^ 2 * (4 * Λ + δ ^ 2) + 1 := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hA
  -- the entries of `b_r(z)`, by (4.15)
  have hJ : ∀ p q : Vec d, 0 ≤ J1Heat a z r p q ∧
      J1Heat a z r p q ≤ Λ * euclideanSq p + euclideanSq q := fun p q =>
    ⟨J1_nonneg a (heatKernel_nonneg z r) (integrable_heatKernel z hr0)
      (integral_heatKernel z hr0).le p q,
     J1_le a (heatKernel_nonneg z r) (integrable_heatKernel z hr0)
      (integral_heatKernel z hr0).le p q⟩
  have hsq : ∀ (v : Vec d) (c : ℝ), euclideanNorm v ≤ c → euclideanSq v ≤ c ^ 2 :=
    fun v c hv => by
      rw [← BaseExponent.euclideanNorm_sq]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hv 2
  have hb : ∀ j k : Fin d, |coarsenedCoefficient a A z r j k| ≤ 4 * Λ + δ ^ 2 := fun j k => by
    have hq := hsq _ _ (euclideanNorm_mulVec_unitVector_le A hA j)
    have h1 := BaseExponent.euclideanNorm_add_le (unitVector j) (unitVector k)
    have h2 := BaseExponent.euclideanNorm_sub_le (unitVector j) (unitVector k)
    rw [euclideanNorm_unitVector_eq_one, euclideanNorm_unitVector_eq_one] at h1 h2
    have hp1 := mul_le_mul_of_nonneg_left
      (hsq (unitVector j + unitVector k) 2 (by linarith)) hΛ0
    have hp2 := mul_le_mul_of_nonneg_left
      (hsq (unitVector j - unitVector k) 2 (by linarith)) hΛ0
    obtain ⟨j1, j2⟩ := hJ (unitVector j + unitVector k) (A.mulVec (unitVector j))
    obtain ⟨j3, j4⟩ := hJ (unitVector j - unitVector k) (A.mulVec (unitVector j))
    simp only [coarsenedCoefficient]
    rw [abs_le]
    constructor <;> linarith
  have hsize : matrixSize (coarsenedCoefficient a A z r) ≤ (d : ℝ) ^ 2 * (4 * Λ + δ ^ 2) := by
    refine (matrixSize_le_sum_abs _).trans ?_
    calc ∑ j : Fin d, ∑ k : Fin d, |coarsenedCoefficient a A z r j k|
        ≤ ∑ _j : Fin d, ∑ _k : Fin d, (4 * Λ + δ ^ 2) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hb j k
      _ = (d : ℝ) ^ 2 * (4 * Λ + δ ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  -- every element of the set defining `H_r(z)`
  unfold coarseFluxDefect
  constructor
  · refine Real.sSup_nonneg ?_
    rintro _ ⟨w, -, -, rfl⟩
    exact Real.sqrt_nonneg _
  · refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨w, hint, hE, rfl⟩
    have hX := (euclideanNorm_integral_heatKernel_smul_mulVec_le a hΛ0 z hr0
      w.aemeasurable_grad hint).trans (mul_le_mul_of_nonneg_left hE hΛ0)
    have hv := (euclideanNorm_integral_heatKernel_smul_le_sqrt z hr0 w.aemeasurable_grad
      hint).trans hE
    set v := ∫ x, heatKernel z r x • w.grad x with hvdef
    have hAv : euclideanNorm (A.mulVec v) ≤ δ * 1 := by
      rw [← norm_toLp, ← Matrix.toEuclideanCLM_toLp]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_toLp]
      exact mul_le_mul hA hv (Real.sqrt_nonneg _) hδ0
    have hbv : euclideanNorm ((coarsenedCoefficient a A z r).mulVec v) ≤
        (d : ℝ) ^ 2 * (4 * Λ + δ ^ 2) * 1 :=
      (euclideanNorm_mulVec_le _ v).trans
        (mul_le_mul hsize hv (Real.sqrt_nonneg _) (by positivity))
    have h1 := BaseExponent.euclideanNorm_sub_le (∫ x, heatKernel z r x • (a x).mulVec (w.grad x))
      (A.mulVec v + (coarsenedCoefficient a A z r).mulVec v)
    have h2 := BaseExponent.euclideanNorm_add_le (A.mulVec v)
      ((coarsenedCoefficient a A z r).mulVec v)
    rw [Matrix.add_mulVec]
    linarith

/-! ## Lemma 5.24 for every `s ∈ (0, 2)` -/

/-- **Lemma 5.24, (5.63)-(5.64), every `s ∈ (0, 2)`**: there is `C(s, d, Λ)` such that, for every
law, every homogenization datum `S`, `z ∈ ℝ^d` and `r ≥ 1`, `|b_r(z)| ≤ O_s(C r^{-d/2})` (5.63) and
the flux defect over `A₁` normalized in `L²(Φ_{z,r})` is `O_{s/2}(C r^{-d})` (5.64).

Proof sketch: `coarsenedCoefficient_aeOsBound` with `EnergyEstimate` at exponent `s` in place of
`1`, i.e. (4.127) at `s < 2` (`J1Heat_sub_homogenizedJ1`) for the five loads of the polarization,
the deterministic polarization bounds (`polarization_bounds`, `|b| ≤ t⁻² Y`, defect `≤ K Y²`), the
sum `Y ≤ O_s(5d²C₀ r^{-d/2})`, and `Y² ≤ O_{s/2}(·)`; no Lemma 4.25. The measurability inputs are
those of `coarsenedCoefficientEstimates_holds`. -/
theorem lemma_5_24 (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ (z : Vec d) (r : ℝ), 1 ≤ r →
        AEOsBound P (fun a => matrixSize (coarsenedCoefficient a S.homogenized z r)) s
            (C * r ^ (-(d : ℝ) / 2)) ∧
          AEOsBound P (fun a => coarseFluxDefect a S.homogenized z r) (s / 2)
            (C * r ^ (-(d : ℝ))) := by
  obtain ⟨C₀, -, h558⟩ := uniformEnergyEstimate_holds d hd Λ hΛ
  have hu0 : (0 : ℝ) < max s 1 := lt_max_of_lt_right one_pos
  obtain ⟨C₁, hC₁, hE⟩ := J1Heat_sub_homogenizedJ1 hd hΛ hu0 (max_lt hs2 one_lt_two)
  have hκ : 0 < 2 * Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hc₁ : 0 < (2 * Real.exp 1 - 1) ^ s⁻¹ := Real.rpow_pos_of_pos hκ _
  have hc₂ : 0 < (2 * Real.exp 1 - 1) ^ (s / 2)⁻¹ := Real.rpow_pos_of_pos hκ _
  have hK := lemma524Constant_pos (by omega : 0 < d) (by linarith : (0 : ℝ) ≤ Λ) hC₁
  refine ⟨((2 * Real.exp 1 - 1) ^ s⁻¹ + (2 * Real.exp 1 - 1) ^ (s / 2)⁻¹) *
    lemma524Constant d Λ C₁, by positivity, fun P hP S z r hr => ?_⟩
  have := hP.1
  have hr0 : 0 < r := by linarith
  obtain ⟨hJm, hdim, hDm⟩ := lemma524_inputs hd hΛ hP S
  obtain ⟨h1, h2⟩ := coarsenedCoefficient_aeOsBound_exponent hd hΛ S.symmetric (h558 P hP S)
    (le_max_right s 1) hC₁ (hE P hP S) hJm hdim hDm z r hr
  have hρ1 : 0 ≤ lemma524Constant d Λ C₁ * r ^ (-(d : ℝ) / 2) :=
    mul_nonneg hK.le (Real.rpow_nonneg hr0.le _)
  have hρ2 : 0 ≤ lemma524Constant d Λ C₁ * r ^ (-(d : ℝ)) :=
    mul_nonneg hK.le (Real.rpow_nonneg hr0.le _)
  constructor
  · refine (h1.mono_exponent hs0 (le_max_left s 1)).mono_scale ?_
    calc (2 * Real.exp 1 - 1) ^ s⁻¹ * (lemma524Constant d Λ C₁ * r ^ (-(d : ℝ) / 2))
        ≤ ((2 * Real.exp 1 - 1) ^ s⁻¹ + (2 * Real.exp 1 - 1) ^ (s / 2)⁻¹) *
          (lemma524Constant d Λ C₁ * r ^ (-(d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc₂.le) hρ1
      _ = _ := by ring
  · refine (h2.mono_exponent (by linarith) (by linarith [le_max_left s 1])).mono_scale ?_
    calc (2 * Real.exp 1 - 1) ^ (s / 2)⁻¹ * (lemma524Constant d Λ C₁ * r ^ (-(d : ℝ)))
        ≤ ((2 * Real.exp 1 - 1) ^ s⁻¹ + (2 * Real.exp 1 - 1) ^ (s / 2)⁻¹) *
          (lemma524Constant d Λ C₁ * r ^ (-(d : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc₁.le) hρ2
      _ = _ := by ring

/-! ## The deterministic half of (5.131) -/

/-- **(5.131), deterministic half**: `H_r(z) ≤ C(d, Λ)` for every coefficient field ("by the
definition of `A₁(Φ_{z,r})`"): `|∫ Φ a∇u| ≤ Λ`, `|∫ Φ ∇u| ≤ 1`, `|ā| ≤ 2Λd²`
(`norm_toEuclideanCLM_le_of_energyEstimate`) and `|b_r(z)| ≤ C` from (4.15) (`J1_le`). -/
theorem coarseFluxDefect_le_const (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ (a : CoefficientField d Λ) (z : Vec d) (r : ℝ), 1 ≤ r →
        0 ≤ coarseFluxDefect a S.homogenized z r ∧ coarseFluxDefect a S.homogenized z r ≤ C := by
  obtain ⟨C₀, -, h558⟩ := uniformEnergyEstimate_holds d hd Λ hΛ
  have hΛ0 : 0 ≤ Λ := by linarith
  refine ⟨Λ + 2 * Λ * (d : ℝ) ^ 2 + (d : ℝ) ^ 2 * (4 * Λ + (2 * Λ * (d : ℝ) ^ 2) ^ 2) + 1,
    by positivity, fun P hP S a z r hr => ?_⟩
  have := hP.1
  have hA := norm_toEuclideanCLM_le_of_energyEstimate (by omega) hΛ0 S.symmetric (h558 P hP S)
  exact coarseFluxDefect_bounds hΛ0 a (by linarith) hA

end QSH
