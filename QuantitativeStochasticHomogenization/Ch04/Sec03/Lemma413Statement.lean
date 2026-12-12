import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma413
import QuantitativeStochasticHomogenization.Ch04.Sec03.EstimateWitnesses

/-!
# Lemma 4.13 at every center and scale

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.3, Lemma 4.13, (4.34), for the corrected coordinates `eⱼ + ∇φ_{eⱼ}`.

Lemma 4.13 is `lemma_4_13` (Lemma413Printed.lean, the printed Steps 1-4), and its form for the
corrected coordinates is `exists_uniform_commutatorEstimateAt_of_lemma_4_13`. The lemmas of this
module are steps of the earlier route (DEVIATIONS RW-4.13); its statements of Lemma 4.13, and the
theorems built on them, were retired.

At large scales the bound is `commutator_osBound_large`; below the threshold where the means of
the polarization vectors are close to `ā⁻¹ eᵢ`, the commutator is bounded by the energy
(`commutator_small`).
-/

open MeasureTheory Filter Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

section Conclusion

variable {P : Measure (CoefficientField d Λ)}

/-- Measurability of the norm of a commutator. -/
theorem measurable_commutator {Ω : Type*} [MeasurableSpace Ω] (M : Mat d) {Pv Fv : Ω → Vec d}
    (hP : Measurable Pv) (hF : Measurable Fv) :
    Measurable fun ω => euclideanNorm (Fv ω - M.mulVec (Pv ω)) := by
  have hc : Measurable fun ω => Fv ω - M.mulVec (Pv ω) :=
    hF.sub ((Matrix.mulVecLin M).continuous_of_finiteDimensional.measurable.comp hP)
  simp only [euclideanNorm, euclideanSq, dot]
  exact (Finset.measurable_sum _ fun k _ =>
    ((measurable_pi_apply k).comp hc).mul ((measurable_pi_apply k).comp hc)).sqrt

/-- **The commutator at any scale from the energy**: `|F eⱼ - ā P eⱼ| ≤ 2Λ √C_N (1 + X^{d/2})`,
hence `O_s` of a constant order. -/
theorem commutator_small [IsProbabilityMeasure P] (hd : 1 ≤ d) (S : HomogenizationData P)
    (hΛ : 0 < Λ) (hA : HomogenizedMatrixBounds S.homogenized Λ) {s τ CN : ℝ} (hs0 : 0 < s)
    (hCN : 0 < CN) (y : Vec d) {r : ℝ} (hr : 1 ≤ r) (XN : CoefficientField d Λ → ℝ)
    (hXN1 : ∀ a, 1 ≤ XN a) (hτs : s ≤ τ / ((d : ℝ) / 2)) (hXNos : OsBound P XN τ CN)
    (havg : ∀ᵐ a ∂P, ∀ l : Fin d,
      (Integrable (fun x => heatKernel y r x • correctedField S a (unitVector l) x) ∧
        Integrable (fun x => heatKernel y r x • (a x).mulVec (correctedField S a (unitVector l) x)) ∧
        Integrable (fun x => heatKernel y r x * dot (correctedField S a (unitVector l) x)
          ((a x).mulVec (correctedField S a (unitVector l) x)))) ∧
      (∫ x, heatKernel y r x * dot (correctedField S a (unitVector l) x)
          ((a x).mulVec (correctedField S a (unitVector l) x))) ≤
        CN * (1 + (XN a / r) ^ d) * euclideanSq (unitVector l : Vec d))
    (j : Fin d) (hPm : Measurable fun a => gradientAverage S a y r (unitVector j))
    (hFm : Measurable fun a => fluxAverage S a y r (unitVector j)) :
    OsBound P (fun a => euclideanNorm (fluxAverage S a y r (unitVector j) -
      S.homogenized.mulVec (gradientAverage S a y r (unitVector j)))) s
      (2 * Λ * (Real.sqrt CN * (2 * (2 : ℝ) ^ s⁻¹ * (1 / Real.log 2 ^ s⁻¹ +
        (2 * Real.exp 1 - 1) ^ s⁻¹ * CN ^ ((d : ℝ) / 2))))) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hN := (size_bound hd hs0 hCN XN hXN1 hτs hXNos).const_mul (by positivity : 0 < 2 * Λ)
  refine hN.of_le_ae (measurable_commutator _ hPm hFm) ?_
  filter_upwards [havg] with a ha
  have hX0 : 0 ≤ XN a := zero_le_one.trans (hXN1 a)
  obtain ⟨hP, hF⟩ := averages_le_of_energy S a hΛ.le y hr0 hCN.le hX0 j (ha j).1 (ha j).2
  have hop := euclideanNorm_homogenized_mulVec_le S.symmetric hA hΛ.le
    (gradientAverage S a y r (unitVector j))
  have h3 : (XN a / r) ^ ((d : ℝ) / 2) ≤ XN a ^ ((d : ℝ) / 2) :=
    Real.rpow_le_rpow (div_nonneg hX0 hr0.le) (div_le_self hX0 hr) (by positivity)
  have h5 : Real.sqrt CN * (1 + (XN a / r) ^ ((d : ℝ) / 2)) ≤
      Real.sqrt CN * (1 + XN a ^ ((d : ℝ) / 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
  have h6 := mul_le_mul_of_nonneg_left h5 hΛ.le
  have h4 := mul_le_mul_of_nonneg_left hP hΛ.le
  calc euclideanNorm (fluxAverage S a y r (unitVector j) -
        S.homogenized.mulVec (gradientAverage S a y r (unitVector j)))
      ≤ euclideanNorm (fluxAverage S a y r (unitVector j)) +
          euclideanNorm (S.homogenized.mulVec (gradientAverage S a y r (unitVector j))) :=
        euclideanNorm_sub_le _ _
    _ ≤ Λ * (Real.sqrt CN * (1 + XN a ^ ((d : ℝ) / 2))) +
          Λ * (Real.sqrt CN * (1 + XN a ^ ((d : ℝ) / 2))) :=
        add_le_add (hF.trans h6) (hop.trans (h4.trans h6))
    _ = 2 * Λ * (Real.sqrt CN * (1 + XN a ^ ((d : ℝ) / 2))) := by ring

/-- Markov's inequality for a nonnegative `X ≤ O_τ(θ)`: `P(r ≤ X) ≤ (1 + 2⌈1/τ⌉!) θ / r`. -/
theorem measureReal_le_of_osBound [IsProbabilityMeasure P] {X : CoefficientField d Λ → ℝ}
    {τ θ : ℝ} (h : OsBound P X τ θ) (hX0 : ∀ a, 0 ≤ X a) {r : ℝ} (hr : 0 < r) :
    P.real {a | r ≤ X a} ≤ momentConstant τ * θ * r⁻¹ := by
  obtain ⟨hXi, hXm⟩ := h.integral_le_factorial_mul hX0
  have hmk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hX0) hXi r
  rw [← div_eq_mul_inv, le_div_iff₀ hr, mul_comm]
  exact hmk.trans hXm

end Conclusion

end QSH
