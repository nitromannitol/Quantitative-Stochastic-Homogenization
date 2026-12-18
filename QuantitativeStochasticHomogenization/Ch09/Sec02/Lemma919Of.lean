import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Short
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Step2
import QuantitativeStochasticHomogenization.Ch09.Sec02.GreenConvolutionOf
import QuantitativeStochasticHomogenization.Ch09.Sec02.GreenConvolutionNoScaleOf
import QuantitativeStochasticHomogenization.AppE.PropositionE1Holds

/-!
# Lemma 9.19: the assembly

Armstrong–Kuusi–Mourrat, Lemma 9.19, pp. 381–388: (9.82) from (9.84)-(9.85), Step 1 ((9.86), pp. 382–387), Step 2 ((9.102), pp. 387–388) and
Step 3: "Combining (9.85), (9.86) and (9.102) yields (9.82)" (p. 388), for `s ≥ 2`; for
`s ∈ [1, 2)` by erratum L919-tau (`lemma_9_19_short`).

* `lemma_9_19_of`: `lemma_9_19_statement` from the named inputs Lemma 9.14 (`lemma_9_14_statement`),
  `duhamelTwoScale_statement`, `greenConvolution_8_19`,
  `greenConvolution_8_19_noScale`, (4.147) for `d = 2` (`h427`) and Proposition E.1.
* `lemma_9_19_of_inputs`: the same with `greenConvolution_8_19`, `greenConvolution_8_19_noScale` and Proposition E.1 discharged
  (`greenConvolution_8_19_of`, `greenConvolution_8_19_noScale_of`, `propositionE1_holds`); open
  inputs: Lemma 9.14, `duhamelTwoScale_statement` and (4.147) for `d = 2`.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

namespace Lemma919

/-- **Lemma 9.19**, (9.82), pp. 381–388, from the named inputs Lemma 9.14, `duhamelTwoScale_statement`
(the Duhamel formula for the two-scale class), `greenConvolution_8_19` and
`greenConvolution_8_19_noScale` ((8.60) with and without the scale), (4.147) for
`d = 2` and Proposition E.1. Step 3 as printed for `s ≥ 2`: (9.85) (`display_9_85`), (9.86)
(`step1_9_86`) and (9.102) (`display_9_102`), the `O`-bounds added at `max σ 1` and lowered to `σ`,
`log^{1/2}(1 + t) ≤ log^{1/2}(1 + t + s)` and `(t + s)^{−1/2} ≤ t^{−1/2}`; for
`s ∈ [1, 2)`, `lemma_9_19_short`. One constant: the maximum of the two branches. The correctors are
replaced by correctors with continuous, jointly measurable potentials (`exists_continuous_transfer`,
filled gap).

It rests on these departures from the printed proof and filled gaps (DEVIATIONS.md, CORRESPONDENCE.md):
* erratum L919-S2 (Step 2: the near/far split of the first pointwise display, `B̄` filled gap, the
  `x − y` print slip) in `display_9_102`;
* erratum L919-tau (the cut-off `τ` for `s ∈ [1, 2)`) in `lemma_9_19_short`;
* erratum E-9.92-m ((9.92), (9.97)) in Step 1;
* the Filled gaps of Step 1: (9.87) for `K`, the measurability of the integrand and
  Lemma A.4 in time, the weight of `greenConvolution_8_19_noScale` and its time integrals
  (`Lemma919TimeWeights.lean`), (9.99) from Proposition 6.2 (`Lemma919Display99.lean`);
* the Filled gaps of the setup: `∫ a∇K̄ · ∇zP = 0` and the representative transfer. -/
theorem lemma_9_19_of (h914 : lemma_9_14_statement) (hb20 : duhamelTwoScale_statement)
    (hb25 : greenConvolution_8_19) (hb26 : greenConvolution_8_19_noScale)
    (h427 : ∀ Λ : ℝ, 1 < Λ → ∀ s : ℝ, 0 < s → s < 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
        ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
        ∀ (r R : ℝ), 2 ≤ r → 2 * r ≤ R →
          (∀ᵐ a ∂P, Integrable (fun z => heatKernel 0 r z * (S.corrector e).potential a z)
              volume ∧
            Integrable (fun z => heatKernel 0 R z * (S.corrector e).potential a z) volume) ∧
          AEOsBound P (fun a => |(∫ z, heatKernel 0 r z * (S.corrector e).potential a z) -
              ∫ z, heatKernel 0 R z * (S.corrector e).potential a z|)
            s (C * Real.sqrt (Real.log (R / r))))
    (hE1 : ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → propositionE1_statement d Λ) :
    lemma_9_19_statement := by
  intro d hd Λ hΛ σ hσ α hα
  have hE := hE1 d hd Λ hΛ
  set σ₁ := max σ 1 with hσ₁def
  have hσ₁1 : 1 ≤ σ₁ := le_max_right _ _
  have hσ₁ : σ₁ ∈ Ioo (0 : ℝ) 2 := ⟨by linarith, max_lt hσ.2 (by norm_num)⟩
  obtain ⟨C1, hC1⟩ := step1_9_86 h914 hb25 hb26 h427 hd hΛ hE hσ₁ hα
  obtain ⟨C2, hC2⟩ := display_9_102 h914 h427 hd hΛ hE hσ₁ hα
  obtain ⟨C3, hC3⟩ := lemma_9_19_short h914 hb20 h427 hd hΛ hE hσ hα
  obtain ⟨Cm, hCm⟩ := Lemma914.estimate_9_63_of hE hΛ
  set κ := (2 * Real.exp 1 - 1) ^ σ⁻¹ with hκ
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  set CL := κ * (|C1| + |C2|) with hCL
  refine ⟨max C3 CL, fun P G DxG DyG φ hG _ x y t ht s hts => ?_⟩
  have hP := hG.law
  have := hP.1
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < s := by linarith
  -- the common factor of the scales
  set L := dimLog d (1 + t + s) with hLdef
  have hL : 0 < L := by rw [hLdef, add_assoc]; exact dimLog_one_add_pos (by linarith)
  set a₀ := t ^ (-(1 / 2 : ℝ)) with ha₀
  have ha₀0 : 0 ≤ a₀ := Real.rpow_nonneg ht0.le _
  set be := (t + s) ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * (t + s)))
    with hbe
  have hbe0 : 0 ≤ be := mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le
  have hR0 : 0 ≤ L * a₀ * be := mul_nonneg (mul_nonneg hL.le ha₀0) hbe0
  have hfin : ∀ c : ℝ, c ≤ max C3 CL → c * L * a₀ * (t + s) ^ (-(d : ℝ) / 2) *
      Real.exp (-α * euclideanSq (x - y) / (4 * (t + s))) ≤
      max C3 CL * L * a₀ * (t + s) ^ (-(d : ℝ) / 2) *
      Real.exp (-α * euclideanSq (x - y) / (4 * (t + s))) := fun c hc => by
    have e : ∀ c' : ℝ, c' * L * a₀ * (t + s) ^ (-(d : ℝ) / 2) *
        Real.exp (-α * euclideanSq (x - y) / (4 * (t + s))) = c' * (L * a₀ * be) :=
      fun c' => by rw [hbe]; ring
    rw [e, e]
    exact mul_le_mul_of_nonneg_right hc hR0
  by_cases hs2 : 2 ≤ s
  · -- `s ≥ 2`: Step 3 as printed
    obtain ⟨ψ, hψm, hψc, htr⟩ := exists_continuous_transfer hd hΛ hP G DyG φ
    obtain ⟨hsymm, hA⟩ := Estimate970.homogenizedMatrix_symm_bounds hP hΛ
    have h1 := hC1 P G DxG DyG ψ hG hψm hψc x y t ht s hs2
    obtain ⟨X2, hX2ae, hX2os⟩ := hC2 P G DxG DyG ψ hG hψm hψc x y t s ht hs2
    have hm : ∀ a, ∀ τ, 0 < τ → DifferentiableAt ℝ (fun τ' => greenFirstMoment (G a) τ' y) τ :=
      fun a τ hτ => (hCm G DxG DyG hG.family a τ hτ y).1
    have hmb : ∀ a, ∀ r ∈ Icc t (t + s),
        euclideanNorm (deriv (fun τ => greenFirstMoment (G a) τ y) r) ≤ |Cm| := by
      intro a r hr
      have hr1 : 1 ≤ r := by linarith [hr.1]
      have h := (hCm G DxG DyG hG.family a r (by linarith) y).2
      have hn0 : 0 ≤ euclideanNorm (greenFirstMoment (G a) r y) := Real.sqrt_nonneg _
      have hsq : r ^ (1 / 2 : ℝ) ≤ r := by
        calc r ^ (1 / 2 : ℝ) ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
          _ = r := Real.rpow_one r
      have hp : 0 ≤ r ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
      have h1 : r * euclideanNorm (deriv (fun τ => greenFirstMoment (G a) τ y) r) ≤ r * |Cm| := by
        calc r * euclideanNorm (deriv (fun τ => greenFirstMoment (G a) τ y) r)
            ≤ Cm * r ^ (1 / 2 : ℝ) := by linarith
          _ ≤ |Cm| * r ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self _) hp
          _ ≤ |Cm| * r := mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
          _ = r * |Cm| := mul_comm _ _
      exact le_of_mul_le_mul_left h1 (by linarith)
    -- (9.85) with (9.102) pathwise
    have hpath : ∀ᵐ a ∂P, |∫ t' in t..(t + s), ∫ z,
        (deriv (fun τ => twoScaleFirstMoment (homogenizedMatrix P) (G a)
            (fun k => (ψ k).potential a) τ z y) t' * G a (t + s - t') x z +
          dot ((a z).mulVec (twoScaleFirstMomentGrad (homogenizedMatrix P) (G a)
              (fun k => (ψ k).potential a) (fun k => (ψ k).grad a) t' z y))
            (DyG a (t + s - t') x z))| ≤
        (∫ t' in t..(t + s - 1), |∫ z,
          (deriv (fun τ => twoScaleFirstMoment (homogenizedMatrix P) (G a)
              (fun k => (ψ k).potential a) τ z y) t' * G a (t + s - t') x z +
            dot ((a z).mulVec (twoScaleFirstMomentGrad (homogenizedMatrix P) (G a)
                (fun k => (ψ k).potential a) (fun k => (ψ k).grad a) t' z y))
              (DyG a (t + s - t') x z))|) + X2 a := by
      filter_upwards [display_9_85 hb20 hd hΛ hE P G DxG DyG ψ hG hsymm hA, hX2ae,
        ae_all_iff.2 hψc] with a h85 hX hc
      exact (h85 hc y (hm a) t s ht0 hs2 |Cm| (hmb a) x).trans
        (add_le_add le_rfl (hX (hm a)))
    -- (9.86) + (9.102) at `max σ 1`, lowered to `σ`
    have h1' := h1.mono_scale (θ' := |C1| * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ)) *
        (t + s) ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * (t + s)))) (by
      have h0 : 0 ≤ dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2) *
          Real.exp (-α * euclideanSq (x - y) / (4 * (t + s))) :=
        mul_nonneg (mul_nonneg (mul_nonneg (dimLog_one_add_pos ht).le ha₀0)
          (Real.rpow_nonneg (by linarith) _)) (Real.exp_pos _).le
      have e : ∀ c : ℝ, c * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2) *
          Real.exp (-α * euclideanSq (x - y) / (4 * (t + s))) =
          c * (dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * (t + s)))) := fun c => by ring
      rw [e, e]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) h0)
    have h2' := hX2os.mono_scale (θ' := |C2| * dimLog d (1 + (t + s)) *
        (t + s) ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2) *
        Real.exp (-α * euclideanSq (x - y) / (4 * (t + s)))) (by
      have h0 : 0 ≤ dimLog d (1 + (t + s)) * (t + s) ^ (-(1 / 2 : ℝ)) *
          (t + s) ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * (t + s))) :=
        mul_nonneg (mul_nonneg (mul_nonneg (dimLog_one_add_pos (by linarith)).le
          (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg (by linarith) _))
          (Real.exp_pos _).le
      have e : ∀ c : ℝ, c * dimLog d (1 + (t + s)) * (t + s) ^ (-(1 / 2 : ℝ)) *
          (t + s) ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * (t + s))) =
          c * (dimLog d (1 + (t + s)) * (t + s) ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * (t + s)))) := fun c => by ring
      rw [e, e]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) h0)
    have hsum := (h1'.add h2' hσ₁1).mono_exponent hσ.1 (le_max_left σ 1)
    have hmeas := (aemeasurable_integral_9_19 hΛ hE G DxG DyG ψ hG hψm x y ht0 hs0.le).congr
      (htr x y t s ht0 hs0.le).symm
    refine (hsum.of_le_ae hmeas ?_).mono_scale ?_
    · filter_upwards [hpath, htr x y t s ht0 hs0.le] with a h1 h2
      exact (le_of_eq h2).trans h1
    · -- the scale: `log^{1/2}(1 + t) ≤ log^{1/2}(1 + t + s)`, `(t + s)^{−1/2} ≤ t^{−1/2}`
      have hL1 : dimLog d (1 + t) ≤ L := by
        rw [hLdef, add_assoc]
        exact Induction973.dimLog_mono (by linarith) (by linarith)
      have hL2 : dimLog d (1 + (t + s)) = L := by rw [hLdef, add_assoc]
      have hr : (t + s) ^ (-(1 / 2 : ℝ)) ≤ a₀ := by
        rw [ha₀, Real.rpow_neg (by linarith), Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow,
          ← Real.sqrt_eq_rpow]
        exact inv_anti₀ (Real.sqrt_pos.2 ht0) (Real.sqrt_le_sqrt (by linarith))
      refine le_trans ?_ (hfin CL (le_max_right _ _))
      have e1 : |C1| * dimLog d (1 + t) * a₀ * (t + s) ^ (-(d : ℝ) / 2) *
          Real.exp (-α * euclideanSq (x - y) / (4 * (t + s))) =
          |C1| * dimLog d (1 + t) * (a₀ * be) := by rw [hbe]; ring
      have e2 : |C2| * dimLog d (1 + (t + s)) * (t + s) ^ (-(1 / 2 : ℝ)) *
          (t + s) ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * (t + s))) =
          |C2| * L * ((t + s) ^ (-(1 / 2 : ℝ)) * be) := by rw [hbe, hL2]; ring
      have e3 : CL * L * a₀ * (t + s) ^ (-(d : ℝ) / 2) *
          Real.exp (-α * euclideanSq (x - y) / (4 * (t + s))) =
          κ * (|C1| * L * (a₀ * be) + |C2| * L * (a₀ * be)) := by rw [hbe, hCL]; ring
      rw [e1, e2, e3]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hκ0.le
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL1 (abs_nonneg _))
          (mul_nonneg ha₀0 hbe0)
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr hbe0)
          (mul_nonneg (abs_nonneg _) hL.le)
  · -- `s ∈ [1, 2)`: erratum L919-tau
    exact (hC3 P G DxG DyG φ hG x y t ht s hts (lt_of_not_ge hs2)).mono_scale
      (hfin C3 (le_max_left _ _))

/-- **Lemma 9.19** from the open inputs Lemma 9.14, `duhamelTwoScale_statement` and (4.147) for `d = 2`: `lemma_9_19_of`
with `greenConvolution_8_19_of`, `greenConvolution_8_19_noScale_of` and Proposition E.1
(`propositionE1_holds`) supplied. -/
theorem lemma_9_19_of_inputs (h914 : lemma_9_14_statement) (hb20 : duhamelTwoScale_statement)
    (h427 : ∀ Λ : ℝ, 1 < Λ → ∀ s : ℝ, 0 < s → s < 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
        ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
        ∀ (r R : ℝ), 2 ≤ r → 2 * r ≤ R →
          (∀ᵐ a ∂P, Integrable (fun z => heatKernel 0 r z * (S.corrector e).potential a z)
              volume ∧
            Integrable (fun z => heatKernel 0 R z * (S.corrector e).potential a z) volume) ∧
          AEOsBound P (fun a => |(∫ z, heatKernel 0 r z * (S.corrector e).potential a z) -
              ∫ z, heatKernel 0 R z * (S.corrector e).potential a z|)
            s (C * Real.sqrt (Real.log (R / r)))) :
    lemma_9_19_statement :=
  lemma_9_19_of h914 hb20 (greenConvolution_8_19_of fun d _ Λ _ => propositionE1_holds d Λ)
    (greenConvolution_8_19_noScale_of fun d _ Λ _ => propositionE1_holds d Λ) h427
    (fun d _ Λ _ => propositionE1_holds d Λ)

end Lemma919

end QSH
