import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma316Printed
import QuantitativeStochasticHomogenization.Ch03.Sec03.CorrectedAffine
import QuantitativeStochasticHomogenization.Ch03.Sec03.FirstOrderLiouville
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38Base
import QuantitativeStochasticHomogenization.Ch03.Sec03.ScalarRmsCalculus
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximationProof
import QuantitativeStochasticHomogenization.Ch03.Sec04.UncenteredSublinearity
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakCongruence
import QuantitativeStochasticHomogenization.AppB.ExtensionH2C11
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Energy
import QuantitativeStochasticHomogenization.Ch05.Sec03.CoarsenedCoefficientEstimatesLiouville

/-!
# Lemma 3.16 by the printed route: the gradients of `A₁`

Armstrong–Kuusi–Mourrat, the proof of Lemma 3.16 (AKM 6944-6951): by (i)_1 of Theorem 3.8 every
`u ∈ A₁` is `ℓ_ξ + φ_ξ` with `φ_ξ` sublinear, and the corrector of slope `ξ` is "uniquely
determined (up to additive constants) by membership in `A₁` and the sublinearity"; identifying
`ξ` with `ξ + ∇φ_ξ` gives `∇A₁ = {ξ + ∇φ_ξ}`.

`firstOrderLiouville_printed` proves `firstOrderLiouvilleStatement` (Theorem 3.8 for `k = 1`, in
the form of the corrected affine functions of any homogenization data `S`) this way:
* S1 (`ae_exists_isSlopeCorrected`): `w.potential = ℓ_ξ + (sublinear)` for some `ξ`;
* the corrected affine function `ξ·x + ∑ᵢ ξᵢ φ_{eᵢ}` of `S` is an element of `A₁`
  (`ae_exists_harmonicA1_correctedAffine`) whose difference to `ℓ_ξ` is sublinear: each `φ_{eᵢ}` is
  (`Corrector.sublinear`, with the mean, and `sublinear_uncentered_of_centered`), and so is their
  combination (`scalarRms_finset_sum_le`) (`isSlopeCorrected_correctedAffine`);
* uniqueness up to constants (`IsSlopeCorrected.ae_eq_add_const`, with (i)_0 of Theorem 3.8),
  then uniqueness of weak gradients.

No result of the high-contrast theory is used. `ae_gradientsOfA1AreCorrected_printed` is the second
half of Lemma 3.16 in the library (`ae_gradientsOfA1AreCorrected_of_liouville`) with this proof.
The earlier `firstOrderLiouville` (HarmonicApproximationProof) stays for its other users until the
module graph allows the replacement.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- The corrected affine function of slope `p` corrects the slope `p`: its difference to `ℓ_p` is
`∑ᵢ pᵢ φ_{eᵢ}`, sublinear when every `φ_{eᵢ}` is. -/
theorem isSlopeCorrected_correctedAffine {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) {a : CoefficientField d Λ} (p : Vec d) (w : HarmonicA1 a)
    (hwp : w.potential = correctedAffine S a p)
    (hloc : ∀ i R, 0 < R →
      MemLp ((S.corrector (unitVector i)).potential a) 2 (volume.restrict (ball 0 R)))
    (hsub : ∀ i, Tendsto (fun r : ℝ => r⁻¹ *
      scalarRms volume (ball 0 r) ((S.corrector (unitVector i)).potential a)) atTop (𝓝 0)) :
    IsSlopeCorrected a p w.potential := by
  refine ⟨w.potential_mem_solutionGrowthSpace, ?_⟩
  have hup : Tendsto (fun r : ℝ => ∑ i, |p i| *
      (r⁻¹ * scalarRms volume (ball 0 r) ((S.corrector (unitVector i)).potential a)))
      atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ => (hsub i).const_mul |p i|
    rwa [show (∑ i : Fin d, |p i| * (0 : ℝ)) = 0 by simp] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with r hr
    exact mul_nonneg (inv_nonneg.mpr hr) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with r hr
    have e : (fun x => w.potential x - dot p x) =
        fun x => ∑ i, p i * (S.corrector (unitVector i)).potential a x := by
      funext x
      rw [hwp]
      simp only [correctedAffine]
      ring
    rw [e]
    calc r⁻¹ * scalarRms volume (ball 0 r)
          (fun x => ∑ i, p i * (S.corrector (unitVector i)).potential a x)
        ≤ r⁻¹ * ∑ i, |p i| *
            scalarRms volume (ball 0 r) ((S.corrector (unitVector i)).potential a) :=
          mul_le_mul_of_nonneg_left
            (scalarRms_finset_sum_le Finset.univ (fun i => hloc i r hr) p) (inv_nonneg.mpr hr.le)
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring

/-- **Theorem 3.8 for `k = 1`, by the printed argument of Lemma 3.16** (AKM 6944-6951): for every
homogenization data `S`, almost surely every `w ∈ A₁` is `c + ξ·x + ∑ᵢ ξᵢ φ_{eᵢ}`, with gradient
`ξ + ∑ᵢ ξᵢ ∇φ_{eᵢ}`. -/
theorem firstOrderLiouville_printed : firstOrderLiouvilleStatement := by
  intro d hd Λ hΛ P hP S
  have hs : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  obtain ⟨C, -, h0⟩ := theorem_3_8_zero hd hΛ one_pos hs
  obtain ⟨X, -, -, hX⟩ := h0 P hP
  have hcorr : ∀ᵐ a ∂P, ∀ i : Fin d,
      (∀ R : ℝ, 0 < R →
        MemLp ((S.corrector (unitVector i)).potential a) 2 (volume.restrict (ball 0 R))) ∧
      Tendsto (fun R : ℝ => R⁻¹ * Real.sqrt (⨍ x in ball 0 R,
        ((S.corrector (unitVector i)).potential a x -
          ⨍ y in ball 0 R, (S.corrector (unitVector i)).potential a y ∂volume) ^ 2 ∂volume))
        atTop (𝓝 0) := by
    rw [ae_all_iff]
    intro i
    filter_upwards [(S.corrector (unitVector i)).locally_square_integrable,
      (S.corrector (unitVector i)).sublinear] with a h1 h2
    exact ⟨fun R hR => (h1 R hR).1, h2⟩
  filter_upwards [hX, ae_exists_isSlopeCorrected hd hΛ P hP,
    ae_exists_harmonicA1_correctedAffine S, hcorr] with a ha hS1 hA1 hc w
  obtain ⟨ξ, hξ⟩ := hS1 w.potential w.potential_mem_solutionGrowthSpace
  obtain ⟨v, hvp, hvg⟩ := hA1 ξ
  have hv : IsSlopeCorrected a ξ v.potential :=
    isSlopeCorrected_correctedAffine S ξ v hvp (fun i => (hc i).1)
      (fun i => sublinear_uncentered_of_centered _ (hc i).1 (hc i).2)
  obtain ⟨c, hcw⟩ := hξ.ae_eq_add_const ha.1 hv
  refine ⟨c, ξ, ?_, ?_⟩
  · filter_upwards [hcw] with x hx
    rw [hx, hvp]
    ring
  · have h1 : HasWeakGradient Set.univ w.potential v.grad := by
      refine hasWeakGradient_congr_ae isOpen_univ (v.weak_gradient.sub_const (-c)) ?_
        (ae_eq_refl _)
      rw [Measure.restrict_univ]
      filter_upwards [hcw] with x hx
      show v.potential x - -c = w.potential x
      rw [hx]
      ring
    filter_upwards [HasWeakGradient.ae_eq isOpen_univ w.weak_gradient h1] with x hx
    rw [hx (mem_univ x), hvg]

/-- **Lemma 3.16, the gradients of `A₁`**: for every homogenization data, almost surely the
gradients of `A₁` are the corrected fields `ξ + ∇φ_ξ`, with the printed proof
(`firstOrderLiouville_printed`). -/
theorem ae_gradientsOfA1AreCorrected_printed (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) (S : HomogenizationData P) :
    ∀ᵐ a ∂P, GradientsOfA1AreCorrected S a :=
  ae_gradientsOfA1AreCorrected_of_liouville firstOrderLiouville_printed hd hΛ hP S

end QSH
