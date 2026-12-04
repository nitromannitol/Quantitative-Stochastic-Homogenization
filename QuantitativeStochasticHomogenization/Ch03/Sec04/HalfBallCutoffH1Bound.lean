import QuantitativeStochasticHomogenization.Ch03.Sec04.HatCutoffRmsRestriction
import QuantitativeStochasticHomogenization.Ch03.Sec04.CutoffProductRms

/-!
# Zero-extended cutoff bound

A compactly supported cutoff of half-ball Sobolev data extends to a
zero-boundary function on the full ball with a normalized `H¹` bound.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The cutoff product has zero boundary values on the full ball and its normalized
`H¹` norm is controlled by the half-ball RMS norms. -/
theorem h01_zero_extend_half_ball_cutoff_h1Norm_le {r K : ℝ}
    {v : Vec d → ℝ} {G : Vec d → Vec d} {χ : Vec d → ℝ}
    (hr : 0 < r) (hv : H1 (ball 0 (r / 2)) v G)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ ball 0 (r / 2)) (hK : 0 ≤ K)
    (hχ1 : ∀ x ∈ ball (0 : Vec d) (r / 2), |χ x| ≤ 1)
    (hχK : ∀ x ∈ ball (0 : Vec d) (r / 2), euclideanNorm (gradient χ x) ≤ K) :
    H01 (ball 0 r) ((ball 0 (r / 2)).indicator (fun x => χ x * v x))
        ((ball 0 (r / 2)).indicator (fun x => χ x • G x + v x • gradient χ x)) ∧
      h1Norm (ball 0 r) ((ball 0 (r / 2)).indicator (fun x => χ x * v x))
          ((ball 0 (r / 2)).indicator (fun x => χ x • G x + v x • gradient χ x)) ≤
        (vectorRms volume (ball 0 (r / 2)) G +
          ((volume.real (ball (0 : Vec d) r)) ^ ((-1 : ℝ) / d) + K) *
            scalarRms volume (ball 0 (r / 2)) v) / Real.sqrt ((2 : ℝ) ^ d) := by
  refine ⟨h01_zero_extend_half_ball_cutoff hr hv hχ hχc hχU, ?_⟩
  have hχ' : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hUm : MeasurableSet (ball (0 : Vec d) (r / 2)) := measurableSet_ball_zero (r / 2)
  have hχae : ∀ᵐ x ∂volume.restrict (ball (0 : Vec d) (r / 2)), |χ x| ≤ 1 :=
    ae_restrict_of_forall_mem hUm hχ1
  have hu := memLp_mul_of_ae_abs_le hχ'.continuous.aestronglyMeasurable hv.1
    (show (0 : ℝ) ≤ 1 by norm_num) hχae
  have hgrad : Continuous (gradient χ) :=
    continuous_pi fun i => continuous_coordinateDerivative hχ' i
  have hterms := memLp_cutoff_product_terms hχ'.continuous.aestronglyMeasurable
    hgrad.aestronglyMeasurable hv.1 hv.2.1 hK hχae
    (ae_restrict_of_forall_mem hUm hχK)
  have hF : MemLp (fun x => χ x • G x + v x • gradient χ x) 2
      (volume.restrict (ball 0 (r / 2))) := by
    have hadd : (fun x => χ x • G x + v x • gradient χ x) =
        (fun x => χ x • G x) + (fun x => v x • gradient χ x) := by
      ext x
      rfl
    rw [hadd]
    exact hterms.1.add hterms.2
  have hs := scalarRms_mul_le hχ'.continuous.aestronglyMeasurable hv.1
    (show (0 : ℝ) ≤ 1 by norm_num) hχae
  simp only [one_mul] at hs
  have hg := vectorRms_cutoff_gradient_le hUm (volume_ball_zero_pos (by positivity : 0 < r / 2)).ne'
    (volume_ball_zero_lt_top (r / 2)).ne hχ' hv.1 hv.2.1 hK hχ1 hχK
  have hc : 0 ≤ (volume.real (ball (0 : Vec d) r)) ^ ((-1 : ℝ) / d) :=
    Real.rpow_nonneg measureReal_nonneg _
  rw [h1Norm, scalarRms_indicator_half_ball hr hu, vectorRms_indicator_half_ball hr hF]
  calc
    _ = ((volume.real (ball (0 : Vec d) r)) ^ ((-1 : ℝ) / d) *
        scalarRms volume (ball 0 (r / 2)) (fun x => χ x * v x) +
        vectorRms volume (ball 0 (r / 2)) (fun x => χ x • G x + v x • gradient χ x)) /
        Real.sqrt ((2 : ℝ) ^ d) := by
      simp only [Measure.real]
      ring
    _ ≤ ((volume.real (ball (0 : Vec d) r)) ^ ((-1 : ℝ) / d) *
        scalarRms volume (ball 0 (r / 2)) v +
        (vectorRms volume (ball 0 (r / 2)) G + K *
          scalarRms volume (ball 0 (r / 2)) v)) / Real.sqrt ((2 : ℝ) ^ d) :=
      div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hs hc) hg)
        (Real.sqrt_nonneg _)
    _ = _ := by ring

end QSH
