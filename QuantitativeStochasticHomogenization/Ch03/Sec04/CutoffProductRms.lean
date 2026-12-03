import QuantitativeStochasticHomogenization.Ch01.Sec05.Theorem117
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp
import QuantitativeStochasticHomogenization.Ch03.Sec03.ScalarRmsCalculus

/-!
# RMS estimates for cutoff products

Bounded multipliers preserve restricted square integrability and give the usual
product-gradient estimate for normalized `L²` norms.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ} {U : Set (Vec d)}

private theorem scalarRms_le_of_abs_le {f g : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U))
    (h : ∀ᵐ x ∂volume.restrict U, |f x| ≤ |g x|) :
    scalarRms volume U f ≤ scalarRms volume U g := by
  unfold scalarRms
  apply Real.sqrt_le_sqrt
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr measureReal_nonneg)
  apply integral_mono_ae hf.integrable_sq hg.integrable_sq
  filter_upwards [h] with x hx
  nlinarith [abs_nonneg (f x), abs_nonneg (g x), sq_abs (f x), sq_abs (g x)]

private theorem vectorRms_eq_scalarRms_norm (G : Vec d → Vec d) :
    vectorRms volume U G = scalarRms volume U (fun x => euclideanNorm (G x)) := by
  unfold vectorRms scalarRms
  simp only [BaseExponent.euclideanNorm_sq]

/-- A bounded measurable scalar multiplier preserves restricted square integrability. -/
theorem memLp_mul_of_ae_abs_le {a f : Vec d → ℝ} {C : ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict U))
    (hf : MemLp f 2 (volume.restrict U)) (hC : 0 ≤ C)
    (haC : ∀ᵐ x ∂volume.restrict U, |a x| ≤ C) :
    MemLp (fun x => a x * f x) 2 (volume.restrict U) := by
  apply (hf.const_mul C).mono ((ha.mul hf.aestronglyMeasurable))
  filter_upwards [haC] with x hx
  simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

/-- A bounded scalar multiplier acts boundedly on the normalized scalar `L²` norm. -/
theorem scalarRms_mul_le {a f : Vec d → ℝ} {C : ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict U))
    (hf : MemLp f 2 (volume.restrict U)) (hC : 0 ≤ C)
    (haC : ∀ᵐ x ∂volume.restrict U, |a x| ≤ C) :
    scalarRms volume U (fun x => a x * f x) ≤ C * scalarRms volume U f := by
  have h := scalarRms_le_of_abs_le (memLp_mul_of_ae_abs_le ha hf hC haC) (hf.const_mul C)
    (haC.mono fun x hx => by
      simp only [abs_mul, abs_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _))
  rw [scalarRms_const_mul, abs_of_nonneg hC] at h
  exact h

/-- The two terms in a cutoff product gradient belong to restricted `L²`. -/
theorem memLp_cutoff_product_terms {a v : Vec d → ℝ} {G H : Vec d → Vec d} {K : ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict U))
    (hH : AEStronglyMeasurable H (volume.restrict U))
    (hv : MemLp v 2 (volume.restrict U)) (hG : MemLp G 2 (volume.restrict U))
    (hK : 0 ≤ K) (ha1 : ∀ᵐ x ∂volume.restrict U, |a x| ≤ 1)
    (hHK : ∀ᵐ x ∂volume.restrict U, euclideanNorm (H x) ≤ K) :
    MemLp (fun x => a x • G x) 2 (volume.restrict U) ∧
      MemLp (fun x => v x • H x) 2 (volume.restrict U) := by
  constructor
  · apply memLp_pi_iff.mpr
    intro i
    exact memLp_mul_of_ae_abs_le ha (hG.eval i) (by norm_num) ha1
  · apply memLp_pi_iff.mpr
    intro i
    have hm : AEStronglyMeasurable (fun x => H x i) (volume.restrict U) :=
      (continuous_apply i).comp_aestronglyMeasurable hH
    have hb : ∀ᵐ x ∂volume.restrict U, |H x i| ≤ K :=
      hHK.mono fun x hx => (abs_coord_le_euclideanNorm (H x) i).trans hx
    have h := memLp_mul_of_ae_abs_le hm hv hK hb
    simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using h

/-- The normalized `L²` norm of the product-gradient expression. -/
theorem vectorRms_cutoff_product_le {a v : Vec d → ℝ} {G H : Vec d → Vec d} {K : ℝ}
    (hU0 : volume U ≠ 0) (hUt : volume U ≠ ⊤)
    (ha : AEStronglyMeasurable a (volume.restrict U))
    (hH : AEStronglyMeasurable H (volume.restrict U))
    (hv : MemLp v 2 (volume.restrict U)) (hG : MemLp G 2 (volume.restrict U))
    (hK : 0 ≤ K) (ha1 : ∀ᵐ x ∂volume.restrict U, |a x| ≤ 1)
    (hHK : ∀ᵐ x ∂volume.restrict U, euclideanNorm (H x) ≤ K) :
    vectorRms volume U (fun x => a x • G x + v x • H x) ≤
      vectorRms volume U G + K * scalarRms volume U v := by
  obtain ⟨h1, h2⟩ := memLp_cutoff_product_terms ha hH hv hG hK ha1 hHK
  have ht := TwoScale.vectorRms_le_sub_add hU0 hUt (fun i => (h1.add h2).eval i) (fun i => h2.eval i)
  have htri : vectorRms volume U (fun x => a x • G x + v x • H x) ≤
      vectorRms volume U (fun x => a x • G x) + vectorRms volume U (fun x => v x • H x) := by
    have hadd : (fun x => a x • G x + v x • H x) =
        (fun x => a x • G x) + (fun x => v x • H x) := by
      ext x
      rfl
    rw [hadd]
    simpa only [Pi.add_apply, add_sub_cancel_right] using ht
  have hgNorm := memLp_euclideanNorm_of_coord (fun i => hG.eval i)
  have h1Norm := memLp_euclideanNorm_of_coord (fun i => h1.eval i)
  have h2Norm := memLp_euclideanNorm_of_coord (fun i => h2.eval i)
  have hfirst : vectorRms volume U (fun x => a x • G x) ≤ vectorRms volume U G := by
    rw [vectorRms_eq_scalarRms_norm, vectorRms_eq_scalarRms_norm]
    apply scalarRms_le_of_abs_le h1Norm hgNorm
    filter_upwards [ha1] with x hx
    have hn : 0 ≤ euclideanNorm (G x) := Real.sqrt_nonneg _
    rw [euclideanNorm_smul_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hn),
      abs_of_nonneg hn]
    exact mul_le_of_le_one_left hn hx
  have hsecond : vectorRms volume U (fun x => v x • H x) ≤ K * scalarRms volume U v := by
    rw [vectorRms_eq_scalarRms_norm]
    have hb : ∀ᵐ x ∂volume.restrict U, |euclideanNorm (v x • H x)| ≤ |K * v x| := by
      filter_upwards [hHK] with x hx
      have hn : 0 ≤ euclideanNorm (H x) := Real.sqrt_nonneg _
      rw [euclideanNorm_smul_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hn),
        abs_mul, abs_of_nonneg hK]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hx (abs_nonneg (v x))
    have h := scalarRms_le_of_abs_le h2Norm (hv.const_mul K) hb
    rw [scalarRms_const_mul, abs_of_nonneg hK] at h
    exact h
  exact htri.trans (add_le_add hfirst hsecond)

/-- A continuously differentiable cutoff satisfies the product-gradient bound. -/
theorem vectorRms_cutoff_gradient_le {χ v : Vec d → ℝ} {G : Vec d → Vec d} {K : ℝ}
    (hUm : MeasurableSet U) (hU0 : volume U ≠ 0) (hUt : volume U ≠ ⊤)
    (hχ : ContDiff ℝ 1 χ) (hv : MemLp v 2 (volume.restrict U))
    (hG : MemLp G 2 (volume.restrict U)) (hK : 0 ≤ K)
    (hχ1 : ∀ x ∈ U, |χ x| ≤ 1)
    (hχK : ∀ x ∈ U, euclideanNorm (gradient χ x) ≤ K) :
    vectorRms volume U (fun x => χ x • G x + v x • gradient χ x) ≤
      vectorRms volume U G + K * scalarRms volume U v := by
  have hc : Continuous (gradient χ) :=
    continuous_pi fun i => continuous_coordinateDerivative hχ i
  exact vectorRms_cutoff_product_le hU0 hUt hχ.continuous.aestronglyMeasurable
    hc.aestronglyMeasurable hv hG hK (ae_restrict_of_forall_mem hUm hχ1)
    (ae_restrict_of_forall_mem hUm hχK)

/-- The cutoff product is bounded in the normalized `H¹` norm. -/
theorem h1Norm_cutoff_le {χ v : Vec d → ℝ} {G : Vec d → Vec d} {K : ℝ}
    (hUm : MeasurableSet U) (hU0 : volume U ≠ 0) (hUt : volume U ≠ ⊤)
    (hχ : ContDiff ℝ 1 χ) (hv : MemLp v 2 (volume.restrict U))
    (hG : MemLp G 2 (volume.restrict U)) (hK : 0 ≤ K)
    (hχ1 : ∀ x ∈ U, |χ x| ≤ 1)
    (hχK : ∀ x ∈ U, euclideanNorm (gradient χ x) ≤ K) :
    h1Norm U (fun x => χ x * v x) (fun x => χ x • G x + v x • gradient χ x) ≤
      vectorRms volume U G + ((volume.real U) ^ ((-1 : ℝ) / d) + K) *
        scalarRms volume U v := by
  have hs := scalarRms_mul_le hχ.continuous.aestronglyMeasurable hv (show (0 : ℝ) ≤ 1 by norm_num)
    (ae_restrict_of_forall_mem hUm hχ1)
  simp only [one_mul] at hs
  have hg := vectorRms_cutoff_gradient_le hUm hU0 hUt hχ hv hG hK hχ1 hχK
  have hc : 0 ≤ (volume.real U) ^ ((-1 : ℝ) / d) := Real.rpow_nonneg measureReal_nonneg _
  change (volume.real U) ^ ((-1 : ℝ) / d) *
      scalarRms volume U (fun x => χ x * v x) +
      vectorRms volume U (fun x => χ x • G x + v x • gradient χ x) ≤ _
  calc
    _ ≤ (volume.real U) ^ ((-1 : ℝ) / d) * scalarRms volume U v +
        (vectorRms volume U G + K * scalarRms volume U v) :=
      add_le_add (mul_le_mul_of_nonneg_left hs hc) hg
    _ = _ := by ring

/-- The normalized `H¹` estimate on a ball of positive radius. -/
theorem h1Norm_cutoff_ball_le {r K : ℝ} {χ v : Vec d → ℝ} {G : Vec d → Vec d}
    (hr : 0 < r) (hχ : ContDiff ℝ 1 χ)
    (hv : MemLp v 2 (volume.restrict (ball 0 r)))
    (hG : MemLp G 2 (volume.restrict (ball 0 r))) (hK : 0 ≤ K)
    (hχ1 : ∀ x ∈ ball (0 : Vec d) r, |χ x| ≤ 1)
    (hχK : ∀ x ∈ ball (0 : Vec d) r, euclideanNorm (gradient χ x) ≤ K) :
    h1Norm (ball 0 r) (fun x => χ x * v x)
        (fun x => χ x • G x + v x • gradient χ x) ≤
      vectorRms volume (ball 0 r) G +
        ((volume.real (ball (0 : Vec d) r)) ^ ((-1 : ℝ) / d) + K) * scalarRms volume (ball 0 r) v :=
  h1Norm_cutoff_le (measurableSet_ball_zero r) (volume_ball_zero_pos hr).ne'
    (volume_ball_zero_lt_top r).ne hχ hv hG hK hχ1 hχK

end QSH
