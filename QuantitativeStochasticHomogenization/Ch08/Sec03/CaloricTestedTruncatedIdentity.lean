import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricTruncatedGradientFubini
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricTerminalTruncatedIdentity
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricTestedCommutatorIntegrability

/-!
# Spatially tested truncated caloric identity

The coefficients of the cutoff commutator are integrable on a bounded cylinder.
-/

open MeasureTheory Set Filter
open scoped BigOperators

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem integrableOn_parH1_mul_of_continuous_compact
    {r t₀ τ : ℝ} (w : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc t₀ τ))
    {f : Vec d × ℝ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    IntegrableOn (fun z => w.toFun z * f z) (ball (0 : Vec d) r ×ˢ Ioc t₀ τ) := by
  have hw : IntegrableOn w.toFun (ball (0 : Vec d) r ×ˢ Ioc t₀ τ) := by
    have h := integrableOn_parH1_ball_time_slab (a := t₀) (b := τ) w
    have hsub : Ioc t₀ τ ⊆ Icc t₀ τ := fun _ hs => ⟨hs.1.le, hs.2⟩
    rwa [inter_eq_left.mpr hsub] at h
  obtain ⟨B, hB⟩ := hf.bounded_above_of_compact_support hfc
  exact hw.mul_bdd hf.measurable.aestronglyMeasurable (Eventually.of_forall hB)

/-- The scalar coefficient of the caloric commutator is integrable. -/
theorem integrableOn_parH1_mul_caloricOp {r t₀ τ : ℝ}
    (w : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc t₀ τ))
    (χ : Vec d × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) :
    IntegrableOn (fun z => w.toFun z * caloricOp (1 : PDE.Mat d) χ z)
      (ball (0 : Vec d) r ×ˢ Ioc t₀ τ) := by
  have hgrad (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (fun z => PDE.parSpaceGrad χ z i) :=
    (hχ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hgradc (i : Fin d) : HasCompactSupport (fun z => PDE.parSpaceGrad χ z i) :=
    hχc.fderiv_apply ℝ (PDE.basisVec i, 0)
  have hop : Continuous (caloricOp (1 : PDE.Mat d) χ) := by
    apply Continuous.add
    · exact (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
    · exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        continuous_const.mul (((hgrad i).continuous_fderiv (by simp)).clm_apply continuous_const)
  have hopc : HasCompactSupport (caloricOp (1 : PDE.Mat d) χ) := by
    apply HasCompactSupport.add
    · exact hχc.fderiv_apply ℝ (0, 1)
    · have hsp : HasCompactSupport (∑ i : Fin d, ∑ j : Fin d, fun z =>
          (1 : PDE.Mat d) i j * PDE.parSpaceGrad (fun w => PDE.parSpaceGrad χ w i) z j) := by
        apply HasCompactSupport.finset_sum
        intro i hi
        apply HasCompactSupport.finset_sum
        intro j hj
        exact ((hgradc i).fderiv_apply ℝ (PDE.basisVec j, 0)).mul_left
          (f := fun _ => (1 : PDE.Mat d) i j)
      have heq : (∑ i : Fin d, ∑ j : Fin d, fun z =>
          (1 : PDE.Mat d) i j * PDE.parSpaceGrad (fun w => PDE.parSpaceGrad χ w i) z j) =
          (fun z => ∑ i : Fin d, ∑ j : Fin d, (1 : PDE.Mat d) i j *
            PDE.parSpaceGrad (fun w => PDE.parSpaceGrad χ w i) z j) := by
        funext z
        simp only [Finset.sum_apply]
      rw [heq] at hsp
      exact hsp
  exact integrableOn_parH1_mul_of_continuous_compact w hop hopc

/-- Each gradient coefficient of the caloric commutator is integrable. -/
theorem integrableOn_parH1_mul_parSpaceGrad {r t₀ τ : ℝ}
    (w : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc t₀ τ))
    (χ : Vec d × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) (i : Fin d) :
    IntegrableOn (fun z => w.toFun z * PDE.parSpaceGrad χ z i)
      (ball (0 : Vec d) r ×ˢ Ioc t₀ τ) := by
  apply integrableOn_parH1_mul_of_continuous_compact w
  · exact ((hχ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
  · exact hχc.fderiv_apply ℝ (PDE.basisVec i, 0)

/-- Testing the finite-cutoff identity in the pole variable gives the caloric
commutator with a positive gradient term. -/
theorem integral_tested_constant_caloric_terminal_truncated
    {r t₀ τ ε : ℝ} (w : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc t₀ τ))
    (hw : PDE.IsParabolicWeakSolution (fun _ => (1 : PDE.Mat d))
      (ball (0 : Vec d) r) (Ioc t₀ τ) w)
    (χ : Vec d × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball (0 : Vec d) r ×ˢ Ioi t₀)
    {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) (hε : 0 < ε) :
    Integrable (fun x : Vec d => ψ x * ∫ z in ball (0 : Vec d) r ×ˢ Ioc t₀ τ,
      (χ z * w.toFun z) *
        (backwardKernelTimeWeight τ ε z.2 * backwardHeatKernel x τ z)) ∧
    IntegrableOn (fun z : Vec d × ℝ => backwardKernelTimeCutoff τ ε z.2 * w.toFun z *
      (caloricOp (1 : PDE.Mat d) χ z * heatConv (τ - z.2) ψ z.1 +
        2 * ∑ i : Fin d, PDE.parSpaceGrad χ z i *
          heatConv (τ - z.2) (coordinateDerivative i ψ) z.1))
      (ball (0 : Vec d) r ×ˢ Ioc t₀ τ) ∧
    (∫ x : Vec d, ψ x * ∫ z in ball (0 : Vec d) r ×ˢ Ioc t₀ τ,
      (χ z * w.toFun z) *
        (backwardKernelTimeWeight τ ε z.2 * backwardHeatKernel x τ z)) =
    ∫ z in ball (0 : Vec d) r ×ˢ Ioc t₀ τ,
      backwardKernelTimeCutoff τ ε z.2 * w.toFun z *
        (caloricOp (1 : PDE.Mat d) χ z * heatConv (τ - z.2) ψ z.1 +
          2 * ∑ i : Fin d, PDE.parSpaceGrad χ z i *
            heatConv (τ - z.2) (coordinateDerivative i ψ) z.1) := by
  let μ : Measure (Vec d × ℝ) := volume.restrict (ball (0 : Vec d) r ×ˢ Ioc t₀ τ)
  let F : Vec d × ℝ → ℝ := fun z => w.toFun z * caloricOp (1 : PDE.Mat d) χ z
  let G : Fin d → Vec d × ℝ → ℝ := fun i z => w.toFun z * PDE.parSpaceGrad χ z i
  have hτ : ∀ᵐ z ∂μ, z.2 < τ := ae_lt_terminal_of_cylinder r t₀ τ
  have hF : Integrable F μ := integrableOn_parH1_mul_caloricOp w χ hχ hχc
  have hG (i : Fin d) : Integrable (G i) μ :=
    integrableOn_parH1_mul_parSpaceGrad w χ hχ hχc i
  have hscalar := integral_truncatedBackwardHeatKernel_test hε hτ hF hψ
  have hgrad (i : Fin d) := integral_parSpaceGrad_truncatedBackwardHeatKernel_test hε hτ (hG i) hψ i
  have hgrad_eq (i : Fin d) :
      (∫ x : Vec d, ψ x * ∫ z, G i z *
        PDE.parSpaceGrad (truncatedBackwardHeatKernel x τ ε) z i ∂μ) =
      ∫ z, G i z * (backwardKernelTimeCutoff τ ε z.2 *
        heatConv (τ - z.2) (coordinateDerivative i ψ) z.1) ∂μ := (hgrad i).2.2
  have hFi (x : Vec d) : Integrable (fun z => F z * truncatedBackwardHeatKernel x τ ε z) μ := by
    refine hF.mul_bdd (c := (4 * Real.pi * (ε / 2)) ^ (-(d : ℝ) / 2))
      (contDiff_truncatedBackwardHeatKernel x τ ε hε).continuous.measurable.aestronglyMeasurable ?_
    filter_upwards [hτ] with z hz
    rw [Real.norm_eq_abs]
    exact abs_truncatedBackwardHeatKernel_le x z.1 τ ε z.2 hε hz
  have hGi (x : Vec d) (i : Fin d) : Integrable (fun z => G i z *
      PDE.parSpaceGrad (truncatedBackwardHeatKernel x τ ε) z i) μ := by
    refine (hG i).mul_bdd (c := (2 : ℝ) ^ ((d : ℝ) / 2) * (2 / Real.sqrt (ε / 2)) *
      (4 * Real.pi * (ε / 2)) ^ (-(d : ℝ) / 2)) ?_ ?_
    · exact (((contDiff_truncatedBackwardHeatKernel x τ ε hε).fderiv_right
        (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous.measurable.aestronglyMeasurable
    · filter_upwards [hτ] with z hz
      rw [Real.norm_eq_abs]
      exact abs_parSpaceGrad_truncatedBackwardHeatKernel_le x z.1 τ ε z.2 hε hz i
  have hpole (x : Vec d) :
      (∫ z, (χ z * w.toFun z) *
        (backwardKernelTimeWeight τ ε z.2 * backwardHeatKernel x τ z) ∂μ) =
      (∫ z, F z * truncatedBackwardHeatKernel x τ ε z ∂μ) +
        2 * ∑ i : Fin d, ∫ z, G i z *
          PDE.parSpaceGrad (truncatedBackwardHeatKernel x τ ε) z i ∂μ := by
    rw [(integral_constant_caloric_terminal_truncated w hw χ hχ hχc hχs x hε).2.2]
    calc
      _ = ∫ z, (F z * truncatedBackwardHeatKernel x τ ε z +
          2 * ∑ i : Fin d, G i z *
            PDE.parSpaceGrad (truncatedBackwardHeatKernel x τ ε) z i) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with z
        dsimp [F, G]
        simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
        simp_rw [← two_mul, ← Finset.mul_sum]
        ring_nf
        rw [Finset.mul_sum]
        simp only [mul_assoc]
      _ = _ := by
        rw [integral_add (hFi x) ((integrable_finsetSum Finset.univ fun i _ => hGi x i).const_mul 2),
          integral_const_mul, integral_finsetSum _ (fun i _ => hGi x i)]
  have hright := integrable_backwardKernelTimeCutoff_mul μ _
    (integrableOn_parH1_tested_caloric_commutator w χ hχ hχc hψ) τ ε
  have hright' : Integrable (fun z : Vec d × ℝ => backwardKernelTimeCutoff τ ε z.2 * w.toFun z *
      (caloricOp (1 : PDE.Mat d) χ z * heatConv (τ - z.2) ψ z.1 +
        2 * ∑ i : Fin d, PDE.parSpaceGrad χ z i *
          heatConv (τ - z.2) (coordinateDerivative i ψ) z.1)) μ := by
    convert hright using 1
    ext z
    ring
  have hleft : Integrable (fun x : Vec d => ψ x * ∫ z,
      (χ z * w.toFun z) * (backwardKernelTimeWeight τ ε z.2 * backwardHeatKernel x τ z) ∂μ) := by
    have h := hscalar.1.add ((integrable_finsetSum Finset.univ fun i _ => (hgrad i).1).const_mul 2)
    apply h.congr
    filter_upwards [] with x
    dsimp only [Pi.add_apply]
    rw [hpole x, ← Finset.mul_sum]
    ring
  refine ⟨hleft, hright', ?_⟩
  calc
    _ = (∫ x : Vec d, ψ x * ∫ z, F z * truncatedBackwardHeatKernel x τ ε z ∂μ) +
        2 * ∑ i : Fin d, ∫ x : Vec d, ψ x * ∫ z, G i z *
          PDE.parSpaceGrad (truncatedBackwardHeatKernel x τ ε) z i ∂μ := by
      have hsplit (x : Vec d) : ψ x * (∫ z,
          (χ z * w.toFun z) *
            (backwardKernelTimeWeight τ ε z.2 * backwardHeatKernel x τ z) ∂μ) =
          ψ x * (∫ z, F z * truncatedBackwardHeatKernel x τ ε z ∂μ) +
            2 * ∑ i : Fin d, ψ x * (∫ z, G i z *
              PDE.parSpaceGrad (truncatedBackwardHeatKernel x τ ε) z i ∂μ) := by
        rw [hpole x, ← Finset.mul_sum]
        ring
      change (∫ x : Vec d, ψ x * ∫ z,
        (χ z * w.toFun z) *
          (backwardKernelTimeWeight τ ε z.2 * backwardHeatKernel x τ z) ∂μ) = _
      simp_rw [hsplit]
      rw [integral_add hscalar.1
        ((integrable_finsetSum Finset.univ fun i _ => (hgrad i).1).const_mul 2),
        integral_const_mul, integral_finsetSum _ (fun i _ => (hgrad i).1)]
    _ = _ := by
      rw [hscalar.2.2]
      simp_rw [hgrad_eq]
      rw [← integral_finsetSum _ (fun i _ => (hgrad i).2.1), ← integral_const_mul,
        ← integral_add hscalar.2.1 ((integrable_finsetSum Finset.univ fun i _ => (hgrad i).2.1).const_mul 2)]
      apply integral_congr_ae
      filter_upwards [] with z
      dsimp [F, G, Finset.sum_apply]
      simp only [← mul_assoc]
      ring_nf
      rw [Finset.mul_sum]
      simp only [mul_assoc]

end QSH
