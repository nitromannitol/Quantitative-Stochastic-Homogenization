import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricPoleSpatialRemainder
import QuantitativeStochasticHomogenization.Ch08.Sec03.ConstantCaloricCutoff
import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianTestPairing

/-!
# Integrability of the spatially tested caloric commutator

Smooth spatial tests give bounded heat convolutions, so the cutoff commutator
is integrable up to the terminal time.
-/

open MeasureTheory Set Filter
open scoped BigOperators

noncomputable section

namespace QSH

/-- The heat convolution preserves a uniform bound at positive times. -/
theorem abs_heatConv_le_of_abs_le {d : ℕ} {t : ℝ} (ht : 0 < t)
    {f : Vec d → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) (x : Vec d) :
    Integrable (fun y => euclideanHeatKernel t (x - y) * f y) ∧
      |heatConv t f x| ≤ M := by
  have hi : Integrable (fun y => euclideanHeatKernel t (x - y) * f y) := by
    refine ((integrable_euclideanHeatKernel_sub ht x).mul_const M).mono' ?_ ?_
    · exact (((continuous_euclideanHeatKernel t).measurable.comp
        (measurable_const.sub measurable_id)).mul hf).aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (euclideanHeatKernel_nonneg ht.le _)]
      exact mul_le_mul_of_nonneg_left (hM y) (euclideanHeatKernel_nonneg ht.le _)
  refine ⟨hi, ?_⟩
  unfold heatConv
  calc
    |∫ y, euclideanHeatKernel t (x - y) * f y|
        ≤ ∫ y, euclideanHeatKernel t (x - y) * M := by
      refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
        (Eventually.of_forall fun y => abs_nonneg _)
        ((integrable_euclideanHeatKernel_sub ht x).mul_const M)
        (Eventually.of_forall fun y => ?_))
      dsimp only
      rw [abs_mul, abs_of_nonneg (euclideanHeatKernel_nonneg ht.le _)]
      exact mul_le_mul_of_nonneg_left (hM y) (euclideanHeatKernel_nonneg ht.le _)
    _ = M := by rw [integral_mul_const, integral_euclideanHeatKernel_sub ht, one_mul]

/-- The terminal time is negligible on a space-time cylinder. -/
theorem ae_lt_terminal_of_cylinder {d : ℕ} (r t₀ τ : ℝ) :
    ∀ᵐ z ∂(volume.restrict (ball (0 : Vec d) r ×ˢ Ioc t₀ τ)), z.2 < τ := by
  have hne : ∀ᵐ z : Vec d × ℝ, z.2 ≠ τ := by
    rw [Measure.volume_eq_prod]
    exact (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Vec d)))
      (ν := (volume : Measure ℝ))).ae (Measure.ae_ne volume τ)
  filter_upwards [ae_restrict_of_ae hne,
    ae_restrict_mem ((isOpen_ball (0 : Vec d) r).measurableSet.prod measurableSet_Ioc)] with z hz hs
  exact lt_of_le_of_ne hs.2.2 hz

/-- A bounded measurable coefficient and a smooth compact spatial test multiply a
parabolic energy function integrably on a finite cylinder. -/
theorem integrableOn_parH1_mul_heatConv {d : ℕ} {r t₀ τ : ℝ}
    (w : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc t₀ τ))
    (b : Vec d × ℝ → ℝ) (hb : Measurable b) {B : ℝ} (hB : ∀ z, ‖b z‖ ≤ B)
    {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    IntegrableOn (fun z : Vec d × ℝ => w.toFun z * b z * heatConv (τ - z.2) ψ z.1)
      (ball (0 : Vec d) r ×ˢ Ioc t₀ τ) := by
  have hw : IntegrableOn w.toFun (ball (0 : Vec d) r ×ˢ Ioc t₀ τ) := by
    have h := integrableOn_parH1_ball_time_slab (a := t₀) (b := τ) w
    have hsub : Ioc t₀ τ ⊆ Icc t₀ τ := fun _ hs => ⟨hs.1.le, hs.2⟩
    rwa [inter_eq_left.mpr hsub] at h
  obtain ⟨M, hM⟩ := hψ.1.continuous.bounded_above_of_compact_support hψ.2
  refine (hw.mul_bdd hb.aestronglyMeasurable (Eventually.of_forall hB)).mul_bdd (c := M)
    (measurable_heatConv_backward τ hψ.1.continuous.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_lt_terminal_of_cylinder (d := d) r t₀ τ] with z hz
  rw [Real.norm_eq_abs]
  exact (abs_heatConv_le_of_abs_le (sub_pos.mpr hz) hψ.1.continuous.measurable
    (fun y => by simpa only [Real.norm_eq_abs] using hM y) z.1).2

/-- The spatially tested cutoff commutator is integrable through the terminal time. -/
theorem integrableOn_parH1_tested_caloric_commutator {d : ℕ} {r t₀ τ : ℝ}
    (w : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc t₀ τ))
    (χ : Vec d × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    IntegrableOn (fun z : Vec d × ℝ => w.toFun z *
      (caloricOp (1 : PDE.Mat d) χ z * heatConv (τ - z.2) ψ z.1 +
        2 * ∑ i : Fin d, PDE.parSpaceGrad χ z i *
          heatConv (τ - z.2) (coordinateDerivative i ψ) z.1))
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
        have hc := ((hgradc i).fderiv_apply ℝ (PDE.basisVec j, 0)).mul_left
          (f := fun _ => (1 : PDE.Mat d) i j)
        exact hc
      have heq : (∑ i : Fin d, ∑ j : Fin d, fun z =>
          (1 : PDE.Mat d) i j * PDE.parSpaceGrad (fun w => PDE.parSpaceGrad χ w i) z j) =
          (fun z => ∑ i : Fin d, ∑ j : Fin d, (1 : PDE.Mat d) i j *
            PDE.parSpaceGrad (fun w => PDE.parSpaceGrad χ w i) z j) := by
        funext z
        simp only [Finset.sum_apply]
      rw [heq] at hsp
      exact hsp
  obtain ⟨B, hB⟩ := hop.bounded_above_of_compact_support hopc
  have hmain := integrableOn_parH1_mul_heatConv w (caloricOp (1 : PDE.Mat d) χ)
    hop.measurable hB hψ
  have hterms : ∀ i : Fin d, IntegrableOn (fun z : Vec d × ℝ =>
      w.toFun z * PDE.parSpaceGrad χ z i * heatConv (τ - z.2) (coordinateDerivative i ψ) z.1)
      (ball (0 : Vec d) r ×ˢ Ioc t₀ τ) := by
    intro i
    obtain ⟨C, hC⟩ := (hgrad i).continuous.bounded_above_of_compact_support (hgradc i)
    exact integrableOn_parH1_mul_heatConv w _ (hgrad i).continuous.measurable hC
      (hψ.coordinateDerivative i)
  have hsum := (integrable_finsetSum Finset.univ fun i _ => hterms i).const_mul 2
  have heq : (fun z : Vec d × ℝ => w.toFun z *
      (caloricOp (1 : PDE.Mat d) χ z * heatConv (τ - z.2) ψ z.1 +
        2 * ∑ i : Fin d, PDE.parSpaceGrad χ z i *
          heatConv (τ - z.2) (coordinateDerivative i ψ) z.1)) =
      (fun z => w.toFun z * caloricOp (1 : PDE.Mat d) χ z * heatConv (τ - z.2) ψ z.1 +
        2 * ∑ i : Fin d, w.toFun z * PDE.parSpaceGrad χ z i *
          heatConv (τ - z.2) (coordinateDerivative i ψ) z.1) := by
    funext z
    calc
      _ = w.toFun z * caloricOp (1 : PDE.Mat d) χ z * heatConv (τ - z.2) ψ z.1 +
          2 * ∑ i : Fin d, w.toFun z * (PDE.parSpaceGrad χ z i *
            heatConv (τ - z.2) (coordinateDerivative i ψ) z.1) := by
        rw [← Finset.mul_sum]
        ring
      _ = _ := by simp only [mul_assoc]
  rw [heq]
  exact hmain.add hsum

end QSH
