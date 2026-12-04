import QuantitativeStochasticHomogenization.Ch04.Sec03.HeatSemigroupAverages
import QuantitativeStochasticHomogenization.Ch04.Sec03.AverageMeasurability
import QuantitativeStochasticHomogenization.Ch04.Sec01.GramSpace

/-!
# Gaussian heat-flow contraction

The Gaussian weighted squared energy of the heat convolution is bounded by the
initial energy, both at each interior time and after integration in time.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

variable {d : ℕ}

open BaseExponent

private theorem measurable_heat_convolution {g : Vec d → Vec d} (hg : Measurable g) :
    Measurable fun p : ℝ × Vec d =>
      ∫ y, heatKernel p.2 (Real.sqrt p.1) y • g y := by
  have hk : Measurable fun q : (ℝ × Vec d) × Vec d =>
      heatKernel q.1.2 (Real.sqrt q.1.1) q.2 :=
    (measurable_heatKernel_center_radius (d := d)).comp
      (((measurable_snd.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_fst).sqrt)).prodMk measurable_snd)
  exact ((hk.smul (hg.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Vec d)))).measurable

private theorem measurable_euclideanSq : Measurable (euclideanSq (d := d)) := by
  unfold euclideanSq dot
  fun_prop

private theorem measurable_heat_convolution_energy (z : Vec d) (T : ℝ)
    {g : Vec d → Vec d} (hg : Measurable g) :
    Measurable fun p : ℝ × Vec d =>
      heatKernel z (Real.sqrt (T - p.1)) p.2 *
        euclideanSq (∫ y, heatKernel p.2 (Real.sqrt p.1) y • g y) := by
  have hsq := measurable_euclideanSq.comp (measurable_heat_convolution hg)
  have hout : Measurable fun p : ℝ × Vec d =>
      heatKernel z (Real.sqrt (T - p.1)) p.2 :=
    (measurable_heatKernel_center_radius (d := d)).comp
      ((measurable_const.prodMk ((measurable_const.sub measurable_fst).sqrt)).prodMk measurable_snd)
  exact hout.mul hsq

/-- Gaussian convolution is a contraction in the backward weighted squared energy. -/
theorem heat_convolution_energy_le {T : ℝ} (hT : 0 < T) (z : Vec d)
    {g : Vec d → Vec d} (hg : Measurable g)
    (henergy : Integrable fun x => heatKernel z (Real.sqrt T) x * euclideanSq (g x)) :
    (∀ t ∈ Ioo (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure (Vec d)),
      Integrable fun y => heatKernel x (Real.sqrt t) y • g y) ∧
    (∀ t ∈ Ioo (0 : ℝ) T, Integrable fun x =>
      heatKernel z (Real.sqrt (T - t)) x *
        euclideanSq (∫ y, heatKernel x (Real.sqrt t) y • g y)) ∧
    (∀ t ∈ Ioo (0 : ℝ) T, (∫ x,
      heatKernel z (Real.sqrt (T - t)) x *
        euclideanSq (∫ y, heatKernel x (Real.sqrt t) y • g y)) ≤
      ∫ x, heatKernel z (Real.sqrt T) x * euclideanSq (g x)) ∧
    IntegrableOn (fun t => ∫ x, heatKernel z (Real.sqrt (T - t)) x *
      euclideanSq (∫ y, heatKernel x (Real.sqrt t) y • g y)) (Ioo 0 T) ∧
    (∫ t in Ioo (0 : ℝ) T, ∫ x, heatKernel z (Real.sqrt (T - t)) x *
      euclideanSq (∫ y, heatKernel x (Real.sqrt t) y • g y)) ≤
      T * ∫ x, heatKernel z (Real.sqrt T) x * euclideanSq (g x) := by
  let Y : ℝ := ∫ x, heatKernel z (Real.sqrt T) x * euclideanSq (g x)
  let X : ℝ → ℝ := fun t => ∫ x, heatKernel z (Real.sqrt (T - t)) x *
    euclideanSq (∫ y, heatKernel x (Real.sqrt t) y • g y)
  have hmeas := measurable_heat_convolution_energy z T hg
  have hm : Measurable X :=
    (hmeas.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vec d)))).measurable
  have hpoint : ∀ t ∈ Ioo (0 : ℝ) T,
      (∀ᵐ x ∂(volume : Measure (Vec d)),
        Integrable fun y => heatKernel x (Real.sqrt t) y • g y) ∧
      Integrable (fun x => heatKernel z (Real.sqrt (T - t)) x *
        euclideanSq (∫ y, heatKernel x (Real.sqrt t) y • g y)) ∧ X t ≤ Y := by
    intro t ht
    have htr : Real.sqrt t < Real.sqrt T := Real.sqrt_lt_sqrt ht.1.le ht.2
    have hsemi := integral_heatKernel_mul_eq_integral_integral z (Real.sqrt_pos.mpr ht.1) htr henergy
    rw [Real.sq_sqrt hT.le, Real.sq_sqrt ht.1.le] at hsemi
    have hdom : ∀ᵐ x ∂(volume : Measure (Vec d)),
        heatKernel z (Real.sqrt (T - t)) x *
          euclideanSq (∫ y, heatKernel x (Real.sqrt t) y • g y) ≤
        heatKernel z (Real.sqrt (T - t)) x *
          ∫ y, heatKernel x (Real.sqrt t) y * euclideanSq (g y) := by
      filter_upwards [hsemi.1] with x hx
      apply mul_le_mul_of_nonneg_left _ (heatKernel_nonneg _ _ _)
      exact euclideanSq_maskIntegral_le (heatKernel_nonneg x _)
        (integrable_heatKernel x (Real.sqrt_pos.mpr ht.1))
        (by rw [integral_heatKernel x (Real.sqrt_pos.mpr ht.1)]) hg.aemeasurable hx
    have hxm : AEStronglyMeasurable (fun x => heatKernel z (Real.sqrt (T - t)) x *
        euclideanSq (∫ y, heatKernel x (Real.sqrt t) y • g y)) volume :=
      (hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hi := hsemi.2.1.mono' hxm (hdom.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_nonneg _ _ _) (euclideanSq_nonneg _))]
      exact hx)
    refine ⟨?_, hi, ?_⟩
    · filter_upwards [hsemi.1] with x hx
      exact integrable_mask_smul (heatKernel_nonneg x _)
        (integrable_heatKernel x (Real.sqrt_pos.mpr ht.1)) hg.aemeasurable hx
    · simpa only [X, Y, hsemi.2.2] using integral_mono_ae hi hsemi.2.1 hdom
  have hc : IntegrableOn (fun _ : ℝ => Y) (Ioo 0 T) :=
    integrableOn_const (measure_Ioo_lt_top.ne)
  have hle : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), X t ≤ Y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hpoint t ht).2.2
  have hi : IntegrableOn X (Ioo 0 T) :=
    hc.mono' hm.aestronglyMeasurable (hle.mono fun t ht => by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x =>
        mul_nonneg (heatKernel_nonneg _ _ _) (euclideanSq_nonneg _))]
      exact ht)
  refine ⟨fun t ht => (hpoint t ht).1, fun t ht => (hpoint t ht).2.1,
    fun t ht => (hpoint t ht).2.2, hi, ?_⟩
  have h := integral_mono_ae hi hc hle
  simpa only [X, Y, integral_const, measureReal_restrict_apply_univ,
    Real.volume_real_Ioo_of_le hT.le, sub_zero, smul_eq_mul] using h

end QSH
