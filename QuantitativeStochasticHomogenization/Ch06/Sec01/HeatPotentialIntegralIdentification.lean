import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatGradWindowLimit
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatSelectedFluxPotential
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Identification of the heat-selected potential by an absolutely integrable formula

The time integral and the heat-selected local limit agree after subtracting
the unit-ball average.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The full positive-time heat formula for an entry of the potential. -/
def heatPotentialIntegral (g : Vec d → Vec d) (i j : Fin d) (x : Vec d) : ℝ :=
  (∫ t in Ioi (0 : ℝ), heatGradConv t i (fun y => g y j) x) -
    ∫ t in Ioi (0 : ℝ), heatGradConv t j (fun y => g y i) x

private theorem abs_heatGradWindow_le_integral {F : Vec d → ℝ} {x : Vec d} {i : Fin d}
    (hi : IntegrableOn (fun t => heatGradConv t i F x) (Ioi 0)) (n : ℕ) :
    |heatGradWindow (((n + 1 : ℕ) : ℝ)⁻¹) ((n + 1 : ℕ) : ℝ) i F x| ≤
      ∫ t in Ioi (0 : ℝ), |heatGradConv t i F x| := by
  have hs : Icc (((n + 1 : ℕ) : ℝ)⁻¹) ((n + 1 : ℕ) : ℝ) ⊆ Ioi 0 :=
    fun _ ht => lt_of_lt_of_le (by positivity) ht.1
  unfold heatGradWindow
  refine abs_integral_le_integral_abs.trans
    (integral_mono_measure (Measure.restrict_mono hs le_rfl) ?_ hi.abs)
  exact Eventually.of_forall fun _ => abs_nonneg _

private theorem tendsto_heatPotentialTruncation_ae {g : Vec d → Vec d}
    (i j : Fin d) (μ : Measure (Vec d)) [SFinite μ]
    (hij : Integrable (fun p : Vec d × ℝ => heatGradConv p.2 i (fun y => g y j) p.1)
      (μ.prod (volume.restrict (Ioi 0))))
    (hji : Integrable (fun p : Vec d × ℝ => heatGradConv p.2 j (fun y => g y i) p.1)
      (μ.prod (volume.restrict (Ioi 0)))) :
    ∀ᵐ x ∂μ, Tendsto (fun n => heatPotentialTruncation g n i j x) atTop
      (𝓝 (heatPotentialIntegral g i j x)) := by
  filter_upwards [hij.prod_right_ae, hji.prod_right_ae] with x hi hj
  exact (tendsto_heatGradWindow_of_integrableOn i (fun y => g y j) x hi).sub
    (tendsto_heatGradWindow_of_integrableOn j (fun y => g y i) x hj)

/-- When both heat kernels are absolutely integrable on every local
space-time product, the selected potential is the full time integral
normalized by its unit-ball average. -/
theorem HeatFormulaHypotheses.ae_heatSelectedPotential_eq_integral {g : Vec d → Vec d}
    (hg : HeatFormulaHypotheses g) (hd : 2 ≤ d) (i j : Fin d)
    (hInt : ∀ (r : ℝ) (i j : Fin d),
      Integrable (fun p : Vec d × ℝ => heatGradConv p.2 i (fun y => g y j) p.1)
        ((volume.restrict (ball 0 r)).prod (volume.restrict (Ioi 0)))) (r : ℝ) :
    ∀ᵐ x ∂(volume.restrict (ball 0 r)), heatSelectedPotential g x i j =
      heatPotentialIntegral g i j x - ⨍ y in ball (0 : Vec d) 1, heatPotentialIntegral g i j y := by
  let μ : Measure (Vec d) := volume.restrict (ball 0 1)
  let G : ℕ → Vec d → ℝ := fun n => heatPotentialTruncation g n i j
  let F : Vec d → ℝ := heatPotentialIntegral g i j
  let B : Vec d → ℝ := fun x =>
    (∫ t in Ioi (0 : ℝ), |heatGradConv t i (fun y => g y j) x|) +
      ∫ t in Ioi (0 : ℝ), |heatGradConv t j (fun y => g y i) x|
  have hB : Integrable B μ := by
    have h₁ : Integrable (fun x => ∫ t in Ioi (0 : ℝ),
        |heatGradConv t i (fun y => g y j) x|) μ := by
      simpa only [μ, Real.norm_eq_abs] using (hInt 1 i j).norm.integral_prod_left
    have h₂ : Integrable (fun x => ∫ t in Ioi (0 : ℝ),
        |heatGradConv t j (fun y => g y i) x|) μ := by
      simpa only [μ, Real.norm_eq_abs] using (hInt 1 j i).norm.integral_prod_left
    exact h₁.add h₂
  have hGB (n : ℕ) : ∀ᵐ x ∂μ, ‖G n x‖ ≤ B x := by
    filter_upwards [(hInt 1 i j).prod_right_ae, (hInt 1 j i).prod_right_ae] with x hi hj
    change ‖heatPotentialTruncation g n i j x‖ ≤ B x
    rw [Real.norm_eq_abs, heatPotentialTruncation]
    exact (abs_sub _ _).trans (add_le_add (abs_heatGradWindow_le_integral hi n)
      (abs_heatGradWindow_le_integral hj n))
  have hG : Tendsto (fun n => ∫ x, G n x ∂μ) atTop (𝓝 (∫ x, F x ∂μ)) :=
    tendsto_integral_of_dominated_convergence B
      (fun n => (hg.measurable_heatPotentialTruncation n i j).aestronglyMeasurable)
      hB hGB (tendsto_heatPotentialTruncation_ae i j μ (hInt 1 i j) (hInt 1 j i))
  have havg : Tendsto (fun n => ⨍ x in ball (0 : Vec d) 1, G n x) atTop
      (𝓝 (⨍ x in ball (0 : Vec d) 1, F x)) := by
    simpa only [setAverage_eq, smul_eq_mul, μ] using
      tendsto_const_nhds.mul hG
  have hae : ∀ᵐ x ∂(volume.restrict (ball 0 r)),
      Tendsto (fun n => centeredHeatPotential g n i j x) atTop
        (𝓝 (F x - ⨍ y in ball (0 : Vec d) 1, F y)) := by
    filter_upwards [tendsto_heatPotentialTruncation_ae i j _ (hInt r i j) (hInt r j i)] with x hx
    exact hx.sub havg
  have hselected := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (hg.tendsto_eLpNorm_centeredHeatPotential hd i j r)
  let : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) r)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_zero_lt_top r).ne
  have hintegral := tendstoInMeasure_of_tendsto_ae
    (fun n => (hg.measurable_centeredHeatPotential n i j).aestronglyMeasurable) hae
  exact tendstoInMeasure_ae_unique hselected hintegral

end QSH
