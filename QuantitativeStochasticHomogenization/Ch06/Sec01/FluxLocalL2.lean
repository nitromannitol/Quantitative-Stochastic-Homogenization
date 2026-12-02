import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorExistence
import QuantitativeStochasticHomogenization.AppC.InteriorMeyers

/-!
# Local square integrability of centered fluxes

A single-ball estimate for the scalar components of the measurable centered flux.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace QSH

variable {d : ℕ} {K : ℝ} {P : Measure (CoefficientField d K)} {e : Vec d}

/-- A component of the flux with arbitrary centering is bounded on a ball by the
volume factor and the normalized square mean of the gradient. -/
theorem eLpNorm_flux_le (hK : 1 ≤ K) (a : CoefficientField d K)
    {g : Vec d → Vec d} {r : ℝ} (hg : MemLp g 2 (volume.restrict (ball 0 r)))
    (c : Vec d) (k : Fin d) (hr : 0 < r) :
    eLpNorm (fun y => ((coefficientRepresentative a y).mulVec (e + g y)) k - c k) 2
        (volume.restrict (ball 0 r)) ≤
      volume (ball (0 : Vec d) r) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal K * (ENNReal.ofReal (euclideanNorm e) +
          ENNReal.ofReal (vectorRms volume (ball 0 r) g)) + ENNReal.ofReal |c k|) := by
  have hK0 : 0 ≤ K := by linarith
  have h0 : volume (ball (0 : Vec d) r) ≠ 0 := by
    rw [ball_zero_eq_euclideanBall hr]
    exact (volume_euclideanBall_pos' hr).ne'
  have ht : volume (ball (0 : Vec d) r) ≠ ⊤ := by
    rw [ball_zero_eq_euclideanBall hr]
    exact volume_euclideanBall_ne_top' r
  have hmeas : AEStronglyMeasurable
      (fun y => ((coefficientRepresentative a y).mulVec (e + g y)) k - c k)
      (volume.restrict (ball 0 r)) := by
    have hm (i j : Fin d) : Measurable (fun y => coefficientRepresentative a y i j) :=
      Measurable.of_uncurry_left (f := fun a y => coefficientRepresentative a y i j)
        (measurable_coefficientRepresentative_apply i j)
    change AEStronglyMeasurable (fun y =>
      (∑ j, coefficientRepresentative a y k j * (e j + g y j)) - c k) _
    have hs : AEStronglyMeasurable
        (∑ j : Fin d, fun y => coefficientRepresentative a y k j * (e j + g y j))
        (volume.restrict (ball 0 r)) :=
      Finset.aestronglyMeasurable_sum Finset.univ fun j _ =>
        (hm k j).aestronglyMeasurable.mul
          (aestronglyMeasurable_const.add (hg.eval j).aestronglyMeasurable)
    have hcmeas : AEStronglyMeasurable (fun _ : Vec d => c k)
        (volume.restrict (ball 0 r)) := aestronglyMeasurable_const
    convert hs.sub hcmeas using 1
    funext y
    simp only [Finset.sum_apply, Pi.sub_apply]
  have hpt : ∀ᵐ y ∂(volume.restrict (ball (0 : Vec d) r)),
      ‖((coefficientRepresentative a y).mulVec (e + g y)) k - c k‖ ≤
        ‖(K * euclideanNorm e + |c k|) + K * euclideanNorm (g y)‖ := by
    filter_upwards [ae_restrict_of_ae (coefficientRepresentative_ae_eq a)] with y hy
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (add_nonneg
      (add_nonneg (mul_nonneg hK0 (euclideanNorm_nonneg e)) (abs_nonneg _))
      (mul_nonneg hK0 (euclideanNorm_nonneg _)))]
    rw [hy]
    have h1 := abs_mulVec_apply_le hK a y (e + g y) k
    have h2 := euclideanNorm_add_le e (g y)
    have h3 := abs_sub ((a.field y).mulVec (e + g y) k) (c k)
    nlinarith
  have he : eLpNorm (fun y => euclideanNorm (g y)) 2 (volume.restrict (ball 0 r)) =
      volume (ball (0 : Vec d) r) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (vectorRms volume (ball 0 r) g) := by
    change PDE.eLpNormOn (ball 0 r) 2 (fun y => euclideanNorm (g y)) = _
    rw [PDE.eLpNormOn_eq_volume_rpow_mul_eLpMeanNormOn (pos_iff_ne_zero.mpr h0)
      (lt_top_iff_ne_top.mpr ht), eLpMeanNormOn_two_euclideanNorm_eq h0 (memLp_pi_iff.mp hg)]
    norm_num
  have hc : eLpNorm (fun _ : Vec d => K * euclideanNorm e + |c k|) 2
      (volume.restrict (ball 0 r)) =
        volume (ball (0 : Vec d) r) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (K * euclideanNorm e + |c k|) := by
    rw [eLpNorm_const' _ (by norm_num) (by norm_num), Measure.restrict_apply_univ,
      Real.enorm_eq_ofReal (add_nonneg (mul_nonneg hK0 (euclideanNorm_nonneg e)) (abs_nonneg _))]
    norm_num [mul_comm]
  calc
    _ ≤ eLpNorm (fun y => (K * euclideanNorm e + |c k|) + K * euclideanNorm (g y)) 2
        (volume.restrict (ball 0 r)) := eLpNorm_mono_ae hmeas hpt
    _ ≤ eLpNorm (fun _ : Vec d => K * euclideanNorm e + |c k|) 2
        (volume.restrict (ball 0 r)) +
        eLpNorm (fun y => K * euclideanNorm (g y)) 2 (volume.restrict (ball 0 r)) :=
      eLpNorm_add_le (by norm_num)
    _ = _ := by
      rw [hc, show (fun y => K * euclideanNorm (g y)) =
        K • (fun y => euclideanNorm (g y)) from rfl, eLpNorm_const_smul,
        Real.enorm_eq_ofReal hK0, he,
        ENNReal.ofReal_add (mul_nonneg hK0 (euclideanNorm_nonneg e)),
        ENNReal.ofReal_mul hK0]
      · ring
      · exact abs_nonneg _

/-- The measurable representative of a corrector flux satisfies the single-ball bound. -/
theorem eLpNorm_representativeFlux_le (hK : 1 ≤ K) (φ : Corrector P e)
    (a : CoefficientField d K) {r : ℝ} (hr : 0 < r)
    (hg : MemLp (φ.grad a) 2 (volume.restrict (ball 0 r))) (k : Fin d) :
    eLpNorm (fun y => representativeFlux φ a y k) 2 (volume.restrict (ball 0 r)) ≤
      volume (ball (0 : Vec d) r) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal K * (ENNReal.ofReal (euclideanNorm e) +
          ENNReal.ofReal (vectorRms volume (ball 0 r) (φ.grad a))) +
            ENNReal.ofReal |meanFlux φ k|) := by
  exact eLpNorm_flux_le hK a hg (meanFlux φ) k hr

end QSH
