import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleSteps
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorDirichletQuantitative

/-!
# Hatted comparison with a corrected plane

The affine gradient and flux estimates transfer to the corrected plane by the
half-ball comparison and ellipticity.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem memLp_of_integrable_euclideanSq {U : Set (Vec d)} {h : Vec d → Vec d}
    (hm : AEStronglyMeasurable h (volume.restrict U))
    (hi : Integrable (fun x => euclideanSq (h x)) (volume.restrict U)) :
    MemLp h 2 (volume.restrict U) := by
  apply memLp_pi_iff.mpr
  intro i
  have hm' : AEStronglyMeasurable (fun x => h x i) (volume.restrict U) :=
    (continuous_apply i).comp_aestronglyMeasurable hm
  apply (memLp_two_iff_integrable_sq hm').2
  refine hi.mono' (hm'.pow 2) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_apply_le_euclideanSq (h x) i

private theorem vector_hat_add_le {U : Set (Vec d)} {f g : Vec d → Vec d}
    (hf : MemLp f 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U)) :
    vectorHatNegativeSobolevNorm U (fun x => f x + g x) ≤
      vectorHatNegativeSobolevNorm U f + vectorHatNegativeSobolevNorm U g := by
  unfold vectorHatNegativeSobolevNorm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => hatNegativeSobolevNorm_add_le (hf.eval i) (hg.eval i)

private theorem vector_hat_le_rms {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) {h : Vec d → Vec d} (hh : MemLp h 2 (volume.restrict U)) :
    vectorHatNegativeSobolevNorm U h ≤
      ENNReal.ofReal ((d : ℝ) * ((volume U).toReal ^ ((1 : ℝ) / d) * vectorRms volume U h)) := by
  unfold vectorHatNegativeSobolevNorm
  calc
    _ ≤ ∑ _i : Fin d, ENNReal.ofReal ((volume U).toReal ^ ((1 : ℝ) / d) * vectorRms volume U h) :=
      Finset.sum_le_sum fun i _ => TwoScale.hatNegativeSobolevNorm_le_rms' hU0 hUt (hh.eval i)
        (TwoScale.scalarRms_apply_le_vectorRms hUt hU0 (fun j => hh.eval j) i)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]

private theorem ball_volume_rpow {ρ : ℝ} (hd : 0 < d) (hρ : 0 < ρ) :
    (volume.real (ball (0 : Vec d) ρ)) ^ ((1 : ℝ) / d) =
      ρ * (volume.real (ball (0 : Vec d) 1)) ^ ((1 : ℝ) / d) := by
  have hvol : volume.real (ball (0 : Vec d) ρ) =
      ρ ^ d * volume.real (ball (0 : Vec d) 1) := by
    rw [ball_eq_euclideanBall 0 hρ, ball_eq_euclideanBall 0 one_pos, measureReal_def,
      measureReal_def]
    exact PDE.volume_euclideanBall_toReal_eq_unit_mul_of_pos 0 hρ
  rw [hvol, Real.mul_rpow (pow_nonneg hρ.le _) measureReal_nonneg, one_div,
    Real.pow_rpow_inv_natCast hρ.le hd.ne']

/-- Half-ball hatted estimates for a corrector gradient and its flux, in terms of
    the affine estimates and the normalized RMS of their gradient difference. -/
theorem corrector_hat_comparison {Λ r Y : ℝ} (hd : 0 < d) (hΛ : 0 ≤ Λ) (hr : 0 < r)
    (a : CoefficientField d Λ) (e : Vec d) (A : Mat d)
    (g G : Vec d → Vec d)
    (hg : MemLp g 2 (volume.restrict (ball 0 (r / 2))))
    (hG : AEStronglyMeasurable G (volume.restrict (ball 0 (r / 2))))
    (hi : Integrable (fun x => euclideanSq (g x - (e + G x)))
      (volume.restrict (ball 0 (r / 2))))
    (hY : vectorRms volume (ball 0 (r / 2)) (fun x => g x - (e + G x)) ≤ Y) :
    let C := (d : ℝ) * (volume.real (ball (0 : Vec d) 1)) ^ ((1 : ℝ) / d)
    vectorHatNegativeSobolevNorm (ball 0 (r / 2)) G ≤
      vectorHatNegativeSobolevNorm (ball 0 (r / 2)) (fun x => g x - e) +
        ENNReal.ofReal (C * (r / 2) * Y) ∧
    vectorHatNegativeSobolevNorm (ball 0 (r / 2))
        (fun x => (a x).mulVec (e + G x) - A.mulVec e) ≤
      vectorHatNegativeSobolevNorm (ball 0 (r / 2))
        (fun x => (a x).mulVec (g x) - A.mulVec e) +
        ENNReal.ofReal (C * (r / 2) * (Λ * Y)) := by
  let U := ball (0 : Vec d) (r / 2)
  let h := fun x => g x - (e + G x)
  have hU0 : volume U ≠ 0 := volume_ball_ne_zero' 0 (by positivity)
  have hUt : volume U ≠ ⊤ := volume_ball_ne_top' 0 _
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hh : MemLp h 2 (volume.restrict U) :=
    memLp_of_integrable_euclideanSq (hg.aestronglyMeasurable.sub
      (aestronglyMeasurable_const.add hG)) hi
  have hhflux : MemLp (fun x => (a x).mulVec (h x)) 2 (volume.restrict U) :=
    memLp_pi_iff.mpr fun i => memLp_coefficient_mulVec_apply a hh i
  have hdiff : MemLp (fun x => g x - e) 2 (volume.restrict U) := hg.sub (memLp_const e)
  have hflux : MemLp (fun x => (a x).mulVec (g x) - A.mulVec e) 2
      (volume.restrict U) :=
    (memLp_pi_iff.mpr fun i => memLp_coefficient_mulVec_apply a hg i).sub (memLp_const _)
  have hradius : (volume U).toReal ^ ((1 : ℝ) / d) =
      r / 2 * (volume.real (ball (0 : Vec d) 1)) ^ ((1 : ℝ) / d) :=
    ball_volume_rpow hd (by positivity)
  have hb : vectorHatNegativeSobolevNorm U h ≤ ENNReal.ofReal
      (((d : ℝ) * (volume.real (ball (0 : Vec d) 1)) ^ ((1 : ℝ) / d)) * (r / 2) * Y) := by
    refine (vector_hat_le_rms hU0 hUt hh).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hradius]
    have hm0 : 0 ≤ (d : ℝ) * (r / 2 * (volume.real (ball (0 : Vec d) 1)) ^ ((1 : ℝ) / d)) := by positivity
    have := mul_le_mul_of_nonneg_left hY hm0
    nlinarith
  have hbf : vectorHatNegativeSobolevNorm U (fun x => (a x).mulVec (h x)) ≤ ENNReal.ofReal
      (((d : ℝ) * (volume.real (ball (0 : Vec d) 1)) ^ ((1 : ℝ) / d)) * (r / 2) * (Λ * Y)) := by
    refine (vector_hat_le_rms hU0 hUt hhflux).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hradius]
    have h := (TwoScale.vectorRms_mulVec_le hΛ a (fun i => hh.eval i) hUt).trans
      (mul_le_mul_of_nonneg_left hY hΛ)
    have hm0 : 0 ≤ (d : ℝ) * (r / 2 * (volume.real (ball (0 : Vec d) 1)) ^ ((1 : ℝ) / d)) := by positivity
    have := mul_le_mul_of_nonneg_left h hm0
    nlinarith
  have hn : vectorHatNegativeSobolevNorm U (-h) = vectorHatNegativeSobolevNorm U h := by
    simp only [vectorHatNegativeSobolevNorm, Pi.neg_apply, hatNegativeSobolevNorm_neg]
  have hnf : vectorHatNegativeSobolevNorm U (-(fun x => (a x).mulVec (h x))) =
      vectorHatNegativeSobolevNorm U (fun x => (a x).mulVec (h x)) := by
    simp only [vectorHatNegativeSobolevNorm, Pi.neg_apply, hatNegativeSobolevNorm_neg]
  constructor
  · have heq : G = fun x => (g x - e) + -h x := by
      funext x i
      simp only [h, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      ring
    rw [heq]
    exact (vector_hat_add_le hdiff hh.neg).trans (by rw [hn]; exact add_le_add le_rfl hb)
  · have heq : (fun x => (a x).mulVec (e + G x) - A.mulVec e) =
        fun x => ((a x).mulVec (g x) - A.mulVec e) + -(a x).mulVec (h x) := by
      funext x i
      simp only [h, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      ring
    rw [heq]
    exact (vector_hat_add_le hflux hhflux.neg).trans (by rw [hnf]; exact add_le_add le_rfl hbf)

end QSH
