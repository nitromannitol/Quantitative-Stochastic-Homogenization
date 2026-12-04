import QuantitativeStochasticHomogenization.Ch03.Sec04.AffineDirichletHalfBallMeyers
import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevLinearEstimates

/-!
# Higher integrability of affine deviations

The gradient and flux deviations of an affine Dirichlet solution have uniformly
bounded sums of normalized component norms on the concentric half ball.
-/

open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The gradient and flux deviations are uniformly bounded in normalized `L^p`. -/
theorem affine_dirichlet_deviation_meyers (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ p C D : ℝ, 2 < p ∧ 0 ≤ C ∧ 0 ≤ D ∧ ∀ r : ℝ, 0 < r →
      ∀ (a : CoefficientField d Λ) (e : Vec d), euclideanNorm e = 1 →
      ∀ (A : Mat d), A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
      H01 (ball 0 r) (fun x => u x - dot e x) (fun x => g x - e) →
      HasWeakDivergence (ball 0 r) (fun x => (a x).mulVec (g x)) (fun _ => 0) →
      (∀ i, MemLp (fun x => (g x - e) i) (ENNReal.ofReal p)
        (volume.restrict (ball 0 (r / 2)))) ∧
      (∀ i, MemLp (fun x => ((a x).mulVec (g x) - A.mulVec e) i) (ENNReal.ofReal p)
        (volume.restrict (ball 0 (r / 2)))) ∧
      (∑ i, (PDE.eLpMeanNormOn (ball 0 (r / 2)) (ENNReal.ofReal p)
        (fun x => (g x - e) i)).toReal) ≤ C ∧
      (∑ i, (PDE.eLpMeanNormOn (ball 0 (r / 2)) (ENNReal.ofReal p)
        (fun x => ((a x).mulVec (g x) - A.mulVec e) i)).toReal) ≤ D := by
  obtain ⟨p, K, hp, hK, hM⟩ := affine_dirichlet_meyers_physicalHalfBall hd hΛ
  refine ⟨p, d * (K + 1), d * (Λ * K + Λ), hp, by positivity, by positivity, ?_⟩
  intro r hr a e he A hsymm hA u g hu hdiv
  let U : Set (Vec d) := ball 0 (r / 2)
  have hU0 : volume U ≠ 0 := volume_ball_ne_zero' 0 (by positivity)
  have hUt : volume U ≠ ⊤ := volume_ball_ne_top' 0 _
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) r)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 r)
  have : IsProbabilityMeasure (PDE.normalizedVolumeOn U) :=
    PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top (pos_iff_ne_zero.mpr hU0) hUt.lt_top
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hp0 : ENNReal.ofReal p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  obtain ⟨hm, hb⟩ := hM r hr a e he u g hu hdiv
  have hsub : U ⊆ ball 0 r := fun x hx => lt_of_lt_of_le hx (show r / 2 ≤ r by linarith)
  have hg2 : MemLp g 2 (volume.restrict (ball 0 r)) := by
    have h := hu.2.1.add (memLp_const e)
    change MemLp (fun x => (g x - e) + e) 2 (volume.restrict (ball 0 r)) at h
    simpa only [sub_add_cancel] using h
  have hgmeas : ∀ i, AEStronglyMeasurable (fun x => g x i) (volume.restrict U) := fun i =>
    ((hg2.eval i).mono_measure (Measure.restrict_mono hsub le_rfl)).aestronglyMeasurable
  have hg : ∀ i, MemLp (fun x => g x i) (ENNReal.ofReal p) (volume.restrict U) := by
    intro i
    refine hm.of_le (hgmeas i) (Filter.Eventually.of_forall fun x => ?_)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ euclideanNorm (g x) from Real.sqrt_nonneg _)] using
      abs_apply_le_euclideanNorm'' (g x) i
  have hflux := memLp_coefficient_mulVec_apply_of_coord (le_of_lt (lt_trans zero_lt_one hΛ)) a hg
  have hgraddev : ∀ i, MemLp (fun x => (g x - e) i) (ENNReal.ofReal p)
      (volume.restrict U) := fun i => (hg i).sub (memLp_const (e i))
  have hfluxdev : ∀ i, MemLp (fun x => ((a x).mulVec (g x) - A.mulVec e) i)
      (ENNReal.ofReal p) (volume.restrict U) := fun i =>
    (hflux i).sub (memLp_const (A.mulVec e i))
  have hbound : (PDE.eLpMeanNormOn U (ENNReal.ofReal p)
      (fun x => euclideanNorm (g x))).toReal ≤ K := by
    simpa only [ENNReal.toReal_ofReal hK] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  have hconst (c : ℝ) : (PDE.eLpMeanNormOn U (ENNReal.ofReal p) (fun _ => c)).toReal = |c| := by
    rw [PDE.eLpMeanNormOn, eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero _), measure_univ]
    simp
  have hgradbound (i : Fin d) : (PDE.eLpMeanNormOn U (ENNReal.ofReal p)
      (fun x => g x i)).toReal ≤ K := by
    have h := toReal_eLpMeanNormOn_le_mul hU0 hUt (by norm_num : (0 : ℝ) ≤ 1)
      (hgmeas i) hm (fun x => by simpa only [one_mul, abs_of_nonneg (show 0 ≤ euclideanNorm (g x) from Real.sqrt_nonneg _)] using
        abs_apply_le_euclideanNorm'' (g x) i)
    exact (by simpa only [one_mul] using h :
      (PDE.eLpMeanNormOn U (ENNReal.ofReal p) (fun x => g x i)).toReal ≤
        (PDE.eLpMeanNormOn U (ENNReal.ofReal p) (fun x => euclideanNorm (g x))).toReal).trans hbound
  have hfluxbound (i : Fin d) : (PDE.eLpMeanNormOn U (ENNReal.ofReal p)
      (fun x => (a x).mulVec (g x) i)).toReal ≤ Λ * K := by
    have h := toReal_eLpMeanNormOn_le_mul hU0 hUt (by linarith : 0 ≤ Λ)
      (hflux i).aestronglyMeasurable hm (fun x => by
        rw [abs_of_nonneg (show 0 ≤ euclideanNorm (g x) from Real.sqrt_nonneg _)]
        exact (abs_apply_le_euclideanNorm'' _ i).trans
          (euclideanNorm_coefficient_mulVec_le a (by linarith) x (g x)))
    exact h.trans (mul_le_mul_of_nonneg_left hbound (by linarith))
  have he' (i : Fin d) : |e i| ≤ 1 := by
    simpa only [he] using abs_apply_le_euclideanNorm'' e i
  have hAe (i : Fin d) : |A.mulVec e i| ≤ Λ := by
    calc |A.mulVec e i| ≤ euclideanNorm (A.mulVec e) := abs_apply_le_euclideanNorm'' _ i
      _ ≤ Λ * euclideanNorm e := euclideanNorm_mulVec_le_mul_of_bounds (by linarith) hsymm hA e
      _ = Λ := by rw [he, mul_one]
  refine ⟨hgraddev, hfluxdev, ?_, ?_⟩
  · calc
      _ ≤ ∑ _i : Fin d, (K + 1) := Finset.sum_le_sum fun i _ => by
        have h := toReal_eLpMeanNormOn_add_le hU0 hUt hp1 (hg i) (memLp_const (-e i))
        simp only [← sub_eq_add_neg, ← Pi.sub_apply, hconst, abs_neg] at h
        linarith [hgradbound i, he' i]
      _ = (d : ℝ) * (K + 1) := by simp [mul_add]
  · calc
      _ ≤ ∑ _i : Fin d, (Λ * K + Λ) := Finset.sum_le_sum fun i _ => by
        have h := toReal_eLpMeanNormOn_add_le hU0 hUt hp1 (hflux i) (memLp_const (-A.mulVec e i))
        simp only [← sub_eq_add_neg, ← Pi.sub_apply, hconst, abs_neg] at h
        linarith [hfluxbound i, hAe i]
      _ = (d : ℝ) * (Λ * K + Λ) := by simp [mul_add]

end QSH
