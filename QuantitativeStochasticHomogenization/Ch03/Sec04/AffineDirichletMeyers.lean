import QuantitativeStochasticHomogenization.Ch01.Sec05.ConvexMeyers
import QuantitativeStochasticHomogenization.Ch01.Sec04.Lemma116
import QuantitativeStochasticHomogenization.AppB.TheoremB9

/-!
# Global Meyers estimate for affine Dirichlet data

On the half-unit ball, affine Dirichlet solutions have a uniform higher-integrability
bound for their gradients. The exponent and constant depend only on the dimension and
ellipticity bound.
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem affine_memW1p_referenceBall (e : Vec d) (p : ℝ≥0∞) :
    IsW1p (ball (0 : Vec d) (1 / 2)) p (fun x => dot e x) (fun _ => e) := by
  let U := ball (0 : Vec d) (1 / 2)
  have hU : Bornology.IsBounded U := isBounded_ball 0 (1 / 2)
  obtain ⟨T, hT⟩ := hU.subset_closedBall 0
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : Vec d) T)) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU.measure_lt_top.ne
  have hcont : Continuous fun x : Vec d => dot e x := by unfold dot; fun_prop
  have hball : MemLp (fun x => dot e x) p (volume.restrict (Metric.closedBall (0 : Vec d) T)) := by
    refine MemLp.of_bound hcont.aestronglyMeasurable ((∑ i, |e i|) * T)
      ((ae_restrict_iff' measurableSet_closedBall).mpr (Eventually.of_forall fun x hx => ?_))
    rw [Real.norm_eq_abs]
    have hx : ‖x‖ ≤ T := by simpa using hx
    calc |dot e x| ≤ ∑ i, |e i * x i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |e i| * T := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm x i).trans hx) (abs_nonneg _)
      _ = (∑ i, |e i|) * T := by rw [Finset.sum_mul]
  exact ⟨hball.mono_measure (Measure.restrict_mono hT le_rfl), memLp_const e,
    hasWeakGradient_mono (subset_univ U) (hasWeakGradient_dot e)⟩

/-- Uniform global higher integrability of affine Dirichlet solutions on the half-unit ball. -/
theorem affine_dirichlet_meyers_referenceBall (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ p C : ℝ, 2 < p ∧ 0 ≤ C ∧ ∀ (a : CoefficientField d Λ) (e : Vec d),
      euclideanNorm e = 1 → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
      H01 (ball 0 (1 / 2)) (fun x => u x - dot e x) (fun x => g x - e) →
      HasWeakDivergence (ball 0 (1 / 2)) (fun x => (a x).mulVec (g x)) (fun _ => 0) →
      MemLp (fun x => euclideanNorm (g x)) (ENNReal.ofReal p)
          (volume.restrict (ball 0 (1 / 2))) ∧
        PDE.eLpMeanNormOn (ball 0 (1 / 2)) (ENNReal.ofReal p)
          (fun x => euclideanNorm (g x)) ≤ ENNReal.ofReal C := by
  let U := ball (0 : Vec d) (1 / 2)
  have hU := isOpenBoundedConvexDomain_ball_of_pos (0 : Vec d) (by norm_num : (0 : ℝ) < 1 / 2)
  have hU0 : volume U ≠ 0 := (volume_ball_pos_of_pos 0 (by norm_num : (0 : ℝ) < 1 / 2)).ne'
  have hUt : volume U ≠ ⊤ := volume_ball_ne_top' 0 (1 / 2)
  have hden := hasBoundaryDensity_of_convex hU.1 hU.2.2
    (by norm_num : (0 : ℝ) < 1 / 2) (Set.Subset.rfl : U ⊆ U) (Set.Subset.rfl : U ⊆ U)
  have hc : 0 < min ((1 / 2 : ℝ) ^ d) (((1 / 2 : ℝ) / (2 * (1 / 2) + 1 / 2)) ^ d) := by
    apply lt_min <;> positivity
  have hc1 : min ((1 / 2 : ℝ) ^ d) (((1 / 2 : ℝ) / (2 * (1 / 2) + 1 / 2)) ^ d) ≤ 1 :=
    (min_le_left _ _).trans (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨δ, C, hδ, hC, hM⟩ := theorem_C_7_of_boundaryDensity hd hΛ.le hU.1 hU0
    (by norm_num : (0 : ℝ) < 1 / 2) (Set.Subset.rfl : U ⊆ U) hc hc1 hden
  refine ⟨2 + δ, C, by linarith, hC, fun a e he u g hu hdiv => ?_⟩
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hbound := hM (2 + δ) (by linarith) a u (fun x => dot e x) g (fun _ => e)
    (fun _ => 0) (fun _ => 0) (affine_memW1p_referenceBall e _) hu (memLp_const 0)
    (fun _ => memLp_const 0) (by rw [negativeSobolevOneNorm_zero_zero]; exact ENNReal.zero_ne_top)
    (by simpa only [add_zero, neg_zero] using hdiv)
  rw [min_self, negativeSobolevOneNorm_zero_zero, add_zero] at hbound
  have : IsProbabilityMeasure (PDE.normalizedVolumeOn U) :=
    PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top (pos_iff_ne_zero.2 hU0)
      (lt_top_iff_ne_top.2 hUt)
  have hnorm : PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun _ => euclideanNorm e) = 1 := by
    rw [he, PDE.eLpMeanNormOn, eLpNorm_const _ (by simp; linarith) (IsProbabilityMeasure.ne_zero _),
      measure_univ]
    simp
  rw [hnorm, mul_one] at hbound
  exact ⟨memLp_of_eLpMeanNormOn_ne_top hU0 hUt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound),
    hbound⟩

end QSH
