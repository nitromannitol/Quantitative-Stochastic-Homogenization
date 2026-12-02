import QuantitativeStochasticHomogenization.Ch02.Sec03.Theorem218
import QuantitativeStochasticHomogenization.AppB.TheoremB9
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximationData

/-!
# Affine Dirichlet comparison at a random scale

The fixed-domain comparison used before the Caccioppoli estimate in the proof of Lemma 3.17
of Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
(3.89)–(3.90). The comparison is on the half unit ball with rescaled coefficients.
-/

open MeasureTheory Filter Set
open scoped ENNReal Pointwise

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem affine_memW1p (e : Vec d) (p : ℝ≥0∞) :
    IsW1p (ball (0 : Vec d) (1 / 2)) p (fun x => dot e x) (fun _ => e) := by
  let U := ball (0 : Vec d) (1 / 2)
  have hU : Bornology.IsBounded U := TwoScale.isBounded_of_subset_ball (Set.Subset.rfl : U ⊆ ball 0 (1 / 2))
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

/-- A common random scale for the fixed-domain affine Dirichlet comparison. -/
theorem affine_dirichlet_scale (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ α : ℝ, 0 < α ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C Cs : ℝ, 0 < C ∧ 0 < Cs ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ R₀ : CoefficientField d Λ → ℝ, OsBound P R₀ s Cs ∧ (∀ a, 1 ≤ R₀ a) ∧ ∀ᵐ a ∂P,
        ∀ R : ℝ, R₀ a ≤ R → ∀ (e : Vec d), euclideanNorm e = 1 →
        ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
        H01 (ball 0 (1 / 2)) (fun x => u x - dot e x) (fun x => g x - e) →
        HasWeakDivergence (ball 0 (1 / 2)) (fun x => (a (R • x)).mulVec (g x)) (fun _ => 0) →
        ENNReal.ofReal (scalarRms volume (ball 0 (1 / 2)) (fun x => u x - dot e x)) ^ 2 +
          vectorHatNegativeSobolevNorm (ball 0 (1 / 2)) (fun x => g x - e) ^ 2 +
          vectorHatNegativeSobolevNorm (ball 0 (1 / 2))
            (fun x => (a (R • x)).mulVec (g x) - (homogenizedMatrix P).mulVec e) ^ 2 +
          negativeSobolevTwoNorm (ENNReal.ofReal 1) (ball 0 (1 / 2)) (fun x =>
            (1 / 2 : ℝ) * dot (g x) ((a (R • x)).mulVec (g x)) -
              (1 / 2 : ℝ) * dot e ((homogenizedMatrix P).mulVec e)) ≤
          ENNReal.ofReal (C * R ^ (-(α * ((d : ℝ) - s)))) := by
  have hU := isOpenBoundedConvexDomain_ball_of_pos (0 : Vec d) (by norm_num : (0 : ℝ) < 1 / 2)
  have hUne : (ball (0 : Vec d) (1 / 2)).Nonempty :=
    ⟨0, by change euclideanNorm ((0 : Vec d) - 0) < 1 / 2
           simp [euclideanNorm, euclideanSq, dot]⟩
  have hUc0 : ball (0 : Vec d) (1 / 2) ⊆ triadicCube d 0 := fun x hx => by
    have h : euclideanNorm x < 1 / 2 := by
      change euclideanNorm (x - 0) < 1 / 2 at hx
      simpa only [sub_zero] using hx
    refine Set.mem_pi.2 fun i _ => ?_
    have hi := (abs_coord_le_euclideanNorm x i).trans_lt h
    rw [abs_lt] at hi
    simp only [pow_zero, Set.mem_Ioo]
    constructor <;> linarith [hi.1, hi.2]
  obtain ⟨β, hβ, h218⟩ := theorem_2_18 hd hΛ hU.1 hU.2.2 hUne hUc0 (δ := 1) (by norm_num)
  refine ⟨min β 1 / 2, by positivity, fun s hs hsd => ?_⟩
  have hds : 0 < (d : ℝ) - s := by linarith
  obtain ⟨C₁, hC₁, h1⟩ := h218 ((s + d) / 2) (by linarith) (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let Cs : ℝ := (2 : ℝ) ^ s⁻¹ * max (C₁ ^ (1 / s)) (1 / Real.log 2 ^ s⁻¹)
  have hCs : 0 < Cs := by dsimp [Cs]; positivity
  refine ⟨2 * C₁, Cs, by positivity, hCs, fun P hP => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨X, hX, hX0, hae⟩ := h1 P hP
  refine ⟨fun a => max (X a ^ (1 / s)) 1, ?_, fun a => le_max_right _ _, ?_⟩
  · have h1' := hX.rpow hX0 (one_div_pos.2 hs)
    rw [one_div_one_div] at h1'
    have h2 := osBound_of_le_const (P := P) (X := fun _ => (1 : ℝ)) measurable_const hs one_pos
      (Eventually.of_forall fun _ => le_rfl)
    exact (osBound_max h1' h2).mono_scale (by dsimp [Cs]; linarith)
  filter_upwards [hae] with a ha
  intro R hR e he u g hu hdiv
  have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
  have hR0 : 0 < R := by linarith
  have hXR : X a ≤ R ^ s := by
    have h := (le_max_left _ _).trans hR
    have eq : X a = (X a ^ (1 / s)) ^ s := by
      rw [← Real.rpow_mul (hX0 a), one_div_mul_cancel hs.ne', Real.rpow_one]
    rw [eq]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (hX0 a) _) h hs.le
  have hb1 : R⁻¹ ^ (β * ((d : ℝ) - (s + d) / 2)) ≤
      R ^ (-(min β 1 / 2 * ((d : ℝ) - s))) := by
    rw [Real.inv_rpow hR0.le, ← Real.rpow_neg hR0.le]
    apply Real.rpow_le_rpow_of_exponent_le hR1
    have := mul_le_mul_of_nonneg_right (min_le_left β 1) hds.le
    linarith
  have hb2 : X a * R⁻¹ ^ ((s + d) / 2) ≤
      R ^ (-(min β 1 / 2 * ((d : ℝ) - s))) := by
    calc X a * R⁻¹ ^ ((s + d) / 2) ≤ R ^ s * R ^ (-((s + d) / 2)) :=
          mul_le_mul hXR (by rw [Real.inv_rpow hR0.le, ← Real.rpow_neg hR0.le])
            (Real.rpow_nonneg (inv_nonneg.2 hR0.le) _) (Real.rpow_nonneg hR0.le _)
      _ = R ^ (-(((d : ℝ) - s) / 2)) := by rw [← Real.rpow_add hR0]; congr 1; ring
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le hR1
        have := mul_le_mul_of_nonneg_right (min_le_right β 1) hds.le
        linarith
  have hzero : H01 (ball (0 : Vec d) (1 / 2))
      (fun x => dot e x - dot e x) (fun _ => e - e) := by
    simpa only [sub_self] using H01_zero (ball (0 : Vec d) (1 / 2))
  have hconst := (hasWeakDivergence_const_field ((homogenizedMatrix P).mulVec e)).mono'
    (subset_univ (ball (0 : Vec d) (1 / 2)))
  have hbound := ha R⁻¹ (inv_pos.mpr hR0) (inv_le_one_of_one_le₀ hR1)
    (fun x => dot e x) (fun _ => e) (affine_memW1p e _)
    u (fun x => dot e x) g (fun _ => e) hu (by simpa only [inv_inv] using hdiv) hzero hconst
  have : IsProbabilityMeasure (PDE.normalizedVolumeOn (ball (0 : Vec d) (1 / 2))) :=
    PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top
      (volume_ball_pos_of_pos 0 (by positivity))
      (lt_top_iff_ne_top.2 (volume_ball_ne_top_of_pos 0 (by positivity)))
  have hnorm : PDE.eLpMeanNormOn (ball (0 : Vec d) (1 / 2)) (ENNReal.ofReal (2 + 1))
      (fun _ => euclideanNorm e) = 1 := by
    rw [he, PDE.eLpMeanNormOn, eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero _),
      measure_univ]
    simp
  rw [hnorm] at hbound
  simp only [one_pow, mul_one, inv_inv] at hbound
  refine hbound.trans ?_
  rw [← ENNReal.ofReal_mul hC₁.le]
  apply ENNReal.ofReal_le_ofReal
  have : R⁻¹ ^ (β * ((d : ℝ) - (s + d) / 2)) + X a * R⁻¹ ^ ((s + d) / 2) ≤
      2 * R ^ (-(min β 1 / 2 * ((d : ℝ) - s))) := by linarith
  nlinarith

end QSH
