import QuantitativeStochasticHomogenization.AppC.GehringBallEstimates

/-!
# Continuity in the radius of integrals over balls

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*.
Spheres are null sets (`volume_sphere_eq_zero`), so `r ↦ ∫_{B_r(x)} Ψ_r` is continuous by dominated
convergence (`continuousAt_setIntegral_ball`). For `F ∈ L²(ℝ^d)` the normalized norm
`r ↦ ‖F‖_{L̲²(B_r(z))}` is continuous on `(0, ∞)` (`continuousAt_eLpMeanNormOn_ball`): this is the
continuity of `r ↦ E(z, r)` used for the stopping radius (C.8) in the proof of Lemma C.4, and the
continuity in the radius used in Lemma 7.6.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

theorem volume_real_ball_eq_pow_mul (x : Vec d) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = r ^ d * volume.real (ball (0 : Vec d) 1) := by
  rw [measureReal_def, measureReal_def, ball_eq_euclideanBall x hr,
    ball_eq_euclideanBall 0 one_pos, PDE.volume_euclideanBall_eq_unit_mul_of_pos x hr,
    PDE.volume_euclideanBall_eq_unit_mul_of_pos 0 one_pos, one_pow, ENNReal.ofReal_one, one_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

theorem continuous_euclideanNorm_of_vec : Continuous (euclideanNorm : Vec d → ℝ) := by
  unfold euclideanNorm euclideanSq dot
  exact Real.continuous_sqrt.comp (by fun_prop)

/-- A Euclidean sphere is a null set. -/
theorem volume_sphere_eq_zero (x : Vec d) {r : ℝ} (hr : 0 < r) :
    volume {y : Vec d | euclideanNorm (y - x) = r} = 0 := by
  set S := {y : Vec d | euclideanNorm (y - x) = r} with hSdef
  have hSm : MeasurableSet S :=
    measurableSet_eq_fun (continuous_euclideanNorm_of_vec.comp
      (continuous_id.sub continuous_const)).measurable measurable_const
  have hSsub : S ⊆ ball x (2 * r) := fun y hy => by
    show euclideanNorm (y - x) < 2 * r
    rw [show euclideanNorm (y - x) = r from hy]
    linarith
  have hSt : volume S ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_ne_top' x (2 * r)) (measure_mono hSsub)
  have hdisj : Disjoint (ball x r) S := Set.disjoint_left.2 fun y hy hyS =>
    (ne_of_lt (show euclideanNorm (y - x) < r from hy)) (show euclideanNorm (y - x) = r from hyS)
  have hbound : ∀ ε : ℝ, 0 < ε →
      volume.real S ≤ r ^ d * volume.real (ball (0 : Vec d) 1) * ((1 + ε) ^ d - 1) := by
    intro ε hε
    have hr' : 0 < r * (1 + ε) := by positivity
    have h1 : volume.real (ball x r) + volume.real S = volume.real (ball x r ∪ S) :=
      (measureReal_union hdisj hSm (volume_ball_ne_top' x r) hSt).symm
    have hsub : ball x r ∪ S ⊆ ball x (r * (1 + ε)) := by
      refine Set.union_subset (fun y hy => ?_) (fun y hy => ?_)
      · show euclideanNorm (y - x) < r * (1 + ε)
        have : euclideanNorm (y - x) < r := hy
        nlinarith
      · show euclideanNorm (y - x) < r * (1 + ε)
        rw [show euclideanNorm (y - x) = r from hy]
        nlinarith
    have h2 : volume.real (ball x r ∪ S) ≤ volume.real (ball x (r * (1 + ε))) :=
      measureReal_mono hsub (volume_ball_ne_top' x _)
    rw [volume_real_ball_eq_pow_mul x hr, volume_real_ball_eq_pow_mul x hr', mul_pow] at *
    nlinarith
  have hlim : Filter.Tendsto (fun ε : ℝ => r ^ d * volume.real (ball (0 : Vec d) 1) *
      ((1 + ε) ^ d - 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : Continuous fun ε : ℝ => r ^ d * volume.real (ball (0 : Vec d) 1) *
        ((1 + ε) ^ d - 1) := by fun_prop
    have := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  have h0 : volume.real S ≤ 0 :=
    ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => hbound ε hε)
  have h00 : volume.real S = 0 := le_antisymm h0 measureReal_nonneg
  exact (measureReal_eq_zero_iff hSt).1 h00

/-- Continuity in the radius of `∫_{B_r(x)} Ψ_r` by dominated convergence (spheres are null). -/
theorem continuousAt_setIntegral_ball {x : Vec d} {r₀ : ℝ} (hr₀ : 0 < r₀) {Ψ : ℝ → Vec d → ℝ}
    {B : Vec d → ℝ} (hmeas : ∀ r, AEStronglyMeasurable (Ψ r) volume)
    (hcont : ∀ y, ContinuousAt (fun r => Ψ r y) r₀)
    (hbound : ∀ᶠ r in nhds r₀, ∀ y, ‖Ψ r y‖ ≤ B y) (hB : IntegrableOn B (ball x (r₀ + 1))) :
    ContinuousAt (fun r => ∫ y in ball x r, Ψ r y) r₀ := by
  have e : (fun r => ∫ y in ball x r, Ψ r y) = fun r => ∫ y, (ball x r).indicator (Ψ r) y :=
    funext fun r => (integral_indicator (measurableSet_ball x r)).symm
  rw [e]
  refine continuousAt_of_dominated (bound := (ball x (r₀ + 1)).indicator B) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun r => (hmeas r).indicator (measurableSet_ball x r)
  · filter_upwards [hbound, Ioo_mem_nhds (by linarith : r₀ - 1 < r₀)
      (by linarith : r₀ < r₀ + 1)] with r hr hr1
    refine Filter.Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ ball x r
    · have hy1 : y ∈ ball x (r₀ + 1) :=
        lt_trans (show euclideanNorm (y - x) < r from hy) hr1.2
      rw [indicator_of_mem hy, indicator_of_mem hy1]
      exact hr y
    · rw [indicator_of_notMem hy, norm_zero]
      by_cases hy1 : y ∈ ball x (r₀ + 1)
      · rw [indicator_of_mem hy1]
        exact (norm_nonneg _).trans (hr y)
      · rw [indicator_of_notMem hy1]
  · exact (integrable_indicator_iff (measurableSet_ball x _)).2 hB
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_sphere_eq_zero x hr₀)] with y hy
    have hy' : euclideanNorm (y - x) ≠ r₀ := hy
    rcases lt_or_gt_of_ne hy' with hlt | hgt
    · refine (hcont y).congr ?_
      filter_upwards [Ioi_mem_nhds hlt] with r hr
      exact (indicator_of_mem (show y ∈ ball x r from hr) _).symm
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Iio_mem_nhds hgt] with r hr
      have hyn : y ∉ ball x r := fun h =>
        absurd (show euclideanNorm (y - x) < r from h) (not_lt.2 (le_of_lt hr))
      exact (indicator_of_notMem hyn _).symm

/-- For `F ∈ L²(ℝ^d)`, `r ↦ ‖F‖_{L̲²(B_r(z))}` is continuous on `(0, ∞)`. -/
theorem continuousAt_eLpMeanNormOn_ball {F : Vec d → ℝ} (hFm : Measurable F)
    (hfin : ∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ) ≠ ⊤) (z : Vec d) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ContinuousAt (fun r => PDE.eLpMeanNormOn (ball z r) 2 F) r₀ := by
  have hsq : ∀ x, ‖F x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (F x ^ 2) := fun x => by
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      Real.rpow_two, sq_abs]
  have hint : Integrable (fun x => F x ^ 2) volume := by
    refine ⟨(hFm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => sq_nonneg (F x))]
    simp_rw [← hsq]
    exact hfin.lt_top
  have hV1 : 0 < volume.real (ball (0 : Vec d) 1) :=
    ENNReal.toReal_pos (volume_ball_ne_zero' 0 one_pos) (volume_ball_ne_top' _ _)
  set m : ℝ → ℝ := fun r =>
    ((r ^ d * volume.real (ball (0 : Vec d) 1))⁻¹ * ∫ y in ball z r, F y ^ 2) ^ ((1 : ℝ) / 2)
    with hm
  have hI : ContinuousAt (fun r => ∫ y in ball z r, F y ^ 2) r₀ :=
    continuousAt_setIntegral_ball hr₀ (Ψ := fun _ y => F y ^ 2) (B := fun y => F y ^ 2)
      (fun _ => (hFm.pow_const 2).aestronglyMeasurable) (fun _ => continuousAt_const)
      (Filter.Eventually.of_forall fun r y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
      hint.integrableOn
  have hmc : ContinuousAt m r₀ := by
    refine ContinuousAt.rpow_const ?_ (Or.inr (by norm_num))
    refine ContinuousAt.mul ?_ hI
    exact ((continuous_pow d).continuousAt.mul continuousAt_const).inv₀
      (mul_pos (pow_pos hr₀ d) hV1).ne'
  refine (ENNReal.continuous_ofReal.continuousAt.comp hmc).congr ?_
  filter_upwards [Ioi_mem_nhds hr₀] with r hr
  have hN := eLpMeanNormOn_rpow_eq (U := ball z r) (s := 2) two_pos hFm.aestronglyMeasurable
  rw [ENNReal.ofReal_ofNat] at hN
  have hInt : ∫⁻ x in ball z r, ‖F x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ y in ball z r, F y ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (Filter.Eventually.of_forall fun x => sq_nonneg (F x))]
    exact lintegral_congr fun x => hsq x
  have hVol : (volume (ball z r))⁻¹ =
      ENNReal.ofReal (r ^ d * volume.real (ball (0 : Vec d) 1))⁻¹ := by
    rw [← volume_real_ball_eq_pow_mul z hr, measureReal_def,
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos (volume_ball_ne_zero' z hr)
        (volume_ball_ne_top' z r)), ENNReal.ofReal_toReal (volume_ball_ne_top' z r)]
  have hinv0 : 0 ≤ (r ^ d * volume.real (ball (0 : Vec d) 1))⁻¹ :=
    inv_nonneg.mpr (mul_pos (pow_pos hr d) hV1).le
  rw [hInt, hVol, ← ENNReal.ofReal_mul hinv0] at hN
  simp only [Function.comp_apply, hm]
  rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hinv0 (setIntegral_nonneg (measurableSet_ball z r)
      fun x _ => sq_nonneg (F x))) (by norm_num), ← hN, ← ENNReal.rpow_mul,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]

end QSH
