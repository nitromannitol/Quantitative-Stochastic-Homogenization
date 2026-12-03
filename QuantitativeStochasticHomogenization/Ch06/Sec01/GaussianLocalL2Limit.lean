import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianPolynomialGrowth
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatFormulaLocal

/-!
# Gaussian convolution of a local L² limit

Uniform Gaussian mass at twice the convolution time controls the tails. On each
ball the convolution is continuous for L² convergence.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem euclideanHeatKernel_eq_mul_double {t : ℝ} (ht : 0 < t) (z : Vec d) :
    euclideanHeatKernel t z =
      (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-euclideanSq z / (8 * t)) *
        euclideanHeatKernel (2 * t) z := by
  unfold euclideanHeatKernel
  have htime : 4 * Real.pi * (2 * t) = 2 * (4 * Real.pi * t) := by ring
  rw [htime, Real.mul_rpow (x := (2 : ℝ)) (y := 4 * Real.pi * t)
    (by norm_num) (by positivity)]
  have hpow :
      (2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by norm_num), show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring,
      Real.rpow_zero]
  have hexp :
      Real.exp (-euclideanSq z / (4 * (2 * t))) *
        Real.exp (-euclideanSq z / (8 * t)) = Real.exp (-euclideanSq z / (4 * t)) := by
    rw [← Real.exp_add]
    congr 1
    rw [show 4 * (2 * t) = 8 * t by ring]
    field_simp
    ring
  calc
    _ = ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(d : ℝ) / 2)) *
        (4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
        (Real.exp (-euclideanSq z / (4 * (2 * t))) *
          Real.exp (-euclideanSq z / (8 * t))) := by rw [hpow, hexp, one_mul]
    _ = _ := by ring

private theorem gaussian_pairing_on_ball_le {t R : ℝ} (ht : 0 < t) (x : Vec d)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (ball 0 R))) :
    (∫ y in ball 0 R, euclideanHeatKernel t (x - y) * |f y|) ≤
      (4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
        (eLpNorm f 2 (volume.restrict (ball 0 R)) *
          volume (ball (0 : Vec d) R) ^ (1 / 2 : ℝ)).toReal := by
  let μ : Measure (Vec d) := volume.restrict (ball 0 R)
  let C := (4 * Real.pi * t) ^ (-(d : ℝ) / 2)
  have hV : volume (ball (0 : Vec d) R) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (volume_ball_zero_lt_top R).ne
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (volume_ball_zero_lt_top R).ne
  have hf₁ : Integrable f μ := hf.integrable (by norm_num)
  have hbound : ∀ y : Vec d, euclideanHeatKernel t (x - y) ≤ C := by
    intro y
    unfold euclideanHeatKernel
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (euclideanSq_nonneg _)) (by positivity)))
  calc
    _ ≤ ∫ y, C * ‖f y‖ ∂μ := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun y =>
        mul_nonneg (euclideanHeatKernel_nonneg ht.le _) (abs_nonneg _))
        (hf₁.norm.const_mul C) (Eventually.of_forall fun y => ?_)
      change euclideanHeatKernel t (x - y) * |f y| ≤ C * ‖f y‖
      rw [Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hbound y) (abs_nonneg _)
    _ = C * (eLpNorm f 1 μ).toReal := by
      rw [integral_const_mul, integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable,
        eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono
        (ENNReal.mul_ne_top hf.eLpNorm_ne_top hV) ?_) (by dsimp [C]; positivity)
      simpa [μ, Measure.restrict_apply_univ, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num] using
        (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num)
          hf.aestronglyMeasurable)

/-- Gaussian convolution commutes with local L² limits under uniform larger-time Gaussian mass
bounds on the differences. -/
theorem tendsto_heatConv_of_local_L2 {u : Vec d → ℝ} {v : ℕ → Vec d → ℝ}
    {t B : ℝ} (ht : 0 < t) (_hB : 0 ≤ B) (x : Vec d)
    (hu : Integrable fun y => euclideanHeatKernel t (x - y) * u y)
    (hv : ∀ m, Integrable fun y => euclideanHeatKernel t (x - y) * v m y)
    (hd : ∀ m R, MemLp (fun y => v m y - u y) 2 (volume.restrict (ball 0 R)))
    (hlim : ∀ R, Tendsto (fun m => eLpNorm (fun y => v m y - u y) 2
      (volume.restrict (ball 0 R))) atTop (𝓝 0))
    (hmass : ∀ m, Integrable (fun y =>
      euclideanHeatKernel (2 * t) (x - y) * |v m y - u y|) ∧
      ∫ y, euclideanHeatKernel (2 * t) (x - y) * |v m y - u y| ≤ B) :
    Tendsto (fun m => heatConv t (v m) x) atTop (𝓝 (heatConv t u x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C := (2 : ℝ) ^ ((d : ℝ) / 2)
  have hC : 0 < C := by dsimp [C]; positivity
  have hexp : Tendsto (fun a : ℝ => C * Real.exp (-a) * B) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C).mul_const B
  obtain ⟨a, ha, he⟩ := ((hexp.eventually (Iio_mem_nhds (half_pos hε))).and
    (eventually_ge_atTop (0 : ℝ))).exists
  let R := euclideanNorm x + Real.sqrt (8 * t * a)
  have ha0 : 0 ≤ 8 * t * a := by positivity
  have hfar (y : Vec d) (hy : y ∉ ball (0 : Vec d) R) :
      euclideanHeatKernel t (x - y) ≤ C * Real.exp (-a) *
        euclideanHeatKernel (2 * t) (x - y) := by
    have hyR : R ≤ euclideanNorm y := by
      simpa [ball, sub_zero, not_lt] using hy
    have htri := euclideanNorm_add_le x (y - x)
    rw [add_comm x, sub_add_cancel] at htri
    have hsymm : euclideanNorm (y - x) = euclideanNorm (x - y) := by
      simp only [euclideanNorm, euclideanSq, dot, Pi.sub_apply, ← pow_two]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsymm] at htri
    have hyx : Real.sqrt (8 * t * a) ≤ euclideanNorm (x - y) := by
      dsimp [R] at hyR
      linarith
    have hsq : 8 * t * a ≤ euclideanSq (x - y) := by
      rw [euclideanSq_eq_euclideanNorm_sq, ← Real.sq_sqrt ha0]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hyx 2
    have ht8 : 0 < 8 * t := by positivity
    have hle : a ≤ euclideanSq (x - y) / (8 * t) :=
      (le_div_iff₀ ht8).2 (by linarith only [hsq])
    rw [euclideanHeatKernel_eq_mul_double ht, neg_div]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hle)) hC.le)
        (euclideanHeatKernel_nonneg (by positivity) _)
  let V : ℝ≥0∞ := volume (ball (0 : Vec d) R) ^ (1 / 2 : ℝ)
  have hV : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (volume_ball_zero_lt_top R).ne
  have hn : Tendsto (fun m => (4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
      (eLpNorm (fun y => v m y - u y) 2 (volume.restrict (ball 0 R)) * V).toReal)
      atTop (𝓝 0) := by
    have h₁ := ENNReal.Tendsto.mul_const (hlim R) (Or.inr hV)
    have h₂ := (ENNReal.tendsto_toReal (a := 0) ENNReal.zero_ne_top).comp
      (by simpa only [zero_mul] using h₁)
    simpa only [Function.comp_apply, ENNReal.toReal_zero, mul_zero] using
      h₂.const_mul ((4 * Real.pi * t) ^ (-(d : ℝ) / 2))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hn.eventually (Iio_mem_nhds (half_pos hε)))
  refine ⟨N, fun m hm => ?_⟩
  change |heatConv t (v m) x - heatConv t u x| < ε
  unfold heatConv
  rw [← integral_sub (hv m) hu]
  let f : Vec d → ℝ := fun y => euclideanHeatKernel t (x - y) * |v m y - u y|
  have hF : Integrable f := ((hv m).sub hu).abs.congr (Eventually.of_forall fun y => by
    change |euclideanHeatKernel t (x - y) * v m y -
      euclideanHeatKernel t (x - y) * u y| =
        euclideanHeatKernel t (x - y) * |v m y - u y|
    rw [← mul_sub, abs_mul, abs_of_nonneg (euclideanHeatKernel_nonneg ht.le _)])
  have hInt :
      |∫ y, euclideanHeatKernel t (x - y) * v m y - euclideanHeatKernel t (x - y) * u y| ≤
        ∫ y, f y := by
    refine abs_integral_le_integral_abs.trans_eq (integral_congr_ae (Eventually.of_forall fun y => ?_))
    dsimp only [f]
    rw [← mul_sub, abs_mul, abs_of_nonneg (euclideanHeatKernel_nonneg ht.le _)]
  have hnear := gaussian_pairing_on_ball_le ht x (hd m R)
  have htail :
      ∫ y in (ball (0 : Vec d) R)ᶜ, f y ≤ C * Real.exp (-a) * B := by
    calc
      _ ≤ ∫ y in (ball (0 : Vec d) R)ᶜ,
          (C * Real.exp (-a)) * (euclideanHeatKernel (2 * t) (x - y) * |v m y - u y|) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun y =>
          mul_nonneg (euclideanHeatKernel_nonneg ht.le _) (abs_nonneg _))
          ((hmass m).1.const_mul _).integrableOn ?_
        filter_upwards [ae_restrict_mem (measurableSet_ball_zero R).compl] with y hy
        dsimp only [f]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hfar y hy) (abs_nonneg _)
      _ ≤ _ := by
        rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (hmass m).2) (by positivity)
        exact setIntegral_le_integral (hmass m).1
          (Eventually.of_forall fun y => mul_nonneg
            (euclideanHeatKernel_nonneg (by positivity) _) (abs_nonneg _))
  have hsplit := integral_add_compl (measurableSet_ball_zero R) hF
  have hm' := hN m hm
  exact hInt.trans_lt (by rw [← hsplit]; dsimp [f] at htail ⊢; linarith)

private theorem integrable_gaussian_mul_of_lintegral_bound {f : Vec d → ℝ} (hf : Measurable f)
    {t : ℝ} (ht : 0 < t) {x : Vec d} {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hbound : ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (euclideanHeatKernel t (x - y)) ≤ B) :
    Integrable (fun y => euclideanHeatKernel t (x - y) * |f y|) ∧
      (∫ y, euclideanHeatKernel t (x - y) * |f y|) ≤ B.toReal := by
  let g : Vec d → ℝ := fun y => euclideanHeatKernel t (x - y) * |f y|
  have hg : Measurable g := ((continuous_euclideanHeatKernel t).measurable.comp
    (measurable_const.sub measurable_id)).mul hf.abs
  have hg0 (y : Vec d) : 0 ≤ g y := mul_nonneg
    (euclideanHeatKernel_nonneg ht.le _) (abs_nonneg _)
  have hmass : (∫⁻ y, ENNReal.ofReal (g y)) ≤ B := by
    refine (le_of_eq (lintegral_congr fun y => ?_)).trans hbound
    dsimp [g]
    rw [ENNReal.ofReal_mul (euclideanHeatKernel_nonneg ht.le _), Real.enorm_eq_ofReal_abs, mul_comm]
  have hmass' : (∫⁻ y, ‖g y‖ₑ) ≤ B := by
    simpa only [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hg0 _)] using hmass
  have hi : Integrable g := ⟨hg.aestronglyMeasurable, lt_of_le_of_lt hmass' (lt_top_iff_ne_top.mpr hB)⟩
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg0) hg.aestronglyMeasurable]
  exact ENNReal.toReal_mono hB hmass

/-- Polynomial growth of the absolute ball masses gives integrability of the Gaussian pairing. -/
theorem integrable_heatKernel_mul_of_ball_mass {f : Vec d → ℝ} (hf : Measurable f)
    {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M) (x : Vec d) (n : ℕ)
    (hball : ∀ R : ℝ, 1 ≤ R → ∫⁻ y in ball 0 R, ‖f y‖ₑ ≤ ENNReal.ofReal (M * R ^ n)) :
    Integrable (fun y => euclideanHeatKernel t (x - y) * f y) := by
  obtain ⟨B, hB, hb⟩ := exists_lintegral_mul_heatKernel_le_of_ball_mass n hM ht x
  have hi := (integrable_gaussian_mul_of_lintegral_bound hf ht hB (hb hf.enorm hball)).1
  have hm : Measurable (fun y : Vec d => euclideanHeatKernel t (x - y) * f y) :=
    ((continuous_euclideanHeatKernel t).measurable.comp
    (measurable_const.sub measurable_id)).mul hf
  refine (integrable_norm_iff hm.aestronglyMeasurable).mp ?_
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (euclideanHeatKernel_nonneg ht.le _)] using hi

/-- Local L² convergence and uniform polynomial growth of absolute ball masses give convergence
of the Gaussian convolutions at every positive time and center. -/
theorem tendsto_heatConv_of_local_L2_of_ball_mass {u : Vec d → ℝ} {v : ℕ → Vec d → ℝ}
    (hu : Measurable u) (hv : ∀ m, Measurable (v m)) {t M : ℝ} (ht : 0 < t)
    (hM : 0 ≤ M) (x : Vec d) (n : ℕ)
    (hd : ∀ m R, MemLp (fun y => v m y - u y) 2 (volume.restrict (ball 0 R)))
    (hlim : ∀ R, Tendsto (fun m => eLpNorm (fun y => v m y - u y) 2
      (volume.restrict (ball 0 R))) atTop (𝓝 0))
    (hballu : ∀ R : ℝ, 1 ≤ R → ∫⁻ y in ball 0 R, ‖u y‖ₑ ≤ ENNReal.ofReal (M * R ^ n))
    (hballv : ∀ m (R : ℝ), 1 ≤ R →
      ∫⁻ y in ball 0 R, ‖v m y‖ₑ ≤ ENNReal.ofReal (M * R ^ n)) :
    Tendsto (fun m => heatConv t (v m) x) atTop (𝓝 (heatConv t u x)) := by
  obtain ⟨B', hB', hb'⟩ := exists_lintegral_mul_heatKernel_le_of_ball_mass n
    (show 0 ≤ 2 * M by positivity) (show 0 < 2 * t by positivity) x
  refine tendsto_heatConv_of_local_L2 ht (B := B'.toReal) ENNReal.toReal_nonneg x
    (integrable_heatKernel_mul_of_ball_mass hu ht hM x n hballu)
    (fun m => integrable_heatKernel_mul_of_ball_mass (hv m) ht hM x n (hballv m))
    hd hlim fun m => ?_
  have hfm := (hv m).sub hu
  refine integrable_gaussian_mul_of_lintegral_bound hfm (by positivity) hB' (hb' hfm.enorm ?_)
  intro R hR
  calc ∫⁻ y in ball 0 R, ‖v m y - u y‖ₑ
      ≤ ∫⁻ y in ball 0 R, ‖v m y‖ₑ + ‖u y‖ₑ := lintegral_mono fun _ => enorm_sub_le
    _ = (∫⁻ y in ball 0 R, ‖v m y‖ₑ) + (∫⁻ y in ball 0 R, ‖u y‖ₑ) :=
      lintegral_add_left (hv m).enorm _
    _ ≤ ENNReal.ofReal (M * R ^ n) + ENNReal.ofReal (M * R ^ n) :=
      add_le_add (hballv m R hR) (hballu R hR)
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end QSH
