import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatFormulaSmallTime

/-!
# A local small-time heat Hessian bound

A heat Hessian time window on a ball is controlled by the local L² norm of the input
on a ball enlarged by one and a Gaussian envelope for its far field.

This is the near part of Step 2 of Lemma 6.1 in Armstrong, Kuusi and Mourrat, *Quantitative
Stochastic Homogenization and Large-Scale Regularity*. With `f₁ = 1_{B_{ρ+1}} f`, the window
`∫_{ε₁}^{ε₂} ∂ᵢ∂ⱼΦ_t * f₁ dt` is `∂ᵢ∂ⱼG * (Φ_{ε₂} − Φ_{ε₁}) * f₁`, bounded in `L²` by Plancherel's
formula as in (6.12) (`eLpNorm_heatHessianWindow_le`), and `‖Φ_{ε₂} * f₁ − Φ_{ε₁} * f₁‖₂ ≤ 2‖f₁‖₂`.

Difference of form (lc-chk3, ra77 F1): the print's Green representation on `B3` with principal
values and the boundary residual `R` (AKM 15460-15548) is made on `ℝ^d`, where `R ≡ 0`, with the
whole-space Fourier multiplier of the print's own proof of (6.12).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem abs_heatHessianConv_far_le_envelope {f : Vec d → ℝ} {A M ρ : ℝ}
    (hA0 : 0 ≤ A)
    (hA : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ i j : Fin d, ∀ z : Vec d,
      1 ≤ euclideanNorm z →
        |coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel t)) z| ≤
          A * euclideanHeatKernel 4 z)
    (hM : ∀ x : Vec d, euclideanNorm x ≤ ρ →
      Integrable (fun y => euclideanHeatKernel 4 (x - y) * |f y|) ∧
        ∫ y, euclideanHeatKernel 4 (x - y) * |f y| ≤ M)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (i j : Fin d) {x : Vec d}
    (hx : euclideanNorm x ≤ ρ) :
    |heatHessianConv t i j ((ball (0 : Vec d) (ρ + 1))ᶜ.indicator f) x| ≤ A * M := by
  have hint := (hM x hx).1
  calc |heatHessianConv t i j ((ball (0 : Vec d) (ρ + 1))ᶜ.indicator f) x|
      ≤ ∫ y, A * (euclideanHeatKernel 4 (x - y) * |f y|) := by
        refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
          (Eventually.of_forall fun y => abs_nonneg _) (hint.const_mul A)
          (Eventually.of_forall fun y => ?_))
        simp only
        by_cases hy : y ∈ ball (0 : Vec d) (ρ + 1)
        · rw [indicator_of_notMem (show y ∉ (ball (0 : Vec d) (ρ + 1))ᶜ from fun h => h hy),
            mul_zero, abs_zero]
          exact mul_nonneg hA0 (mul_nonneg (euclideanHeatKernel_nonneg (by norm_num) _)
            (abs_nonneg _))
        · rw [indicator_of_mem hy, abs_mul, ← mul_assoc]
          have hdist : 1 ≤ euclideanNorm (x - y) :=
            one_le_euclideanNorm_sub hx hy
          exact mul_le_mul_of_nonneg_right (hA t ht ht1 i j _ hdist) (abs_nonneg _)
    _ = A * ∫ y, euclideanHeatKernel 4 (x - y) * |f y| := integral_const_mul _ _
    _ ≤ A * M := mul_le_mul_of_nonneg_left (hM x hx).2 hA0

/-- Small-time Hessian windows on a ball obey a local L² bound with a Gaussian tail. -/
theorem exists_eLpNorm_heatHessianWindow_smallTime_ball_le (d : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (ρ : ℝ) {f : Vec d → ℝ}, Measurable f →
      MemLp f 2 (volume.restrict (ball 0 (ρ + 1))) → HasGaussianMoments f →
      ∀ {M : ℝ}, 0 ≤ M →
        (∀ x : Vec d, euclideanNorm x ≤ ρ →
          Integrable (fun y => euclideanHeatKernel 4 (x - y) * |f y|) ∧
            ∫ y, euclideanHeatKernel 4 (x - y) * |f y| ≤ M) →
        ∀ {ε₁ ε₂ : ℝ}, 0 < ε₁ → ε₁ ≤ ε₂ → ε₂ ≤ 1 → ∀ i j : Fin d,
          eLpNorm (heatHessianWindow ε₁ ε₂ i j f) 2 (volume.restrict (ball 0 ρ)) ≤
            2 * eLpNorm f 2 (volume.restrict (ball 0 (ρ + 1))) +
              ENNReal.ofReal (A * M) * volume (ball (0 : Vec d) ρ) ^ ((1 : ℝ) / 2) := by
  obtain ⟨A, hA0, hA⟩ := exists_heatHessian_far_le d
  refine ⟨A, hA0, ?_⟩
  intro ρ f hfm hloc hf M hM0 hM ε₁ ε₂ hε₁ hε hε₂ i j
  set U := ball (0 : Vec d) (ρ + 1) with hU
  have hUm : MeasurableSet U := measurableSet_ball_zero _
  set f₁ := U.indicator f with hf₁
  set f₂ := Uᶜ.indicator f with hf₂
  have hsum : f = f₁ + f₂ := (indicator_self_add_compl U f).symm
  have hf₁m : Measurable f₁ := hfm.indicator hUm
  have hf₂m : Measurable f₂ := hfm.indicator hUm.compl
  have hf₁2 : MemLp f₁ 2 volume := (memLp_indicator_iff_restrict hUm).2 hloc
  have hf₁mom := hasGaussianMoments_of_memLp hf₁m hf₁2
  have hf₂mom : HasGaussianMoments f₂ := hf.mono hf₂m fun y => by
    simpa only [Real.norm_eq_abs] using norm_indicator_le_norm_self (s := Uᶜ) (f := f) (a := y)
  have hsplit : heatHessianWindow ε₁ ε₂ i j f =
      heatHessianWindow ε₁ ε₂ i j f₁ + heatHessianWindow ε₁ ε₂ i j f₂ := by
    funext x
    rw [Pi.add_apply, ← heatHessianWindow_add_of_moments hf₁mom hf₂mom hf₁m hf₂m hε₁ i j x,
      ← hsum]
  have hnear : eLpNorm (heatHessianWindow ε₁ ε₂ i j f₁) 2
      (volume.restrict (ball 0 ρ)) ≤ 2 * eLpNorm f 2 (volume.restrict U) := by
    calc eLpNorm (heatHessianWindow ε₁ ε₂ i j f₁) 2 (volume.restrict (ball 0 ρ))
        ≤ eLpNorm (heatHessianWindow ε₁ ε₂ i j f₁) 2 volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ eLpNorm (fun x => heatConv ε₂ f₁ x - heatConv ε₁ f₁ x) 2 volume :=
          eLpNorm_heatHessianWindow_le hε₁ hε i j hf₁m hf₁2
      _ ≤ eLpNorm (heatConv ε₂ f₁) 2 volume + eLpNorm (heatConv ε₁ f₁) 2 volume :=
          eLpNorm_sub_le (by norm_num)
      _ ≤ eLpNorm f₁ 2 volume + eLpNorm f₁ 2 volume := add_le_add
          (eLpNorm_heatConv_le (lt_of_lt_of_le hε₁ hε) hf₁m)
          (eLpNorm_heatConv_le hε₁ hf₁m)
      _ = 2 * eLpNorm f 2 (volume.restrict U) := by
          rw [hf₁, eLpNorm_indicator_eq_eLpNorm_restrict hUm, two_mul]
  have hfar : eLpNorm (heatHessianWindow ε₁ ε₂ i j f₂) 2
      (volume.restrict (ball 0 ρ)) ≤ ENNReal.ofReal (A * M) *
        volume (ball (0 : Vec d) ρ) ^ ((1 : ℝ) / 2) := by
    have hbd : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) ρ)),
        ‖heatHessianWindow ε₁ ε₂ i j f₂ x‖ ≤ A * M := by
      filter_upwards [ae_restrict_mem (measurableSet_ball_zero ρ)] with x hx
      have hx' : euclideanNorm (x - 0) < ρ := hx
      rw [sub_zero] at hx'
      have hb := norm_setIntegral_le_of_norm_le_const (s := Icc ε₁ ε₂)
        (f := fun t => heatHessianConv t i j f₂ x) (C := A * M)
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
        (fun t ht => by
          rw [Real.norm_eq_abs, hf₂, hU]
          exact abs_heatHessianConv_far_le_envelope hA0 hA hM
            (lt_of_lt_of_le hε₁ ht.1) (ht.2.trans hε₂) i j hx'.le)
      simp only [measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ ε₂ - ε₁)] at hb
      calc ‖heatHessianWindow ε₁ ε₂ i j f₂ x‖ ≤ (A * M) * (ε₂ - ε₁) := hb
        _ ≤ A * M := by nlinarith [mul_nonneg hA0 hM0]
    have h := eLpNorm_le_of_ae_bound (p := 2)
      (stronglyMeasurable_heatHessianWindow hε₁ i j hf₂m).aestronglyMeasurable hbd
    simpa only [Measure.restrict_apply_univ, ENNReal.toReal_ofNat, one_div, mul_comm] using h
  rw [hsplit]
  exact (eLpNorm_add_le (by norm_num)).trans (add_le_add hnear hfar)


/-- Small-time Hessian windows on the unit ball obey a local L² bound with a Gaussian tail. -/
theorem exists_eLpNorm_heatHessianWindow_unitBall_le (d : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {f : Vec d → ℝ}, Measurable f →
      MemLp f 2 (volume.restrict (ball 0 2)) → HasGaussianMoments f →
      ∀ {M : ℝ}, 0 ≤ M →
        (∀ x : Vec d, euclideanNorm x ≤ 1 →
          Integrable (fun y => euclideanHeatKernel 4 (x - y) * |f y|) ∧
            ∫ y, euclideanHeatKernel 4 (x - y) * |f y| ≤ M) →
        ∀ {ε₁ ε₂ : ℝ}, 0 < ε₁ → ε₁ ≤ ε₂ → ε₂ ≤ 1 → ∀ i j : Fin d,
          eLpNorm (heatHessianWindow ε₁ ε₂ i j f) 2 (volume.restrict (ball 0 1)) ≤
            2 * eLpNorm f 2 (volume.restrict (ball 0 2)) +
              ENNReal.ofReal (A * M) * volume (ball (0 : Vec d) 1) ^ ((1 : ℝ) / 2) := by
  obtain ⟨A, hA0, h⟩ := exists_eLpNorm_heatHessianWindow_smallTime_ball_le d
  refine ⟨A, hA0, ?_⟩
  intro f hfm hloc hf M hM0 hM ε₁ ε₂ hε₁ hε hε₂ i j
  have hloc' : MemLp f 2 (volume.restrict (ball 0 ((1 : ℝ) + 1))) := by
    simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using hloc
  simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using
    h 1 hfm hloc' hf hM0 hM hε₁ hε hε₂ i j

end QSH
