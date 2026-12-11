import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatFormulaSmallTimeBound
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatFormulaMiddleTimeBound
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatPotentialOscillation

/-!
# A local bound for a truncated heat Hessian

Splitting a positive-time window at one and at the squared pairing scale combines the local
small-time estimate, the Gaussian middle-time bound, and the pairing estimate at large times.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem eLpNorm_heatHessianWindow_ball_le_of_bound {f : Vec d → ℝ}
    (hf : Measurable f) {a b K ρ : ℝ} (ha : 0 < a) (i j : Fin d)
    (hbound : ∀ x ∈ ball (0 : Vec d) ρ, |heatHessianWindow a b i j f x| ≤ K) :
    eLpNorm (heatHessianWindow a b i j f) 2 (volume.restrict (ball 0 ρ)) ≤
      ENNReal.ofReal K * volume (ball (0 : Vec d) ρ) ^ ((1 : ℝ) / 2) := by
  have hbd : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) ρ)),
      ‖heatHessianWindow a b i j f x‖ ≤ K := by
    filter_upwards [ae_restrict_mem (measurableSet_ball_zero ρ)] with x hx
    rw [Real.norm_eq_abs]
    exact hbound x hx
  have h := eLpNorm_le_of_ae_bound (p := 2)
    (stronglyMeasurable_heatHessianWindow ha i j hf).aestronglyMeasurable hbd
  simpa only [Measure.restrict_apply_univ, ENNReal.toReal_ofNat, one_div, mul_comm] using h

private theorem rpow_pairing_scale_cancel {r κ : ℝ} (hr : 0 < r) :
    r ^ κ * (r ^ 2) ^ (-(κ / 2)) = 1 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
  have h : κ + ((2 : ℕ) : ℝ) * (-(κ / 2)) = 0 := by push_cast; ring
  rw [h, Real.rpow_zero]

private theorem eLpNorm_middleWindow_le {f : Vec d → ℝ} (hfm : Measurable f)
    (hf : HasGaussianMoments f) {R B C₁ C₂ ρ : ℝ} (hR : 1 ≤ R) (hB0 : 0 ≤ B)
    (hC₁ : 0 ≤ C₁) (hC₂ : C₂ = (2 : ℝ) ^ ((d : ℝ) / 2) * 2)
    (hB : ∀ t ∈ Icc (1 : ℝ) (R ^ 2), ∀ x ∈ ball (0 : Vec d) ρ,
      (∫ y, euclideanHeatKernel (2 * t) (x - y) * |f y|) ≤ B) (i j : Fin d) :
    eLpNorm (heatHessianWindow 1 (R ^ 2) i j f) 2 (volume.restrict (ball 0 ρ)) ≤
      ENNReal.ofReal ((C₁ + C₂) * B * Real.log (R ^ 2)) *
        volume (ball (0 : Vec d) ρ) ^ ((1 : ℝ) / 2) := by
  have hR2 : (1 : ℝ) ≤ R ^ 2 := by nlinarith
  have hlog : 0 ≤ Real.log (R ^ 2) := Real.log_nonneg hR2
  apply eLpNorm_heatHessianWindow_ball_le_of_bound hfm (by norm_num) i j
  intro x hx
  have hm := (hf.abs_heatHessianWindow_le_log_at hfm le_rfl hR2 hB0 x
    (fun t ht => hB t ht x hx) i j).2
  simp only [Real.log_one, sub_zero] at hm
  rw [← hC₂] at hm
  calc |heatHessianWindow 1 (R ^ 2) i j f x| ≤ C₂ * B * Real.log (R ^ 2) := hm
    _ ≤ (C₁ + C₂) * B * Real.log (R ^ 2) := by gcongr; linarith

private theorem eLpNorm_largeWindow_le {f : Vec d → ℝ} (hfm : Measurable f)
    {R A κ C₁ C₂ T ρ : ℝ} (hR : 1 ≤ R) (hA0 : 0 ≤ A) (hκ : 0 < κ)
    (hC₂ : 0 ≤ C₂) (i j : Fin d)
    (hL : ∀ x ∈ ball (0 : Vec d) ρ,
      |heatHessianWindow (R ^ 2) T i j f x| ≤
        C₁ / κ * A * R ^ κ * (R ^ 2) ^ (-(κ / 2))) :
    eLpNorm (heatHessianWindow (R ^ 2) T i j f) 2 (volume.restrict (ball 0 ρ)) ≤
      ENNReal.ofReal ((C₁ + C₂) / κ * A) *
        volume (ball (0 : Vec d) ρ) ^ ((1 : ℝ) / 2) := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  apply eLpNorm_heatHessianWindow_ball_le_of_bound hfm (by positivity) i j
  intro x hx
  calc |heatHessianWindow (R ^ 2) T i j f x|
      ≤ C₁ / κ * A * R ^ κ * (R ^ 2) ^ (-(κ / 2)) := hL x hx
    _ = C₁ / κ * A := by rw [mul_assoc, rpow_pairing_scale_cancel hR0, mul_one]
    _ ≤ (C₁ + C₂) / κ * A := by gcongr; linarith

private theorem euclideanNorm_sq_le_sq_of_mem_ball {R ρ : ℝ} (hρ : 0 ≤ ρ) (hR : ρ ≤ R)
    {x : Vec d} (hx : x ∈ ball (0 : Vec d) ρ) : euclideanNorm x ^ 2 ≤ R ^ 2 := by
  have hx' : euclideanNorm (x - 0) < ρ := hx
  rw [sub_zero] at hx'
  have hn := euclideanNorm_nonneg x
  nlinarith

private theorem eLpNorm_add_add_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g h : α → ℝ) :
    eLpNorm ((f + g) + h) 2 μ ≤ (eLpNorm f 2 μ + eLpNorm g 2 μ) + eLpNorm h 2 μ := by
  calc
    eLpNorm ((f + g) + h) 2 μ ≤ eLpNorm (f + g) 2 μ + eLpNorm h 2 μ :=
      eLpNorm_add_le (p := 2) (f := f + g) (g := h) (μ := μ) (by norm_num)
    _ ≤ (eLpNorm f 2 μ + eLpNorm g 2 μ) + eLpNorm h 2 μ :=
      add_le_add (eLpNorm_add_le (p := 2) (f := f) (g := g) (μ := μ)
        (by norm_num)) le_rfl

private theorem eLpNorm_three_heatHessianWindows {f : Vec d → ℝ} (hf : HasGaussianMoments f)
    (hfm : Measurable f) {ε R T ρ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hR : 1 ≤ R ^ 2) (hT : R ^ 2 ≤ T) (i j : Fin d) :
    eLpNorm (heatHessianWindow ε T i j f) 2 (volume.restrict (ball 0 ρ)) ≤
      (eLpNorm (heatHessianWindow ε 1 i j f) 2 (volume.restrict (ball 0 ρ)) +
        eLpNorm (heatHessianWindow 1 (R ^ 2) i j f) 2 (volume.restrict (ball 0 ρ))) +
        eLpNorm (heatHessianWindow (R ^ 2) T i j f) 2 (volume.restrict (ball 0 ρ)) := by
  have hsplit : heatHessianWindow ε T i j f =
      (heatHessianWindow ε 1 i j f + heatHessianWindow 1 (R ^ 2) i j f) +
        heatHessianWindow (R ^ 2) T i j f := by
    funext x
    simp only [Pi.add_apply]
    rw [hf.heatHessianWindow_add hε0 hε1 hR i j hfm x,
      hf.heatHessianWindow_add hε0 (hε1.trans hR) hT i j hfm x]
  rw [hsplit]
  exact eLpNorm_add_add_le _ _ _ _

/-- A uniform truncated heat Hessian bound on a ball for times at least one. -/
theorem exists_eLpNorm_heatHessianWindow_ball_truncation_le_of_one_le (d : ℕ) :
    ∃ C₀ C : ℝ, 0 ≤ C₀ ∧ 0 ≤ C ∧
      ∀ (ρ : ℝ), 1 ≤ ρ → ∀ {f : Vec d → ℝ}, Measurable f →
        MemLp f 2 (volume.restrict (ball 0 (ρ + 1))) → HasGaussianMoments f →
        ∀ {M B R₀ A κ : ℝ}, 0 ≤ M → 0 ≤ B → ρ ≤ R₀ → 0 ≤ A → 0 < κ →
          (∀ x : Vec d, euclideanNorm x ≤ ρ →
            Integrable (fun y => euclideanHeatKernel 4 (x - y) * |f y|) ∧
              ∫ y, euclideanHeatKernel 4 (x - y) * |f y| ≤ M) →
          (∀ t ∈ Icc (1 : ℝ) (R₀ ^ 2), ∀ x ∈ ball (0 : Vec d) ρ,
            Integrable (fun y => euclideanHeatKernel (2 * t) (x - y) * |f y|) ∧
              ∫ y, euclideanHeatKernel (2 * t) (x - y) * |f y| ≤ B) →
          HasScalePairingBound f R₀ A κ →
          ∀ {ε T : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ T → ∀ i j : Fin d,
            eLpNorm (heatHessianWindow ε T i j f) 2 (volume.restrict (ball 0 ρ)) ≤
              2 * eLpNorm f 2 (volume.restrict (ball 0 (ρ + 1))) +
                ENNReal.ofReal (C₀ * M) * volume (ball (0 : Vec d) ρ) ^ ((1 : ℝ) / 2) +
                ENNReal.ofReal (C * B * Real.log (R₀ ^ 2)) *
                  volume (ball (0 : Vec d) ρ) ^ ((1 : ℝ) / 2) +
                ENNReal.ofReal (C / κ * A) * volume (ball (0 : Vec d) ρ) ^ ((1 : ℝ) / 2) := by
  obtain ⟨C₀, hC₀, hsmall⟩ := exists_eLpNorm_heatHessianWindow_smallTime_ball_le d
  obtain ⟨C₁, hC₁, hlarge⟩ := exists_abs_heatHessianWindow_large_le d
  set C₂ : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) * 2
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  refine ⟨C₀, C₁ + C₂, hC₀, add_nonneg hC₁ hC₂, ?_⟩
  intro ρ hρ f hfm hloc hf M B R₀ A κ hM0 hB0 hR hA0 hκ hM hB hpair ε T hε0 hε1 hT i j
  have hρ0 : 0 ≤ ρ := le_trans zero_le_one hρ
  have hR1 : 1 ≤ R₀ := hρ.trans hR
  have hR0 : 0 < R₀ := lt_of_lt_of_le zero_lt_one hR1
  have hR2 : (1 : ℝ) ≤ R₀ ^ 2 := by nlinarith
  have hsmall' := hsmall ρ hfm hloc hf hM0 hM hε0 hε1 le_rfl i j
  by_cases hRT : R₀ ^ 2 ≤ T
  · have hmid := eLpNorm_middleWindow_le hfm hf hR1 hB0 hC₁ rfl
      (fun t ht x hx => (hB t ht x hx).2) i j
    have htail := eLpNorm_largeWindow_le hfm hR1 hA0 hκ hC₂ i j (fun x hx =>
      hlarge hpair hR0 hA0 hκ hfm hf i j le_rfl hRT x
        (euclideanNorm_sq_le_sq_of_mem_ball hρ0 hR hx))
    exact (eLpNorm_three_heatHessianWindows hf hfm hε0 hε1 hR2 hRT i j).trans
      (add_le_add (add_le_add hsmall' hmid) htail)
  · have hTR : T ≤ R₀ ^ 2 := le_of_not_ge hRT
    have hsqrt : Real.sqrt T ^ 2 = T := Real.sq_sqrt (by linarith)
    have hmid := eLpNorm_middleWindow_le hfm hf (Real.one_le_sqrt.mpr hT) hB0 hC₁ rfl
      (fun t ht x hx => (hB t ⟨ht.1, (by rw [hsqrt] at ht; exact ht.2.trans hTR)⟩ x hx).2) i j
    rw [hsqrt] at hmid
    have hlog : Real.log T ≤ Real.log (R₀ ^ 2) :=
      Real.log_le_log (by linarith) hTR
    have hmid' :
        eLpNorm (heatHessianWindow 1 T i j f) 2 (volume.restrict (ball 0 ρ)) ≤
          ENNReal.ofReal ((C₁ + C₂) * B * Real.log (R₀ ^ 2)) *
            volume (ball (0 : Vec d) ρ) ^ ((1 : ℝ) / 2) := by
      refine hmid.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
      exact mul_le_mul_of_nonneg_left hlog (mul_nonneg (add_nonneg hC₁ hC₂) hB0)
    have hsplit : heatHessianWindow ε T i j f =
        heatHessianWindow ε 1 i j f + heatHessianWindow 1 T i j f := by
      funext x
      simp only [Pi.add_apply]
      exact (hf.heatHessianWindow_add hε0 hε1 hT i j hfm x).symm
    rw [hsplit]
    calc
      eLpNorm (heatHessianWindow ε 1 i j f + heatHessianWindow 1 T i j f) 2
          (volume.restrict (ball 0 ρ)) ≤
          eLpNorm (heatHessianWindow ε 1 i j f) 2 (volume.restrict (ball 0 ρ)) +
            eLpNorm (heatHessianWindow 1 T i j f) 2 (volume.restrict (ball 0 ρ)) :=
        eLpNorm_add_le (by norm_num)
      _ ≤ _ := (add_le_add hsmall' hmid').trans (le_add_right le_rfl)

/-- A uniform truncated heat Hessian bound on the unit ball for times at least one. -/
theorem exists_eLpNorm_heatHessianWindow_truncation_le_of_one_le (d : ℕ) :
    ∃ C₀ C : ℝ, 0 ≤ C₀ ∧ 0 ≤ C ∧
      ∀ {f : Vec d → ℝ}, Measurable f →
        MemLp f 2 (volume.restrict (ball 0 2)) → HasGaussianMoments f →
        ∀ {M B R₀ A κ : ℝ}, 0 ≤ M → 0 ≤ B → 1 ≤ R₀ → 0 ≤ A → 0 < κ →
          (∀ x : Vec d, euclideanNorm x ≤ 1 →
            Integrable (fun y => euclideanHeatKernel 4 (x - y) * |f y|) ∧
              ∫ y, euclideanHeatKernel 4 (x - y) * |f y| ≤ M) →
          (∀ t ∈ Icc (1 : ℝ) (R₀ ^ 2), ∀ x ∈ ball (0 : Vec d) 1,
            Integrable (fun y => euclideanHeatKernel (2 * t) (x - y) * |f y|) ∧
              ∫ y, euclideanHeatKernel (2 * t) (x - y) * |f y| ≤ B) →
          HasScalePairingBound f R₀ A κ →
          ∀ {ε T : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ T → ∀ i j : Fin d,
            eLpNorm (heatHessianWindow ε T i j f) 2 (volume.restrict (ball 0 1)) ≤
              2 * eLpNorm f 2 (volume.restrict (ball 0 2)) +
                ENNReal.ofReal (C₀ * M) * volume (ball (0 : Vec d) 1) ^ ((1 : ℝ) / 2) +
                ENNReal.ofReal (C * B * Real.log (R₀ ^ 2)) *
                  volume (ball (0 : Vec d) 1) ^ ((1 : ℝ) / 2) +
                ENNReal.ofReal (C / κ * A) * volume (ball (0 : Vec d) 1) ^ ((1 : ℝ) / 2) := by
  obtain ⟨C₀, C, hC₀, hC, h⟩ :=
    exists_eLpNorm_heatHessianWindow_ball_truncation_le_of_one_le d
  refine ⟨C₀, C, hC₀, hC, ?_⟩
  intro f hfm hloc hf M B R₀ A κ hM0 hB0 hR hA0 hκ hM hB hpair ε T hε0 hε1 hT i j
  have hloc' : MemLp f 2 (volume.restrict (ball 0 ((1 : ℝ) + 1))) := by
    simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using hloc
  simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using
    h 1 le_rfl hfm hloc' hf hM0 hB0 hR hA0 hκ hM hB hpair hε0 hε1 hT i j

/-- A three-window bound for a heat Hessian on the unit ball. -/
theorem exists_eLpNorm_heatHessianWindow_truncation_le (d : ℕ) :
    ∃ C₀ C : ℝ, 0 ≤ C₀ ∧ 0 ≤ C ∧
      ∀ {f : Vec d → ℝ}, Measurable f →
        MemLp f 2 (volume.restrict (ball 0 2)) → HasGaussianMoments f →
        ∀ {M B R₀ A κ : ℝ}, 0 ≤ M → 0 ≤ B → 1 ≤ R₀ → 0 ≤ A → 0 < κ →
          (∀ x : Vec d, euclideanNorm x ≤ 1 →
            Integrable (fun y => euclideanHeatKernel 4 (x - y) * |f y|) ∧
              ∫ y, euclideanHeatKernel 4 (x - y) * |f y| ≤ M) →
          (∀ t ∈ Icc (1 : ℝ) (R₀ ^ 2), ∀ x ∈ ball (0 : Vec d) 1,
            Integrable (fun y => euclideanHeatKernel (2 * t) (x - y) * |f y|) ∧
              ∫ y, euclideanHeatKernel (2 * t) (x - y) * |f y| ≤ B) →
          HasScalePairingBound f R₀ A κ →
          ∀ {ε T : ℝ}, 0 < ε → ε ≤ 1 → R₀ ^ 2 ≤ T → ∀ i j : Fin d,
            eLpNorm (heatHessianWindow ε T i j f) 2 (volume.restrict (ball 0 1)) ≤
              2 * eLpNorm f 2 (volume.restrict (ball 0 2)) +
                ENNReal.ofReal (C₀ * M) * volume (ball (0 : Vec d) 1) ^ ((1 : ℝ) / 2) +
                ENNReal.ofReal (C * B * Real.log (R₀ ^ 2)) *
                  volume (ball (0 : Vec d) 1) ^ ((1 : ℝ) / 2) +
                ENNReal.ofReal (C / κ * A) * volume (ball (0 : Vec d) 1) ^ ((1 : ℝ) / 2) := by
  obtain ⟨C₀, C, hC₀, hC, h⟩ := exists_eLpNorm_heatHessianWindow_truncation_le_of_one_le d
  refine ⟨C₀, C, hC₀, hC, ?_⟩
  intro f hfm hloc hf M B R₀ A κ hM0 hB0 hR hA0 hκ hM hB hpair ε T hε0 hε1 hT i j
  have hR2 : (1 : ℝ) ≤ R₀ ^ 2 := by nlinarith
  exact h hfm hloc hf hM0 hB0 hR hA0 hκ hM hB hpair hε0 hε1 (hR2.trans hT) i j

/-! ### Step 1 of Lemma 6.1: the times `t ≥ 1` in one piece

AKM Lemma 6.1, Step 1 (AKM 15426-15440): the piece `t ∈ (1, ∞)` of (6.7) is bounded by the time
integral of `|∂ⱼ∂ᵢΦ_t * f|` over `t > 1`, which (6.11) and Lemma A.4 control. The window `[ε, T]`
is split at `t = 1` only. -/

/-- The window `[1, T]` of the heat Hessian is bounded by the time integral of its modulus over
`t > 1`. -/
theorem enorm_heatHessianWindow_one_le_lintegral {f : Vec d → ℝ} {T : ℝ} (i j : Fin d)
    (x : Vec d) :
    ‖heatHessianWindow 1 T i j f x‖ₑ ≤ ∫⁻ t in Ioi 1, ‖heatHessianConv t i j f x‖ₑ := by
  rw [setLIntegral_congr (Ioi_ae_eq_Ici (a := (1 : ℝ)))]
  exact (enorm_integral_le_lintegral_enorm _).trans
    (lintegral_mono_set Icc_subset_Ici_self)

/-- On `t > 1`, the modulus of the heat Hessian of a measurable function is a.e. measurable in
time. -/
theorem aemeasurable_enorm_heatHessianConv_Ioi {f : Vec d → ℝ} (hf : Measurable f)
    (i j : Fin d) (x : Vec d) :
    AEMeasurable (fun t => ‖heatHessianConv t i j f x‖ₑ) (volume.restrict (Ioi 1)) := by
  have hm : Measurable (fun t : ℝ => ‖∫ y, heatHessianKernel t i j (x - y) * f y‖ₑ) :=
    measurable_enorm.comp ((stronglyMeasurable_heatHessianKernelConv i j hf).measurable.comp
      (measurable_id.prodMk measurable_const))
  refine hm.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [heatHessianConv_eq_kernel (lt_trans one_pos ht)]

/-- The time integral over `t > 1` of the modulus of the heat Hessian of a measurable function
is measurable in space. -/
theorem measurable_lintegral_enorm_heatHessianConv_Ioi {f : Vec d → ℝ} (hf : Measurable f)
    (i j : Fin d) :
    Measurable (fun x => ∫⁻ t in Ioi 1, ‖heatHessianConv t i j f x‖ₑ) := by
  have hm : Measurable (fun q : Vec d × ℝ =>
      ‖∫ y, heatHessianKernel q.2 i j (q.1 - y) * f y‖ₑ) :=
    measurable_enorm.comp ((stronglyMeasurable_heatHessianKernelConv i j hf).measurable.comp
      measurable_swap)
  have heq : (fun x => ∫⁻ t in Ioi 1, ‖heatHessianConv t i j f x‖ₑ) =
      fun x => ∫⁻ t in Ioi 1, ‖∫ y, heatHessianKernel t i j (x - y) * f y‖ₑ := by
    funext x
    refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    show ‖heatHessianConv t i j f x‖ₑ = ‖∫ y, heatHessianKernel t i j (x - y) * f y‖ₑ
    rw [heatHessianConv_eq_kernel (lt_trans one_pos ht)]
  rw [heq]
  exact hm.lintegral_prod_right' (ν := volume.restrict (Ioi 1))

/-- **Step 1 of Lemma 6.1 on the unit ball, deterministic part.** A truncated heat Hessian with
`ε ≤ 1 ≤ T` is bounded on `B₁` by the small-time bound of the window `[ε, 1]` plus the `L²(B₁)` norm
of `x ↦ ∫_{t > 1} |∂ⱼ∂ᵢΦ_t * f|(x) dt`. -/
theorem exists_eLpNorm_heatHessianWindow_le_add_largeTime (d : ℕ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ {f : Vec d → ℝ}, Measurable f →
        MemLp f 2 (volume.restrict (ball 0 2)) → HasGaussianMoments f →
        ∀ {M : ℝ}, 0 ≤ M →
          (∀ x : Vec d, euclideanNorm x ≤ 1 →
            Integrable (fun y => euclideanHeatKernel 4 (x - y) * |f y|) ∧
              ∫ y, euclideanHeatKernel 4 (x - y) * |f y| ≤ M) →
          ∀ {ε T : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ T → ∀ i j : Fin d,
            eLpNorm (heatHessianWindow ε T i j f) 2 (volume.restrict (ball 0 1)) ≤
              2 * eLpNorm f 2 (volume.restrict (ball 0 2)) +
                ENNReal.ofReal (C₀ * M) * volume (ball (0 : Vec d) 1) ^ ((1 : ℝ) / 2) +
                eLpNorm (fun x => ∫⁻ t in Ioi 1, ‖heatHessianConv t i j f x‖ₑ) 2
                  (volume.restrict (ball 0 1)) := by
  obtain ⟨C₀, hC₀, hsmall⟩ := exists_eLpNorm_heatHessianWindow_smallTime_ball_le d
  refine ⟨C₀, hC₀, ?_⟩
  intro f hfm hloc hf M hM0 hM ε T hε0 hε1 hT i j
  have hloc' : MemLp f 2 (volume.restrict (ball 0 ((1 : ℝ) + 1))) := by
    simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using hloc
  have hsmall' := hsmall 1 hfm hloc' hf hM0 hM hε0 hε1 le_rfl i j
  rw [show (1 : ℝ) + 1 = 2 by norm_num] at hsmall'
  have hlarge : eLpNorm (heatHessianWindow 1 T i j f) 2 (volume.restrict (ball 0 1)) ≤
      eLpNorm (fun x => ∫⁻ t in Ioi 1, ‖heatHessianConv t i j f x‖ₑ) 2
        (volume.restrict (ball 0 1)) :=
    eLpNorm_mono_enorm (stronglyMeasurable_heatHessianWindow one_pos i j hfm).aestronglyMeasurable
      (fun x => (enorm_heatHessianWindow_one_le_lintegral i j x).trans (enorm_eq_self _).ge)
  have hsplit : heatHessianWindow ε T i j f =
      heatHessianWindow ε 1 i j f + heatHessianWindow 1 T i j f := by
    funext x
    simp only [Pi.add_apply]
    exact (hf.heatHessianWindow_add hε0 hε1 hT i j hfm x).symm
  rw [hsplit]
  exact (eLpNorm_add_le (by norm_num)).trans (add_le_add hsmall' hlarge)

end QSH
