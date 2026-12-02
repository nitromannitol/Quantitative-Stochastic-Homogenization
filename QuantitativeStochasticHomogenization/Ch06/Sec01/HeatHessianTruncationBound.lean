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

private theorem eLpNorm_heatHessianWindow_unitBall_le_of_bound {f : Vec d → ℝ}
    (hf : Measurable f) {a b K : ℝ} (ha : 0 < a) (i j : Fin d)
    (hbound : ∀ x ∈ ball (0 : Vec d) 1, |heatHessianWindow a b i j f x| ≤ K) :
    eLpNorm (heatHessianWindow a b i j f) 2 (volume.restrict (ball 0 1)) ≤
      ENNReal.ofReal K * volume (ball (0 : Vec d) 1) ^ ((1 : ℝ) / 2) := by
  have hbd : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) 1)),
      ‖heatHessianWindow a b i j f x‖ ≤ K := by
    filter_upwards [ae_restrict_mem (measurableSet_ball_zero 1)] with x hx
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
    (hf : HasGaussianMoments f) {R B C₁ C₂ : ℝ} (hR : 1 ≤ R) (hB0 : 0 ≤ B)
    (hC₁ : 0 ≤ C₁) (hC₂ : C₂ = (2 : ℝ) ^ ((d : ℝ) / 2) * 2)
    (hB : ∀ t ∈ Icc (1 : ℝ) (R ^ 2), ∀ x ∈ ball (0 : Vec d) 1,
      (∫ y, euclideanHeatKernel (2 * t) (x - y) * |f y|) ≤ B) (i j : Fin d) :
    eLpNorm (heatHessianWindow 1 (R ^ 2) i j f) 2 (volume.restrict (ball 0 1)) ≤
      ENNReal.ofReal ((C₁ + C₂) * B * Real.log (R ^ 2)) *
        volume (ball (0 : Vec d) 1) ^ ((1 : ℝ) / 2) := by
  have hR2 : (1 : ℝ) ≤ R ^ 2 := by nlinarith
  have hlog : 0 ≤ Real.log (R ^ 2) := Real.log_nonneg hR2
  apply eLpNorm_heatHessianWindow_unitBall_le_of_bound hfm (by norm_num) i j
  intro x hx
  have hm := (hf.abs_heatHessianWindow_le_log hfm.aemeasurable le_rfl hR2 hB0 hB i j hx).2
  simp only [Real.log_one, sub_zero] at hm
  rw [← hC₂] at hm
  calc |heatHessianWindow 1 (R ^ 2) i j f x| ≤ C₂ * B * Real.log (R ^ 2) := hm
    _ ≤ (C₁ + C₂) * B * Real.log (R ^ 2) := by gcongr; linarith

private theorem eLpNorm_largeWindow_le {f : Vec d → ℝ} (hfm : Measurable f)
    {R A κ C₁ C₂ T : ℝ} (hR : 1 ≤ R) (hA0 : 0 ≤ A) (hκ : 0 < κ)
    (hC₂ : 0 ≤ C₂) (i j : Fin d)
    (hL : ∀ x ∈ ball (0 : Vec d) 1,
      |heatHessianWindow (R ^ 2) T i j f x| ≤
        C₁ / κ * A * R ^ κ * (R ^ 2) ^ (-(κ / 2))) :
    eLpNorm (heatHessianWindow (R ^ 2) T i j f) 2 (volume.restrict (ball 0 1)) ≤
      ENNReal.ofReal ((C₁ + C₂) / κ * A) *
        volume (ball (0 : Vec d) 1) ^ ((1 : ℝ) / 2) := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  apply eLpNorm_heatHessianWindow_unitBall_le_of_bound hfm (by positivity) i j
  intro x hx
  calc |heatHessianWindow (R ^ 2) T i j f x|
      ≤ C₁ / κ * A * R ^ κ * (R ^ 2) ^ (-(κ / 2)) := hL x hx
    _ = C₁ / κ * A := by rw [mul_assoc, rpow_pairing_scale_cancel hR0, mul_one]
    _ ≤ (C₁ + C₂) / κ * A := by gcongr; linarith

private theorem euclideanNorm_sq_le_sq_of_mem_unitBall {R : ℝ} (hR : 1 ≤ R)
    {x : Vec d} (hx : x ∈ ball (0 : Vec d) 1) : euclideanNorm x ^ 2 ≤ R ^ 2 := by
  have hx' : euclideanNorm (x - 0) < 1 := hx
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
    (hfm : Measurable f) {ε R T : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hR : 1 ≤ R ^ 2) (hT : R ^ 2 ≤ T) (i j : Fin d) :
    eLpNorm (heatHessianWindow ε T i j f) 2 (volume.restrict (ball 0 1)) ≤
      (eLpNorm (heatHessianWindow ε 1 i j f) 2 (volume.restrict (ball 0 1)) +
        eLpNorm (heatHessianWindow 1 (R ^ 2) i j f) 2 (volume.restrict (ball 0 1))) +
        eLpNorm (heatHessianWindow (R ^ 2) T i j f) 2 (volume.restrict (ball 0 1)) := by
  have hsplit : heatHessianWindow ε T i j f =
      (heatHessianWindow ε 1 i j f + heatHessianWindow 1 (R ^ 2) i j f) +
        heatHessianWindow (R ^ 2) T i j f := by
    funext x
    simp only [Pi.add_apply]
    rw [hf.heatHessianWindow_add hε0 hε1 hR i j hfm x,
      hf.heatHessianWindow_add hε0 (hε1.trans hR) hT i j hfm x]
  rw [hsplit]
  exact eLpNorm_add_add_le _ _ _ _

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
  obtain ⟨C₀, hC₀, hsmall⟩ := exists_eLpNorm_heatHessianWindow_unitBall_le d
  obtain ⟨C₁, hC₁, hlarge⟩ := exists_abs_heatHessianWindow_large_le d
  set C₂ : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) * 2
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  refine ⟨C₀, C₁ + C₂, hC₀, add_nonneg hC₁ hC₂, ?_⟩
  intro f hfm hloc hf M B R₀ A κ hM0 hB0 hR hA0 hκ hM hB hpair ε T hε0 hε1 hT i j
  have hR0 : 0 < R₀ := lt_of_lt_of_le zero_lt_one hR
  have hR2 : (1 : ℝ) ≤ R₀ ^ 2 := by nlinarith
  have hsmall' := hsmall hfm hloc hf hM0 hM hε0 hε1 le_rfl i j
  have hmid := eLpNorm_middleWindow_le hfm hf hR hB0 hC₁ rfl
    (fun t ht x hx => (hB t ht x hx).2) i j
  have htail := eLpNorm_largeWindow_le hfm hR hA0 hκ hC₂ i j (fun x hx =>
    hlarge hpair hR0 hA0 hκ hfm hf i j le_rfl hT x
      (euclideanNorm_sq_le_sq_of_mem_unitBall hR hx))
  exact (eLpNorm_three_heatHessianWindows hf hfm hε0 hε1 hR2 hT i j).trans
    (add_le_add (add_le_add hsmall' hmid) htail)

end QSH
