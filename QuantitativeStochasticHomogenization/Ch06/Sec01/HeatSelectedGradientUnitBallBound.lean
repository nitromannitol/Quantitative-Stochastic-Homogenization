import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianTruncationBound
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatSelectedFluxExistence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Unit-ball bound for the heat-selected gradient

A uniform bound for the finite heat windows passes to the prescribed local L² limit.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

/-- The deterministic unit-ball estimate for every component of a heat-selected gradient. -/
theorem exists_eLpNorm_heatSelectedGradient_unitBall_le (d : ℕ) :
    ∃ C₀ C : ℝ, 0 ≤ C₀ ∧ 0 ≤ C ∧
      ∀ {g : Vec d → Vec d} {G : Fin d → Fin d → Vec d → Vec d},
        HeatFormulaHypotheses g → IsHeatSelectedFluxGradient g G →
        ∀ {M B R₀ A κ : ℝ}, 0 ≤ M → 0 ≤ B → 1 ≤ R₀ → 0 ≤ A → 0 < κ →
          (∀ k x, euclideanNorm x ≤ 1 →
            Integrable (fun y => euclideanHeatKernel 4 (x - y) * |g y k|) ∧
              ∫ y, euclideanHeatKernel 4 (x - y) * |g y k| ≤ M) →
          (∀ k, ∀ t ∈ Icc (1 : ℝ) (R₀ ^ 2), ∀ x ∈ ball (0 : Vec d) 1,
            Integrable (fun y => euclideanHeatKernel (2 * t) (x - y) * |g y k|) ∧
              ∫ y, euclideanHeatKernel (2 * t) (x - y) * |g y k| ≤ B) →
          (∀ k, HasScalePairingBound (fun y => g y k) R₀ A κ) →
          ∀ i j k : Fin d,
            eLpNorm (fun x => G i j x k) 2 (volume.restrict (ball 0 1)) ≤
              (2 * eLpNorm (fun y => g y j) 2 (volume.restrict (ball 0 2)) +
                ENNReal.ofReal (C₀ * M) * volume (ball (0 : Vec d) 1) ^ ((1 : ℝ) / 2) +
                ENNReal.ofReal (C * B * Real.log (R₀ ^ 2)) *
                  volume (ball (0 : Vec d) 1) ^ ((1 : ℝ) / 2) +
                ENNReal.ofReal (C / κ * A) * volume (ball (0 : Vec d) 1) ^ ((1 : ℝ) / 2)) +
              (2 * eLpNorm (fun y => g y i) 2 (volume.restrict (ball 0 2)) +
                ENNReal.ofReal (C₀ * M) * volume (ball (0 : Vec d) 1) ^ ((1 : ℝ) / 2) +
                ENNReal.ofReal (C * B * Real.log (R₀ ^ 2)) *
                  volume (ball (0 : Vec d) 1) ^ ((1 : ℝ) / 2) +
                ENNReal.ofReal (C / κ * A) * volume (ball (0 : Vec d) 1) ^ ((1 : ℝ) / 2)) := by
  obtain ⟨C₀, C, hC₀, hC, hwin⟩ := exists_eLpNorm_heatHessianWindow_truncation_le d
  refine ⟨C₀, C, hC₀, hC, ?_⟩
  intro g G hg hG M B R₀ A κ hM hB hR hA hκ hgauss hmid hpair i j k
  let μ : Measure (Vec d) := volume.restrict (ball 0 1)
  have hdiag : Tendsto (fun n : ℕ => (n, n)) atTop (atTop : Filter (ℕ × ℕ)) :=
    tendsto_atTop_diagonal
  have hconv := ((hG i j k 0).2.2.2).comp hdiag
  have hmeasure : TendstoInMeasure μ
      (fun n x => iteratedHeatGradientTruncation g n n i j k x) atTop
      (fun x => G i j x k) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 2) (by norm_num) (by norm_num)
    simpa [μ, Pi.sub_def, Function.comp_def] using hconv
  apply eLpNorm_le_of_tendstoInMeasure ?_ hmeasure
    (fun n => by simpa [μ] using ((hG i j k 0).2.1 n n).aestronglyMeasurable)
  obtain ⟨N, hN⟩ := exists_nat_gt (R₀ ^ 2)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hT : R₀ ^ 2 ≤ ((n + 1 : ℕ) : ℝ) := by
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hnn : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    exact le_trans (le_of_lt hN) (le_trans hn' hnn)
  have hfirst := hwin (hg.measurable j) (hg.memLp_ball j 2) (hg.moments j)
    hM hB hR hA hκ (hgauss j) (hmid j) (hpair j) (natCast_succ_inv_pos n)
    (natCast_succ_inv_le_one n) hT i k
  have hsecond := hwin (hg.measurable i) (hg.memLp_ball i 2) (hg.moments i)
    hM hB hR hA hκ (hgauss i) (hmid i) (hpair i) (natCast_succ_inv_pos n)
    (natCast_succ_inv_le_one n) hT j k
  have heq : (fun x => iteratedHeatGradientTruncation g n n i j k x) =
      heatHessianTruncation n n i k (fun y => g y j) -
        heatHessianTruncation n n j k (fun y => g y i) := by
    funext x
    exact hg.truncation_eq n n i j k x
  rw [heq]
  exact (eLpNorm_sub_le (by norm_num)).trans (add_le_add hfirst hsecond)

/-- **Step 1 of Lemma 6.1 for a heat-selected gradient, from Gaussian moments** (AKM 15426-15440):
`exists_eLpNorm_heatSelectedGradient_unitBall_le_largeTime` with the hypotheses it uses, namely
measurable components with local L² bounds on `B₂` and Gaussian moments; no large-time decay. The
deterministic small-time core (Step 2, AKM 15460-15548) is
`exists_eLpNorm_heatHessianWindow_le_add_largeTime`. -/
theorem exists_eLpNorm_heatSelectedGradient_unitBall_le_largeTime_of_moments (d : ℕ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ {g : Vec d → Vec d} {G : Fin d → Fin d → Vec d → Vec d},
        (∀ k, Measurable (fun y => g y k)) →
        (∀ k, MemLp (fun y => g y k) 2 (volume.restrict (ball 0 2))) →
        (∀ k, HasGaussianMoments (fun y => g y k)) → IsHeatSelectedFluxGradient g G →
        ∀ {M : ℝ}, 0 ≤ M →
          (∀ k x, euclideanNorm x ≤ 1 →
            Integrable (fun y => euclideanHeatKernel 4 (x - y) * |g y k|) ∧
              ∫ y, euclideanHeatKernel 4 (x - y) * |g y k| ≤ M) →
          ∀ i j k : Fin d,
            eLpNorm (fun x => G i j x k) 2 (volume.restrict (ball 0 1)) ≤
              (2 * eLpNorm (fun y => g y j) 2 (volume.restrict (ball 0 2)) +
                ENNReal.ofReal (C₀ * M) * volume (ball (0 : Vec d) 1) ^ ((1 : ℝ) / 2) +
                eLpNorm (fun x => ∫⁻ t in Ioi 1,
                  ‖heatHessianConv t i k (fun y => g y j) x‖ₑ) 2
                  (volume.restrict (ball 0 1))) +
              (2 * eLpNorm (fun y => g y i) 2 (volume.restrict (ball 0 2)) +
                ENNReal.ofReal (C₀ * M) * volume (ball (0 : Vec d) 1) ^ ((1 : ℝ) / 2) +
                eLpNorm (fun x => ∫⁻ t in Ioi 1,
                  ‖heatHessianConv t j k (fun y => g y i) x‖ₑ) 2
                  (volume.restrict (ball 0 1))) := by
  obtain ⟨C₀, hC₀, hwin⟩ := exists_eLpNorm_heatHessianWindow_le_add_largeTime d
  refine ⟨C₀, hC₀, ?_⟩
  intro g G hgm hloc hmom hG M hM hgauss i j k
  let μ : Measure (Vec d) := volume.restrict (ball 0 1)
  have hdiag : Tendsto (fun n : ℕ => (n, n)) atTop (atTop : Filter (ℕ × ℕ)) :=
    tendsto_atTop_diagonal
  have hconv := ((hG i j k 0).2.2.2).comp hdiag
  have hmeasure : TendstoInMeasure μ
      (fun n x => iteratedHeatGradientTruncation g n n i j k x) atTop
      (fun x => G i j x k) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 2) (by norm_num) (by norm_num)
    simpa [μ, Pi.sub_def, Function.comp_def] using hconv
  apply eLpNorm_le_of_tendstoInMeasure ?_ hmeasure
    (fun n => by simpa [μ] using ((hG i j k 0).2.1 n n).aestronglyMeasurable)
  filter_upwards with n
  have hT : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := one_le_natCast_succ n
  have hfirst := hwin (hgm j) (hloc j) (hmom j) hM (hgauss j)
    (natCast_succ_inv_pos n) (natCast_succ_inv_le_one n) hT i k
  have hsecond := hwin (hgm i) (hloc i) (hmom i) hM (hgauss i)
    (natCast_succ_inv_pos n) (natCast_succ_inv_le_one n) hT j k
  have heq : (fun x => iteratedHeatGradientTruncation g n n i j k x) =
      heatHessianTruncation n n i k (fun y => g y j) -
        heatHessianTruncation n n j k (fun y => g y i) := by
    funext x
    exact iteratedHeatGradientTruncation_eq_of_moments hgm hmom n n i j k x
  rw [heq]
  exact (eLpNorm_sub_le (by norm_num)).trans (add_le_add hfirst hsecond)

/-- **Step 1 of Lemma 6.1 for a heat-selected gradient** (AKM 15426-15440): every component of a
heat-selected gradient is bounded on `B₁` by the small-time bounds and the `L²(B₁)` norms of the
time integrals over `t > 1` of `|∂_k∂ᵢΦ_t * g_j|` and `|∂_k∂ⱼΦ_t * g_i|`. The heat formula is split
at `t = 1` only. -/
theorem exists_eLpNorm_heatSelectedGradient_unitBall_le_largeTime (d : ℕ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ {g : Vec d → Vec d} {G : Fin d → Fin d → Vec d → Vec d},
        HeatFormulaHypotheses g → IsHeatSelectedFluxGradient g G →
        ∀ {M : ℝ}, 0 ≤ M →
          (∀ k x, euclideanNorm x ≤ 1 →
            Integrable (fun y => euclideanHeatKernel 4 (x - y) * |g y k|) ∧
              ∫ y, euclideanHeatKernel 4 (x - y) * |g y k| ≤ M) →
          ∀ i j k : Fin d,
            eLpNorm (fun x => G i j x k) 2 (volume.restrict (ball 0 1)) ≤
              (2 * eLpNorm (fun y => g y j) 2 (volume.restrict (ball 0 2)) +
                ENNReal.ofReal (C₀ * M) * volume (ball (0 : Vec d) 1) ^ ((1 : ℝ) / 2) +
                eLpNorm (fun x => ∫⁻ t in Ioi 1,
                  ‖heatHessianConv t i k (fun y => g y j) x‖ₑ) 2
                  (volume.restrict (ball 0 1))) +
              (2 * eLpNorm (fun y => g y i) 2 (volume.restrict (ball 0 2)) +
                ENNReal.ofReal (C₀ * M) * volume (ball (0 : Vec d) 1) ^ ((1 : ℝ) / 2) +
                eLpNorm (fun x => ∫⁻ t in Ioi 1,
                  ‖heatHessianConv t j k (fun y => g y i) x‖ₑ) 2
                  (volume.restrict (ball 0 1))) := by
  obtain ⟨C₀, hC₀, h⟩ := exists_eLpNorm_heatSelectedGradient_unitBall_le_largeTime_of_moments d
  exact ⟨C₀, hC₀, fun hg hG => h hg.measurable (fun k => hg.memLp_ball k 2) hg.moments hG⟩

end QSH
