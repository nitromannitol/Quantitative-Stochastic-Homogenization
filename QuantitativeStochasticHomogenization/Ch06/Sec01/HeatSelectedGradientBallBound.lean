import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianTruncationBound
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatSelectedFluxExistence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Ball bounds for the heat-selected gradient

Uniform bounds for finite heat windows pass to the selected local L² limit on each
ball of positive integer radius.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

/-- The deterministic ball estimate for every component of a heat-selected gradient. -/
theorem exists_eLpNorm_heatSelectedGradient_ball_le (d : ℕ) :
    ∃ C₀ C : ℝ, 0 ≤ C₀ ∧ 0 ≤ C ∧
      ∀ {g : Vec d → Vec d} {G : Fin d → Fin d → Vec d → Vec d},
        HeatFormulaHypotheses g → IsHeatSelectedFluxGradient g G →
        ∀ n : ℕ, ∀ {M B R₀ A κ : ℝ}, 0 ≤ M → 0 ≤ B → (n : ℝ) + 1 ≤ R₀ →
          0 ≤ A → 0 < κ →
          (∀ k x, euclideanNorm x ≤ (n : ℝ) + 1 →
            Integrable (fun y => euclideanHeatKernel 4 (x - y) * |g y k|) ∧
              ∫ y, euclideanHeatKernel 4 (x - y) * |g y k| ≤ M) →
          (∀ k, ∀ t ∈ Icc (1 : ℝ) (R₀ ^ 2),
            ∀ x ∈ ball (0 : Vec d) ((n : ℝ) + 1),
              Integrable (fun y => euclideanHeatKernel (2 * t) (x - y) * |g y k|) ∧
                ∫ y, euclideanHeatKernel (2 * t) (x - y) * |g y k| ≤ B) →
          (∀ k, HasScalePairingBound (fun y => g y k) R₀ A κ) →
          ∀ i j k : Fin d,
            eLpNorm (fun x => G i j x k) 2
                (volume.restrict (ball 0 ((n : ℝ) + 1))) ≤
              (2 * eLpNorm (fun y => g y j) 2
                  (volume.restrict (ball 0 (((n : ℝ) + 1) + 1))) +
                ENNReal.ofReal (C₀ * M) *
                  volume (ball (0 : Vec d) ((n : ℝ) + 1)) ^ ((1 : ℝ) / 2) +
                ENNReal.ofReal (C * B * Real.log (R₀ ^ 2)) *
                  volume (ball (0 : Vec d) ((n : ℝ) + 1)) ^ ((1 : ℝ) / 2) +
                ENNReal.ofReal (C / κ * A) *
                  volume (ball (0 : Vec d) ((n : ℝ) + 1)) ^ ((1 : ℝ) / 2)) +
              (2 * eLpNorm (fun y => g y i) 2
                  (volume.restrict (ball 0 (((n : ℝ) + 1) + 1))) +
                ENNReal.ofReal (C₀ * M) *
                  volume (ball (0 : Vec d) ((n : ℝ) + 1)) ^ ((1 : ℝ) / 2) +
                ENNReal.ofReal (C * B * Real.log (R₀ ^ 2)) *
                  volume (ball (0 : Vec d) ((n : ℝ) + 1)) ^ ((1 : ℝ) / 2) +
                ENNReal.ofReal (C / κ * A) *
                  volume (ball (0 : Vec d) ((n : ℝ) + 1)) ^ ((1 : ℝ) / 2)) := by
  obtain ⟨C₀, C, hC₀, hC, hwin⟩ :=
    exists_eLpNorm_heatHessianWindow_ball_truncation_le_of_one_le d
  refine ⟨C₀, C, hC₀, hC, ?_⟩
  intro g G hg hG n M B R₀ A κ hM hB hR hA hκ hgauss hmid hpair i j k
  let ρ : ℝ := (n : ℝ) + 1
  have hρ : 1 ≤ ρ := le_add_of_nonneg_left (Nat.cast_nonneg n)
  let μ : Measure (Vec d) := volume.restrict (ball 0 ρ)
  have hdiag : Tendsto (fun p : ℕ => (p, p)) atTop (atTop : Filter (ℕ × ℕ)) :=
    tendsto_atTop_diagonal
  have hconv := ((hG i j k n).2.2.2).comp hdiag
  have hmeasure : TendstoInMeasure μ
      (fun p x => iteratedHeatGradientTruncation g p p i j k x) atTop
      (fun x => G i j x k) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 2) (by norm_num) (by norm_num)
    simpa [μ, ρ, Pi.sub_def, Function.comp_def] using hconv
  apply eLpNorm_le_of_tendstoInMeasure ?_ hmeasure
    (fun p => by simpa [μ, ρ] using ((hG i j k n).2.1 p p).aestronglyMeasurable)
  filter_upwards [] with p
  have hT : (1 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le p)
  have hfirst := hwin ρ hρ (hg.measurable j) (hg.memLp_ball j (ρ + 1)) (hg.moments j)
    hM hB hR hA hκ (hgauss j) (hmid j) (hpair j) (natCast_succ_inv_pos p)
    (natCast_succ_inv_le_one p) hT i k
  have hsecond := hwin ρ hρ (hg.measurable i) (hg.memLp_ball i (ρ + 1)) (hg.moments i)
    hM hB hR hA hκ (hgauss i) (hmid i) (hpair i) (natCast_succ_inv_pos p)
    (natCast_succ_inv_le_one p) hT j k
  have heq : (fun x => iteratedHeatGradientTruncation g p p i j k x) =
      heatHessianTruncation p p i k (fun y => g y j) -
        heatHessianTruncation p p j k (fun y => g y i) := by
    funext x
    exact hg.truncation_eq p p i j k x
  rw [heq]
  exact (eLpNorm_sub_le (by norm_num)).trans (add_le_add hfirst hsecond)

end QSH
