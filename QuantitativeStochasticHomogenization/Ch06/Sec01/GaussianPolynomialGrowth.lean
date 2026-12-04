import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianWeightedEnergy
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianL2

/-!
# Gaussian integration of locally polynomially bounded functions

A bound on ball masses at every radius at least one gives a finite Gaussian
integral at every positive time. The degree need not be the space dimension.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- A polynomial bound on ball masses controls a Gaussian integral by a finite constant. -/
theorem exists_lintegral_mul_heatKernel_le_of_ball_mass (n : ℕ) {M t : ℝ}
    (hM : 0 ≤ M) (ht : 0 < t) (x : Vec d) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ {f : Vec d → ℝ≥0∞}, Measurable f →
      (∀ R : ℝ, 1 ≤ R → ∫⁻ y in ball 0 R, f y ≤ ENNReal.ofReal (M * R ^ n)) →
      ∫⁻ y, f y * ENNReal.ofReal (euclideanHeatKernel t (x - y)) ≤ B := by
  let s : ℝ := max t (euclideanNorm x ^ 2 + 1)
  have hts : t ≤ s := le_max_left _ _
  have hs : 0 < s := ht.trans_le hts
  have hs1 : 1 ≤ s := (le_add_of_nonneg_left (sq_nonneg (euclideanNorm x))).trans (le_max_right _ _)
  let r := Real.sqrt s
  have hr : 1 ≤ r := Real.one_le_sqrt.mpr hs1
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hx : euclideanNorm x ≤ r :=
    Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
  let c := (s / t) ^ ((d : ℝ) / 2) * (4 * Real.pi * s) ^ (-(d : ℝ) / 2)
  let w : ℕ → ℝ := fun k => Real.exp (-((k : ℝ) + 1) ^ 2 / 4)
  let B : ℝ≥0∞ := ENNReal.ofReal (c * M * r ^ n * (2 ^ n + gaussianShellSum n))
  refine ⟨B, ENNReal.ofReal_ne_top, ?_⟩
  intro f hfm hf
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hball (R : ℝ) (hR : 1 ≤ R) :
      ∫⁻ y, (ball (0 : Vec d) R).indicator f y ≤ ENNReal.ofReal (M * R ^ n) := by
    rw [lintegral_indicator (measurableSet_ball_zero _)]
    exact hf R hR
  let g : ℝ → Vec d → ℝ≥0∞ := fun R => (ball (0 : Vec d) R).indicator f
  let G : ℕ → Vec d → ℝ≥0∞ := fun k y => ENNReal.ofReal (w k) * g (((k : ℝ) + 3) * r) y
  have hg (R : ℝ) : Measurable (g R) := hfm.indicator (measurableSet_ball_zero _)
  have hG (k : ℕ) : Measurable (G k) := (hg _).const_mul _
  have hdom (y : Vec d) :
      f y * ENNReal.ofReal (euclideanHeatKernel t (x - y)) ≤
        ENNReal.ofReal c * (g (2 * r) y + ∑' k, G k y) := by
    have hind (R : ℝ) : f y * (ball (0 : Vec d) R).indicator 1 y = g R y := by
      by_cases hy : y ∈ ball (0 : Vec d) R <;> simp [g, hy]
    have hks : euclideanHeatKernel t (x - y) ≤ c * Real.exp (-euclideanSq (y - x) / (4 * s)) := by
      refine (euclideanHeatKernel_le_mul ht hts (x - y)).trans_eq ?_
      rw [show x - y = -(y - x) by abel, euclideanHeatKernel_neg]
      unfold c euclideanHeatKernel
      ring
    calc _ ≤ ENNReal.ofReal c * (f y * ENNReal.ofReal
        (Real.exp (-euclideanSq (y - x) / (4 * s)))) := by
          rw [← mul_left_comm, ← ENNReal.ofReal_mul hc]
          exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hks) _
      _ ≤ _ := by
        apply mul_le_mul_right
        refine (mul_le_mul_right (ofReal_exp_le_shells hs hx) (f y)).trans ?_
        rw [mul_add, hind, ← ENNReal.tsum_mul_left]
        apply add_le_add_right
        exact le_of_eq (tsum_congr fun k => by
          dsimp only [G]
          rw [← hind]
          ring)
  have htwo : 1 ≤ 2 * r := by linarith
  have hrk (k : ℕ) : 1 ≤ ((k : ℝ) + 3) * r :=
    hr.trans (le_mul_of_one_le_left hr0 (one_le_natCast_add_three k))
  have hsum : Summable fun k => w k * ((k : ℝ) + 3) ^ n := summable_gaussianShell n
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal c * (g (2 * r) y + ∑' k, G k y) := lintegral_mono hdom
    _ = ENNReal.ofReal c * ((∫⁻ y, g (2 * r) y) + ∑' k, ∫⁻ y, G k y) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hg _),
        lintegral_tsum fun k => (hG k).aemeasurable]
    _ ≤ ENNReal.ofReal c *
        (ENNReal.ofReal (M * (2 * r) ^ n) +
        ∑' k, ENNReal.ofReal (M * r ^ n * (w k * ((k : ℝ) + 3) ^ n))) := by
      refine mul_le_mul_right (add_le_add (hball _ htwo) (ENNReal.tsum_le_tsum fun k => ?_)) _
      dsimp only [G]
      rw [lintegral_const_mul _ (hg _)]
      refine (mul_le_mul_right (hball _ (hrk k)) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_pow]
      congr 1
      ring
    _ = B := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun k => mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (by positivity)))
        (hsum.mul_left _), tsum_mul_left]
      change ENNReal.ofReal c *
        (ENNReal.ofReal (M * (2 * r) ^ n) + ENNReal.ofReal (M * r ^ n * gaussianShellSum n)) = B
      rw [← ENNReal.ofReal_add (by positivity)
        (mul_nonneg (by positivity) (gaussianShellSum_nonneg n)), ← ENNReal.ofReal_mul hc]
      dsimp [B]
      congr 1
      rw [mul_pow]
      ring

end QSH
