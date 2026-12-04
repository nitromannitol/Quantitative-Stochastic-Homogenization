import QuantitativeStochasticHomogenization.Ch05.Sec02.HeatHaarPairing
import QuantitativeStochasticHomogenization.Ch05.Sec02.HeatKernelCellTail

/-!
# Sums of squared Haar heat pairings

Finite sums of squared nonconstant Haar pairings inherit the spatial Gaussian
tail of the underlying heat kernel samples.
-/

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace QSH.WhiteNoise

/-- The squared heat pairings of nonconstant Haar representatives on cells in
the unit ball have a Gaussian spatial tail. -/
theorem sum_sq_integral_dyadicHaar_mul_heatKernel_le {d : ℕ} (n : ℤ)
    (S : Finset (Fin d → ℤ)) {t : ℝ} (ht : 0 < t)
    (hs : (2 : ℝ) ^ (-n) ≤ Real.sqrt t) (y : Vec d)
    (hS : ∀ z ∈ S, ∀ x ∈ dyadicCell n z, ‖x‖ ≤ 1) :
    (∀ z ∈ S, ∀ m ∈ Finset.univ.filter (fun m : Fin d → Fin 2 => m ≠ 0),
      Integrable (fun x => dyadicHaar n z m x * euclideanHeatKernel t (x - y)) volume) ∧
    ∑ z ∈ S, ∑ m ∈ Finset.univ.filter (fun m : Fin d → Fin 2 => m ≠ 0),
        (∫ x, dyadicHaar n z m x * euclideanHeatKernel t (x - y) ∂volume) ^ 2 ≤
      ((Finset.univ.filter (fun m : Fin d → Fin 2 => m ≠ 0)).card : ℝ) *
        (heatKernelOscillationConst d * (2 : ℝ) ^ (-n) / Real.sqrt t) ^ 2 *
        (heatKernelCellSumConst d * (4 * Real.pi * (8 * t)) ^ (-(d : ℝ) / 2) *
          ((2 : ℝ) ^ ((d : ℝ) / 2) *
            Real.exp (-(max (‖y‖ - 1) 0) ^ 2 / (64 * t)))) := by
  classical
  constructor
  · intro z _ m _
    exact integrable_dyadicHaar_mul_heatKernel n z m ht hs y
  · let M := Finset.univ.filter (fun m : Fin d → Fin 2 => m ≠ 0)
    let A := heatKernelOscillationConst d * (2 : ℝ) ^ (-n) / Real.sqrt t
    let K : (Fin d → ℤ) → ℝ := fun z =>
      euclideanHeatKernel (4 * t) ((fun i => (2 : ℝ) ^ (-n) * (z i : ℝ)) - y)
    have hpoint (z : Fin d → ℤ) (m : Fin d → Fin 2) (hm : m ∈ M) :
        (∫ x, dyadicHaar n z m x * euclideanHeatKernel t (x - y) ∂volume) ^ 2 ≤
          A ^ 2 * (volume.real (dyadicCell n z) * (K z) ^ 2) := by
      have hm' : m ≠ 0 := (Finset.mem_filter.mp hm).2
      have h := abs_integral_dyadicHaar_mul_heatKernel_le n z hm' ht hs y
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at hsq
      calc
        (∫ x, dyadicHaar n z m x * euclideanHeatKernel t (x - y) ∂volume) ^ 2 ≤
            (A * K z * Real.sqrt (volume.real (dyadicCell n z))) ^ 2 := hsq
        _ = A ^ 2 * (volume.real (dyadicCell n z) * (K z) ^ 2) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt measureReal_nonneg]
          ring
    calc
      ∑ z ∈ S, ∑ m ∈ M,
          (∫ x, dyadicHaar n z m x * euclideanHeatKernel t (x - y) ∂volume) ^ 2 ≤
        ∑ z ∈ S, ∑ _m ∈ M, A ^ 2 * (volume.real (dyadicCell n z) * (K z) ^ 2) :=
          Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun m hm => hpoint z m hm
      _ = (M.card : ℝ) * A ^ 2 *
          ∑ z ∈ S, volume.real (dyadicCell n z) * (K z) ^ 2 := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ ≤ (M.card : ℝ) * A ^ 2 *
          (heatKernelCellSumConst d * (4 * Real.pi * (8 * t)) ^ (-(d : ℝ) / 2) *
            ((2 : ℝ) ^ ((d : ℝ) / 2) *
              Real.exp (-(max (‖y‖ - 1) 0) ^ 2 / (64 * t)))) :=
        mul_le_mul_of_nonneg_left
          (sum_volume_mul_heatKernel_sq_le_of_norm_le_one n S ht hs y hS)
          (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
