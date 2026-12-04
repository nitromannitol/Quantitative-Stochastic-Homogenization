import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorKernel
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCutoffNeighborhood
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricOffDiagonalHeatKernel

/-!
# Bounds for the unit caloric commutator kernel

The separate cutoff coefficients give time separation or spatial separation
from the pole, and hence a uniform bound for the commutator kernel.
-/

open Set
open scoped BigOperators

noncomputable section

namespace QSH

open TwoScale

/-- The unit commutator kernel is bounded uniformly in the inner neighborhood. -/
theorem exists_abs_caloricUnitCommutatorKernel_le (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ caloricUnitCutoffNeighborhood d,
      ∀ z ∈ (ball 0 1 ×ˢ Ioc (-1 : ℝ) 0),
        |caloricUnitCommutatorKernel p z| ≤ C := by
  classical
  obtain ⟨A, hA, hAb⟩ := exists_caloricUnitTimeCutoff_derivative_bound
  obtain ⟨B, hB, hB₁, hB₂⟩ := exists_caloricUnitSpatialCutoff_derivative_bound d
  obtain ⟨T, hT, hTb⟩ := abs_multiIndexDerivative_euclideanHeatKernel_le_of_pos_le
    (countIndex ([] : List (Fin d)).get) (η := (1 : ℝ) / 4) (by norm_num)
  have hkernel : ∀ l : List (Fin d), ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : Vec d, (1 / 16 : ℝ) ≤ euclideanNorm x →
        |heatKernelDeriv t l x| ≤ C := by
    intro l
    obtain ⟨C, hC, hCb⟩ := abs_multiIndexDerivative_euclideanHeatKernel_le_pow_of_norm_ge
      (countIndex l.get) 0 (δ := (1 : ℝ) / 16) (by norm_num)
    refine ⟨C, hC, fun t ht ht1 x hx => ?_⟩
    rw [← List.ofFn_get l, heatKernelDeriv_ofFn_eq]
    simpa only [pow_zero, mul_one] using hCb t ht ht1 x hx
  choose K hK hKb using hkernel
  let S := K [] + ∑ i : Fin d, K [i]
  have hS : 0 ≤ S := add_nonneg (hK []) (Finset.sum_nonneg fun i _ => hK [i])
  have hKnil : K [] ≤ S := by
    dsimp [S]
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => hK [i])]
  have hKi (i : Fin d) : K [i] ≤ S := by
    have hi := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hK [j])
      (Finset.mem_univ i)
    dsimp [S]
    linarith [hK []]
  refine ⟨A * T + (d : ℝ) * B * S + 2 * ((d : ℝ) * B * S), by positivity, ?_⟩
  intro p hp z _hz
  have hcoord (i : Fin d) (f : Vec d → ℝ) :
      PDE.euclideanCoordDeriv i f = coordinateDerivative i f := by
    funext x
    simp only [PDE.euclideanCoordDeriv, coordinateDerivative, PDE.basisVec, unitVector]
  have ht : |caloricUnitCommutatorTimeKernel p z| ≤ A * T := by
    by_cases hd : deriv caloricUnitTimeCutoff z.2 = 0
    · simp only [caloricUnitCommutatorTimeKernel, hd, mul_zero, zero_mul, abs_zero]
      positivity
    by_cases hpos : 0 < p.2 - z.2
    · have hgap := caloricUnitCutoffNeighborhood_time_derivative_gap hp (le_of_lt (sub_pos.mp hpos)) hd
      have hsupport : z.2 ∈ tsupport caloricUnitTimeCutoff :=
        support_deriv_subset (show z.2 ∈ Function.support (deriv caloricUnitTimeCutoff) from hd)
      have hupper := caloricUnitCutoffNeighborhood_time_sub_le_one_of_mem_tsupport hp hsupport
      have hk : |heatKernelDerivZeroExtension [] (p.2 - z.2, z.1 - p.1)| ≤ T := by
        rw [heatKernelDerivZeroExtension_of_pos _ _ hpos]
        simpa only [List.ofFn_get] using
          (by
            rw [heatKernelDeriv_ofFn_eq]
            exact hTb (p.2 - z.2) hgap hupper (z.1 - p.1) :
            |heatKernelDeriv (p.2 - z.2) (List.ofFn ([] : List (Fin d)).get)
              (z.1 - p.1)| ≤ T)
      have ha : |caloricUnitSpatialCutoff z.1| ≤ 1 := by
        rw [abs_of_nonneg (caloricUnitSpatialCutoff_nonneg_le_one z.1).1]
        exact (caloricUnitSpatialCutoff_nonneg_le_one z.1).2
      unfold caloricUnitCommutatorTimeKernel
      rw [abs_mul, abs_mul]
      calc
        |caloricUnitSpatialCutoff z.1| * |deriv caloricUnitTimeCutoff z.2| *
            |heatKernelDerivZeroExtension [] (p.2 - z.2, z.1 - p.1)| ≤ 1 * A * T := by
              gcongr
              exact hAb _
        _ = A * T := by ring
    · rw [caloricUnitCommutatorTimeKernel,
        heatKernelDerivZeroExtension_of_nonpos _ _ (le_of_not_gt hpos)]
      simp only [mul_zero, abs_zero]
      positivity
  have hs : |caloricUnitCommutatorSpaceKernel p z| ≤
      (d : ℝ) * B * S + 2 * ((d : ℝ) * B * S) := by
    by_cases hb : caloricUnitTimeCutoff z.2 = 0
    · simp only [caloricUnitCommutatorSpaceKernel, hb, zero_mul, mul_zero, add_zero, abs_zero]
      positivity
    by_cases hy : z.1 ∈ ball 0 (5 / 8)
    · have hfirst (i : Fin d) : PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff z.1 = 0 := by
        simpa only [PDE.euclideanCoordDeriv, coordinateDerivative, PDE.basisVec, unitVector] using
          coordinateDerivative_caloricUnitSpatialCutoff_eq_zero i hy
      have hsecond (i : Fin d) : PDE.euclideanCoordDeriv i
          (PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff) z.1 = 0 := by
        rw [hcoord, hcoord]
        exact coordinateDerivative_coordinateDerivative_caloricUnitSpatialCutoff_eq_zero i i hy
      change ∀ i : Fin d,
        fderiv ℝ (PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff) z.1 (PDE.basisVec i) = 0 at hsecond
      simp only [caloricUnitCommutatorSpaceKernel, PDE.euclideanCoordLaplacian,
        PDE.euclideanCoordSecondDeriv, hsecond, hfirst, Finset.sum_const_zero, mul_zero, zero_mul, add_zero,
        abs_zero]
      positivity
    by_cases hpos : 0 < p.2 - z.2
    · have hgap := caloricUnitCutoffNeighborhood_spatial_gap hp hy
      have hupper := caloricUnitCutoffNeighborhood_time_sub_le_one_of_mem_tsupport hp
        (subset_tsupport _ hb)
      have hk (l : List (Fin d)) (hl : K l ≤ S) :
          |heatKernelDerivZeroExtension l (p.2 - z.2, z.1 - p.1)| ≤ S := by
        rw [heatKernelDerivZeroExtension_of_pos _ _ hpos]
        exact (hKb l _ hpos hupper _ hgap).trans hl
      have hfirst (i : Fin d) : |PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff z.1| ≤ B := by
        simpa only [PDE.euclideanCoordDeriv, coordinateDerivative, PDE.basisVec, unitVector] using hB₁ i z.1
      have hsecond (i : Fin d) : |PDE.euclideanCoordDeriv i
          (PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff) z.1| ≤ B := by
        rw [hcoord, hcoord]
        exact hB₂ i i z.1
      have hlap : |PDE.euclideanCoordLaplacian caloricUnitSpatialCutoff z.1| ≤ (d : ℝ) * B := by
        unfold PDE.euclideanCoordLaplacian PDE.euclideanCoordSecondDeriv
        calc
          |∑ i : Fin d, PDE.euclideanCoordDeriv i (PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff) z.1| ≤
              ∑ i : Fin d, |PDE.euclideanCoordDeriv i (PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff) z.1| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin d, B := Finset.sum_le_sum fun i _ => hsecond i
          _ = (d : ℝ) * B := by simp
      have hsum : |∑ i : Fin d, PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff z.1 *
          heatKernelDerivZeroExtension [i] (p.2 - z.2, z.1 - p.1)| ≤ (d : ℝ) * B * S := by
        calc
          _ ≤ ∑ i : Fin d, |PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff z.1 *
              heatKernelDerivZeroExtension [i] (p.2 - z.2, z.1 - p.1)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin d, B * S := by
            apply Finset.sum_le_sum
            intro i hi
            rw [abs_mul]
            exact mul_le_mul (hfirst i) (hk [i] (hKi i)) (abs_nonneg _) hB
          _ = (d : ℝ) * B * S := by simp [mul_assoc]
      have htime : |caloricUnitTimeCutoff z.2| ≤ 1 := by
        rw [abs_of_nonneg (caloricUnitTimeCutoff_nonneg_le_one z.2).1]
        exact (caloricUnitTimeCutoff_nonneg_le_one z.2).2
      unfold caloricUnitCommutatorSpaceKernel
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
      have hleft : |caloricUnitTimeCutoff z.2| * |PDE.euclideanCoordLaplacian caloricUnitSpatialCutoff z.1| *
          |heatKernelDerivZeroExtension [] (p.2 - z.2, z.1 - p.1)| ≤ (d : ℝ) * B * S := by
        calc
          _ ≤ 1 * ((d : ℝ) * B) * S := by gcongr; exact hk [] hKnil
          _ = _ := by ring
      have hright : 2 * |caloricUnitTimeCutoff z.2| * |∑ i : Fin d,
          PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff z.1 *
          heatKernelDerivZeroExtension [i] (p.2 - z.2, z.1 - p.1)| ≤
          2 * ((d : ℝ) * B * S) := by
        calc
          _ ≤ 2 * 1 * ((d : ℝ) * B * S) := by gcongr
          _ = _ := by ring
      exact add_le_add hleft hright
    · have hkzero (l : List (Fin d)) :
          heatKernelDerivZeroExtension l (p.2 - z.2, z.1 - p.1) = 0 :=
        heatKernelDerivZeroExtension_of_nonpos l _ (le_of_not_gt hpos)
      simp only [caloricUnitCommutatorSpaceKernel, hkzero, mul_zero,
        Finset.sum_const_zero, add_zero, abs_zero]
      positivity
  simpa only [caloricUnitCommutatorKernel, add_assoc] using
    (abs_add_le (caloricUnitCommutatorTimeKernel p z)
      (caloricUnitCommutatorSpaceKernel p z)).trans (add_le_add ht hs)

end QSH
