import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricAffineHeatKernelDerivativeBound
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorKernelSmooth

/-!
# Derivative bound for the unit caloric commutator kernel

The first parameter derivative is uniformly bounded on the common neighborhood.
The time and spatial cutoff coefficients supply the respective separation from
the heat kernel pole.
-/

open Set Filter
open scoped BigOperators Topology

noncomputable section

namespace QSH

open TwoScale

/-- The first parameter derivative of the unit commutator kernel is uniformly bounded. -/
theorem exists_norm_fderiv_caloricUnitCommutatorKernel_le (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ caloricUnitCutoffNeighborhood d,
      ∀ z ∈ (ball 0 1 ×ˢ Ioc (-1 : ℝ) 0),
        ‖fderiv ℝ (fun p => caloricUnitCommutatorKernel p z) p‖ ≤ C := by
  classical
  obtain ⟨A, hA, hAb⟩ := exists_caloricUnitTimeCutoff_derivative_bound
  obtain ⟨B, hB, hB₁, hB₂⟩ := exists_caloricUnitSpatialCutoff_derivative_bound d
  obtain ⟨T, hT, hTb⟩ :=
    norm_fderiv_heatKernelDerivZeroExtension_affine_le_of_pos_le
      ([] : List (Fin d)) (η := (1 : ℝ) / 4) (by norm_num)
  have hkernel : ∀ l : List (Fin d), ∃ C : ℝ, 0 ≤ C ∧
      ∀ p z : Vec d × ℝ, p.2 - z.2 ≤ 1 →
        (1 / 16 : ℝ) ≤ euclideanNorm (z.1 - p.1) →
        ‖fderiv ℝ (fun q : Vec d × ℝ =>
          heatKernelDerivZeroExtension l (q.2 - z.2, z.1 - q.1)) p‖ ≤ C := by
    intro l
    exact norm_fderiv_heatKernelDerivZeroExtension_affine_le_of_norm_ge
      l (δ := (1 : ℝ) / 16) (by norm_num)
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
  have ht : ‖fderiv ℝ (fun q => caloricUnitCommutatorTimeKernel q z) p‖ ≤ A * T := by
    by_cases hd : deriv caloricUnitTimeCutoff z.2 = 0
    · simp only [caloricUnitCommutatorTimeKernel, hd, mul_zero, zero_mul, fderiv_const_apply,
        norm_zero]
      positivity
    by_cases horder : z.2 ≤ p.2
    · have hgap := caloricUnitCutoffNeighborhood_time_derivative_gap hp horder hd
      have hupper := caloricUnitCutoffNeighborhood_time_sub_le_one_of_mem_tsupport hp
        (support_deriv_subset
          (show z.2 ∈ Function.support (deriv caloricUnitTimeCutoff) from hd))
      have hdom : (p.2 - z.2, z.1 - p.1) ∈ heatKernelZeroExtensionDomain d :=
        Or.inl (by linarith)
      have hdiff := (hasFDerivAt_heatKernelDerivZeroExtension_affine [] p z hdom).differentiableAt
      have ha : |caloricUnitSpatialCutoff z.1| ≤ 1 := by
        rw [abs_of_nonneg (caloricUnitSpatialCutoff_nonneg_le_one z.1).1]
        exact (caloricUnitSpatialCutoff_nonneg_le_one z.1).2
      change ‖fderiv ℝ (fun q : Vec d × ℝ =>
        (caloricUnitSpatialCutoff z.1 * deriv caloricUnitTimeCutoff z.2) *
          heatKernelDerivZeroExtension [] (q.2 - z.2, z.1 - q.1)) p‖ ≤ A * T
      rw [fderiv_const_mul hdiff, norm_smul, Real.norm_eq_abs, abs_mul]
      have hcoeff : |caloricUnitSpatialCutoff z.1| *
          |deriv caloricUnitTimeCutoff z.2| ≤ A := by
        simpa only [one_mul] using
          mul_le_mul ha (hAb z.2) (abs_nonneg _) (show (0 : ℝ) ≤ 1 by norm_num)
      exact mul_le_mul hcoeff (hTb p z hgap hupper) (norm_nonneg _) hA
    · have hlt : p.2 < z.2 := lt_of_not_ge horder
      have he : (fun q => caloricUnitCommutatorTimeKernel q z) =ᶠ[𝓝 p]
          (fun _ : Vec d × ℝ => (0 : ℝ)) := by
        filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hlt] with q hq
        rw [caloricUnitCommutatorTimeKernel,
          heatKernelDerivZeroExtension_of_nonpos [] (q.2 - z.2, z.1 - q.1)
            (sub_nonpos.mpr hq.le), mul_zero]
      rw [he.fderiv_eq, fderiv_const_apply, norm_zero]
      positivity
  have hs : ‖fderiv ℝ (fun q => caloricUnitCommutatorSpaceKernel q z) p‖ ≤
      (d : ℝ) * B * S + 2 * ((d : ℝ) * B * S) := by
    by_cases hb : caloricUnitTimeCutoff z.2 = 0
    · have he : (fun q => caloricUnitCommutatorSpaceKernel q z) =
          (fun _ : Vec d × ℝ => (0 : ℝ)) := by
        funext q
        simp only [caloricUnitCommutatorSpaceKernel, hb, zero_mul, mul_zero, add_zero]
      rw [he, fderiv_const_apply, norm_zero]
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
      have he : (fun q => caloricUnitCommutatorSpaceKernel q z) =
          (fun _ : Vec d × ℝ => (0 : ℝ)) := by
        funext q
        simp only [caloricUnitCommutatorSpaceKernel, PDE.euclideanCoordLaplacian,
          PDE.euclideanCoordSecondDeriv, hsecond, hfirst, Finset.sum_const_zero, mul_zero,
          zero_mul, add_zero]
      rw [he, fderiv_const_apply, norm_zero]
      positivity
    · have hgap := caloricUnitCutoffNeighborhood_spatial_gap hp hy
      have hupper := caloricUnitCutoffNeighborhood_time_sub_le_one_of_mem_tsupport hp
        (subset_tsupport _ hb)
      have hdom : (p.2 - z.2, z.1 - p.1) ∈ heatKernelZeroExtensionDomain d :=
        Or.inr (Or.inr (by linarith))
      have hdiff (l : List (Fin d)) : DifferentiableAt ℝ
          (fun q : Vec d × ℝ =>
            heatKernelDerivZeroExtension l (q.2 - z.2, z.1 - q.1)) p :=
        (hasFDerivAt_heatKernelDerivZeroExtension_affine l p z hdom).differentiableAt
      have hk (l : List (Fin d)) (hl : K l ≤ S) :
          ‖fderiv ℝ (fun q : Vec d × ℝ =>
            heatKernelDerivZeroExtension l (q.2 - z.2, z.1 - q.1)) p‖ ≤ S :=
        (hKb l p z hupper hgap).trans hl
      have hfirst (i : Fin d) : |PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff z.1| ≤ B := by
        simpa only [PDE.euclideanCoordDeriv, coordinateDerivative, PDE.basisVec, unitVector] using
          hB₁ i z.1
      have hsecond (i : Fin d) : |PDE.euclideanCoordDeriv i
          (PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff) z.1| ≤ B := by
        rw [hcoord, hcoord]
        exact hB₂ i i z.1
      have hlap : |PDE.euclideanCoordLaplacian caloricUnitSpatialCutoff z.1| ≤ (d : ℝ) * B := by
        unfold PDE.euclideanCoordLaplacian PDE.euclideanCoordSecondDeriv
        calc
          |∑ i : Fin d, PDE.euclideanCoordDeriv i
              (PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff) z.1| ≤
              ∑ i : Fin d, |PDE.euclideanCoordDeriv i
                (PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff) z.1| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin d, B := Finset.sum_le_sum fun i _ => hsecond i
          _ = (d : ℝ) * B := by simp
      have htime : |caloricUnitTimeCutoff z.2| ≤ 1 := by
        rw [abs_of_nonneg (caloricUnitTimeCutoff_nonneg_le_one z.2).1]
        exact (caloricUnitTimeCutoff_nonneg_le_one z.2).2
      have hsumdiff : DifferentiableAt ℝ (fun q : Vec d × ℝ =>
          ∑ i : Fin d, PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff z.1 *
            heatKernelDerivZeroExtension [i] (q.2 - z.2, z.1 - q.1)) p :=
        DifferentiableAt.fun_sum fun i _ => (hdiff [i]).const_mul _
      have hsum : ‖fderiv ℝ (fun q : Vec d × ℝ =>
          ∑ i : Fin d, PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff z.1 *
            heatKernelDerivZeroExtension [i] (q.2 - z.2, z.1 - q.1)) p‖ ≤
          (d : ℝ) * B * S := by
        rw [fderiv_fun_sum (fun i _ => (hdiff [i]).const_mul _)]
        calc
          _ ≤ ∑ i : Fin d, ‖fderiv ℝ (fun q : Vec d × ℝ =>
              PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff z.1 *
                heatKernelDerivZeroExtension [i] (q.2 - z.2, z.1 - q.1)) p‖ :=
            norm_sum_le _ _
          _ ≤ ∑ _i : Fin d, B * S := by
            apply Finset.sum_le_sum
            intro i _
            rw [fderiv_const_mul (hdiff [i]), norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (hfirst i) (hk [i] (hKi i)) (norm_nonneg _) hB
          _ = (d : ℝ) * B * S := by simp [mul_assoc]
      change ‖fderiv ℝ (fun q : Vec d × ℝ =>
        (caloricUnitTimeCutoff z.2 * PDE.euclideanCoordLaplacian caloricUnitSpatialCutoff z.1) *
          heatKernelDerivZeroExtension [] (q.2 - z.2, z.1 - q.1) +
        (2 * caloricUnitTimeCutoff z.2) *
          ∑ i : Fin d, PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff z.1 *
            heatKernelDerivZeroExtension [i] (q.2 - z.2, z.1 - q.1)) p‖ ≤ _
      rw [fderiv_fun_add ((hdiff []).const_mul _) (hsumdiff.const_mul _),
        fderiv_const_mul (hdiff []), fderiv_const_mul hsumdiff]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
      have hleft : |caloricUnitTimeCutoff z.2| *
          |PDE.euclideanCoordLaplacian caloricUnitSpatialCutoff z.1| *
          ‖fderiv ℝ (fun q : Vec d × ℝ =>
            heatKernelDerivZeroExtension [] (q.2 - z.2, z.1 - q.1)) p‖ ≤
          (d : ℝ) * B * S := by
        have hcoeff : |caloricUnitTimeCutoff z.2| *
            |PDE.euclideanCoordLaplacian caloricUnitSpatialCutoff z.1| ≤ (d : ℝ) * B := by
          simpa only [one_mul] using mul_le_mul htime hlap (abs_nonneg _) zero_le_one
        exact mul_le_mul hcoeff (hk [] hKnil) (norm_nonneg _) (by positivity)
      have hright : 2 * |caloricUnitTimeCutoff z.2| *
          ‖fderiv ℝ (fun q : Vec d × ℝ =>
            ∑ i : Fin d, PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff z.1 *
              heatKernelDerivZeroExtension [i] (q.2 - z.2, z.1 - q.1)) p‖ ≤
          2 * ((d : ℝ) * B * S) := by
        have hscaled := mul_le_mul htime hsum (norm_nonneg _) zero_le_one
        simpa only [mul_assoc, one_mul] using
          mul_le_mul_of_nonneg_left hscaled (show (0 : ℝ) ≤ 2 by norm_num)
      exact add_le_add hleft hright
  have htimeDiff : DifferentiableAt ℝ (fun q => caloricUnitCommutatorTimeKernel q z) p :=
    (((contDiffOn_caloricUnitCommutatorTimeKernel z).differentiableOn (by simp) p hp).differentiableAt
      ((isOpen_caloricUnitCutoffNeighborhood d).mem_nhds hp))
  have hspaceDiff : DifferentiableAt ℝ (fun q => caloricUnitCommutatorSpaceKernel q z) p :=
    (((contDiffOn_caloricUnitCommutatorSpaceKernel z).differentiableOn (by simp) p hp).differentiableAt
      ((isOpen_caloricUnitCutoffNeighborhood d).mem_nhds hp))
  change ‖fderiv ℝ (fun q => caloricUnitCommutatorTimeKernel q z +
    caloricUnitCommutatorSpaceKernel q z) p‖ ≤ _
  rw [fderiv_fun_add htimeDiff hspaceDiff]
  simpa only [add_assoc] using (norm_add_le _ _).trans (add_le_add ht hs)

end QSH
