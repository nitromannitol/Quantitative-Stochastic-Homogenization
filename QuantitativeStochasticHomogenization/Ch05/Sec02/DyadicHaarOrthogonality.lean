import QuantitativeStochasticHomogenization.Ch05.Sec02.DyadicHaarZeroMask
import QuantitativeStochasticHomogenization.Ch05.Sec02.DyadicAncestors

/-!
# Orthogonality of dyadic Haar functions

Haar functions on distinct parents at a fixed level are orthogonal. At different
levels, a finer Haar function with nonzero mask is orthogonal to every coarser
Haar function.
-/

open MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace

noncomputable section

namespace QSH.WhiteNoise

private theorem cell_ne_top {d : ℕ} (n : ℤ) (z : Fin d → ℤ) :
    volume (dyadicCell n z) ≠ ∞ := by
  rw [volume_dyadicCell]
  exact ENNReal.ofReal_ne_top

private theorem child_subset {d : ℕ} (n : ℤ) (z : Fin d → ℤ) (η : Fin d → Fin 2) :
    childCell n z η ⊆ dyadicCell n z := by
  rw [dyadicCell_eq_iUnion_children]
  exact subset_iUnion (fun η => childCell n z η) η

/-- A Haar function pairs to zero with an indicator disjoint from its parent. -/
theorem inner_dyadicHaar_indicator_eq_zero_of_disjoint {d : ℕ} (n : ℤ)
    (z : Fin d → ℤ) (m : Fin d → Fin 2) (s : Set (Fin d → ℝ))
    (hs : MeasurableSet s) (hμs : volume s ≠ ∞) (hd : Disjoint (dyadicCell n z) s) :
    inner ℝ (dyadicHaar n z m) (indicatorConstLp 2 hs hμs (1 : ℝ)) = 0 := by
  classical
  rw [dyadicHaar_eq_indicator_sum, sum_inner]
  apply Finset.sum_eq_zero
  intro η _
  rw [inner_smul_left, RCLike.conj_to_real,
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
      (measurableSet_dyadicCell _ _) hs (cell_ne_top _ _) hμs]
  have hdis : Disjoint (childCell n z η) s := hd.mono_left (child_subset n z η)
  change Disjoint (dyadicCell (n + 1) (fun i => 2 * z i + (η i : ℕ))) s at hdis
  rw [Set.disjoint_iff_inter_eq_empty.mp hdis, measureReal_empty, mul_zero]

/-- A nonconstant Haar function pairs to zero with an indicator containing its parent. -/
theorem inner_dyadicHaar_indicator_eq_zero_of_subset {d : ℕ} (n : ℤ)
    (z : Fin d → ℤ) {m : Fin d → Fin 2} (hm : m ≠ 0) (s : Set (Fin d → ℝ))
    (hs : MeasurableSet s) (hμs : volume s ≠ ∞) (hsub : dyadicCell n z ⊆ s) :
    inner ℝ (dyadicHaar n z m) (indicatorConstLp 2 hs hμs (1 : ℝ)) = 0 := by
  classical
  have heq : inner ℝ (dyadicHaar n z m) (indicatorConstLp 2 hs hμs (1 : ℝ)) =
      inner ℝ (dyadicHaar n z m)
        (indicatorConstLp 2 (measurableSet_dyadicCell n z) (cell_ne_top n z) (1 : ℝ)) := by
    rw [dyadicHaar_eq_indicator_sum, sum_inner, sum_inner]
    apply Finset.sum_congr rfl
    intro η _
    rw [inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
      (measurableSet_dyadicCell _ _) hs (cell_ne_top _ _) hμs,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
      (measurableSet_dyadicCell _ _) (measurableSet_dyadicCell n z)
        (cell_ne_top _ _) (cell_ne_top n z)]
    change _ * volume.real (childCell n z η ∩ s) =
      _ * volume.real (childCell n z η ∩ dyadicCell n z)
    rw [Set.inter_eq_left.mpr ((child_subset n z η).trans hsub),
      Set.inter_eq_left.mpr (child_subset n z η)]
  rw [heq]
  have hc := inner_dyadicHaar_dyadicCellIndicator_eq_zero n z hm
  unfold dyadicCellIndicator at hc
  rw [inner_smul_right] at hc
  have hn : (Real.sqrt (volume.real (dyadicCell n z)))⁻¹ ≠ 0 := by
    apply inv_ne_zero
    apply (Real.sqrt_pos.2 _).ne'
    rw [measureReal_def, volume_dyadicCell, ENNReal.toReal_ofReal (by positivity)]
    positivity
  exact (mul_eq_zero.mp hc).resolve_left hn

/-- Haar functions on distinct parents at the same level are orthogonal. -/
theorem inner_dyadicHaar_eq_zero_of_ne {d : ℕ} (n : ℤ) {z w : Fin d → ℤ}
    (hzw : z ≠ w) (m k : Fin d → Fin 2) :
    inner ℝ (dyadicHaar n z m) (dyadicHaar n w k) = 0 := by
  classical
  rw [dyadicHaar_eq_indicator_sum n w k, inner_sum]
  apply Finset.sum_eq_zero
  intro η _
  rw [inner_smul_right]
  have hd : Disjoint (dyadicCell n z) (childCell n w η) :=
    (pairwise_disjoint_dyadicCell n hzw).mono_right (child_subset n w η)
  rw [inner_dyadicHaar_indicator_eq_zero_of_disjoint n z m _
    (measurableSet_dyadicCell _ _) (cell_ne_top _ _) hd, mul_zero]

/-- A nonconstant Haar function on a finer parent is orthogonal to any coarser one. -/
theorem inner_dyadicHaar_eq_zero_of_lt {d : ℕ} {n l : ℤ} (hnl : n < l)
    (z w : Fin d → ℤ) {m : Fin d → Fin 2} (hm : m ≠ 0) (k : Fin d → Fin 2) :
    inner ℝ (dyadicHaar l w m) (dyadicHaar n z k) = 0 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j : ℕ, l = n + 1 + (j : ℤ) := by
    refine ⟨(l - (n + 1)).toNat, ?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  obtain ⟨a, ha⟩ := exists_dyadicCell_ancestor (n + 1) j w
  rw [← hj] at ha
  rw [dyadicHaar_eq_indicator_sum n z k, inner_sum]
  apply Finset.sum_eq_zero
  intro η _
  rw [inner_smul_right]
  by_cases h : a = (fun i => 2 * z i + (η i : ℕ))
  · have hsub : dyadicCell l w ⊆ childCell n z η := by
      simpa only [childCell, h] using ha
    rw [inner_dyadicHaar_indicator_eq_zero_of_subset l w hm _
      (measurableSet_dyadicCell _ _) (cell_ne_top _ _) hsub, mul_zero]
  · have hd : Disjoint (dyadicCell l w) (childCell n z η) := by
      apply (pairwise_disjoint_dyadicCell (n + 1) h).mono_left ha
    rw [inner_dyadicHaar_indicator_eq_zero_of_disjoint l w m _
      (measurableSet_dyadicCell _ _) (cell_ne_top _ _) hd, mul_zero]

end QSH.WhiteNoise
