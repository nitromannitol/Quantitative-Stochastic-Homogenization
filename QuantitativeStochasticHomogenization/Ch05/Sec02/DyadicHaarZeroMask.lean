import QuantitativeStochasticHomogenization.Ch05.Sec02.DyadicHaarBasis

/-!
# The constant mask of a dyadic Haar family

The zero mask gives the normalized indicator of the parent, and all other masks
are orthogonal to this indicator.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH.WhiteNoise

private theorem dyadicCell_volume_ne_top {d : ℕ} (n : ℤ) (z : Fin d → ℤ) :
    volume (dyadicCell n z) ≠ ∞ := by
  rw [volume_dyadicCell]
  exact ENNReal.ofReal_ne_top

/-- The normalized indicator of a dyadic cell as a real `L²` function. -/
def dyadicCellIndicator {d : ℕ} (n : ℤ) (z : Fin d → ℤ) :
    Lp ℝ 2 (volume : Measure (Fin d → ℝ)) :=
  (Real.sqrt (volume.real (dyadicCell n z)))⁻¹ •
    indicatorConstLp 2 (measurableSet_dyadicCell n z) (dyadicCell_volume_ne_top n z) (1 : ℝ)

/-- The Haar function of mask zero is the normalized indicator of its parent. -/
theorem dyadicHaar_zero_eq_dyadicCellIndicator {d : ℕ} (n : ℤ) (z : Fin d → ℤ) :
    dyadicHaar n z 0 = dyadicCellIndicator n z := by
  classical
  rw [dyadicHaar_eq_indicator_sum, dyadicCellIndicator]
  simp only [haarChildSign, haarSign, Pi.zero_apply, zero_ne_one, false_and, ite_false,
    Finset.prod_const_one, mul_one, ← Finset.smul_sum]
  congr 1
  let I (η : Fin d → Fin 2) : Lp ℝ 2 (volume : Measure (Fin d → ℝ)) :=
    indicatorConstLp 2 (measurableSet_dyadicCell (n + 1) (fun i => 2 * z i + (η i : ℕ)))
      (dyadicCell_volume_ne_top (n + 1) (fun i => 2 * z i + (η i : ℕ))) (1 : ℝ)
  change (∑ η, I η) =
    indicatorConstLp 2 (measurableSet_dyadicCell n z) (dyadicCell_volume_ne_top n z) 1
  apply Lp.ext
  have hI : ∀ η : Fin d → Fin 2, ⇑(I η) =ᵐ[volume] (childCell n z η).indicator (fun _ => 1) :=
    fun _ => indicatorConstLp_coeFn
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ I, ae_all_iff.mpr hI,
    indicatorConstLp_coeFn (p := 2) (hs := measurableSet_dyadicCell n z)
      (hμs := dyadicCell_volume_ne_top n z) (c := (1 : ℝ))] with x hsum hi hp
  rw [hsum, hp]
  simp_rw [hi]
  have hsub (η : Fin d → Fin 2) : childCell n z η ⊆ dyadicCell n z := by
    rw [dyadicCell_eq_iUnion_children]
    exact subset_iUnion (fun η => childCell n z η) η
  by_cases hx : x ∈ dyadicCell n z
  · obtain ⟨η, hη⟩ := Set.mem_iUnion.mp ((dyadicCell_eq_iUnion_children n z) ▸ hx)
    change x ∈ childCell n z η at hη
    rw [indicator_of_mem hx, Finset.sum_eq_single η]
    · exact indicator_of_mem hη _
    · intro θ _ hθ
      apply indicator_of_notMem
      intro hxθ
      exact Set.disjoint_left.mp (pairwise_disjoint_dyadicCell_children n z hθ) hxθ hη
    · exact fun h => (h (Finset.mem_univ η)).elim
  · rw [indicator_of_notMem hx]
    exact Finset.sum_eq_zero (fun η _ => indicator_of_notMem (fun h => hx (hsub η h)) _)

/-- A nonzero Haar mask is orthogonal to the normalized parent indicator. -/
theorem inner_dyadicHaar_dyadicCellIndicator_eq_zero {d : ℕ} (n : ℤ) (z : Fin d → ℤ)
    {m : Fin d → Fin 2} (hm : m ≠ 0) :
    inner ℝ (dyadicHaar n z m) (dyadicCellIndicator n z) = 0 := by
  classical
  rw [← dyadicHaar_zero_eq_dyadicCellIndicator]
  simpa only [hm, ite_false] using (orthonormal_iff_ite.mp (orthonormal_dyadicHaar n z)) m 0

end QSH.WhiteNoise
