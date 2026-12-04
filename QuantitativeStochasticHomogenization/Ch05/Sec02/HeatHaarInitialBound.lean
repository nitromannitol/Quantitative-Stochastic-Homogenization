import QuantitativeStochasticHomogenization.Ch05.Sec02.HeatHaarInitial
import QuantitativeStochasticHomogenization.Ch05.Sec04.HeatConvolutionLipschitz

/-!
# Bounds for finite heat-Haar increments

The finite initial field is bounded by its largest coefficient, and the heat
convolution inherits a spatial Lipschitz estimate.
-/

open MeasureTheory
open scoped BigOperators NNReal
noncomputable section
namespace QSH.WhiteNoise

/-- The largest absolute coefficient among the level's unit-cube Haar coordinates. -/
def unitCubeHaarCoefficientMax (d n : ℕ) (ω : DyadicHaarGlobalIndex d → ℝ) : ℝ≥0 :=
  ((unitCubeHaarPositions d n).product (Finset.univ :
    Finset {m : Fin d → Fin 2 // m ≠ 0})).sup fun p =>
      ⟨|ω (unitCubeHaarCoordinate d n p)|, abs_nonneg _⟩

/-- The initial field is almost everywhere bounded by the number of masks times
its largest coefficient divided by the square root of a parent-cell volume. -/
theorem abs_unitCubeHaarInitial_le_ae (d n : ℕ) (ω : DyadicHaarGlobalIndex d → ℝ) :
    ∀ᵐ x, |unitCubeHaarInitial d n ω x| ≤
      (Fintype.card {m : Fin d → Fin 2 // m ≠ 0} : ℝ) *
        (unitCubeHaarCoefficientMax d n ω : ℝ) /
          Real.sqrt (volume.real (dyadicCell (n : ℤ) (0 : Fin d → ℤ))) := by
  classical
  have hcoeff (z : Fin d → ℤ) (hz : z ∈ unitCubeHaarPositions d n)
      (m : {m : Fin d → Fin 2 // m ≠ 0}) :
      |ω (unitCubeHaarCoordinate d n (z, m))| ≤ (unitCubeHaarCoefficientMax d n ω : ℝ) := by
    have hmem : (z, m) ∈ (unitCubeHaarPositions d n).product
        (Finset.univ : Finset {m : Fin d → Fin 2 // m ≠ 0}) :=
      Finset.mem_product.mpr ⟨hz, Finset.mem_univ m⟩
    have h := Finset.le_sup (f := fun p : (Fin d → ℤ) × {m : Fin d → Fin 2 // m ≠ 0} =>
      (⟨|ω (unitCubeHaarCoordinate d n p)|, abs_nonneg _⟩ : ℝ≥0)) hmem
    exact_mod_cast h
  filter_upwards [ae_all_iff.mpr (fun z : Fin d → ℤ =>
      ae_all_iff.mpr (fun m : {m : Fin d → Fin 2 // m ≠ 0} =>
        dyadicHaar_ae_eq_zero_off_cell (n : ℤ) z m.1)),
    ae_all_iff.mpr (fun z : Fin d → ℤ =>
      ae_all_iff.mpr (fun m : {m : Fin d → Fin 2 // m ≠ 0} =>
        norm_dyadicHaar_ae_on_cell (n : ℤ) z m.1))] with x hoff hnorm
  by_cases h : ∃ z ∈ unitCubeHaarPositions d n, x ∈ dyadicCell (n : ℤ) z
  · obtain ⟨z, hz, hx⟩ := h
    have hsum : unitCubeHaarInitial d n ω x =
        ∑ m : {m : Fin d → Fin 2 // m ≠ 0},
          ω (unitCubeHaarCoordinate d n (z, m)) * dyadicHaar (n : ℤ) z m.1 x := by
      unfold unitCubeHaarInitial
      apply Finset.sum_eq_single_of_mem z hz
      intro w hw hwz
      have hnot : x ∉ dyadicCell (n : ℤ) w := by
        intro hxw
        exact Set.disjoint_left.mp (pairwise_disjoint_dyadicCell (n : ℤ) hwz) hxw hx
      apply Finset.sum_eq_zero
      intro m hm
      rw [hoff w m hnot, mul_zero]
    rw [hsum]
    calc
      _ ≤ ∑ m : {m : Fin d → Fin 2 // m ≠ 0},
          |ω (unitCubeHaarCoordinate d n (z, m)) * dyadicHaar (n : ℤ) z m.1 x| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m : {m : Fin d → Fin 2 // m ≠ 0},
          (unitCubeHaarCoefficientMax d n ω : ℝ) *
            (Real.sqrt (volume.real (dyadicCell (n : ℤ) (0 : Fin d → ℤ))))⁻¹ := by
        apply Finset.sum_le_sum
        intro m hm
        have hmag := hnorm z m hx
        rw [Real.norm_eq_abs] at hmag
        rw [abs_mul, hmag]
        have hv : volume.real (dyadicCell (n : ℤ) z) =
            volume.real (dyadicCell (n : ℤ) (0 : Fin d → ℤ)) := by
          simp only [measureReal_def, volume_dyadicCell]
        rw [hv]
        exact mul_le_mul_of_nonneg_right (hcoeff z hz m) (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv]; ring
  · have hzero : unitCubeHaarInitial d n ω x = 0 := by
      unfold unitCubeHaarInitial
      apply Finset.sum_eq_zero
      intro z hz
      apply Finset.sum_eq_zero
      intro m hm
      have hnot : x ∉ dyadicCell (n : ℤ) z := fun hx => h ⟨z, hz, hx⟩
      rw [hoff z m hnot, mul_zero]
    rw [hzero, abs_zero]
    positivity
/-- Spatial Lipschitz bound for the heat-Haar increment. -/
theorem norm_sub_unitCubeHeatHaarIncrement_le {d n : ℕ} {t : ℝ} (ht : 0 < t)
    (hs : (2 : ℝ) ^ (-(n : ℤ)) ≤ Real.sqrt t)
    (ω : DyadicHaarGlobalIndex d → ℝ) (x y : Vec d) :
    ‖unitCubeHeatHaarIncrement d n t x ω - unitCubeHeatHaarIncrement d n t y ω‖ ≤
      ((d : ℝ) * ((2 : ℝ) ^ ((d : ℝ) / 2) * 2) *
        ((Fintype.card {m : Fin d → Fin 2 // m ≠ 0} : ℝ) *
          (unitCubeHaarCoefficientMax d n ω : ℝ) /
          Real.sqrt (volume.real (dyadicCell (n : ℤ) (0 : Fin d → ℤ)))) /
        Real.sqrt t) * ‖x - y‖ := by
  have h := norm_sub_heat_convolution_le ht (integrable_unitCubeHaarInitial d n ω)
    (abs_unitCubeHaarInitial_le_ae d n ω) x y
  rw [heat_convolution_unitCubeHaarInitial ht hs x ω,
    heat_convolution_unitCubeHaarInitial ht hs y ω] at h
  exact h

end QSH.WhiteNoise
