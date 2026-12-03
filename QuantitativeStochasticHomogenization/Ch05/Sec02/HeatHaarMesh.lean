import QuantitativeStochasticHomogenization.Ch05.Sec02.HeatHaarCoefficientMaximum
import QuantitativeStochasticHomogenization.Ch04.Sec05.CubeDecomposition

/-!
# Spatial mesh approximation of heat-Haar increments

A lattice point near each spatial point controls the actual increment up to a
measurable multiple of its initial-data Lipschitz majorant.
-/

open MeasureTheory
noncomputable section

namespace QSH.WhiteNoise

/-- The mesh error associated with the initial Haar coefficient maximum. -/
def unitCubeHeatHaarMeshError (d n : ℕ) (t δ : ℝ)
    (ω : DyadicHaarGlobalIndex d → ℝ) : ℝ :=
  δ * ((d : ℝ) * ((2 : ℝ) ^ ((d : ℝ) / 2) * 2) *
    ((Fintype.card {m : Fin d → Fin 2 // m ≠ 0} : ℝ) *
      (unitCubeHaarCoefficientMax d n ω : ℝ) /
      Real.sqrt (volume.real (dyadicCell (n : ℤ) (0 : Fin d → ℤ)))) / Real.sqrt t)

/-- The mesh error is measurable in the common Gaussian coordinates. -/
theorem measurable_unitCubeHeatHaarMeshError (d n : ℕ) (t δ : ℝ) :
    Measurable (unitCubeHeatHaarMeshError d n t δ) := by
  unfold unitCubeHeatHaarMeshError
  exact measurable_const.mul ((measurable_const.mul
    ((measurable_const.mul (measurable_unitCubeHaarCoefficientMax d n)).div_const _)).div_const _)

/-- The center of the lattice cell containing a point is within one mesh width. -/
theorem norm_sub_meshPoint_le {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (x : Vec d) :
    ‖x - δ • latticeShift (cellIndex δ x)‖ ≤ δ := by
  have hx : x ∈ latticeCell δ (cellIndex δ x) := (mem_latticeCell_iff hδ).2 rfl
  have hc := latticeCell_subset_closedCube δ (cellIndex δ x) hx
  apply (pi_norm_le_iff_of_nonneg hδ.le).2
  intro i
  have hi := hc i
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  linarith

/-- Every spatial value is bounded by the value at its lattice-cell center plus
an error depending on the actual Haar coefficients. -/
theorem abs_unitCubeHeatHaarIncrement_le_mesh {d n : ℕ} {t δ : ℝ}
    (ht : 0 < t) (hs : (2 : ℝ) ^ (-(n : ℤ)) ≤ Real.sqrt t) (hδ : 0 < δ)
    (ω : DyadicHaarGlobalIndex d → ℝ) (x : Vec d) :
    |unitCubeHeatHaarIncrement d n t x ω| ≤
      |unitCubeHeatHaarIncrement d n t (δ • latticeShift (cellIndex δ x)) ω| +
        unitCubeHeatHaarMeshError d n t δ ω := by
  have hdist := norm_sub_meshPoint_le hδ x
  have hlip := norm_sub_unitCubeHeatHaarIncrement_le ht hs ω x
    (δ • latticeShift (cellIndex δ x))
  have hcoef : 0 ≤ ((d : ℝ) * ((2 : ℝ) ^ ((d : ℝ) / 2) * 2) *
      ((Fintype.card {m : Fin d → Fin 2 // m ≠ 0} : ℝ) *
        (unitCubeHaarCoefficientMax d n ω : ℝ) /
        Real.sqrt (volume.real (dyadicCell (n : ℤ) (0 : Fin d → ℤ)))) / Real.sqrt t) := by
    positivity
  have hbound := mul_le_mul_of_nonneg_left hdist hcoef
  have htri := norm_add_le
    (unitCubeHeatHaarIncrement d n t x ω -
      unitCubeHeatHaarIncrement d n t (δ • latticeShift (cellIndex δ x)) ω)
    (unitCubeHeatHaarIncrement d n t (δ • latticeShift (cellIndex δ x)) ω)
  simp only [sub_add_cancel, Real.norm_eq_abs] at htri hlip
  unfold unitCubeHeatHaarMeshError
  linarith

/-- The mesh width used for the spatial interpolation of level `n`. -/
def unitCubeHeatHaarMeshWidth (d n : ℕ) : ℝ :=
  (2 : ℝ) ^ (-((2 : ℝ) + (d : ℝ) / 2) * (n : ℝ))

/-- The interpolation estimate at the dyadic heat-Haar mesh width. -/
theorem abs_unitCubeHeatHaarIncrement_le_dyadicMesh {d n : ℕ} {t : ℝ}
    (ht : 0 < t) (hs : (2 : ℝ) ^ (-(n : ℤ)) ≤ Real.sqrt t)
    (ω : DyadicHaarGlobalIndex d → ℝ) (x : Vec d) :
    |unitCubeHeatHaarIncrement d n t x ω| ≤
      |unitCubeHeatHaarIncrement d n t
        (unitCubeHeatHaarMeshWidth d n • latticeShift (cellIndex (unitCubeHeatHaarMeshWidth d n) x)) ω| +
      unitCubeHeatHaarMeshError d n t (unitCubeHeatHaarMeshWidth d n) ω := by
  apply abs_unitCubeHeatHaarIncrement_le_mesh ht hs
  unfold unitCubeHeatHaarMeshWidth
  positivity

/-- The dyadic mesh estimate applies throughout the heat time range beginning
at `2^(-2n)`. -/
theorem abs_unitCubeHeatHaarIncrement_le_dyadicMesh_of_time_lower_bound
    {d n : ℕ} {t : ℝ} (ht : (2 : ℝ) ^ (-(2 * (n : ℤ))) ≤ t)
    (ω : DyadicHaarGlobalIndex d → ℝ) (x : Vec d) :
    |unitCubeHeatHaarIncrement d n t x ω| ≤
      |unitCubeHeatHaarIncrement d n t
        (unitCubeHeatHaarMeshWidth d n • latticeShift (cellIndex (unitCubeHeatHaarMeshWidth d n) x)) ω| +
      unitCubeHeatHaarMeshError d n t (unitCubeHeatHaarMeshWidth d n) ω := by
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hp : ((2 : ℝ) ^ (-(n : ℤ))) ^ 2 ≤ t := by
    convert ht using 1
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    ring
  have hs := Real.sqrt_le_sqrt hp
  rw [Real.sqrt_sq (by positivity)] at hs
  exact abs_unitCubeHeatHaarIncrement_le_dyadicMesh htpos hs ω x

end QSH.WhiteNoise
