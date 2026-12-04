import QuantitativeStochasticHomogenization.Ch05.Sec02.HeatHaarLatticeMaximum
import QuantitativeStochasticHomogenization.Ch05.Sec02.HeatHaarMesh

/-!
# Gaussian tails on the heat-Haar mesh

The lattice union bound has a dimension-dependent square-root level shift on
the spatial mesh used to interpolate heat-Haar increments.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace QSH.WhiteNoise

/-- The dimension-dependent factor in the spatial Gaussian lattice sum. -/
def heatHaarLatticeCount (d : ℕ) : ℝ :=
  (2 * Real.exp (3 * ((1 / 64 : ℝ) / d)) /
    (2 * ((1 / 64 : ℝ) / d) * Real.exp (-(2 * ((1 / 64 : ℝ) / d))))) ^ d

/-- The square-root shift absorbs the spatial lattice count at every level. -/
def heatHaarMeshShift (d : ℕ) : ℝ :=
  1 + Real.sqrt (max (Real.log (heatHaarLatticeCount d)) 0 +
    (d : ℝ) * (2 + (d : ℝ) / 2) * Real.log 2)

/-- The inverse mesh volume grows exponentially in the level. -/
theorem unitCubeHeatHaarMeshWidth_inv_pow (d n : ℕ) :
    (unitCubeHeatHaarMeshWidth d n)⁻¹ ^ d =
      Real.exp ((n : ℝ) * (d : ℝ) * (2 + (d : ℝ) / 2) * Real.log 2) := by
  unfold unitCubeHeatHaarMeshWidth
  rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_def_of_pos (by norm_num)]
  congr 1
  ring

/-- The dimension-only shift is positive. -/
theorem heatHaarMeshShift_pos (d : ℕ) : 0 < heatHaarMeshShift d := by
  unfold heatHaarMeshShift
  positivity

/-- The actual lattice increments have a centered Gaussian tail on the
heat-Haar mesh, with the square-root level shift absorbing the mesh count. -/
theorem measure_iUnion_unitCubeHeatHaarIncrement_mesh_le
    {d n : ℕ} (hd : 0 < d) {t z : ℝ}
    (ht : (2 : ℝ) ^ (-(2 * (n : ℤ))) ≤ t) (ht₁ : t ≤ 1) (hz : 0 ≤ z) :
    gaussSeq (DyadicHaarGlobalIndex d)
      (⋃ k : LatticeIndex d,
        {ω | heatHaarDimensionScale d * (2 : ℝ) ^ (-(n : ℤ)) *
            t ^ (-((d : ℝ) + 2) / 4) *
            (heatHaarMeshShift d * Real.sqrt ((n : ℝ) + 1) + z) ≤
          |unitCubeHeatHaarIncrement d n t
            (unitCubeHeatHaarMeshWidth d n • latticeShift k) ω|}) ≤
      ENNReal.ofReal (2 * Real.exp (-z ^ 2)) := by
  let c := heatHaarLatticeCount d
  let b : ℝ := (d : ℝ) * (2 + (d : ℝ) / 2) * Real.log 2
  let a := heatHaarMeshShift d
  let s := Real.sqrt ((n : ℝ) + 1)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hc : 0 < c := by
    dsimp [c, heatHaarLatticeCount]
    positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = (n : ℝ) + 1 := by dsimp [s]; rw [Real.sq_sqrt]; positivity
  have hs1 : 1 ≤ s := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hr : 0 ≤ max (Real.log c) 0 + b := by positivity
  have ha : a = 1 + Real.sqrt (max (Real.log c) 0 + b) := rfl
  have ha1 : 1 ≤ a := by rw [ha]; have := Real.sqrt_nonneg (max (Real.log c) 0 + b); linarith
  have ha2 : max (Real.log c) 0 + b ≤ a ^ 2 := by
    have hsq := Real.sq_sqrt hr
    have hnonneg := Real.sqrt_nonneg (max (Real.log c) 0 + b)
    rw [ha]
    nlinarith
  have hu : 1 ≤ a * s + z := by nlinarith
  have hcount : Real.log c + (n : ℝ) * b ≤ (a * s + z) ^ 2 - z ^ 2 := by
    have hlog := le_max_left (Real.log c) 0
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hm := mul_nonneg (show 0 ≤ a ^ 2 - (max (Real.log c) 0 + b) by linarith)
      (show 0 ≤ (n : ℝ) + 1 by positivity)
    have hzprod : 0 ≤ a * s * z := by positivity
    have hterm : a ^ 2 * ((n : ℝ) + 1) = (a * s) ^ 2 := by
      rw [← hs2]
      ring
    nlinarith [mul_nonneg hb hn, mul_nonneg (le_max_right (Real.log c) 0) hn]
  have hδ : 0 < unitCubeHeatHaarMeshWidth d n := by
    unfold unitCubeHeatHaarMeshWidth
    positivity
  have hδ₁ : unitCubeHeatHaarMeshWidth d n ≤ 1 := by
    unfold unitCubeHeatHaarMeshWidth
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    simpa only [neg_mul] using
      (neg_nonpos.mpr (show 0 ≤ ((2 : ℝ) + (d : ℝ) / 2) * (n : ℝ) by positivity))
  have htail := measure_iUnion_unitCubeHeatHaarIncrement_le_of_time_lower_bound
    hd ht ht₁ hδ hδ₁ hu
  apply htail.trans
  apply ENNReal.ofReal_le_ofReal
  change 2 * Real.exp (-(a * s + z) ^ 2) * c *
    (unitCubeHeatHaarMeshWidth d n)⁻¹ ^ d ≤ 2 * Real.exp (-z ^ 2)
  rw [unitCubeHeatHaarMeshWidth_inv_pow, ← Real.exp_log hc]
  calc
    _ = 2 * Real.exp (-(a * s + z) ^ 2 + Real.log c + (n : ℝ) * b) := by
      rw [Real.exp_add, Real.exp_add]
      dsimp [b]
      ring
    _ ≤ 2 * Real.exp (-z ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      linarith

/-- On the same sample, the lattice tail and the mesh error control every
spatial point. -/
theorem measure_exists_unitCubeHeatHaarIncrement_le_meshError
    {d n : ℕ} (hd : 0 < d) {t z : ℝ}
    (ht : (2 : ℝ) ^ (-(2 * (n : ℤ))) ≤ t) (ht₁ : t ≤ 1) (hz : 0 ≤ z) :
    gaussSeq (DyadicHaarGlobalIndex d)
      {ω | ∃ x : Vec d,
        heatHaarDimensionScale d * (2 : ℝ) ^ (-(n : ℤ)) *
            t ^ (-((d : ℝ) + 2) / 4) *
            (heatHaarMeshShift d * Real.sqrt ((n : ℝ) + 1) + z) +
            unitCubeHeatHaarMeshError d n t (unitCubeHeatHaarMeshWidth d n) ω <
          |unitCubeHeatHaarIncrement d n t x ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-z ^ 2)) := by
  refine (measure_mono ?_).trans (measure_iUnion_unitCubeHeatHaarIncrement_mesh_le hd ht ht₁ hz)
  intro ω hω
  obtain ⟨x, hx⟩ := hω
  apply Set.mem_iUnion.mpr
  refine ⟨cellIndex (unitCubeHeatHaarMeshWidth d n) x, ?_⟩
  have hm := abs_unitCubeHeatHaarIncrement_le_dyadicMesh_of_time_lower_bound ht ω x
  change heatHaarDimensionScale d * (2 : ℝ) ^ (-(n : ℤ)) *
    t ^ (-((d : ℝ) + 2) / 4) *
    (heatHaarMeshShift d * Real.sqrt ((n : ℝ) + 1) + z) ≤
      |unitCubeHeatHaarIncrement d n t
        (unitCubeHeatHaarMeshWidth d n • latticeShift (cellIndex (unitCubeHeatHaarMeshWidth d n) x)) ω|
  linarith

end QSH.WhiteNoise
