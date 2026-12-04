import QuantitativeStochasticHomogenization.Ch05.Sec02.HeatHaarMeshTail
import QuantitativeStochasticHomogenization.Ch05.Sec02.HeatHaarMeshOs

/-!
# The heat-Haar lattice maximum

The countable lattice maximum is a measurable extended nonnegative random variable.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace QSH.WhiteNoise

/-- The extended absolute maximum of the actual increments on the dyadic mesh. -/
def unitCubeHeatHaarMeshMaximum (d n : ℕ) (t : ℝ)
    (ω : DyadicHaarGlobalIndex d → ℝ) : ℝ≥0∞ :=
  ⨆ k : LatticeIndex d, ENNReal.ofReal
    |unitCubeHeatHaarIncrement d n t (unitCubeHeatHaarMeshWidth d n • latticeShift k) ω|

/-- The countable lattice maximum is measurable. -/
theorem measurable_unitCubeHeatHaarMeshMaximum (d n : ℕ) (t : ℝ) :
    Measurable (unitCubeHeatHaarMeshMaximum d n t) := by
  unfold unitCubeHeatHaarMeshMaximum
  apply Measurable.iSup
  intro k
  apply ENNReal.measurable_ofReal.comp
  apply Measurable.abs
  unfold unitCubeHeatHaarIncrement heatHaarIncrement
  fun_prop

/-- Strict exceedance of the lattice maximum has a lattice witness. -/
theorem exists_unitCubeHeatHaarIncrement_of_lt_meshMaximum {d n : ℕ} {t a : ℝ}
    (ω : DyadicHaarGlobalIndex d → ℝ)
    (h : ENNReal.ofReal a < unitCubeHeatHaarMeshMaximum d n t ω) :
    ∃ k : LatticeIndex d, a <
      |unitCubeHeatHaarIncrement d n t (unitCubeHeatHaarMeshWidth d n • latticeShift k) ω| := by
  obtain ⟨k, hk⟩ := lt_iSup_iff.mp h
  exact ⟨k, lt_of_not_ge (fun hle => (not_le_of_gt hk) (ENNReal.ofReal_le_ofReal hle))⟩

/-- The extended lattice maximum inherits the centered Gaussian tail. -/
theorem measure_unitCubeHeatHaarMeshMaximum_gt {d n : ℕ} (hd : 0 < d) {t z : ℝ}
    (ht : (2 : ℝ) ^ (-(2 * (n : ℤ))) ≤ t) (ht₁ : t ≤ 1) (hz : 0 ≤ z) :
    gaussSeq (DyadicHaarGlobalIndex d)
      {ω | ENNReal.ofReal (heatHaarDimensionScale d * (2 : ℝ) ^ (-(n : ℤ)) *
        t ^ (-((d : ℝ) + 2) / 4) *
        (heatHaarMeshShift d * Real.sqrt ((n : ℝ) + 1) + z)) <
          unitCubeHeatHaarMeshMaximum d n t ω} ≤
      ENNReal.ofReal (2 * Real.exp (-z ^ 2)) := by
  refine (measure_mono ?_).trans (measure_iUnion_unitCubeHeatHaarIncrement_mesh_le hd ht ht₁ hz)
  intro ω hω
  obtain ⟨k, hk⟩ := exists_unitCubeHeatHaarIncrement_of_lt_meshMaximum ω hω
  exact Set.mem_iUnion.mpr ⟨k, hk.le⟩

/-- The extended lattice maximum is finite almost surely. -/
theorem unitCubeHeatHaarMeshMaximum_ne_top_ae {d n : ℕ} (hd : 0 < d) {t : ℝ}
    (ht : (2 : ℝ) ^ (-(2 * (n : ℤ))) ≤ t) (ht₁ : t ≤ 1) :
    ∀ᵐ ω ∂gaussSeq (DyadicHaarGlobalIndex d),
      unitCubeHeatHaarMeshMaximum d n t ω ≠ ∞ := by
  rw [ae_iff]
  simp only [not_ne_iff]
  apply le_antisymm _ bot_le
  have hlim : Filter.Tendsto (fun m : ℕ => ENNReal.ofReal (2 * Real.exp (-(m : ℝ))))
      Filter.atTop (nhds 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop : Filter.Tendsto (fun m : ℕ => (m : ℝ)) Filter.atTop Filter.atTop)).const_mul 2
    simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim ?_
  intro m
  have hm : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have htail := measure_unitCubeHeatHaarMeshMaximum_gt hd ht ht₁ hm
  refine (measure_mono ?_).trans (htail.trans ?_)
  · intro ω hω
    change unitCubeHeatHaarMeshMaximum d n t ω = ∞ at hω
    change ENNReal.ofReal _ < unitCubeHeatHaarMeshMaximum d n t ω
    rw [hω]
    exact ENNReal.ofReal_lt_top
  · apply ENNReal.ofReal_le_ofReal
    gcongr
    nlinarith [sq_nonneg (m : ℝ), Nat.cast_nonneg (α := ℝ) m]

/-- The real lattice maximum, with its value at infinity set to zero. -/
def unitCubeHeatHaarMeshMaximumReal (d n : ℕ) (t : ℝ)
    (ω : DyadicHaarGlobalIndex d → ℝ) : ℝ :=
  (unitCubeHeatHaarMeshMaximum d n t ω).toReal

/-- The real lattice maximum is measurable. -/
theorem measurable_unitCubeHeatHaarMeshMaximumReal (d n : ℕ) (t : ℝ) :
    Measurable (unitCubeHeatHaarMeshMaximumReal d n t) :=
  ENNReal.measurable_toReal.comp (measurable_unitCubeHeatHaarMeshMaximum d n t)

/-- The lattice maximum and mesh error jointly control every spatial point. -/
theorem abs_unitCubeHeatHaarIncrement_le_meshMaximum_ae {d n : ℕ} (hd : 0 < d) {t : ℝ}
    (ht : (2 : ℝ) ^ (-(2 * (n : ℤ))) ≤ t) (ht₁ : t ≤ 1) :
    ∀ᵐ ω ∂gaussSeq (DyadicHaarGlobalIndex d), ∀ x : Vec d,
      |unitCubeHeatHaarIncrement d n t x ω| ≤
        unitCubeHeatHaarMeshMaximumReal d n t ω +
          unitCubeHeatHaarMeshError d n t (unitCubeHeatHaarMeshWidth d n) ω := by
  filter_upwards [unitCubeHeatHaarMeshMaximum_ne_top_ae hd ht ht₁] with ω hω
  intro x
  refine (abs_unitCubeHeatHaarIncrement_le_dyadicMesh_of_time_lower_bound ht ω x).trans ?_
  gcongr
  have hle : ENNReal.ofReal |unitCubeHeatHaarIncrement d n t
      (unitCubeHeatHaarMeshWidth d n • latticeShift
        (cellIndex (unitCubeHeatHaarMeshWidth d n) x)) ω| ≤
      unitCubeHeatHaarMeshMaximum d n t ω := by
    unfold unitCubeHeatHaarMeshMaximum
    exact le_iSup (fun k : LatticeIndex d => ENNReal.ofReal
      |unitCubeHeatHaarIncrement d n t (unitCubeHeatHaarMeshWidth d n • latticeShift k) ω|) _
  have h := ENNReal.toReal_mono hω hle
  simpa only [unitCubeHeatHaarMeshMaximumReal, ENNReal.toReal_ofReal (abs_nonneg _)] using h

end QSH.WhiteNoise
