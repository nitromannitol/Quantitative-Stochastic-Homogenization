import QuantitativeStochasticHomogenization.Ch05.Sec02.HeatHaarMesh

/-!
# Quadratic exponential bound for the heat-Haar mesh error

The interpolation error has the scale dictated by the dyadic mesh and heat time.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace QSH.WhiteNoise

/-- The dimension-dependent coefficient in the mesh error. -/
def heatHaarMeshDimensionFactor (d : ℕ) : ℝ :=
  (d : ℝ) * ((2 : ℝ) ^ ((d : ℝ) / 2) * 2) *
    (Fintype.card {m : Fin d → Fin 2 // m ≠ 0} : ℝ)

/-- The dyadic mesh width divided by the square root of the parent volume. -/
theorem unitCubeHeatHaarMeshWidth_div_sqrt_volume (d n : ℕ) :
    unitCubeHeatHaarMeshWidth d n /
        Real.sqrt (volume.real (dyadicCell (n : ℤ) (0 : Fin d → ℤ))) =
      (2 : ℝ) ^ (-(2 * (n : ℝ))) := by
  have hv : volume.real (dyadicCell (n : ℤ) (0 : Fin d → ℤ)) =
      (2 : ℝ) ^ (-(n : ℝ) * (d : ℝ)) := by
    rw [measureReal_def, volume_dyadicCell, ENNReal.toReal_ofReal (by positivity)]
    rw [← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    rfl
  rw [unitCubeHeatHaarMeshWidth, hv, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- The mesh error is a deterministic factor times the coefficient maximum. -/
theorem unitCubeHeatHaarMeshError_eq (d n : ℕ) (t : ℝ)
    (ω : DyadicHaarGlobalIndex d → ℝ) :
    unitCubeHeatHaarMeshError d n t (unitCubeHeatHaarMeshWidth d n) ω =
      (heatHaarMeshDimensionFactor d * (2 : ℝ) ^ (-(2 * (n : ℝ))) /
        Real.sqrt t) * (unitCubeHaarCoefficientMax d n ω : ℝ) := by
  unfold unitCubeHeatHaarMeshError heatHaarMeshDimensionFactor
  have h := unitCubeHeatHaarMeshWidth_div_sqrt_volume d n
  rw [div_eq_mul_inv] at h
  rw [← h]
  ring

/-- The square root of the level grows no faster than the dyadic scale. -/
theorem sqrt_level_le_two_pow (n : ℕ) :
    Real.sqrt ((n : ℝ) + 1) ≤ (2 : ℝ) ^ n := by
  have h : n + 1 ≤ 2 ^ n := by
    simpa only [Nat.choose_one_right] using Nat.choose_succ_le_two_pow n 1
  have hr : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast h
  exact (Real.sqrt_le_self_iff.mpr (Or.inr (by have := Nat.cast_nonneg (α := ℝ) n; linarith))).trans hr

/-- The mesh factor, including its level-dependent centering, has the desired
space-time scale. -/
theorem dyadic_mesh_scale_le (d n : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    (2 : ℝ) ^ (-(2 * (n : ℝ))) / Real.sqrt t * Real.sqrt ((n : ℝ) + 1) ≤
      (2 : ℝ) ^ (-(n : ℝ)) * t ^ (-((d : ℝ) + 2) / 4) := by
  have hpow : (2 : ℝ) ^ (-(2 * (n : ℝ))) * (2 : ℝ) ^ n =
      (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have htime : (Real.sqrt t)⁻¹ ≤ t ^ (-((d : ℝ) + 2) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le]
    apply Real.rpow_le_rpow_of_exponent_ge ht ht1
    have : (0 : ℝ) ≤ d := by positivity
    linarith
  calc
    (2 : ℝ) ^ (-(2 * (n : ℝ))) / Real.sqrt t * Real.sqrt ((n : ℝ) + 1) =
        ((2 : ℝ) ^ (-(2 * (n : ℝ))) * Real.sqrt ((n : ℝ) + 1)) *
          (Real.sqrt t)⁻¹ := by ring
    _ ≤ ((2 : ℝ) ^ (-(2 * (n : ℝ))) * (2 : ℝ) ^ n) *
          t ^ (-((d : ℝ) + 2) / 4) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (sqrt_level_le_two_pow n) (by positivity)
      · exact htime
      · positivity
      · positivity
    _ = _ := by rw [hpow]

/-- The actual dyadic mesh error satisfies a quadratic exponential bound at the
heat-Haar scale, uniformly over levels and positive times at most one. -/
theorem osBound_unitCubeHeatHaarMeshError (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ 1 →
      OsBound (gaussSeq (DyadicHaarGlobalIndex d))
        (unitCubeHeatHaarMeshError d n t (unitCubeHeatHaarMeshWidth d n))
        2 (C * (2 : ℝ) ^ (-(n : ℝ)) * t ^ (-((d : ℝ) + 2) / 4)) := by
  let B : ℝ := heatHaarMeshDimensionFactor d + 1
  let A : ℝ := Real.sqrt (2 * ((d : ℝ) + 1) * Real.log 2)
  let G : ℝ := (8 : ℝ) ^ (2 : ℝ)⁻¹ * 2
  let L : ℝ := Real.log 2 ^ (2 : ℝ)⁻¹
  have hD : 0 ≤ heatHaarMeshDimensionFactor d := by
    unfold heatHaarMeshDimensionFactor
    positivity
  have hB : 0 < B := by dsimp [B]; linarith
  have hA : 0 < A := by dsimp [A]; positivity
  have hG : 0 < G := by dsimp [G]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨B * (G + A / L), by positivity, ?_⟩
  intro n t ht ht1
  let u : ℝ := (2 : ℝ) ^ (-(2 * (n : ℝ))) / Real.sqrt t
  let v : ℝ := (2 : ℝ) ^ (-(n : ℝ)) * t ^ (-((d : ℝ) + 2) / 4)
  let F : ℝ := B * u
  let S : ℝ := Real.sqrt ((n : ℝ) + 1)
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hF : 0 < F := mul_pos hB hu
  have hS : 1 ≤ S := by
    dsimp [S]
    rw [Real.one_le_sqrt]
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  have hscale : u * S ≤ v := dyadic_mesh_scale_le d n ht ht1
  have hFscale : F ≤ B * v := by
    have h : u ≤ v := (le_mul_of_one_le_right hu.le hS).trans hscale
    exact mul_le_mul_of_nonneg_left h hB.le
  have hshift : F * (A * S) ≤ B * A * v := by
    calc
      F * (A * S) = (B * A) * (u * S) := by dsimp [F]; ring
      _ ≤ (B * A) * v := mul_le_mul_of_nonneg_left hscale (mul_nonneg hB.le hA.le)
      _ = _ := by ring
  have hcenter : OsBound (gaussSeq (DyadicHaarGlobalIndex d))
      (fun ω => F * ((unitCubeHaarCoefficientMax d n ω : ℝ) - A * S))
      2 (B * v * G) := by
    have h := (osBound_unitCubeHaarCoefficientMax d n).const_mul hF
    change OsBound _ (fun ω => F * ((unitCubeHaarCoefficientMax d n ω : ℝ) - A * S))
      2 (F * G) at h
    exact h.mono_scale (mul_le_mul_of_nonneg_right hFscale hG.le)
  have hconstant : OsBound (gaussSeq (DyadicHaarGlobalIndex d))
      (fun _ => F * (A * S)) 2 (B * A * v / L) := by
    apply osBound_of_le_const measurable_const (by norm_num) (by positivity)
    exact Filter.Eventually.of_forall (fun _ => hshift)
  have hsum := osBound_add hcenter hconstant (by norm_num)
  have hsum' := hsum.mono_scale (le_of_eq (show
    B * v * G + B * A * v / L = B * (G + A / L) * v by ring))
  rw [show B * (G + A / L) * (2 : ℝ) ^ (-(n : ℝ)) *
    t ^ (-((d : ℝ) + 2) / 4) = B * (G + A / L) * v by dsimp [v]; ring]
  apply hsum'.of_le (measurable_unitCubeHeatHaarMeshError d n t _)
  intro ω
  rw [unitCubeHeatHaarMeshError_eq]
  have hM : 0 ≤ (unitCubeHaarCoefficientMax d n ω : ℝ) := by positivity
  have hle : heatHaarMeshDimensionFactor d * u ≤ F := by
    dsimp [F, B]
    nlinarith [hu.le]
  calc
    _ = (heatHaarMeshDimensionFactor d * u) *
        (unitCubeHaarCoefficientMax d n ω : ℝ) := by dsimp [u]; ring
    _ ≤ F * (unitCubeHaarCoefficientMax d n ω : ℝ) :=
      mul_le_mul_of_nonneg_right hle hM
    _ = _ := by ring

end QSH.WhiteNoise
