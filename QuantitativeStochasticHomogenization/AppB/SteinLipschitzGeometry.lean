import QuantitativeStochasticHomogenization.AppB.DefinitionB1
import QuantitativeStochasticHomogenization.Ch03.Sec05.GraphCylinderDensity
import QuantitativeStochasticHomogenization.AppC.BallLebesgueDifferentiation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Geometry of the special Lipschitz domains in the extension theorem

The signed vertical depth is globally Lipschitz and decreases at unit rate
along the inward chart direction. Exterior samples are contained in a cube
strictly inside the special domain. Translation invariance and the depth
identity also give a null boundary without differentiating the chart.
-/

open MeasureTheory Set
open scoped NNReal ENNReal Pointwise Matrix
noncomputable section
namespace QSH.SteinLipschitz

/-- The signed depth in a special Lipschitz domain and its inward direction. -/
structure Depth (d : ℕ) where
  h : Vec d → ℝ
  n : Vec d
  L : ℝ≥0
  lip : LipschitzWith L h
  norm_n : ‖n‖ ≤ 1
  along : ∀ (x : Vec d) (t : ℝ), h (x + t • n) = h x - t

namespace Depth

variable {d : ℕ} (H : Depth d)

def interior : Set (Vec d) := {x | H.h x < 0}
def exterior : Set (Vec d) := {x | 0 < H.h x}

theorem interior_open : IsOpen H.interior := isOpen_lt H.lip.continuous continuous_const
theorem exterior_open : IsOpen H.exterior := isOpen_lt continuous_const H.lip.continuous

theorem closure_interior : closure H.interior = {x | H.h x ≤ 0} := by
  refine subset_antisymm (closure_minimal (fun x hx => show H.h x ≤ 0 from le_of_lt hx)
    (isClosed_le H.lip.continuous continuous_const)) ?_
  intro x hx
  change H.h x ≤ 0 at hx
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  have ht : 0 < ε / 2 := half_pos hε
  refine ⟨x + (ε / 2) • H.n, ?_, ?_⟩
  · change H.h (x + (ε / 2) • H.n) < 0
    rw [H.along]
    linarith
  · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht]
    exact (mul_le_of_le_one_right ht.le H.norm_n).trans_lt (half_lt_self hε)

theorem frontier_interior : frontier H.interior = {x | H.h x = 0} := by
  rw [H.interior_open.frontier_eq, H.closure_interior]
  ext x
  change (H.h x ≤ 0 ∧ ¬ H.h x < 0) ↔ H.h x = 0
  exact ⟨fun h => le_antisymm h.1 (le_of_not_gt h.2), fun h => by simp [h]⟩

theorem zero_level_null : volume {x | H.h x = 0} = 0 := by
  let t : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have ht0 (m : ℕ) : 0 < t m := by dsimp [t]; positivity
  have ht1 (m : ℕ) : t m ≤ 1 := by
    dsimp [t]
    apply (div_le_one (by positivity)).mpr
    linarith
  let v : ℕ → Vec d := fun m => t m • H.n
  have hb : Bornology.IsBounded (range v) := Metric.isBounded_closedBall.subset (by
    rintro _ ⟨m, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖t m • H.n‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ht0 m)]
    exact (mul_le_of_le_one_right (ht0 m).le H.norm_n).trans (ht1 m))
  have hlevel (m : ℕ) {x : Vec d} (hx : x ∈ ({v m} : Set (Vec d)) + {x | H.h x = 0}) :
      H.h x = -t m := by
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    change H.h b = 0 at hb
    change H.h (a + b) = -t m
    rw [mem_singleton_iff.mp ha, add_comm]
    change H.h (b + t m • H.n) = -t m
    rw [H.along, hb, zero_sub]
  apply Measure.addHaar_eq_zero_of_disjoint_translates volume v hb
  · intro m n hmn
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have he : t m = t n := neg_injective ((hlevel m hx).symm.trans (hlevel n hy))
    simp only [t, one_div, inv_inj, add_right_cancel_iff] at he
    exact hmn (by exact_mod_cast he)
  · exact (isClosed_eq H.lip.continuous continuous_const).measurableSet

theorem frontier_null : volume (frontier H.interior) = 0 := by
  rw [H.frontier_interior, H.zero_level_null]

/-- A cube around the interior point twice the exterior depth along the
inward direction. Its radius leaves a uniform interior margin. -/
def sampleCenter (y : Vec d) : Vec d := y + (2 * H.h y) • H.n

def sampleRadius (y : Vec d) : ℝ := H.h y / (2 * ((H.L : ℝ) + 1))

def sampleCube (y : Vec d) : Set (Vec d) := Metric.ball (H.sampleCenter y) (H.sampleRadius y)

theorem sampleRadius_pos {y : Vec d} (hy : y ∈ H.exterior) : 0 < H.sampleRadius y := by
  change 0 < H.h y at hy
  unfold sampleRadius
  positivity

theorem center_height (y : Vec d) : H.h (H.sampleCenter y) = -H.h y := by
  rw [sampleCenter, H.along]
  ring

theorem sample_height {y z : Vec d} (hy : y ∈ H.exterior) (hz : z ∈ H.sampleCube y) :
    -3 * H.h y / 2 ≤ H.h z ∧ H.h z ≤ -H.h y / 2 := by
  change 0 < H.h y at hy
  have hd : dist z (H.sampleCenter y) < H.sampleRadius y := hz
  have hdiff := H.lip.dist_le_mul z (H.sampleCenter y)
  rw [Real.dist_eq, H.center_height] at hdiff
  have hL : 0 ≤ (H.L : ℝ) := NNReal.zero_le_coe
  unfold sampleRadius at hd
  have hd' := (lt_div_iff₀ (by positivity : 0 < 2 * ((H.L : ℝ) + 1))).mp hd
  have hh : (H.L : ℝ) * dist z (H.sampleCenter y) ≤ H.h y / 2 := by
    nlinarith [dist_nonneg (x := z) (y := H.sampleCenter y)]
  obtain ⟨h₁, h₂⟩ := abs_le.mp (hdiff.trans hh)
  constructor <;> linarith

theorem sample_inside {y : Vec d} (hy : y ∈ H.exterior) :
    H.sampleCube y ⊆ H.interior := fun z hz =>
  (H.sample_height hy hz).2.trans_lt (by change 0 < H.h y at hy; linarith)

theorem sample_distance {y z : Vec d} (hy : y ∈ H.exterior) (hz : z ∈ H.sampleCube y) :
    dist y z ≤ 3 * H.h y := by
  change 0 < H.h y at hy
  have hd : dist z (H.sampleCenter y) < H.sampleRadius y := hz
  have hc : dist y (H.sampleCenter y) ≤ 2 * H.h y := by
    rw [dist_comm, dist_eq_norm, sampleCenter, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 2 * H.h y)]
    exact mul_le_of_le_one_right (by positivity) H.norm_n
  have hr : H.sampleRadius y ≤ H.h y := by
    unfold sampleRadius
    exact div_le_self hy.le (by nlinarith [show 0 ≤ (H.L : ℝ) from NNReal.zero_le_coe])
  rw [dist_comm] at hd
  exact (dist_triangle y (H.sampleCenter y) z).trans (by linarith)

/-- The exterior points whose sampling cube contains z. -/
def incident (z : Vec d) : Set (Vec d) := {y ∈ H.exterior | z ∈ H.sampleCube y}

theorem incident_measurable (z : Vec d) : MeasurableSet (H.incident z) := by
  have hc : Continuous H.sampleCenter :=
    continuous_id.add ((continuous_const.mul H.lip.continuous).smul continuous_const)
  have hr : Continuous H.sampleRadius := H.lip.continuous.div_const _
  exact H.exterior_open.measurableSet.inter
    (isOpen_lt (continuous_const.dist hc) hr).measurableSet

/-- The counting estimate used in Tonelli's theorem for the normalized sampling cubes. -/
theorem incident_count (z : Vec d) :
    ∫⁻ y in H.incident z, ENNReal.ofReal ((H.h y)⁻¹ ^ d) ≤ ENNReal.ofReal (18 ^ d) := by
  by_cases hz : z ∈ H.interior
  · change H.h z < 0 at hz
    let b := -H.h z
    have hb : 0 < b := by dsimp [b]; linarith
    have hregion : H.incident z ⊆ Metric.closedBall z (6 * b) := by
      intro y hy
      have hm := (H.sample_height hy.1 hy.2).2
      have hd := H.sample_distance hy.1 hy.2
      rw [Metric.mem_closedBall]
      exact hd.trans (by dsimp [b]; linarith)
    have hi : ∀ y ∈ H.incident z,
        ENNReal.ofReal ((H.h y)⁻¹ ^ d) ≤ ENNReal.ofReal ((3 / (2 * b)) ^ d) := by
      intro y hy
      have hh : 0 < H.h y := hy.1
      have hm := (H.sample_height hy.1 hy.2).1
      have hh' : 2 * b / 3 ≤ H.h y := by dsimp [b]; linarith
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (inv_nonneg.mpr hh.le) ?_ _)
      exact ((inv_le_inv₀ hh (by positivity)).2 hh').trans_eq (by field_simp)
    calc _ ≤ ∫⁻ _y in H.incident z, ENNReal.ofReal ((3 / (2 * b)) ^ d) :=
          setLIntegral_mono measurable_const hi
      _ ≤ ∫⁻ _y in Metric.closedBall z (6 * b), ENNReal.ofReal ((3 / (2 * b)) ^ d) :=
          lintegral_mono_set hregion
      _ = _ := by
        rw [setLIntegral_const, ← ENNReal.ofReal_toReal measure_closedBall_lt_top.ne,
          ← measureReal_def, volume_real_metric_closedBall z (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
        congr 1
        congr 1
        field_simp
        norm_num
  · have hempty : H.incident z = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
      hz (H.sample_inside hy.1 hy.2)
    rw [hempty]
    simp

end Depth

variable {d : ℕ}

/-- Package an arbitrary Lipschitz graph in orthogonal coordinates as a
special domain, without using higher derivatives of its graph. -/
def depthOfChart (Q : Mat d) (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (i : Fin d) {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {L : ℝ≥0}
    (hγ : LipschitzWith L γ) : Depth d where
  h x := γ (coordsExcept i (Q *ᵥ x)) - (Q *ᵥ x) i
  n := Qᵀ *ᵥ Pi.single i 1
  L := (L + 1) * d
  lip := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hQn (z : Vec d) : euclideanNorm (Q *ᵥ z) ≤ d * ‖z‖ :=
      (GraphCylinderGeometry.euclideanNorm_mulVec hQ z).le.trans
        (GraphCylinderGeometry.euclideanNorm_le_mul_norm z)
    have hc : dist (coordsExcept i (Q *ᵥ x)) (coordsExcept i (Q *ᵥ y)) ≤
        d * dist x y := by
      rw [dist_eq_norm, dist_eq_norm,
        show coordsExcept i (Q *ᵥ x) - coordsExcept i (Q *ᵥ y) =
            coordsExcept i (Q *ᵥ (x-y)) by rw [Matrix.mulVec_sub]; rfl]
      exact (BoundaryChartNormal.norm_coordsExcept_le i _).trans (hQn _)
    have hg := (hγ.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left hc (NNReal.zero_le_coe))
    have hi : |(Q *ᵥ x) i - (Q *ᵥ y) i| ≤ d * dist x y := by
      rw [dist_eq_norm, ← Pi.sub_apply, ← Matrix.mulVec_sub]
      exact (abs_coord_le_euclideanNorm _ _).trans (hQn _)
    rw [Real.dist_eq] at hg ⊢
    rw [show γ (coordsExcept i (Q *ᵥ x)) - (Q *ᵥ x) i -
        (γ (coordsExcept i (Q *ᵥ y)) - (Q *ᵥ y) i) =
        (γ (coordsExcept i (Q *ᵥ x)) - γ (coordsExcept i (Q *ᵥ y))) -
          ((Q *ᵥ x) i - (Q *ᵥ y) i) by ring]
    exact (abs_sub _ _).trans ((add_le_add hg hi).trans_eq (by push_cast; ring))
  norm_n := by
    refine (GraphCylinderGeometry.norm_le_euclideanNorm'' _).trans ?_
    rw [← GraphCylinderGeometry.euclideanNorm_mulVec hQ,
      mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ,
      GraphCylinderGeometry.euclideanNorm_single, abs_one]
  along := by
    intro x t
    rw [Matrix.mulVec_add, Matrix.mulVec_smul,
      mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ, coordsExcept_add_smul_single]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    ring

end QSH.SteinLipschitz
