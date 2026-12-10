import QuantitativeStochasticHomogenization.Front.Notation
import PDEFoundation.Geometry.EuclideanBall.Basic

/-!
# Euclidean balls: basic facts

The elementary facts on the Euclidean balls `ball z T = {x | |x - z| < T}` of `Vec d` (open,
measurable, bounded, of finite positive volume, inside the sup-norm closed ball of the same radius,
equal to the ball of `PDEFoundation`). They were proved in later chapters (`HarmonicPairSpace`,
`GehringBallEstimates`, `SmoothedObservationBound`, `CoordinateMinimizerCoercivity`) and are
collected here, unchanged, so that early chapters can use them without importing those files.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Euclidean balls -/

theorem zero_le_euclideanSq (x : Vec d) : 0 ≤ euclideanSq x := by
  show 0 ≤ ∑ i, x i * x i
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem zero_le_euclideanNorm (x : Vec d) : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _

theorem sq_euclideanNorm (x : Vec d) : euclideanNorm x ^ 2 = euclideanSq x :=
  Real.sq_sqrt (zero_le_euclideanSq x)

theorem continuous_euclideanSq : Continuous (euclideanSq : Vec d → ℝ) := by
  show Continuous fun x : Vec d => ∑ i, x i * x i
  fun_prop

theorem euclideanNorm_continuous : Continuous (euclideanNorm : Vec d → ℝ) :=
  Real.continuous_sqrt.comp continuous_euclideanSq

theorem abs_coord_le_euclideanNorm (x : Vec d) (i : Fin d) : |x i| ≤ euclideanNorm x := by
  refine Real.abs_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
    (Finset.mem_univ i)

/-- The Euclidean norm is the norm of `EuclideanSpace`. -/
theorem euclideanNorm_eq_euclideanSpace_norm (x : Vec d) :
    euclideanNorm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold euclideanNorm euclideanSq dot
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.norm_eq_abs, sq]

theorem euclideanNorm_add_le_add (x y : Vec d) :
    euclideanNorm (x + y) ≤ euclideanNorm x + euclideanNorm y := by
  rw [euclideanNorm_eq_euclideanSpace_norm, euclideanNorm_eq_euclideanSpace_norm, euclideanNorm_eq_euclideanSpace_norm, WithLp.toLp_add]
  exact norm_add_le _ _

theorem euclideanNorm_sub_le_sub_add (x y z : Vec d) :
    euclideanNorm (x - y) ≤ euclideanNorm (x - z) + euclideanNorm (z - y) := by
  have h := euclideanNorm_add_le_add (x - z) (z - y)
  rwa [sub_add_sub_cancel] at h

theorem euclideanNorm_sub_comm (x y : Vec d) : euclideanNorm (x - y) = euclideanNorm (y - x) := by
  rw [euclideanNorm_eq_euclideanSpace_norm, euclideanNorm_eq_euclideanSpace_norm, ← norm_neg, ← WithLp.toLp_neg, neg_sub]

theorem isOpen_ball (z : Vec d) (T : ℝ) : IsOpen (ball z T) :=
  isOpen_lt (euclideanNorm_continuous.comp (continuous_id.sub continuous_const)) continuous_const

theorem measurableSet_ball (z : Vec d) (T : ℝ) : MeasurableSet (ball z T) :=
  (isOpen_ball z T).measurableSet

theorem ball_subset_closedBall (z : Vec d) (T : ℝ) : ball z T ⊆ Metric.closedBall z T := by
  intro y hy
  have hT : 0 ≤ T := (zero_le_euclideanNorm _).trans hy.le
  rw [Metric.mem_closedBall, dist_pi_le_iff hT]
  intro i
  rw [Real.dist_eq]
  have := abs_coord_le_euclideanNorm (y - z) i
  simp only [Pi.sub_apply] at this
  exact this.trans hy.le

theorem isBounded_ball (z : Vec d) (T : ℝ) : Bornology.IsBounded (ball z T) :=
  Metric.isBounded_closedBall.subset (ball_subset_closedBall z T)

theorem volume_ball_lt_top (z : Vec d) (T : ℝ) : volume (ball z T) < ∞ :=
  (measure_mono (ball_subset_closedBall z T)).trans_lt measure_closedBall_lt_top

theorem mem_ball_self (z : Vec d) {T : ℝ} (hT : 0 < T) : z ∈ ball z T := by
  simp [ball, euclideanNorm, euclideanSq, dot, hT]

theorem volume_ball_pos (z : Vec d) {T : ℝ} (hT : 0 < T) : 0 < volume (ball z T) :=
  (isOpen_ball z T).measure_pos volume ⟨z, mem_ball_self z hT⟩

theorem volume_real_ball_pos (z : Vec d) {T : ℝ} (hT : 0 < T) : 0 < volume.real (ball z T) :=
  ENNReal.toReal_pos (volume_ball_pos z hT).ne' (volume_ball_lt_top z T).ne

instance isFiniteMeasure_ballMeasure (z : Vec d) (T : ℝ) :
    IsFiniteMeasure (volume.restrict (ball z T)) :=
  isFiniteMeasure_restrict.2 (volume_ball_lt_top z T).ne


theorem volume_ball_ne_zero' (z : Vec d) {r : ℝ} (hr : 0 < r) : volume (ball z r) ≠ 0 :=
  (volume_ball_pos z hr).ne'

theorem volume_ball_ne_top' (z : Vec d) (r : ℝ) : volume (ball z r) ≠ ⊤ :=
  (volume_ball_lt_top z r).ne

theorem ball_subset_metric_closedBall (z : Vec d) (T : ℝ) :
    ball z T ⊆ Metric.closedBall z T := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (le_of_lt (lt_of_le_of_lt (zero_le_euclideanNorm _) hx))).2
    fun i => ?_
  rw [Real.norm_eq_abs]
  exact (abs_coord_le_euclideanNorm (x - z) i).trans (le_of_lt hx)

theorem ball_eq_euclideanBall (z : Vec d) {T : ℝ} (hT : 0 < T) :
    ball z T = PDE.euclideanBall z T := by
  ext x
  simp only [ball, PDE.euclideanBall, PDE.euclideanSqDist, PDE.vecNormSq, PDE.vecDot,
    euclideanNorm, euclideanSq, dot, Set.mem_ofPred_eq]
  exact Real.sqrt_lt' hT

end QSH
