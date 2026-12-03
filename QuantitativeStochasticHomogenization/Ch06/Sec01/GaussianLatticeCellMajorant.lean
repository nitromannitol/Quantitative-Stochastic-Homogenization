import QuantitativeStochasticHomogenization.Ch04.Sec03.PeriodicAverages
import QuantitativeStochasticHomogenization.Ch04.Sec03.EnergyFromRate
import QuantitativeStochasticHomogenization.Ch04.Sec04.SmoothedObservationOs

/-!
# Gaussian majorants on lattice cells

A Gaussian of scale at least one is bounded on each unit lattice cell by a
summable multiple of a Gaussian of twice the scale evaluated at the cell's
center. The total weight is bounded by a constant depending only on dimension.
-/

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The dimension-dependent factor in the cellwise Gaussian majorant. -/
def gaussianLatticeCellFactor (d : ℕ) : ℝ :=
  (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp d * (2 : ℝ) ^ d

/-- The Gaussian weight assigned to a unit lattice cell. -/
def gaussianLatticeCellWeight (y : Vec d) (r : ℝ) (z : LatticeIndex d) : ℝ :=
  gaussianLatticeCellFactor d * heatKernel y (2 * r) (latticeShift z)

/-- A scale-uniform bound for the sum of the Gaussian cell weights. -/
def gaussianLatticeCellSumBound (d : ℕ) : ℝ :=
  gaussianLatticeCellFactor d * (1 + thetaError 1) ^ d

theorem gaussianLatticeCellFactor_pos (d : ℕ) : 0 < gaussianLatticeCellFactor d := by
  unfold gaussianLatticeCellFactor
  positivity

theorem gaussianLatticeCellSumBound_pos (d : ℕ) : 0 < gaussianLatticeCellSumBound d := by
  unfold gaussianLatticeCellSumBound
  exact mul_pos (gaussianLatticeCellFactor_pos d)
    (pow_pos (by linarith [thetaError_nonneg (t := 1) one_pos]) d)

theorem gaussianLatticeCellWeight_nonneg (y : Vec d) (r : ℝ) (z : LatticeIndex d) :
    0 ≤ gaussianLatticeCellWeight y r z :=
  mul_nonneg (gaussianLatticeCellFactor_pos d).le (heatKernel_nonneg _ _ _)

theorem summable_gaussianLatticeCellWeight (y : Vec d) {r : ℝ} (hr : 0 < r) :
    Summable (gaussianLatticeCellWeight y r) := by
  unfold gaussianLatticeCellWeight
  have h := (hasSum_heatKernel_add_latticeShift y 0 (show 0 < 2 * r by positivity)).summable
  simpa only [zero_add] using h.mul_left (gaussianLatticeCellFactor d)

private theorem euclideanSq_sub_latticeShift_le {x : Vec d} {z : LatticeIndex d}
    (hx : x ∈ latticeCell 1 z) : euclideanSq (x - latticeShift z) ≤ d := by
  have hi (i : Fin d) : (x - latticeShift z) i * (x - latticeShift z) i ≤ 1 := by
    obtain ⟨hlo, hhi⟩ := hx i
    simp only [one_mul] at hlo hhi
    simp only [Pi.sub_apply, latticeShift]
    nlinarith
  unfold euclideanSq dot
  calc
    ∑ i, (x - latticeShift z) i * (x - latticeShift z) i ≤
        ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => hi i
    _ = d := by simp

/-- Every point of a unit cell is dominated by its Gaussian cell weight. -/
theorem heatKernel_le_gaussianLatticeCellWeight (y : Vec d) {r : ℝ} (hr : 1 ≤ r)
    {z : LatticeIndex d} {x : Vec d} (hx : x ∈ latticeCell 1 z) :
    heatKernel y r x ≤ gaussianLatticeCellWeight y r z := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hsq := euclideanSq_sub_latticeShift_le hx
  have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  have hprod : 0 ≤ (d : ℝ) * (r ^ 2 - 1) := mul_nonneg hd (sub_nonneg.mpr hr2)
  have hexp : Real.exp (euclideanSq (x - latticeShift z) / (4 * r ^ 2)) ≤ Real.exp d := by
    apply Real.exp_le_exp.mpr
    apply (div_le_iff₀ (show 0 < 4 * r ^ 2 by positivity)).2
    nlinarith
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hsqrt0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hratio : (2 * r) / (Real.sqrt 2 * r) ≤ 2 := by
    apply (div_le_iff₀ (mul_pos hsqrt0 hr0)).2
    have hsqrt1 : 1 ≤ Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hsqrt1) hr0.le]
  have hratio0 : 0 ≤ (2 * r) / (Real.sqrt 2 * r) := by positivity
  have hscale := heatKernel_le_mul y (show 0 < Real.sqrt 2 * r by positivity)
    (show Real.sqrt 2 * r ≤ 2 * r by nlinarith [mul_nonneg (sub_nonneg.mpr hsqrt) hr0.le])
    (latticeShift z)
  have hscale' : heatKernel y (Real.sqrt 2 * r) (latticeShift z) ≤
      (2 : ℝ) ^ d * heatKernel y (2 * r) (latticeShift z) :=
    hscale.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hratio0 hratio d)
      (heatKernel_nonneg _ _ _))
  have hshift := heatKernel_le_shift x (latticeShift z) y hr0
  rw [heatKernel_comm x r y, heatKernel_comm (latticeShift z) _ y] at hshift
  calc
    heatKernel y r x ≤ (2 : ℝ) ^ ((d : ℝ) / 2) *
        Real.exp (euclideanSq (x - latticeShift z) / (4 * r ^ 2)) *
        heatKernel y (Real.sqrt 2 * r) (latticeShift z) := hshift
    _ ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp d *
        ((2 : ℝ) ^ d * heatKernel y (2 * r) (latticeShift z)) := by
      have hfactor : 0 ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := by positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left hexp hfactor) hscale'
        (heatKernel_nonneg _ _ _) (mul_nonneg hfactor (Real.exp_pos _).le)
    _ = gaussianLatticeCellWeight y r z := by
      unfold gaussianLatticeCellWeight gaussianLatticeCellFactor
      ring

/-- The total weight is bounded uniformly in the center and scale. -/
theorem tsum_gaussianLatticeCellWeight_le (y : Vec d) {r : ℝ} (hr : 1 ≤ r) :
    (∑' z, gaussianLatticeCellWeight y r z) ≤ gaussianLatticeCellSumBound d := by
  have ht : 1 ≤ (2 * r) ^ 2 := by nlinarith
  have ht0 : 0 < (2 * r) ^ 2 := by positivity
  have hE0 := thetaError_nonneg ht0
  have hE1 := thetaError_nonneg (t := 1) one_pos
  have hexp : Real.exp (-(4 * Real.pi ^ 2 * ((2 * r) ^ 2 - 1))) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]
    have hsub : 0 ≤ (2 * r) ^ 2 - 1 := sub_nonneg.mpr ht
    positivity
  have htheta : thetaError ((2 * r) ^ 2) ≤ thetaError 1 :=
    (thetaError_le_mul_exp ht).trans (mul_le_of_le_one_right hE1 hexp)
  have hperiod := periodizedHeatKernel_le y (show 0 < 2 * r by linarith) 0
  have hpow : (1 + thetaError ((2 * r) ^ 2)) ^ d ≤ (1 + thetaError 1) ^ d :=
    pow_le_pow_left₀ (by linarith) (by linarith) d
  unfold gaussianLatticeCellWeight gaussianLatticeCellSumBound
  rw [tsum_mul_left]
  apply mul_le_mul_of_nonneg_left _ (gaussianLatticeCellFactor_pos d).le
  simpa only [periodizedHeatKernel, zero_add] using hperiod.trans hpow

end QSH
