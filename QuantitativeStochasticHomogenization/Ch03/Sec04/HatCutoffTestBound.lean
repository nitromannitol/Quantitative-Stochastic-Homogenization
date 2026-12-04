import QuantitativeStochasticHomogenization.Ch03.Sec04.ZeroBoundaryExtension
import QuantitativeStochasticHomogenization.Ch03.Sec04.CutoffTestIdentity
import QuantitativeStochasticHomogenization.Ch03.Sec04.BallMeanSquareScaling
import QuantitativeStochasticHomogenization.Ch01.Sec04.HatNegativeSobolev

/-!
# Zero-extended cutoff tests on concentric balls

A smooth compactly supported cutoff of a Sobolev function on a half ball
extends by zero as a zero-boundary test on the full ball.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The cutoff product and its weak gradient extend by zero to the full ball. -/
theorem h01_zero_extend_half_ball_cutoff {r : ℝ} (hr : 0 < r)
    {v : Vec d → ℝ} {G : Vec d → Vec d} {χ : Vec d → ℝ}
    (hv : H1 (ball 0 (r / 2)) v G)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ ball 0 (r / 2)) :
    H01 (ball 0 r) ((ball 0 (r / 2)).indicator (fun x => χ x * v x))
      ((ball 0 (r / 2)).indicator (fun x => χ x • G x + v x • gradient χ x)) := by
  have hU := isOpenBoundedConvexDomain_ball (0 : Vec d) (by positivity : 0 < r / 2)
  have hV := isOpenBoundedConvexDomain_ball (0 : Vec d) hr
  have hsub : ball (0 : Vec d) (r / 2) ⊆ ball 0 r := by
    intro x hx
    change euclideanNorm (x - 0) < r / 2 at hx
    change euclideanNorm (x - 0) < r
    linarith
  have hbound : Bornology.IsBounded (ball (0 : Vec d) r) := by
    rw [ball_eq_pdeEuclideanBall 0 hr]
    exact Metric.isBounded_ball.subset (PDE.euclideanBall_subset_supBall hr)
  exact (h01_cutoff_mul hU hv.1 (fun i => hv.2.1.eval i) hv.2.2 hχ hχc hχU).zero_extend
    hU.1 hV.1 hbound hsub

/-- The full ball has exactly `2^d` times the volume of its concentric half ball. -/
theorem volume_real_ball_eq_two_pow_mul_half (r : ℝ) (hr : 0 < r) :
    volume.real (ball (0 : Vec d) r) =
      (2 : ℝ) ^ d * volume.real (ball (0 : Vec d) (r / 2)) := by
  rw [volume_real_euclideanBall r hr, volume_real_euclideanBall (r / 2) (by positivity), div_pow]
  field_simp

end QSH
