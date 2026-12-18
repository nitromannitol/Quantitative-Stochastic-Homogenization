import QuantitativeStochasticHomogenization.AppB.DirichletCone
import QuantitativeStochasticHomogenization.AppC.VanishingSobolevPoincare
import QuantitativeStochasticHomogenization.AppC.BallIntegralContinuity
import QuantitativeStochasticHomogenization.Ch03.Sec05.HalfBallCore
import QuantitativeStochasticHomogenization.Ch07.Sec01.Lemma76Setup

/-!
# The exterior portion in the boundary Poincaré estimate

If an interior ball fails at a point of the smaller ball, translate an
exterior point back along the inward direction. A ball about the translate
lies in the exterior. Its volume is a fixed fraction of the larger ball.
The resulting estimate also works in dimension one.
-/

open MeasureTheory Set
open scoped ENNReal

namespace QSH.Dirichlet

variable {d : ℕ} {U N : Set (Vec d)} {z x e : Vec d} {L r : ℝ}

theorem Inward.exterior (h : Inward U N L e) (hL : 1 ≤ L) (he : euclideanNorm e = 1)
    (hr : 0 < r) (hn : ball z (3*r) ⊆ N) (hx : x ∈ ball z r)
    (hfail : ¬ball x (r/4) ⊆ U) :
    ∃ a : Vec d, ball a (r/4/L) ⊆ ball z (2*r) \ U := by
  obtain ⟨y,hy,hyU⟩ := Set.not_subset.mp hfail
  have hx' : euclideanNorm (x-z) < r := hx
  have hy' : euclideanNorm (y-x) < r/4 := hy
  have hyz : euclideanNorm (y-z) < 5*r/4 := by
    linarith [euclideanNorm_sub_le_sub_add y z x]
  have hyN : y ∈ N := hn (show euclideanNorm (y-z) < 3*r by linarith)
  let v := (r/4) • e
  have hv : euclideanNorm v = r/4 := by
    unfold v
    rw [euclideanNorm_smul_abs, abs_of_pos (by positivity : 0 < r/4), he, mul_one]
  refine ⟨y-v, fun w hw => ?_⟩
  have hw' : euclideanNorm (w-(y-v)) < r/4/L := hw
  have hwv : euclideanNorm (w+v-y) < r/4/L := by rwa [show w+v-y = w-(y-v) by abel]
  have hdist := hwv.trans_le (div_le_self (by positivity) hL)
  have hwz : euclideanNorm (w+v-z) < 3*r/2 := by
    linarith [euclideanNorm_sub_le_sub_add (w+v) z y]
  have hwz' : euclideanNorm (w-z) < 2*r := by
    have h' := euclideanNorm_sub_le_sub_add w z (w+v)
    rw [euclideanNorm_sub_comm w (w+v), add_sub_cancel_left, hv] at h'
    linarith
  refine ⟨hwz', fun hwU => hyU ?_⟩
  have hwN : w ∈ N := hn (show euclideanNorm (w-z) < 3*r by linarith)
  have hwvN : w+v ∈ N := hn (show euclideanNorm (w+v-z) < 3*r by linarith)
  refine h (w+v) hwvN (r/4) (by positivity) ?_ y hyN ?_
  · change w+v-v ∈ U ∩ N
    rw [add_sub_cancel_right]
    exact ⟨hwU, hwN⟩
  · rw [euclideanNorm_sub_comm, mul_comm]
    exact ((lt_div_iff₀ (zero_lt_one.trans_le hL)).mp hwv).le

/-- Comparison of means between balls of radii r/4 and 2r. -/
theorem rms_small {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (ball z (2*r))))
    (hr : 0 < r) (hx : x ∈ ball z r) :
    scalarRms volume (ball x (r/4)) f ≤
      Real.sqrt (8 ^ d) * scalarRms volume (ball z (2*r)) f := by
  have hs : ball x (r/4) ⊆ ball z (2*r) := by
    apply ball_subset_ball_of_norm
    have : euclideanNorm (x-z) < r := hx
    linarith
  refine (scalarRms_le_of_subset hs (volume_ball_lt_top _ _)
    (volume_real_ball_pos x (by positivity)) hf.integrable_sq).trans_eq ?_
  have hv : volume.real (ball z (2*r)) = 8 ^ d * volume.real (ball x (r/4)) := by
    rw [volume_real_ball_eq_pow_mul z (by positivity : 0 < 2*r),
      volume_real_ball_eq_pow_mul x (by positivity : 0 < r/4),
      ← mul_assoc, ← mul_pow, show 8*(r/4) = 2*r by ring]
  rw [hv, mul_div_cancel_right₀ _ (volume_real_ball_pos x (by positivity : 0 < r/4)).ne']

theorem exterior_poincare (hL : 1 ≤ L) (hr : 0 < r)
    (hex : ∃ a : Vec d, ball a (r/4/L) ⊆ ball z (2*r) \ U)
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hu : H1 (ball z (2*r)) u g)
    (h0 : ∀ y ∉ U, u y = 0) :
    scalarRms volume (ball z (2*r)) u ≤
      (1 + ((1/(8*L)) ^ d) ^ (-(1 : ℝ)/2)) *
        (2 ^ d * 2 * (2*r) * vectorRms volume (ball z (2*r)) g) := by
  obtain ⟨a,ha⟩ := hex
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hr' : 0 < 2*r := by positivity
  let B := ball z (2*r)
  let E := ball a (r/4/L)
  let θ := (1/(8*L)) ^ d
  have hθ : 0 < θ := by unfold θ; positivity
  have hv : θ * volume.real B = volume.real E := by
    unfold θ B E
    rw [volume_real_ball_eq_pow_mul z hr',
      volume_real_ball_eq_pow_mul a (by positivity : 0 < r/4/L),
      ← mul_assoc, ← mul_pow, show 1/(8*L)*(2*r) = r/4/L by ring]
  have hB0 := volume_ball_ne_zero' z hr'
  have hBt := volume_ball_ne_top' z (2*r)
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hBt
  let m := ⨍ y in B, u y
  have hm : MemLp (fun y => u y - m) 2 (volume.restrict B) := hu.1.sub (memLp_const m)
  have hb := eLpMeanNormOn_two_le_of_eq_zero_on hB0 hBt
    (show E ⊆ B from fun _ hx => (ha hx).1) (measurableSet_ball _ _) hθ hv.le hu.1
    (fun y hy => h0 y (ha hy).2) m
  have hc : 0 ≤ 1 + θ ^ (-(1 : ℝ)/2) := by positivity
  rw [eLpMeanNormOn_two_eq_ofReal_sqrt hB0 hu.1, eLpMeanNormOn_two_eq_ofReal_sqrt hB0 hm,
    ← ENNReal.ofReal_mul hc] at hb
  exact ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (Real.sqrt_nonneg _))).mp hb).trans
    (mul_le_mul_of_nonneg_left (scalarRms_sub_average_le_vectorRms z hr' hu.1 hu.2.1 hu.2.2) hc)

end QSH.Dirichlet
