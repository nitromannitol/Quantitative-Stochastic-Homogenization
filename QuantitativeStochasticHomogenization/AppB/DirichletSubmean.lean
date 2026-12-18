import QuantitativeStochasticHomogenization.AppB.SobolevQuotient
import QuantitativeStochasticHomogenization.Front.BallBasics
import PDEFoundation.PDE.HarmonicConvolution
import PDEFoundation.PDE.HarmonicEnergySmooth

/-!
# The mean inequality across a Dirichlet boundary

For Proposition B.16, apply the smooth subharmonic mean inequality to the
mollifications of the square of the zero extension. On each strictly smaller
ball the translated mollifier is an admissible nonnegative test. Convergence
in L¹ transfers the comparison to the original function at both fixed radii.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace QSH.Dirichlet

variable {d : ℕ} {f : Vec d → ℝ}

private theorem tendsto_mollified_mean (hf : Integrable f) {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) (ht : Tendsto ε atTop (𝓝 0)) (U : Set (Vec d)) :
    Tendsto (fun n => PDE.integralAverage U (mollifierConv (ε n) f)) atTop
      (𝓝 (PDE.integralAverage U f)) := by
  unfold PDE.integralAverage
  apply Tendsto.const_mul
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    (tendsto_integral_abs_mollifierConv_sub hf hε ht)
  have hi := integrable_mollifierConv (hε n) hf
  rw [← integral_sub hi.integrableOn hf.integrableOn]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Real.norm_eq_abs]
  exact setIntegral_le_integral (hi.sub hf).abs (Eventually.of_forall fun _ => abs_nonneg _)

/-- Positivity of the distributional Laplacian on the large ball implies
positivity of the classical Laplacian of a mollification on the inner ball. -/
private theorem mollified_laplacian_nonneg (hf : Integrable f) {z : Vec d} {R c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) (hr : ε + c ≤ R)
    (hlap : ∀ ψ : Vec d → ℝ, IsSpatialTest (PDE.euclideanBall z R) ψ →
      (∀ x, 0 ≤ ψ x) → 0 ≤ ∫ x, f x * PDE.euclideanCoordLaplacian ψ x)
    (y : Vec d) (hy : y ∈ PDE.euclideanBall z c) :
    0 ≤ PDE.euclideanCoordLaplacian (mollifierConv ε f) y := by
  let K : Vec d → ℝ := scaledMollifier ε
  let ψ := fun x => K (y - x)
  obtain ⟨hK,hKc⟩ : IsSmoothCompact K := isSmoothCompact_scaledMollifier hε
  have htest : IsSpatialTest (PDE.euclideanBall z R) ψ := by
    refine ⟨hK.comp (contDiff_const.sub contDiff_id),
      hKc.comp_homeomorph (Homeomorph.subLeft y), ?_⟩
    rw [← ball_eq_euclideanBall z (lt_of_lt_of_le (add_pos hε hc) hr)]
    rw [← ball_eq_euclideanBall z hc] at hy
    intro x hx
    have hx' : y - x ∈ tsupport K :=
      tsupport_comp_subset_preimage (f := fun x => y - x) K
        (continuous_const.sub continuous_id) hx
    have hxy := tsupport_scaledMollifier_subset hε hx'
    change euclideanNorm (y - x) ≤ ε at hxy
    rw [euclideanNorm_sub_comm] at hxy
    change euclideanNorm (y - z) < c at hy
    exact (euclideanNorm_sub_le_sub_add x z y).trans_lt
      ((add_lt_add_of_le_of_lt hxy hy).trans_le hr)
  have hh := hlap ψ htest (fun x => scaledMollifier_nonneg hε (y - x))
  rw [mollifierConv_eq_kconv, kconv,
    PDE.euclideanCoordLaplacian_convolution_left hKc hK hf.locallyIntegrable]
  refine hh.trans_eq ?_
  rw [← kconv, kconv_apply]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    dsimp only [ψ]
    rw [PDE.euclideanCoordLaplacian_comp_const_sub hK y x, mul_comm])

/-- Mean monotonicity for the distributional subharmonicity needed in
the reverse Hölder estimate, including balls across the graph. -/
theorem mean_mono_of_distributional_laplacian [NeZero d] (hf : Integrable f)
    {z : Vec d} {R a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < R)
    (hlap : ∀ ψ : Vec d → ℝ, IsSpatialTest (PDE.euclideanBall z R) ψ →
      (∀ x, 0 ≤ ψ x) → 0 ≤ ∫ x, f x * PDE.euclideanCoordLaplacian ψ x) :
    PDE.integralAverage (PDE.euclideanBall z a) f ≤
      PDE.integralAverage (PDE.euclideanBall z b) f := by
  obtain ⟨c, hbc, hcR⟩ := exists_between hb
  have hc := (ha.trans_le hab).trans hbc
  obtain ⟨ε, -, hε, ht⟩ := exists_seq_strictAnti_tendsto'
    (show (0 : ℝ) < R - c from sub_pos.mpr hcR)
  have hpos : ∀ n, 0 < ε n := fun n => (hε n).1
  refine le_of_tendsto_of_tendsto' (tendsto_mollified_mean hf hpos ht _)
    (tendsto_mollified_mean hf hpos ht _) (fun n => ?_)
  exact PDE.integralAverage_euclideanBall_mono_of_laplacian_nonneg
    ((contDiff_mollifierConv (hpos n) hf.locallyIntegrable).of_le (by simp)) hc
    (mollified_laplacian_nonneg hf hc (hpos n) (le_sub_iff_add_le.mp (hε n).2.le) hlap)
    ha hab hbc

end QSH.Dirichlet
