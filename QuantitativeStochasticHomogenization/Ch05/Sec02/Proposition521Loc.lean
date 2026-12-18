import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521
import QuantitativeStochasticHomogenization.Ch05.Sec02.WhiteNoiseLocNegSobolev

/-!
# Proposition 5.21: the gradient GFF on every ball

Armstrong–Kuusi–Mourrat, Proposition 5.21 (p. 211), `∇Ψ ∈ W^{-α,∞}_loc`: a gradient GFF
law is bounded, almost surely, on the tests supported in every ball `B_{R+1}` with
`‖f‖_{W^{α,1}(ℝ^d)} ≤ 1`.

Departure from the printed proof (minor), DEVIATIONS row RD-5.21-ball: the print gets the bound on every ball from
the bound on `B₁` by translation invariance of the law and a covering by unit balls
(p. 212); here it comes on each `B_R` directly from the comparison of erratum E-5.21-U
(`IsGradientGFFLaw.exists_majorant_ball`) with Exercise 5.20 on `B_R`
(`exists_vecWhiteNoise_normBall_majorant`). Only finiteness is claimed; the constant depends on
`R`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ} {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))

include hd hsym ha in
/-- **A gradient GFF law is bounded on every ball** (departure from the printed proof (minor), RD-5.21-ball):
almost surely, for every `R ∈ ℕ` there is `M` with `|∇Ψ(f)| ≤ M` for every smooth vector test `f`
supported in `B_{R+1}` with `‖f‖_{W^{α,1}(ℝ^d)} ≤ 1`. -/
theorem IsGradientGFFLaw.ae_forall_ball_bound {Q : Mat d} (hQ : Q.PosSemidef)
    {μ : Measure (VecNoiseSample d)} (hμ : IsGradientGFFLaw a Q μ) (α : ℝ)
    (hα : (d : ℝ) / 2 < α) :
    ∀ᵐ s ∂μ, ∀ R : ℕ, ∃ M : ℝ, ∀ f : Fin d → NoiseTest d,
      (∀ i, tsupport (f i : Vec d → ℝ) ⊆ ball 0 ((R : ℝ) + 1)) →
      vecSmoothSobolevOneNorm ⟨α, (by positivity : 0 ≤ (d : ℝ) / 2).trans hα.le⟩ f ≤ 1 →
      |vecPairing s f| ≤ M := by
  refine ae_all_iff.2 fun R => ?_
  obtain ⟨C, -, h⟩ := exists_vecWhiteNoise_normBall_majorant hd α hα
    (by positivity : (0 : ℝ) ≤ (R : ℝ) + 1)
  have hc0 : 0 ≤ matrixSize Q := Real.sqrt_nonneg _
  obtain ⟨P', hlaw, hos, hae⟩ := h _ (Matrix.PosSemidef.one.smul hc0)
  obtain ⟨X, -, -, hX⟩ := hμ.exists_majorant_ball hd hsym ha hQ ⟨P', hlaw, hos, by
    filter_upwards [hae] with w hw f hf hn
    apply hw f (fun i y hy => ?_) hn
    have h1 : euclideanNorm (y - 0) < (R : ℝ) + 1 := hf i hy
    rw [sub_zero] at h1
    exact (norm_le_euclideanNorm y).trans h1.le⟩
  filter_upwards [hX] with s hs
  exact ⟨X s, hs⟩

end QSH.WhiteNoise
