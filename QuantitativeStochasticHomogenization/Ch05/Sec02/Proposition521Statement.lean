import QuantitativeStochasticHomogenization.Ch05.Sec02.VectorWhiteNoiseMajorant
import QuantitativeStochasticHomogenization.Ch05.Sec02.GradientGFF
import QuantitativeStochasticHomogenization.Ch05.Sec02.Existence
import QuantitativeStochasticHomogenization.Ch05.Sec03HeuristicScalingLimit

/-!
# Proposition 5.21: the approved statement (smooth-test form)

Armstrong–Kuusi–Mourrat, Section 5.2, Proposition 5.21 ((5.45)-(5.48)). The statement
`WhiteNoise.SmoothUnitBallGradientGFFMajorant` is the one approved in Chapter 5 batch 3
(drafts/ch5-521-535-statements.lean, review qa-105), copied verbatim, with the divergence of a
smooth vector test (`testDivergence`). `VecNoiseSample`, `vecPairing` and `vecSmoothSobolevOneNorm`
of the approved batch are those of `VectorWhiteNoiseMajorant` (same definitions).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace QSH

namespace WhiteNoise

variable {d : ℕ}

/-- The divergence `∇·f = Σᵢ ∂ᵢ fᵢ` of a smooth vector test. -/
def testDivergence (f : Fin d → NoiseTest d) : NoiseTest d :=
  ∑ i, coordLineDeriv i (f i)

/-- **Proposition 5.21 with (5.48), on smooth tests** (the parallel of
`SmoothUnitBallSobolevMajorant`). For `α > d/2` there is `C(d, α)` such that, for every `ā`
symmetric with (5.46) and every nonnegative symmetric `Q`, there is a joint law `P` of a vector
sample `∇Ψ` and a real majorant `X` with:
* (Definition 5.8) some gradient GFF `W` of `ā`, `Q` on the same space (`IsGradientGFF`, its
  `L²`-indexed family) agrees almost surely with the pairing on every smooth vector test `f`, where
  `F` is the `L²` class of `f`; so `∇Ψ(f)` is centred Gaussian of variance `∫ P_ā f · Q P_ā f`;
* ((5.45), the `pot` in `W^{-α,∞}_{pot,loc}`) on one event, `∇Ψ(f) = 0` for every smooth `f` with
  `∇·f = 0`;
* ((5.48)) `X ≤ O₂(θ)` for every `θ > C|Q|^{1/2}`, and on one event `|∇Ψ(f)| ≤ X` for every smooth
  `f` supported in `B₁` with `‖f‖_{W^{α,1}} ≤ 1`. (`OsBound` needs `θ > 0`; "every `θ > C|Q|^{1/2}`"
  is `X ≤ O₂(C|Q|^{1/2})` when `Q ≠ 0` by monotone convergence, and `X ≤ 0` a.s. when `Q = 0`.)

Here `|Q|` is the Frobenius norm `matrixSize Q` (any norm, up to `C(d)`), and `ball 0 1` is the
repository's Euclidean ball `B₁` (`QSH.ball`), as in `SmoothUnitBallSobolevMajorant`. The book's
`C(d)` is `C(d, α)`, as for (5.20); it cannot be uniform as `α ↓ d/2`. It does not depend on `ā`:
(5.47) uses only (5.46), so the covariance of `∇Ψ` on finitely many tests is at most that of a white
noise of covariance `|Q| I`, and (5.48) follows from (5.44) by conditional Jensen.

Not part of this statement (the open part, as for Proposition 5.14): `∇Ψ ∈ W^{-α,∞}_loc`, i.e.
(i) the extension of `f ↦ ∇Ψ(f)` from `C_c^∞` to compactly supported `f ∈ W^{α,1}` by density, and
(ii) the bound on every ball `B_R`, from translation invariance of the law and a covering by unit
balls.

Proof route (the book's, with ruling R3, item 4): `W` a vector white noise of covariance `Q`
(Proposition 5.14, Exercise 5.20), `∇Ψ(f) := W(P_ā f)` (5.49) through the cutoffs
`∇Ψ_r(f) = W(χ_r P_ā f)`; (5.50)-(5.51) by (5.52)-(5.57), with the mesh `t r^{-d/2}` in (5.57) and
the `W^{α,p}` reading of (5.54) (qa-081 §3 (c)); Step 2a of Proposition 5.14, Propositions B.13 and
D.1 as in `SmoothUnitBallSobolevMajorant`; then the constant uniform in `ā` by comparison with
(5.44) (a filled step: the book's estimates (5.54) and (5.57) depend on the ellipticity ratio). -/
def SmoothUnitBallGradientGFFMajorant : Prop :=
  ∀ (d : ℕ) (α : ℝ) (hα : (d : ℝ) / 2 < α), ∃ C : ℝ, 0 < C ∧
    ∀ A : Mat d, A.transpose = A → (∀ ξ : Vec d, dot ξ ξ ≤ dot ξ (A.mulVec ξ)) →
    ∀ Q : Mat d, Q.PosSemidef →
      ∃ (P : Measure (VecNoiseSample d × ℝ)) (_ : IsProbabilityMeasure P),
        (∃ W : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)) →
            VecNoiseSample d × ℝ → ℝ,
          IsGradientGFF d P A Q W ∧
          ∀ (f : Fin d → NoiseTest d)
            (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
            (∀ᵐ x ∂volume, ∀ i, (F x).ofLp i = f i x) →
            W F =ᵐ[P] fun w => vecPairing w.1 f) ∧
        (∀ᵐ w ∂P, ∀ f : Fin d → NoiseTest d, testDivergence f = 0 → vecPairing w.1 f = 0) ∧
        (∀ θ : ℝ, C * Real.sqrt (matrixSize Q) < θ → OsBound P Prod.snd 2 θ) ∧
        ∀ᵐ w ∂P, ∀ f : Fin d → NoiseTest d,
          (∀ i, tsupport (f i : Vec d → ℝ) ⊆ ball 0 1) →
          vecSmoothSobolevOneNorm ⟨α, (by positivity : 0 ≤ (d : ℝ) / 2).trans hα.le⟩ f ≤ 1 →
          |vecPairing w.1 f| ≤ w.2


end WhiteNoise

end QSH
