import QuantitativeStochasticHomogenization.Ch05.Sec02.WhiteNoiseLocNegSobolev
import QuantitativeStochasticHomogenization.Ch05.Sec02.WhiteNoiseSobolevOne

/-!
# Proposition 5.14 on one law: the joint statement

Armstrong–Kuusi–Mourrat, Proposition 5.14 (p. 201) gives one white noise `W` with
all its properties. `WhiteNoiseLocNegSobolev` and `WhiteNoiseSobolevOneTests` each choose their
own law; `Proposition514` puts both on one law `P` and one almost sure event. Its conjuncts are
the two bodies verbatim: the `∀ᵐ` of `WhiteNoiseLocNegSobolev` and the
`WhiteNoiseEvaluation` of `WhiteNoiseSobolevOneTests` joined in one `∀ᵐ`, then the law of
`WhiteNoiseSobolevOneTests`.
-/

open MeasureTheory Set

noncomputable section

namespace QSH.WhiteNoise

/-- **Proposition 5.14** (p. 201), on one law: for `α > d/2` there are
`C = C(d, α)`, a law `P` of `(W, M)` with `W` white noise and `M 0 ≤ O₂(C)`, and an evaluation
map `E` such that almost surely: (5.20) on smooth tests in `B₁`, `W ∈ W^{-α,∞}_loc(ℝ^d)` in the
sense of (B.4), and `WhiteNoiseEvaluation α E (W, M)` (the evaluation on compactly supported
`W^{α,1}(ℝ^d)` tests extends `W`, is bounded on balls, satisfies (5.21) and (5.20)); and for
every `f ∈ W^{α,1}(ℝ^d)` with compact support, `E W f` is a centered Gaussian with variance
`‖f‖²_{L²(ℝ^d)}`. -/
def Proposition514 : Prop :=
  ∀ (d : ℕ) (α : ℝ) (hα : (d : ℝ) / 2 < α),
    ∃ C : ℝ, 0 < C ∧
      ∃ P : Measure (NoiseSample d × (ℕ → ℝ)), IsWhiteNoiseLaw (P.map Prod.fst) ∧
        OsBound P (fun w => w.2 0) 2 C ∧
        ∃ E : NoiseSample d → (Vec d → ℝ) → ℝ,
          (∀ᵐ w ∂P, ((∀ f : NoiseTest d, tsupport (f : Vec d → ℝ) ⊆ ball 0 1 →
            smoothSobolevOneNorm ⟨α, (by positivity : 0 ≤ (d : ℝ) / 2).trans hα.le⟩ f ≤ 1 →
              |w.1 f| ≤ w.2 0) ∧ IsLocNegSobolevInfty α w.1) ∧
            WhiteNoiseEvaluation α E w) ∧
          ∀ (f : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ), IsWAlphaOne α f g →
            HasCompactSupport f → ∀ r : ℝ,
              (∫ w, Complex.exp (Complex.I * (r : ℂ) * (E w.1 f : ℂ)) ∂P) =
                Complex.exp (((-(1 / 2 : ℝ)) * r ^ 2 * ∫ y : Vec d, (f y) ^ 2) : ℂ)

end QSH.WhiteNoise
