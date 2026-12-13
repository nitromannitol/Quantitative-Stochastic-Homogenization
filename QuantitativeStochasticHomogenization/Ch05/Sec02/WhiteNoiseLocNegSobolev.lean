import QuantitativeStochasticHomogenization.Ch05.Sec02.WhiteNoiseBallMajorants
import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Majorant
import QuantitativeStochasticHomogenization.AppD.RemarkD6Fractional

/-!
# Proposition 5.14: white noise is in `W^{-α,∞}_loc(ℝ^d)` in the sense of (B.4)

AKM.txt 12714-12720, (B.4) at 28336, `W_loc` at 30054-30056. Step 2 bounds `W` on tests normed in
`W^{α,1}(ℝ^d)` (`whiteNoise_ballMajorants`); tests in `C_c^∞(B_r)` normed in `W^{α,1}(B_r)` are
extended by zero, not stated in the print (as Remark D.6, card c52): Hardy at `q = 1`, scaling
`x ↦ r x`, each `∂^β v` with `|β| = ⌊α⌋`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal Distributions

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-- **The norm (B.4) of `W^{-α,∞}(U)`** of a distribution (AKM.txt 28336): the supremum of the
pairing `W(v)` over `v ∈ C_c^∞(U)` with `‖v‖_{W^{α,1}(U)} ≤ 1`, the norm (B.3) on `U`
(`sobolevNormOn`). -/
def negSobolevInftyNormOn {d : ℕ} (α : ℝ) (U : Set (Vec d)) (W : NoiseSample d) : ℝ≥0∞ :=
  ⨆ v : {v : NoiseTest d // tsupport (v : Vec d → ℝ) ⊆ U ∧ sobolevNormOn α 1 U v ≤ 1},
    ENNReal.ofReal (W v.1)

/-- **`W ∈ W^{-α,∞}_loc(ℝ^d)`** (AKM.txt 30054-30056): `‖W‖_{W^{-α,∞}(B_r)} < ∞` for every
`r > 0`. -/
def IsLocNegSobolevInfty {d : ℕ} (α : ℝ) (W : NoiseSample d) : Prop :=
  ∀ r : ℝ, 0 < r → negSobolevInftyNormOn α (ball 0 r) W ≠ ⊤

/-- **Proposition 5.14, `W ∈ W^{-α,∞}_loc(ℝ^d)` with (5.20) on smooth tests** (AKM.txt
12714-12720): for `α > d/2` there are `C = C(d, α)` and a law `P` of `(W, M)` with `W` white
noise, `M 0 ≤ O₂(C)`, and almost surely: `|W(f)| ≤ M 0` for every smooth `f` supported in `B₁`
with `‖f‖_{W^{α,1}(ℝ^d)} ≤ 1` ((5.20)), and `W ∈ W^{-α,∞}_loc(ℝ^d)` in the sense of (B.4). -/
def WhiteNoiseLocNegSobolev : Prop :=
  ∀ (d : ℕ) (α : ℝ) (hα : (d : ℝ) / 2 < α),
    ∃ C : ℝ, 0 < C ∧
      ∃ P : Measure (NoiseSample d × (ℕ → ℝ)), IsWhiteNoiseLaw (P.map Prod.fst) ∧
        OsBound P (fun w => w.2 0) 2 C ∧
        ∀ᵐ w ∂P, (∀ f : NoiseTest d, tsupport (f : Vec d → ℝ) ⊆ ball 0 1 →
          smoothSobolevOneNorm ⟨α, (by positivity : 0 ≤ (d : ℝ) / 2).trans hα.le⟩ f ≤ 1 →
            |w.1 f| ≤ w.2 0) ∧ IsLocNegSobolevInfty α w.1

end QSH.WhiteNoise
