import QuantitativeStochasticHomogenization.AppB.DefinitionB3
import QuantitativeStochasticHomogenization.Ch05.Sec02.Existence
import QuantitativeStochasticHomogenization.AppA.OsNotation

/-!
# Proposition 5.14 on `W^{α,1}(ℝ^d)` tests with compact support: the statement

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Proposition 5.14 (p. 201), the part beyond the smooth tests: the evaluation of the
white noise `W` on compactly supported `W^{α,1}(ℝ^d)` tests, its law, (5.20) and (5.21) on those
tests. The membership `W ∈ W^{−α,∞}_loc(ℝ^d)` in the (B.4) form is `WhiteNoiseLocNegSobolev`.

## Reading choices

* `W^{α,1}(ℝ^d)`: Definition B.3 (`IsWkαp`, `fractionalSobolevNormOn`) on `U = univ`, `p = 1`,
  `k = ⌊α⌋`, for `α ∉ ℕ`; Definition B.2 (`IsWkp`, `wkpNorm`) with `k = α` for `α ∈ ℕ`. A test is
  a function `f` with its weak derivatives `g l` along lists (each multi-index counted `|β|!/β!`
  times: the norm up to `C(α, d)`).
* "with compact support": `HasCompactSupport f`; "supp f ⊆ B₁": `tsupport f ⊆ ball 0 1`.
* "the evaluation of `W` against `f`": an evaluation map `E`, existential, extending `W` from the
  smooth tests and bounded on the tests supported in each ball; with the density of smooth tests
  (p. 466) these determine `E W f`.
* The law: the characteristic function, as in `IsWhiteNoiseLaw`. (5.20) in the reading of
  Remark 5.15 with `X = w.2 0`. (5.21) in one `∀ᵐ`, with all almost sure items.
-/
open MeasureTheory Set
open scoped ENNReal Distributions

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-- **`f ∈ W^{α,1}(ℝ^d)`**, given with its weak derivatives `g l` along lists `l` of coordinates
(`g [] = f`). For `α ∉ ℕ`: Definition B.3 on `U = ℝ^d`, `p = 1`, `k = ⌊α⌋`, fractional part
`α - ⌊α⌋` (`IsWkαp`). For `α ∈ ℕ`: Definition B.2 with `k = α` (`IsWkp`); (B.3) is printed for a
fractional part in `(0, 1)` only. -/
def IsWAlphaOne (α : ℝ) (f : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ) : Prop :=
  if α = (⌊α⌋₊ : ℝ) then IsWkp univ 1 ⌊α⌋₊ f g
  else IsWkαp univ 1 ⌊α⌋₊ (α - ⌊α⌋₊) f g

/-- **`‖f‖_{W^{α,1}(ℝ^d)}`** of the family `g` of `IsWAlphaOne`: the norm (B.3)
(`fractionalSobolevNormOn`) on `U = ℝ^d`, `p = 1`, `k = ⌊α⌋`, fractional part `α - ⌊α⌋` for
`α ∉ ℕ`; the norm (B.1) (`wkpNorm`) with `k = α` for `α ∈ ℕ`. -/
def wAlphaOneNorm (α : ℝ) (g : List (Fin d) → Vec d → ℝ) : ℝ≥0∞ :=
  if α = (⌊α⌋₊ : ℝ) then wkpNorm univ 1 ⌊α⌋₊ g
  else fractionalSobolevNormOn ⌊α⌋₊ (α - ⌊α⌋₊) 1 univ g

/-- **The almost sure part of Proposition 5.14 on `W^{α,1}` tests with compact support**, for a
sample `w = (W, M)` and an evaluation map `E` (`E W f` is "the evaluation of `W` against `f`"):
* `E W` extends `W` from the smooth tests;
* `E W` is continuous on the tests supported in each ball `B_r`, in `‖·‖_{W^{α,1}(ℝ^d)}`
  (with the density of smooth tests, these two items determine `E W f`);
* (5.21): `E W (λ f + h) = λ E W f + E W h` for all compactly supported `W^{α,1}` tests `f, h`;
* (5.20) in the reading of Remark 5.15: `|E W f| ≤ M 0` for `‖f‖_{W^{α,1}(ℝ^d)} ≤ 1` and
  `supp f ⊆ B₁`. -/
def WhiteNoiseEvaluation (α : ℝ) (E : NoiseSample d → (Vec d → ℝ) → ℝ)
    (w : NoiseSample d × (ℕ → ℝ)) : Prop :=
  (∀ φ : NoiseTest d, E w.1 (φ : Vec d → ℝ) = w.1 φ) ∧
  (∀ r : ℝ, 0 < r → ∃ M : ℝ, ∀ (f : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ),
    IsWAlphaOne α f g → tsupport f ⊆ ball 0 r →
      |E w.1 f| ≤ M * (wAlphaOneNorm α g).toReal) ∧
  (∀ (f h : Vec d → ℝ) (gf gh : List (Fin d) → Vec d → ℝ) (c : ℝ),
    IsWAlphaOne α f gf → HasCompactSupport f → IsWAlphaOne α h gh → HasCompactSupport h →
      E w.1 (c • f + h) = c * E w.1 f + E w.1 h) ∧
  ∀ (f : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ), IsWAlphaOne α f g →
    tsupport f ⊆ ball 0 1 → wAlphaOneNorm α g ≤ 1 → |E w.1 f| ≤ w.2 0

/-- **Proposition 5.14 on `W^{α,1}` tests with compact support** (p. 201): for
`α > d/2` there are `C = C(d, α)`, a law `P` of `(W, M)` with `W` white noise and `M 0 ≤ O₂(C)`,
and an evaluation map `E` such that almost surely `WhiteNoiseEvaluation α E (W, M)` holds, and for
every `f ∈ W^{α,1}(ℝ^d)` with compact support, `E W f` is a centered Gaussian with variance
`‖f‖²_{L²(ℝ^d)}` (its characteristic function, as in `IsWhiteNoiseLaw`). -/
def WhiteNoiseSobolevOneTests : Prop :=
  ∀ (d : ℕ) (α : ℝ), (d : ℝ) / 2 < α →
    ∃ C : ℝ, 0 < C ∧
      ∃ P : Measure (NoiseSample d × (ℕ → ℝ)), IsWhiteNoiseLaw (P.map Prod.fst) ∧
        OsBound P (fun w => w.2 0) 2 C ∧
        ∃ E : NoiseSample d → (Vec d → ℝ) → ℝ, (∀ᵐ w ∂P, WhiteNoiseEvaluation α E w) ∧
          ∀ (f : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ), IsWAlphaOne α f g →
            HasCompactSupport f → ∀ r : ℝ,
              (∫ w, Complex.exp (Complex.I * (r : ℂ) * (E w.1 f : ℂ)) ∂P) =
                Complex.exp (((-(1 / 2 : ℝ)) * r ^ 2 * ∫ y : Vec d, (f y) ^ 2) : ℂ)

end QSH.WhiteNoise
