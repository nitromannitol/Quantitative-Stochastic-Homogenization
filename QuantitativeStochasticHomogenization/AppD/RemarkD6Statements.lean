import QuantitativeStochasticHomogenization.AppD.HeatSmoothing
import QuantitativeStochasticHomogenization.Ch06.Sec02.Statements

/-!
# Appendix D, Remark D.6 (local versions): the norm of `W^{-α,p}(B₁)` and the statements (D.26)-(D.28)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Remark D.6, AKM.txt 30074-30117. Statements only, no proofs.

* `sobolevNormOn α q U g`: the norm (B.3) of `W^{α,q}(U)` (AKM.txt 28251, 28291) for every `α > 0`
  (for `α ∈ ℕ` it is (B.1)), with the derivatives along lists of coordinates, as
  `fractionalSobolevNorm` (AppD/PropositionD1Fractional.lean) writes (B.3) on `ℝ^d`; the
  fractional seminorm (B.2) on `U` is `fractionalSeminormOn` (Ch06/Sec02/Statements.lean).
* `negativeSobolevNormBall α p u`: the norm (B.4) of `W^{-α,p}(B₁)` (AKM.txt 28336), the supremum
  of `|∫_{B₁} u g|` over `g ∈ C_c^∞(B₁)` with `‖g‖_{W^{α,p'}(B₁)} ≤ 1`, `p' = p/(p-1)`; these are
  the tests of the proof of Remark D.6 ("now `g ∈ W₀^{α,q}(B₁)`", AKM.txt 30094).
* `remarkD6_D26_statement`, `remarkD6_D27_statement`, `remarkD6_D28_statement`; the last two with
  the critical exponent `(α - ⌊α⌋) p/(p-1) = 1` excluded (STATEMENT ERRATUM D6-frac).

The weight is `Ψ(x) = exp(-|x|)` and `Φ(t) ∗ u = heatSmooth t u`.

Conventions, each recorded in the docstrings:
* the constants come after `α` and `p` and before `u`: the Remark says "In Proposition D.1, one
  can replace…", and Proposition D.1 has `C(α, p, d)` (AKM.txt 29087). So the factor
  `1/|α - [α]|` of (D.27) is kept as printed but is decoration (`[α] = ⌊α⌋`);
* the class of `u`: `u` a.e. strongly measurable with `∫ Ψ |u|^p < ∞` (`u ∈ L^p(Ψ)`, the norm the
  Remark puts on the right). This contains `L^p(ℝ^d)`, and at `p = 2` it is the class of
  `negativeIntegerSobolevNorm_le_heatSquareFunction` (AppD/RemarkD6Integer.lean);
* the norms are the unnormalized ones of (B.1)-(B.4). `negativeIntegerSobolevNorm` (Front/Notation)
  is the normalized `H^{-m}(B₁)` norm of (0.29), with the averaged pairing `⨍` and the normalized
  test norm `integerSobolevTestNorm`. For `α = m ∈ ℕ` and `p = 2` the two agree up to factors
  `C(d, m)`: the test norms are equivalent on `B₁` (multi-indices against lists of coordinates,
  `|B₁|`-powers, rms against `L²`). This agreement is noted here and not stated as a lemma.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The norm (B.3) of `W^{α,q}(U)`** (AKM.txt 28251-28291), for `α > 0` and `q ∈ [1, ∞)`, of a
smooth `g`. With `k = ⌊α⌋` and the derivatives along lists `w` of coordinates:
`∑_{j ≤ k} ∑_{|w| = j} ‖∂_w g‖_{L^q(U)} + ∑_{|w| = k} [∂_w g]_{W^{α-k,q}(U)}`. The seminorm term
is absent when `α ∈ ℕ`, so the norm is then (B.1). A list `w` of length `j` and its permutations
give the same derivative, so each multi-index `β` of (B.1)/(B.3) is counted with a multiplicity at most
`j!`; this changes the norm by a factor `C(α, d)` only. -/
def sobolevNormOn (α q : ℝ) (U : Set (Vec d)) (g : Vec d → ℝ) : ℝ≥0∞ :=
  (∑ j ∈ Finset.range (⌊α⌋₊ + 1), ∑ w : Fin j → Fin d,
      eLpNorm ((List.ofFn w).foldr coordinateDerivative g) (ENNReal.ofReal q)
        (volume.restrict U)) +
    if α = (⌊α⌋₊ : ℝ) then 0 else
      ∑ w : Fin ⌊α⌋₊ → Fin d,
        fractionalSeminormOn (α - ⌊α⌋₊) (ENNReal.ofReal q) U
          ((List.ofFn w).foldr coordinateDerivative g)

/-- **The norm (B.4) of `W^{-α,p}(B₁)`** (AKM.txt 28336): the supremum of `|∫_{B₁} u g|` over
`g ∈ C_c^∞(B₁)` with `‖g‖_{W^{α,p/(p-1)}(B₁)} ≤ 1`. The norm of `g` is (B.3) on `B₁`
(`sobolevNormOn`). -/
def negativeSobolevNormBall (α p : ℝ) (u : Vec d → ℝ) : ℝ≥0∞ :=
  ⨆ g : {g : Vec d → ℝ // IsSpatialTest (originBall d 1) g ∧
      sobolevNormOn α (p / (p - 1)) (originBall d 1) g ≤ 1},
    ENNReal.ofReal |∫ x in originBall d 1, u x * g.1 x|

/-- **Remark D.6, (D.26)** (AKM.txt 30078-30082): "In particular, for `α ∈ ℕ` and `p ∈ (2, ∞)`
we have `‖u‖_{W^{-α,p}(B₁)} ≤ C (∫_{ℝ^d} exp(-|x|) (∫_0^1 (t^{α/2} |u ∗ Φ(t, ·)(x)|)² dt/t)^{p/2}
dx)^{1/p}`." Here `α = m ≥ 1` (Proposition D.1 has `α ∈ (0, ∞)`, so `α ∈ ℕ` means `m ≥ 1`),
and `(t^{m/2} |·|)² / t = t^m/t |·|²`. Constant: `C(m, p, d)`. -/
def remarkD6_D26_statement (d : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ p : ℝ, 2 < p →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Vec d → ℝ, AEStronglyMeasurable u volume →
      Integrable (fun x => Real.exp (-euclideanNorm x) * |u x| ^ p) →
      negativeSobolevNormBall (m : ℝ) p u ≤
        ENNReal.ofReal C *
          (∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
            (∫⁻ t in Ioc (0 : ℝ) 1,
              ENNReal.ofReal (t ^ m / t) * ‖heatSmooth t u x‖ₑ ^ (2 : ℝ)) ^ (p / 2)) ^ (1 / p)

/-- **Remark D.6, (D.27)** (AKM.txt 30084-30086): "For `α ∈ (0, ∞) \ ℕ`, on the other hand, we
have `‖u‖_{W^{-α,p}(B₁)} ≤ C/|α - [α]| (∫_0^1 (t^{α/2} ‖u ∗ Φ(t, ·)‖_{L^p(Ψ)})^p dt/t)^{1/p}`",
with `‖f‖^p_{L^p(Ψ)} = ∫ exp(-|x|) |f(x)|^p dx` and `[α] = ⌊α⌋`. The range `p ∈ (1, ∞)` is
Proposition D.1's (AKM.txt 29087), which the Remark modifies. Constant: `C(α, p, d)`, as printed,
so the factor `1/|α - [α]|` is decoration; it may also depend on the distance `|(α - [α]) q - 1|`,
`q = p/(p-1)`, which is a function of `α` and `p`.

STATEMENT ERRATUM (D6-frac): the exponents with `(α - [α]) q = 1`, `q = p/(p-1)`, are excluded
(Remark D.6, AKM.txt 30074-30117). The proof localizes (D.22) because the tests are in
`W₀^{α,q}(B₁)` (AKM.txt 30094), and this needs `[∂_w g]_{W^{β,q}(ℝ^d)} ≤ C ‖g‖_{W^{α,q}(B₁)}` for
`g ∈ C_c^∞(B₁)`, `|w| = [α]`, `β = α - [α]` (zero extension), a fractional Hardy inequality on `B₁`.
It holds for `βq ≠ 1` and fails at `βq = 1`, where `H^{1/2}_{00}(B₁) ⊊ H^{1/2}_0(B₁)`
(Lions–Magenes): for `p = 2`, `α = 1/2` there are `g_n ∈ C_c^∞(B₁)` bounded in `H^{1/2}(B₁)` with
`∫ g_n² / dist(·, ∂B₁) → ∞`. The repair (lc-coord, 9 Dec 03:57Z): the hypothesis
`(α - ⌊α⌋) · (p/(p-1)) ≠ 1`, the norm (B.4) on `B₁` of the tests kept. -/
def remarkD6_D27_statement (d : ℕ) : Prop :=
  ∀ α : ℝ, 0 < α → (∀ n : ℕ, α ≠ n) → ∀ p : ℝ, 1 < p → (α - ⌊α⌋) * (p / (p - 1)) ≠ 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Vec d → ℝ, AEStronglyMeasurable u volume →
      Integrable (fun x => Real.exp (-euclideanNorm x) * |u x| ^ p) →
      negativeSobolevNormBall α p u ≤
        ENNReal.ofReal (C / |α - ⌊α⌋|) *
          (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (p * α / 2) / t) *
            ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
              ‖heatSmooth t u x‖ₑ ^ p) ^ (1 / p)

/-- **Remark D.6, (D.28)** (AKM.txt 30088-30092): "and, finally, for `p = 2` and
`α ∈ (0, ∞)`, `‖u‖_{H^{-α}(B₁)} ≤ C (∫_0^1 t^α ‖u ∗ Φ(t, ·)‖²_{L²(Ψ)} dt/t)^{1/2}`". Constant:
`C(α, d)`; it may also depend on the distance `|2(α - [α]) - 1|`, a function of `α`.
For `α ∉ ℕ` this is (D.27) at `p = 2`: there `t^{2α/2}/t = t^α/t`, and since `C` may depend on `α`,
the factor `1/|α - [α]|` goes into `C`. For `α ∈ ℕ` it is not a case of (D.26), which requires
`2 < p`; it is the `p = 2` case of the local Proposition D.1 for the unnormalized norm (B.1). On
main, `negativeIntegerSobolevNorm_le_heatSquareFunction` states it for the normalized norm (0.29),
a different left side.

STATEMENT ERRATUM (D6-frac): the orders with `α - [α] = 1/2` are excluded (Remark D.6, AKM.txt
30074-30117). This is the critical exponent `(α - [α]) q = 1` of (D.27) at `p = q = 2`: the
localization of (D.22) (AKM.txt 30094) needs the zero extension bound
`[∂_w g]_{W^{1/2,2}(ℝ^d)} ≤ C ‖g‖_{W^{α,2}(B₁)}` for `g ∈ C_c^∞(B₁)`, which fails since
`H^{1/2}_{00}(B₁) ⊊ H^{1/2}_0(B₁)` (Lions–Magenes). The repair (lc-coord, 9 Dec 03:57Z): the
hypothesis `α - ⌊α⌋ ≠ 1/2`, the norm (B.4) on `B₁` of the tests kept. Integer orders are not
affected (`α - ⌊α⌋ = 0`). -/
def remarkD6_D28_statement (d : ℕ) : Prop :=
  ∀ α : ℝ, 0 < α → α - ⌊α⌋ ≠ 1 / 2 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Vec d → ℝ, AEStronglyMeasurable u volume →
      Integrable (fun x => Real.exp (-euclideanNorm x) * |u x| ^ (2 : ℝ)) →
      negativeSobolevNormBall α 2 u ≤
        ENNReal.ofReal C *
          (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ α / t) *
            ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
              ‖heatSmooth t u x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)

end QSH
