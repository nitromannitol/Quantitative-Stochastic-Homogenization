import QuantitativeStochasticHomogenization.Ch08.Sec02.Statements
import QuantitativeStochasticHomogenization.Ch08.Sec05.Statements
import QuantitativeStochasticHomogenization.AppE.Statements
import QuantitativeStochasticHomogenization.Ch09.Sec01.Statements
import QuantitativeStochasticHomogenization.Ch09.Sec02.Statements
import QuantitativeStochasticHomogenization.Ch03.Sec04.HeatKernelConvolution
import QuantitativeStochasticHomogenization.Ch04.Opening
import QuantitativeStochasticHomogenization.Ch03.Sec04FirstOrderCorrectors

/-!
# Section 8.6: statements of Theorem 8.20, Corollary 8.21 and Lemmas 8.22–8.25

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 8, Section 8.6 (Homogenization of the Green Functions).

The parabolic Green function `P(t, x, y)` of Appendix E is the predicate
`IsParabolicGreenFunction a P DxP DyP` ((E.1)–(E.4), nonnegativity, continuity), imported from
`AppE/Statements.lean`; no second Green function is defined. Two properties of the Green function that Section 8.6 uses
and that Appendix E proves (or implies) are explicit hypotheses until those proofs exist:

* `HasGreenSemigroupProperty P`: `P(t + s, x, y) = ∫ P(t, x, z) P(s, z, y) dz`;
* `IsNashAronsonBounded Λ P CA`: the upper Nash–Aronson bound (8.47), (E.7), with the constant
  `CA α` for each `α ∈ (0, Λ⁻¹)`.

As in Section 8.2, the four lemmas are deterministic: the random minimal scale `X_σ(y)` of
Remark 8.14 enters only through the bounds that hold above it, which are hypotheses here:

* `CorrectorOscillationAbove φ y X θ K`: (3.94) of Remark 3.19 at `y`, `‖φ_{e_k} - (φ_{e_k})_{B_r(y)}‖_{L^∞(B_r(y))} ≤ K r^{1-θ}` for `r ≥ X`;
* `CorrectorL2Above`, `FluxCorrectorL2Above`: the `L̲²` forms of (3.85) and of Proposition 6.2 at `y`;
* `GreenGradientDecayAbove Λ DP X CG`: (8.52) of Theorem 8.15 at every point `z`, above a scale
  function `X`.

The exponent `θ` stands for the book's `β(d - σ)` (Lemma 3.17); the conclusions carry the powers
of `θ` that the book writes `δ(d - σ)`. Theorem 8.20 and Corollary 8.21 are stated in their
printed random form.

Imported from Sections 9.1 and 9.2: `homogenizedHeatKernel` (8.45, `Ch09/Sec01/Statements.lean`)
and `ellipticGreenOf` ((8.49)/(8.50), `Ch09/Sec02/Statements.lean`). Defined here: `gaussianDecay`, `greenTwoScaleExpansion` (8.68) and
its gradient, `greenInitialValueApprox` (`Q` of (8.77), by Duhamel's formula (8.43)),
`greenCorrectorInitialError` (`v` of (8.79)), `greenExpansionRemainder` (`w` of (8.85)),
`greenExpansionFlux` and `greenExpansionSource` (`F`, `f` of Lemma 8.24),
`HasEllipticGreenOf` (existence of `G` of (8.49)/(8.50)), `homogenizedEllipticGreen` (`Ḡ`, that is
`ellipticGreenOf` for `P̄` at the pole `0`) and its existence, `ellipticGreenTwoScaleExpansion`
(8.73) and its gradient, and the statements.

Points of space-time are written `(t, x)` in the arguments of `P`, as in the book.

Audit q28d (existence rule): every integral, average and `L²` norm with a default value in a
statement comes with its existence: `HasHeatAverage` for the heat averages `(φ ∗ Φ(t, ·))(y)`,
`HasEllipticGreenOf` for `G`, `HasHomogenizedEllipticGreen` for `Ḡ`, `Integrable` for the Duhamel integrands of `Q` and `v`,
`IntegrableOn`/`MemLp` inside the hypotheses (3.85), (3.94), (6.8), (8.52) and (8.49)/(8.50), and
`MemLp` with every `eLpNorm` and `L̲²` bound.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Gaussians and the homogenized heat kernel -/

/-- The Gaussian envelope `t^{-d/2} exp(-α|x|²/(4t))` of (8.47). -/
def gaussianDecay (α t : ℝ) (x : Vec d) : ℝ :=
  t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq x) / (4 * t))

/-! ## The inputs from Appendix E and from the minimal scales -/

/-- **The semigroup property** `P(t + s, x, y) = ∫ P(t, x, z) P(s, z, y) dz` for `t, s > 0`, used
throughout Section 8.6 ("by the semigroup property", AKM 20883, (8.91)). For the Green function
it follows from the uniqueness of the Cauchy problem (`parabolicGreenFunction_unique_statement`
of Appendix E); it is a separate hypothesis until that is proved. -/
def HasGreenSemigroupProperty (P : ℝ → Vec d → Vec d → ℝ) : Prop :=
  ∀ t s : ℝ, 0 < t → 0 < s → ∀ x y : Vec d,
    Integrable (fun z => P t x z * P s z y) ∧ P (t + s) x y = ∫ z, P t x z * P s z y

/-- **The upper Nash–Aronson bound** (8.47), (E.7), with the constant `CA α`: for every
`α ∈ (0, Λ⁻¹)`, `|P(t, x, y)| ≤ CA(α) t^{-d/2} exp(-α|x - y|²/(4t))`. -/
def IsNashAronsonBounded (Λ : ℝ) (P : ℝ → Vec d → Vec d → ℝ) (CA : ℝ → ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α < Λ⁻¹ → ∀ t : ℝ, 0 < t → ∀ x y : Vec d,
    |P t x y| ≤ CA α * gaussianDecay α t (x - y)

/-- **(3.94) of Remark 3.19 at `y`** above the scale `X`: for `r ≥ X` and every `k`,
`|φ_{e_k} - (φ_{e_k})_{B_r(y)}| ≤ K r^{1-θ}` almost everywhere in `B_r(y)`. -/
def CorrectorOscillationAbove (φ : Vec d → Vec d → ℝ) (y : Vec d) (X θ K : ℝ) : Prop :=
  ∀ r : ℝ, X ≤ r → ∀ k : Fin d, IntegrableOn (φ (unitVector k)) (ball y r) ∧
    ∀ᵐ z ∂(volume.restrict (ball y r)),
      |φ (unitVector k) z - ⨍ w in ball y r, φ (unitVector k) w| ≤ K * r ^ (1 - θ)

/-- **(3.85) at `y`** above the scale `X`: `‖φ_{e_k} - (φ_{e_k})_{B_r(y)}‖_{L̲²(B_r(y))} ≤ K r^{1-θ}`
for `r ≥ X`. -/
def CorrectorL2Above (φ : Vec d → Vec d → ℝ) (y : Vec d) (X θ K : ℝ) : Prop :=
  ∀ r : ℝ, X ≤ r → ∀ k : Fin d, MemLp (φ (unitVector k)) 2 (volume.restrict (ball y r)) ∧
    scalarRms volume (ball y r) (fun z => φ (unitVector k) z - ⨍ w in ball y r, φ (unitVector k) w)
      ≤ K * r ^ (1 - θ)

/-- **The flux correctors at `y`** (Proposition 6.2, (6.13)) above the scale `X`:
`‖S_{e_k,ij} - (S_{e_k,ij})_{B_r(y)}‖_{L̲²(B_r(y))} ≤ K r^{1-θ}` for `r ≥ X`. -/
def FluxCorrectorL2Above (S : Vec d → Vec d → Mat d) (y : Vec d) (X θ K : ℝ) : Prop :=
  ∀ r : ℝ, X ≤ r → ∀ k i j : Fin d,
    MemLp (fun z => S (unitVector k) z i j) 2 (volume.restrict (ball y r)) ∧ scalarRms volume (ball y r)
      (fun z => S (unitVector k) z i j - ⨍ w in ball y r, S (unitVector k) w i j) ≤ K * r ^ (1 - θ)

/-- **(8.52) of Theorem 8.15 above a scale function `X`**: for every `α ∈ (0, Λ⁻¹)`, `t > 0`,
`x, z` and `r ∈ [X(z), √t]`, `‖∇_y P(t, x, ·)‖_{L̲²(B_r(z))} ≤ CG(α) t^{-1/2} t^{-d/2}
exp(-α|x - z|²/(4t))`, written with the symmetry `∇_y P(t, x, w) = ∇_x P(t, w, x)`. -/
def GreenGradientDecayAbove (Λ : ℝ) (DP : ℝ → Vec d → Vec d → Vec d) (X : Vec d → ℝ)
    (CG : ℝ → ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α < Λ⁻¹ → ∀ t : ℝ, 0 < t → ∀ x z : Vec d, ∀ r : ℝ, X z ≤ r →
    r ≤ Real.sqrt t →
      MemLp (fun w => DP t w x) 2 (volume.restrict (ball z r)) ∧
      vectorRms volume (ball z r) (fun w => DP t w x) ≤
        CG α * t ^ (-(1 : ℝ) / 2) * gaussianDecay α t (z - x)

/-- **The heat average `(K ∗ Φ(t, ·))(y)` exists**: `x ↦ K(x) Φ(t, x - y)` is integrable (the
integral `heatKernelConvolution t K y` is otherwise `0` by convention). -/
def HasHeatAverage (K : Vec d → ℝ) (t : ℝ) (y : Vec d) : Prop :=
  Integrable (fun x => K x * euclideanHeatKernel t (x - y))

/-! ## The two-scale expansion and the functions `Q`, `v`, `w`, `F`, `f` -/

/-- **The two-scale expansion of `P`**, (8.68):
`H(t, x, y) = P̄(t, x - y) + ∑_k (φ_{e_k}(x) - (φ_{e_k} ∗ Φ(t, ·))(y)) ∂_{x_k}P̄(t, x - y)`, with
`(φ ∗ Φ(t, ·))(y) = heatKernelConvolution t φ y`. -/
def greenTwoScaleExpansion (aBar : Mat d) (φ : Vec d → Vec d → ℝ) (t : ℝ) (x y : Vec d) : ℝ :=
  homogenizedHeatKernel aBar t (x - y) +
    ∑ k : Fin d, (φ (unitVector k) x - heatKernelConvolution t (φ (unitVector k)) y) *
      coordinateDerivative k (homogenizedHeatKernel aBar t) (x - y)

/-- **The spatial gradient of `H`** in `x`, with the weak gradients `Dφ_{e_k}` of the correctors:
`∇P̄ + ∑_k (Dφ_{e_k}(x) ∂_kP̄ + (φ_{e_k}(x) - (φ_{e_k} ∗ Φ(t, ·))(y)) ∇∂_kP̄)` at `(t, x - y)`. -/
def greenTwoScaleExpansionGrad (aBar : Mat d) (φ : Vec d → Vec d → ℝ)
    (Dφ : Vec d → Vec d → Vec d) (t : ℝ) (x y : Vec d) : Vec d :=
  gradient (homogenizedHeatKernel aBar t) (x - y) +
    ∑ k : Fin d,
      (coordinateDerivative k (homogenizedHeatKernel aBar t) (x - y) • Dφ (unitVector k) x +
        (φ (unitVector k) x - heatKernelConvolution t (φ (unitVector k)) y) •
          gradient (coordinateDerivative k (homogenizedHeatKernel aBar t)) (x - y))

/-- **The function `Q`** of (8.77), by Duhamel's formula (8.43):
`Q(t, x, s, y) = ∫ P̄(s, z - y) P(t - s, x, z) dz` for `t > s`. -/
def greenInitialValueApprox (aBar : Mat d) (P : ℝ → Vec d → Vec d → ℝ) (t : ℝ) (x : Vec d)
    (s : ℝ) (y : Vec d) : ℝ :=
  ∫ z, homogenizedHeatKernel aBar s (z - y) * P (t - s) x z

/-- **The function `v`** of (8.79):
`v(t, x, s, y) = ∑_k ∫ (φ_{e_k}(z) - (φ_{e_k} ∗ Φ(s, ·))(y)) ∂_{x_k}P̄(s, z - y) P(t - s, x, z) dz`. -/
def greenCorrectorInitialError (aBar : Mat d) (φ : Vec d → Vec d → ℝ)
    (P : ℝ → Vec d → Vec d → ℝ) (t : ℝ) (x : Vec d) (s : ℝ) (y : Vec d) : ℝ :=
  ∑ k : Fin d, ∫ z, (φ (unitVector k) z - heatKernelConvolution s (φ (unitVector k)) y) *
    coordinateDerivative k (homogenizedHeatKernel aBar s) (z - y) * P (t - s) x z

/-- **The function `w`** of (8.85): `w = H - Q - v`. -/
def greenExpansionRemainder (aBar : Mat d) (φ : Vec d → Vec d → ℝ)
    (P : ℝ → Vec d → Vec d → ℝ) (t : ℝ) (x : Vec d) (s : ℝ) (y : Vec d) : ℝ :=
  greenTwoScaleExpansion aBar φ t x y - greenInitialValueApprox aBar P t x s y -
    greenCorrectorInitialError aBar φ P t x s y

/-- **The vector field `F`** of Lemma 8.24:
`F_i(t, x, y) = ∑_{j,k} ∂_{x_j}∂_{x_k}P̄(t, x - y) (S̃_{e_k,ij}(t, x, y) - a_{ij}(x) φ̃_{e_k}(t, x, y))`,
with `S̃_{e_k,ij}(t, x, y) = S_{e_k,ij}(x) - (S_{e_k,ij})_{B_{√t}(y)}` and
`φ̃_{e_k}(t, x, y) = φ_{e_k}(x) - (φ_{e_k} ∗ Φ(t, ·))(y)`. -/
def greenExpansionFlux {Λ : ℝ} (a : CoefficientField d Λ) (aBar : Mat d)
    (φ : Vec d → Vec d → ℝ) (S : Vec d → Vec d → Mat d) (t : ℝ) (x y : Vec d) : Vec d :=
  fun i => ∑ j : Fin d, ∑ k : Fin d,
    coordinateDerivative j (coordinateDerivative k (homogenizedHeatKernel aBar t)) (x - y) *
      ((S (unitVector k) x i j - ⨍ w in ball y (Real.sqrt t), S (unitVector k) w i j) -
        a x i j * (φ (unitVector k) x - heatKernelConvolution t (φ (unitVector k)) y))

/-- **The function `f`** of Lemma 8.24:
`f(t, x, y) = ∂ₜ(∑_k φ̃_{e_k}(t, x, y) ∂_{x_k}P̄(t, x - y))`. -/
def greenExpansionSource (aBar : Mat d) (φ : Vec d → Vec d → ℝ) (t : ℝ) (x y : Vec d) : ℝ :=
  deriv (fun τ => ∑ k : Fin d,
    (φ (unitVector k) x - heatKernelConvolution τ (φ (unitVector k)) y) *
      coordinateDerivative k (homogenizedHeatKernel aBar τ) (x - y)) t

/-! ## Elliptic Green functions -/

/-- **`G(x, y)` of (8.49)/(8.50) exists**: for `d > 2` the integral `∫_0^∞ P(t, x, y) dt`
converges absolutely; for `d = 2` the heat averages `(P(t, ·, y) ∗ Φ(1, ·))(0)` exist, the integrand
of (8.50) is integrable on `(0, T)` and the limit as `T → ∞` exists (otherwise `ellipticGreenOf`
takes a default value). -/
def HasEllipticGreenOf (Pt : ℝ → Vec d → Vec d → ℝ) (x y : Vec d) : Prop :=
  if 2 < d then IntegrableOn (fun t => Pt t x y) (Ioi 0)
  else (∀ t : ℝ, 0 < t → Integrable (fun z => Pt t z y * euclideanHeatKernel 1 (0 - z))) ∧
    (∀ T : ℝ, 0 < T → IntervalIntegrable
      (fun t => Pt t x y - ∫ z, Pt t z y * euclideanHeatKernel 1 (0 - z)) volume 0 T) ∧
    ∃ L : ℝ, Tendsto (fun T : ℝ =>
      ∫ t in (0 : ℝ)..T, (Pt t x y - ∫ z, Pt t z y * euclideanHeatKernel 1 (0 - z))) atTop (𝓝 L)

/-- **The elliptic Green function `Ḡ` of `aBar`**, (8.49)/(8.50) for `P(t, x, y) = P̄(t, x - y)`,
taken at the pole `0`: `Ḡ(x) = ellipticGreenOf P̄ x 0`, so that `Ḡ(x - y)` is the book's
function of `x - y`. -/
def homogenizedEllipticGreen (aBar : Mat d) (x : Vec d) : ℝ :=
  ellipticGreenOf (fun t x y => homogenizedHeatKernel aBar t (x - y)) x 0

/-- **`Ḡ(x)` exists** (`HasEllipticGreenOf` for `P̄` at the pole `0`). -/
def HasHomogenizedEllipticGreen (aBar : Mat d) (x : Vec d) : Prop :=
  HasEllipticGreenOf (fun t x y => homogenizedHeatKernel aBar t (x - y)) x 0

/-- **The two-scale expansion of `G`**, (8.73):
`F(x, y) = Ḡ(x - y) + ∑_k (φ_{e_k}(x) - (φ_{e_k} ∗ Φ(|x - y|², ·))(y)) ∂_{x_k}Ḡ(x - y)`. -/
def ellipticGreenTwoScaleExpansion (aBar : Mat d) (φ : Vec d → Vec d → ℝ) (x y : Vec d) : ℝ :=
  homogenizedEllipticGreen aBar (x - y) +
    ∑ k : Fin d, (φ (unitVector k) x -
        heatKernelConvolution (euclideanSq (x - y)) (φ (unitVector k)) y) *
      coordinateDerivative k (homogenizedEllipticGreen aBar) (x - y)

/-- **The gradient of `F`** in `x`, the scale `|x - y|²` of the heat average frozen at the point
`x` where the gradient is taken (as `∇_x H` freezes `t`):
`∇Ḡ + ∑_k (Dφ_{e_k}(x) ∂_kḠ + (φ_{e_k}(x) - (φ_{e_k} ∗ Φ(|x - y|², ·))(y)) ∇∂_kḠ)` at `x - y`. -/
def ellipticGreenTwoScaleExpansionGrad (aBar : Mat d) (φ : Vec d → Vec d → ℝ)
    (Dφ : Vec d → Vec d → Vec d) (x y : Vec d) : Vec d :=
  gradient (homogenizedEllipticGreen aBar) (x - y) +
    ∑ k : Fin d,
      (coordinateDerivative k (homogenizedEllipticGreen aBar) (x - y) • Dφ (unitVector k) x +
        (φ (unitVector k) x - heatKernelConvolution (euclideanSq (x - y)) (φ (unitVector k)) y) •
          gradient (coordinateDerivative k (homogenizedEllipticGreen aBar)) (x - y))

/-! ## The statements -/

/-- **Lemma 8.22**, (8.78), deterministic form. For `d ≥ 2`, `α ∈ (0, Λ⁻¹)` and the constants
`CA` of (8.47) and `CG` of (8.52) there is `C` such that the following holds. Let `a` be a
coefficient field, `aBar` symmetric with `Id ≤ aBar ≤ Λ Id`, `P` a Green function (`IsParabolicGreenFunction`) with the semigroup property and (8.47), and `X` a `1`-Lipschitz scale function above which (8.52) holds. Then for
every `x, y`, `s ≥ X(y)²` and `t ≥ 3s`,
`|Q(t, x, s, y) - P(t, x, y)| ≤ C (s/t)^{1/2} t^{-d/2} exp(-α|x - y|²/(4t))`.

Differences with the print: `DP(t, ·, x)` is the weak gradient of `P(t, ·, x)` at every
time `t` (audit q28d: the Poincaré step of the proof uses it at the time `t - s`, and
`IsParabolicGreenFunction` fixes `DP` only for almost every time); `X_σ(y)` of Remark 8.14 is replaced by any `1`-Lipschitz `X` above
which (8.52) holds (Theorem 8.15 gives this for `X_σ`), and `C` depends on `CA`, `CG` (which depend
on `σ, α, d, Λ`); `Q` is given by Duhamel's formula (8.43) (`greenInitialValueApprox`), which is the
solution of (8.77) with Gaussian bounds; the print's ranges `t ∈ [3X², ∞)`, `s ∈ [X², t/3]` are
`X(y)² ≤ s` and `3s ≤ t`. The proof uses (8.65) of Lemma 8.19 at the centres `z ∈ B_R(y)`
with the correction of erratum 8.5-e (only `X(z) ≤ 2R` holds there).
(8.65) uses (E.8) of Proposition E.1 (AKM 30205-30215), which holds for every `α' ∈ (0, Λ⁻¹)`: it is the
hypothesis `GreenGradientEnergyBound` with constant `CE α'` (ruling lc-coord 9 Dec 23:47Z). -/
def lemma_8_22_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → ∀ α : ℝ, 0 < α → α < Λ⁻¹ → ∀ CA CG CE : ℝ → ℝ,
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d), aBar.transpose = aBar →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ (P : ℝ → Vec d → Vec d → ℝ) (DP DyP : ℝ → Vec d → Vec d → Vec d),
    IsParabolicGreenFunction a P DP DyP →
    (∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (fun w => P t w x) (fun w => DP t w x)) →
    HasGreenSemigroupProperty P → IsNashAronsonBounded Λ P CA →
    (∀ α' : ℝ, 0 < α' → α' < Λ⁻¹ → GreenGradientEnergyBound DP DyP α' (CE α')) →
    ∀ X : Vec d → ℝ, (∀ z w : Vec d, X z ≤ X w + euclideanNorm (z - w)) →
    GreenGradientDecayAbove Λ DP X CG →
    ∀ (x y : Vec d) (s t : ℝ), 0 < s → X y ^ 2 ≤ s → 3 * s ≤ t →
      Integrable (fun z => homogenizedHeatKernel aBar s (z - y) * P (t - s) x z) ∧
      |greenInitialValueApprox aBar P t x s y - P t x y| ≤
        C * Real.sqrt (s / t) * gaussianDecay α t (x - y)

/-- **Lemma 8.23**, (8.81), deterministic form. For `d ≥ 2`, `θ ∈ (0, 1]`, `α ∈ [0, Λ⁻¹)` and the
constants `CA` of (8.47) and `K` of (3.94) there is `C` such that, for `a`, `aBar` as in
`lemma_8_22_statement`, `P` a Green function with the semigroup property and (8.47), correctors
`φ_{e_k}` satisfying (3.94) at `y` above the scale `X ≥ 1`, and every `x`, `s ≥ X²`, `t > s`,
`|v(t, x, s, y)| ≤ C s^{-θ/2} t^{-d/2} exp(-α|x - y|²/(4t))`.

Differences with the print: (3.94) at `y` above `X` (`CorrectorOscillationAbove`) replaces
`s ≥ X_σ(y)²`; the exponent `δ(d - σ)` is `θ/2` for the exponent `θ` of (3.94) (the print's
`β(d - σ)`); `C` depends on `CA`, `K`. -/
def lemma_8_23_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ α : ℝ, 0 ≤ α → α < Λ⁻¹ →
  ∀ (CA : ℝ → ℝ) (K : ℝ),
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d), aBar.transpose = aBar →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ (P : ℝ → Vec d → Vec d → ℝ) (DP DyP : ℝ → Vec d → Vec d → Vec d),
    IsParabolicGreenFunction a P DP DyP → HasGreenSemigroupProperty P →
    IsNashAronsonBounded Λ P CA →
    ∀ (φ : Vec d → Vec d → ℝ) (Dφ : Vec d → Vec d → Vec d), IsCoordinateCorrectorFamily a φ Dφ →
    ∀ (y : Vec d) (X : ℝ), 1 ≤ X → CorrectorOscillationAbove φ y X θ K →
    ∀ (x : Vec d) (s t : ℝ), X ^ 2 ≤ s → s < t →
      (∀ k : Fin d, HasHeatAverage (φ (unitVector k)) s y ∧
        Integrable (fun z => (φ (unitVector k) z - heatKernelConvolution s (φ (unitVector k)) y) *
          coordinateDerivative k (homogenizedHeatKernel aBar s) (z - y) * P (t - s) x z)) ∧
      |greenCorrectorInitialError aBar φ P t x s y| ≤
        C * s ^ (-θ / 2) * gaussianDecay α t (x - y)

/-- **Lemma 8.24**, (8.83)–(8.84), deterministic form. For `d ≥ 2`, `θ ∈ (0, 1]`, `α ∈ [0, Λ⁻¹)`
and the constant `K` of (3.85), (6.8) there is `C` such that, for a coefficient field `a`,
`aBar`, correctors and flux correctors `cd : CorrectorData a aBar` and `y ∈ ℝ^d`:
* `F = greenExpansionFlux` and `f = greenExpansionSource` are in `L²` of every bounded cylinder
  `B_R × (T₀, T₁)`, `T₀ > 0`, and `(∂ₜ - ∇_x·a∇_x)H(·, ·, y) = f + ∇_x·F` weakly in
  `ℝ^d × (1, ∞)`, with `∇_xH` the gradient `greenTwoScaleExpansionGrad`;
* if the correctors satisfy (3.85) and (6.8) at `y` above the scale `X ≥ 1`, then for `t ≥ X²`,
  `‖(|F(t, ·, y)| + t^{1/2}|f(t, ·, y)|) exp(α|· - y|²/(4t))‖²_{L²(ℝ^d)} ≤ C t^{-d/2 - 1 - θ}`.

Differences with the print: the bounds above `X` (`CorrectorL2Above`, `FluxCorrectorL2Above`)
replace `t ≥ X_σ(y)²`; `δ(d - σ)` is `θ`; the print's existence of `F`, `f` is given by the
explicit fields of its proof; the identity is stated on `(1, ∞)` (the print: `t ∈ [1, ∞)`). -/
def lemma_8_24_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ α : ℝ, 0 ≤ α → α < Λ⁻¹ → ∀ K : ℝ,
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d), aBar.transpose = aBar →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ (cd : CorrectorData a aBar) (y : Vec d),
      ((∀ t : ℝ, 0 < t → ∀ k : Fin d, HasHeatAverage (cd.φ (unitVector k)) t y) →
        (∀ t : ℝ, 0 < t → ∀ k i j : Fin d,
          IntegrableOn (fun w => cd.S (unitVector k) w i j) (ball y (Real.sqrt t))) ∧
        (∀ R : ℝ, 0 < R → ∀ T₀ T₁ : ℝ, 0 < T₀ → T₀ < T₁ →
          (∀ i : Fin d, MemLp (fun z : Vec d × ℝ => greenExpansionFlux a aBar cd.φ cd.S z.2 z.1 y i) 2
            (volume.restrict (ball 0 R ×ˢ Ioo T₀ T₁))) ∧
          MemLp (fun z : Vec d × ℝ => greenExpansionSource aBar cd.φ z.2 z.1 y) 2
            (volume.restrict (ball 0 R ×ˢ Ioo T₀ T₁))) ∧
        ∀ ψ : PDE.ParTestFunction (univ : Set (Vec d)) (Ioi 1),
          Integrable (fun z : Vec d × ℝ => -(greenTwoScaleExpansion aBar cd.φ z.2 z.1 y *
              PDE.parTimeDeriv ψ.toFun z) +
            dot ((a z.1).mulVec (greenTwoScaleExpansionGrad aBar cd.φ cd.Dφ z.2 z.1 y) +
              greenExpansionFlux a aBar cd.φ cd.S z.2 z.1 y) (PDE.parSpaceGrad ψ.toFun z) -
            greenExpansionSource aBar cd.φ z.2 z.1 y * ψ.toFun z) ∧
          ∫ z : Vec d × ℝ, (-(greenTwoScaleExpansion aBar cd.φ z.2 z.1 y *
              PDE.parTimeDeriv ψ.toFun z) +
            dot ((a z.1).mulVec (greenTwoScaleExpansionGrad aBar cd.φ cd.Dφ z.2 z.1 y) +
              greenExpansionFlux a aBar cd.φ cd.S z.2 z.1 y) (PDE.parSpaceGrad ψ.toFun z) -
            greenExpansionSource aBar cd.φ z.2 z.1 y * ψ.toFun z) = 0) ∧
      ∀ X : ℝ, 1 ≤ X → CorrectorL2Above cd.φ y X θ K → FluxCorrectorL2Above cd.S y X θ K →
      ∀ t : ℝ, X ^ 2 ≤ t →
        (∀ k : Fin d, HasHeatAverage (cd.φ (unitVector k)) t y) ∧
        MemLp (fun x => (euclideanNorm (greenExpansionFlux a aBar cd.φ cd.S t x y) +
            Real.sqrt t * |greenExpansionSource aBar cd.φ t x y|) *
              Real.exp (α * euclideanSq (x - y) / (4 * t))) 2 volume ∧
        eLpNorm (fun x => (euclideanNorm (greenExpansionFlux a aBar cd.φ cd.S t x y) +
            Real.sqrt t * |greenExpansionSource aBar cd.φ t x y|) *
              Real.exp (α * euclideanSq (x - y) / (4 * t))) 2 volume ^ 2 ≤
          ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1 - θ))

/-- **Lemma 8.25**, (8.87), deterministic form. For `d ≥ 2`, `θ ∈ (0, 1]`, `α ∈ [0, Λ⁻¹)`,
`ε ∈ (0, 1/2]` and the constants `CA` of (8.47) and `K` of (3.85), (3.94), (6.8) there is `C` such
that, for `a`, `aBar`, `cd : CorrectorData a aBar`, `P` a Green function with the semigroup property and
(8.47), `y` at which the correctors satisfy (3.85), (3.94) and (6.8) above the scale `X ≥ 1`,
`s ≥ X²` and `t > s`,
`‖w(t, ·, s, y) exp(α|· - y|²/(4t))‖_{L²(ℝ^d)} ≤ C s^{-d/4 - θ/2} (t/s)^ε`.

Differences with the print: the bounds above `X` replace `s ≥ X_σ(y)²`; `δ(d - σ)` is `θ/2`; `C`
depends on `CA`, `K`. -/
def lemma_8_25_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ α : ℝ, 0 ≤ α → α < Λ⁻¹ →
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ (CA : ℝ → ℝ) (K : ℝ),
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d), aBar.transpose = aBar →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ (cd : CorrectorData a aBar) (P : ℝ → Vec d → Vec d → ℝ) (DP DyP : ℝ → Vec d → Vec d → Vec d),
    IsParabolicGreenFunction a P DP DyP → HasGreenSemigroupProperty P →
    IsNashAronsonBounded Λ P CA →
    ∀ (y : Vec d) (X : ℝ), 1 ≤ X → CorrectorOscillationAbove cd.φ y X θ K →
      CorrectorL2Above cd.φ y X θ K → FluxCorrectorL2Above cd.S y X θ K →
    ∀ s t : ℝ, X ^ 2 ≤ s → s < t →
      (∀ k : Fin d, HasHeatAverage (cd.φ (unitVector k)) s y ∧
        HasHeatAverage (cd.φ (unitVector k)) t y) ∧
      (∀ x : Vec d, Integrable (fun z => homogenizedHeatKernel aBar s (z - y) * P (t - s) x z) ∧
        ∀ k : Fin d, Integrable (fun z =>
          (cd.φ (unitVector k) z - heatKernelConvolution s (cd.φ (unitVector k)) y) *
            coordinateDerivative k (homogenizedHeatKernel aBar s) (z - y) * P (t - s) x z)) ∧
      MemLp (fun x => greenExpansionRemainder aBar cd.φ P t x s y *
          Real.exp (α * euclideanSq (x - y) / (4 * t))) 2 volume ∧
      eLpNorm (fun x => greenExpansionRemainder aBar cd.φ P t x s y *
          Real.exp (α * euclideanSq (x - y) / (4 * t))) 2 volume ≤
        ENNReal.ofReal (C * s ^ (-(d : ℝ) / 4 - θ / 2) * (t / s) ^ ε)

/-- **Theorem 8.20**, (8.69)–(8.71), with (8.76). For `d ≥ 2` and `Λ > 1` there is `δ(d, Λ) > 0`
such that for `σ ∈ (0, d)` there is `C(σ, d, Λ)` with the following property. For every law
satisfying (0.10)–(0.11), its homogenization data `S` (correctors `φ_e` and `aBar`) and every
family of parabolic Green functions `P_a` (Green functions of `a` with the semigroup property and a uniform
(8.47)), there is a random field `Y_σ(y) ≤ O_σ(C)`, jointly measurable and continuous in `y`, with `Y_σ ≥ 1` and
`y ↦ Y_σ(y)^{1/(1+θ)}` 1-Lipschitz (Euclidean) for a `θ(σ, d, Λ) > 0` (the print's `Y_σ := X_{(σ+d)/2}^{1+θ}`,
AKM 21125, with `X` 1-Lipschitz by Remark 8.14; the exposure used by Lemma 9.9 Step 2, ruling lc-coord 10 Dec
00:42Z-00:47Z), such
that for every `α ∈ (0, Λ⁻¹)`, with `C(α, σ, d, Λ)` (and `CA`) chosen before the law, almost surely, for every `x, y` and
`t > 0`:
* if `√t ≥ Y_σ(y)`: `|H(t, x, y) - P(t, x, y)| + |P(t, x, y) - P̄(t, x - y)| ≤
  C t^{-δ(d-σ)} t^{-d/2} exp(-α|x - y|²/(4t))`, (8.70);
* if moreover `r ∈ [Y_σ(x), √t/2]`: `‖∇_xP(t, ·, y) - ∇_xH(t, ·, y)‖_{L̲²(B_r(x))} ≤
  C t^{-δ(d-σ)} t^{-1/2 - d/2} exp(-α|x - y|²/(4t))`, (8.71);
* if `√t ≥ Y_σ(x) ∧ Y_σ(y)`: `|P(t, x, y) - P̄(t, x - y)| ≤ C t^{-δ(d-σ)} t^{-d/2}
  exp(-α|x - y|²/(4t))`, (8.76).

Differences with the print: `Λ > 1` (the library's corrector bounds); the joint measurability and
continuity of `Y_σ`, which the print gets from Remark 8.14 and Chapter 9 uses (AKM 22046, 23529);
`P_a` is any family of Green functions (`IsParabolicGreenFunction`, unique by Appendix E) with the semigroup property and (8.47) as hypotheses (see the module docstring); the gradient in (8.71) is the
weak gradient `DP_a`; `aBar = homogenizedMatrix`.

Audit q28d: the constants `C(α)` are chosen before the law (as `theorem_6_11_random_statement`),
after the Nash–Aronson constant function `CA` of the hypothesis (8.47) (as in the lemmas); the
potentials `φ_e` are the continuous representatives (De Giorgi–Nash, the "true pointwise estimate"
of AKM 20663–20664), since (8.70) evaluates `φ_e` at the point `x`; `DP_a(t, ·, y)` is the weak
gradient of `P_a(t, ·, y)` at every time `t` (the predicate `IsParabolicGreenFunction` fixes it only
for almost every `t`, and (8.71) is at a fixed `t`). -/
def theorem_8_20_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ → ∃ δ : ℝ, 0 < δ ∧ ∀ σ : ℝ, 0 < σ → σ < d →
  ∃ C₀ θ : ℝ, 0 < C₀ ∧ 0 < θ ∧ ∀ CA : ℝ → ℝ, ∃ C : ℝ → ℝ, (∀ α, 0 < C α) ∧
  ∀ Pr : Measure (CoefficientField d Λ), LawHypotheses Pr →
  ∀ (S : HomogenizationData Pr) (Pg : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DPg DyPg : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
    (∀ e, ∀ᵐ a ∂Pr, Continuous ((S.corrector e).potential a)) →
    (∀ a, IsParabolicGreenFunction a (Pg a) (DPg a) (DyPg a)) →
    (∀ a t, 0 < t → ∀ y, HasWeakGradient univ (fun x => Pg a t x y) (fun x => DPg a t x y)) →
    (∀ a, HasGreenSemigroupProperty (Pg a)) →
    (∀ a, IsNashAronsonBounded Λ (Pg a) CA) →
  ∃ Y : Vec d → CoefficientField d Λ → ℝ,
    Measurable (fun p : Vec d × CoefficientField d Λ => Y p.1 p.2) ∧
    (∀ a, Continuous (fun y => Y y a)) ∧ (∀ y, OsBound Pr (Y y) σ C₀) ∧
    (∀ y a, 1 ≤ Y y a) ∧
    (∀ a (x x' : Vec d), |Y x a ^ (1 / (1 + θ)) - Y x' a ^ (1 / (1 + θ))| ≤ euclideanNorm (x - x')) ∧
    ∀ α : ℝ, 0 < α → α < Λ⁻¹ → ∀ᵐ a ∂Pr,
      ∀ (x y : Vec d) (t : ℝ), 0 < t →
        (∀ k : Fin d, HasHeatAverage ((S.corrector (unitVector k)).potential a) t y) ∧
        (Y y a ≤ Real.sqrt t →
          |greenTwoScaleExpansion (homogenizedMatrix Pr)
              (fun e => (S.corrector e).potential a) t x y - Pg a t x y| +
            |Pg a t x y - homogenizedHeatKernel (homogenizedMatrix Pr) t (x - y)| ≤
          C α * t ^ (-δ * ((d : ℝ) - σ)) * gaussianDecay α t (x - y)) ∧
        (Y y a ≤ Real.sqrt t → ∀ r : ℝ, Y x a ≤ r → r ≤ Real.sqrt t / 2 →
          MemLp (fun z => DPg a t z y -
            greenTwoScaleExpansionGrad (homogenizedMatrix Pr)
              (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) t z y) 2
            (volume.restrict (ball x r)) ∧
          vectorRms volume (ball x r) (fun z => DPg a t z y -
            greenTwoScaleExpansionGrad (homogenizedMatrix Pr)
              (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) t z y) ≤
          C α * t ^ (-δ * ((d : ℝ) - σ)) * t ^ (-(1 : ℝ) / 2) * gaussianDecay α t (x - y)) ∧
        (min (Y x a) (Y y a) ≤ Real.sqrt t →
          |Pg a t x y - homogenizedHeatKernel (homogenizedMatrix Pr) t (x - y)| ≤
          C α * t ^ (-δ * ((d : ℝ) - σ)) * gaussianDecay α t (x - y))

/-- **Corollary 8.21**, (8.74)–(8.75), stated together with Theorem 8.20 under its random scale:
erratum E3 (approved): in d = 2, G − Ḡ for G of (8.50) equals a constant c(y) in x, not small; same source as 8.5-a.

AKM 20695–20705: "Corollary 8.21 (Homogenization of the elliptic Green function) Fix σ ∈ (0, d) and
α ∈ (0, Λ⁻¹) and let Y_σ(y) be as in Theorem 8.20. There exist constants δ(d, Λ) > 0 and
C(σ, α, d, Λ) < ∞ such that, for every x, y ∈ ℝ^d with |x − y| ⩾ Y_σ(y),
|G(x, y) − Ḡ(x − y)| ⩽ C|x − y|^{−δ}|x − y|^{2−d} (8.74) and, if r ∈ [Y_σ(x), ½|x − y|], then we also
have ‖∇_x G(·, y) − ∇_x F(·, y)‖_{L̲²(B_r(x))} ⩽ C|x − y|^{−δ}|x − y|^{1−d}. (8.75)"

The `Y_σ` of Corollary 8.21 is a random field satisfying the conclusions of Theorem 8.20 (with `δ`
halved); in the proof, it is Theorem 8.20's field at `(σ + d)/2` to the power `(σ + d)/(2σ)`
(erratum 8.21-small). So the statement gives one random field `Y`
with the conclusions of `theorem_8_20_statement` (with its `δ` and `C(α)`) and, under the same
`Y`, the conclusions of the corollary (as `remark_8_8_statement` does for Theorem 8.7 and
Remark 8.8). For `d ≥ 2`, `Λ > 1` and `σ ∈ (0, d)` there are `δ' > 0` and `C₀`, and, for every
law, homogenization data and family `P_a` as in `theorem_8_20_statement`, a random field
`Y_σ(y) ≤ O_σ(C₀)` (jointly measurable, continuous in `y`) and a constant `C'` with, almost surely,
for every weak gradient `DG(·, y)` on `ℝ^d \ {y}` of `G = ellipticGreenOf P_a` and every `x, y`
with `|x - y| ≥ Y_σ(y)`:
* `G(x, y)` and `Ḡ(x - y)` exist (`HasEllipticGreenOf`, `HasHomogenizedEllipticGreen`);
* `|G(x, y) - Ḡ(x - y)| ≤ C' |x - y|^{-δ'} |x - y|^{2-d}` for `d ≥ 3`, (8.74); for `d = 2` the same
  bound for `G(x, y) - c(y) - Ḡ(x - y)` with a constant `c(y)` (depending on `a`, `y`; erratum E3);
* for `r ∈ [Y_σ(x), |x - y|/2]`, `‖∇_xG(·, y) - ∇_xF(·, y)‖_{L̲²(B_r(x))} ≤
  C' |x - y|^{-δ'} |x - y|^{1-d}`, (8.75).

Correction of the printed dependence list: `δ'` depends on `σ` (the print: `δ(d, Λ)`; the printed
proof chooses `δ` after `σ`: its exponent is `δ(d - σ)` of Theorem 8.20), so `δ'` is chosen after `σ`.

Other differences with the print: the print fixes `α ∈ (0, Λ⁻¹)`, which does not enter
(8.74)–(8.75) and is dropped from `C'`; `Λ > 1`; `G = ellipticGreenOf P_a` and
`Ḡ = homogenizedEllipticGreen ā` are (8.49)/(8.50) (lc-team-c's definition); erratum E3 in `d = 2`:
with (8.50) for both `G` and `Ḡ`, for `a ≡ Id` (so `P = P̄`, `aBar = Id`),
`G(x, y) - Ḡ(x - y) = ∫_0^∞ (Φ(t + 1, 0) - Φ(t + 1, y)) dt`, a positive constant in `x` for
`y ≠ 0`, while the right side of (8.74) tends to `0` as `|x| → ∞`; the gradient in (8.75)
freezes the scale `|x - y|²` of the heat average at the center `x`
(`ellipticGreenTwoScaleExpansionGrad`).

Audit q28d: as in `theorem_8_20_statement`, the constants are chosen before the law and after `CA`,
and the hypotheses on `φ_e` (continuous representatives) and on `DP_a` (weak gradient at every
time) are those of Theorem 8.20. -/
def corollary_8_21_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ → ∃ δ : ℝ, 0 < δ ∧ ∀ σ : ℝ, 0 < σ → σ < d →
  ∃ δ' C₀ : ℝ, 0 < δ' ∧ 0 < C₀ ∧ ∀ CA : ℝ → ℝ, ∃ C : ℝ → ℝ, (∀ α, 0 < C α) ∧
  ∃ C' : ℝ, 0 < C' ∧
  ∀ Pr : Measure (CoefficientField d Λ), LawHypotheses Pr →
  ∀ (S : HomogenizationData Pr) (Pg : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DPg DyPg : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
    (∀ e, ∀ᵐ a ∂Pr, Continuous ((S.corrector e).potential a)) →
    (∀ a, IsParabolicGreenFunction a (Pg a) (DPg a) (DyPg a)) →
    (∀ a t, 0 < t → ∀ y, HasWeakGradient univ (fun x => Pg a t x y) (fun x => DPg a t x y)) →
    (∀ a, HasGreenSemigroupProperty (Pg a)) →
    (∀ a, IsNashAronsonBounded Λ (Pg a) CA) →
  ∃ Y : Vec d → CoefficientField d Λ → ℝ,
    Measurable (fun p : Vec d × CoefficientField d Λ => Y p.1 p.2) ∧
    (∀ a, Continuous (fun y => Y y a)) ∧ (∀ y, OsBound Pr (Y y) σ C₀) ∧
    (∀ α : ℝ, 0 < α → α < Λ⁻¹ → ∀ᵐ a ∂Pr,
      ∀ (x y : Vec d) (t : ℝ), 0 < t →
        (∀ k : Fin d, HasHeatAverage ((S.corrector (unitVector k)).potential a) t y) ∧
        (Y y a ≤ Real.sqrt t →
          |greenTwoScaleExpansion (homogenizedMatrix Pr)
              (fun e => (S.corrector e).potential a) t x y - Pg a t x y| +
            |Pg a t x y - homogenizedHeatKernel (homogenizedMatrix Pr) t (x - y)| ≤
          C α * t ^ (-δ * ((d : ℝ) - σ)) * gaussianDecay α t (x - y)) ∧
        (Y y a ≤ Real.sqrt t → ∀ r : ℝ, Y x a ≤ r → r ≤ Real.sqrt t / 2 →
          MemLp (fun z => DPg a t z y -
            greenTwoScaleExpansionGrad (homogenizedMatrix Pr)
              (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) t z y) 2
            (volume.restrict (ball x r)) ∧
          vectorRms volume (ball x r) (fun z => DPg a t z y -
            greenTwoScaleExpansionGrad (homogenizedMatrix Pr)
              (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) t z y) ≤
          C α * t ^ (-δ * ((d : ℝ) - σ)) * t ^ (-(1 : ℝ) / 2) * gaussianDecay α t (x - y)) ∧
        (min (Y x a) (Y y a) ≤ Real.sqrt t →
          |Pg a t x y - homogenizedHeatKernel (homogenizedMatrix Pr) t (x - y)| ≤
          C α * t ^ (-δ * ((d : ℝ) - σ)) * gaussianDecay α t (x - y))) ∧
    ∀ᵐ a ∂Pr,
      ∀ DG : Vec d → Vec d → Vec d,
      (∀ y : Vec d, HasWeakGradient ({y}ᶜ) (fun x => ellipticGreenOf (Pg a) x y)
        (fun x => DG x y)) →
      ∀ y : Vec d, (∀ t : ℝ, 0 < t → ∀ k : Fin d,
        HasHeatAverage ((S.corrector (unitVector k)).potential a) t y) ∧
      ∃ c : ℝ, (2 < d → c = 0) ∧ ∀ x : Vec d, Y y a ≤ euclideanNorm (x - y) →
        HasEllipticGreenOf (Pg a) x y ∧
        HasHomogenizedEllipticGreen (homogenizedMatrix Pr) (x - y) ∧
        |ellipticGreenOf (Pg a) x y - c - homogenizedEllipticGreen (homogenizedMatrix Pr) (x - y)| ≤
          C' * euclideanNorm (x - y) ^ (-δ') * euclideanNorm (x - y) ^ (2 - (d : ℝ)) ∧
        ∀ r : ℝ, Y x a ≤ r → r ≤ euclideanNorm (x - y) / 2 →
          MemLp (fun z => DG z y -
            ellipticGreenTwoScaleExpansionGrad (homogenizedMatrix Pr)
              (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) z y) 2
            (volume.restrict (ball x r)) ∧
          vectorRms volume (ball x r) (fun z => DG z y -
            ellipticGreenTwoScaleExpansionGrad (homogenizedMatrix Pr)
              (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) z y) ≤
          C' * euclideanNorm (x - y) ^ (-δ') * euclideanNorm (x - y) ^ (1 - (d : ℝ))

end QSH
