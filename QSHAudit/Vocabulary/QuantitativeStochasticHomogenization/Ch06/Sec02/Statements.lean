import Mathlib
import QSHAudit.Vocabulary.PDEFoundation.Ambient.Basic
import QSHAudit.Vocabulary.PDEFoundation.Ambient.Basis
import QSHAudit.Vocabulary.PDEFoundation.Geometry.ConvexDomain
import QSHAudit.Vocabulary.PDEFoundation.Geometry.Domain
import QSHAudit.Vocabulary.PDEFoundation.Measure.NormalizedLp
import QSHAudit.Vocabulary.PDEFoundation.Measure.RestrictedVolume
import QSHAudit.Vocabulary.PDEFoundation.Sobolev.H1.Basic
import QSHAudit.Vocabulary.PDEFoundation.Sobolev.W1p.Basic
import QSHAudit.Vocabulary.PDEFoundation.Sobolev.WeakDerivative
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppB.SobolevSpaces
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppC.NegativeSobolevPairing
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch04.Opening
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch06.Sec02.Statements`

The declarations of the module `QuantitativeStochasticHomogenization.Ch06.Sec02.Statements` that the
challenge statements use, copied from the library source with their context. This file imports only
Mathlib and other vocabulary files.
-/

open MeasureTheory

open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- The unnormalized standard mollifier of (0.22): `exp (1 / (|x|² - 1))` for `|x| < 1`, else `0`. -/
def standardMollifierProfile (x : Vec d) : ℝ :=
  expNegInvGlue (1 - euclideanSq x)

/-- **The standard mollifier** `ζ` of (0.22): the profile divided by its integral. -/
def standardMollifier (x : Vec d) : ℝ :=
  (∫ y : Vec d, standardMollifierProfile y)⁻¹ * standardMollifierProfile x

/-- The rescaled mollifier `ζ_ε(x) = ε^{-d} ζ(x / ε)`. -/
def scaledMollifier (ε : ℝ) (x : Vec d) : ℝ :=
  (ε ^ d)⁻¹ * standardMollifier (ε⁻¹ • x)

/-- The convolution `(ζ_ε ∗ f)(x) = ∫ ζ_ε(x - y) f(y) dy`. -/
def mollifierConv (ε : ℝ) (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∫ y, scaledMollifier ε (x - y) * f y

/-- **The rescaled corrector** (6.17): `φ^ε(x) = φ(x / ε) - (φ ∗ Φ_{1/ε})(0)`, where `Φ_{1/ε}` is
the heat kernel mask `heatKernel 0 ε⁻¹`. -/
def rescaledCorrector (ε : ℝ) (φ : Vec d → ℝ) (x : Vec d) : ℝ :=
  φ (ε⁻¹ • x) - ∫ y, heatKernel 0 ε⁻¹ y * φ y

/-- **The rescaled flux corrector** (6.18), entry by entry:
`S^ε(x) = S(x / ε) - (S ∗ Φ_{1/ε})(0)`. -/
def rescaledFluxCorrector (ε : ℝ) (S : Vec d → Mat d) (x : Vec d) : Mat d :=
  Matrix.of fun i j => S (ε⁻¹ • x) i j - ∫ y, heatKernel 0 ε⁻¹ y * S y i j

/-- `u ∈ H¹_loc(ℝ^d)` with weak gradient `Du`. -/
def IsH1Loc (u : Vec d → ℝ) (Du : Vec d → Vec d) : Prop :=
  (∀ R : ℝ, 0 < R →
    MemLp u 2 (volume.restrict (ball 0 R)) ∧ MemLp Du 2 (volume.restrict (ball 0 R))) ∧
  HasWeakGradient Set.univ u Du

/-- **Correctors and flux correctors of a coefficient field**, deterministically. For every unit
slope `e`: `φ e` is a corrector with weak gradient `Dφ e`, that is `φ e ∈ H¹_loc` and
`-∇·a(e + ∇φ_e) = 0`; `S e` is a skew-symmetric matrix field with entries in `H¹_loc` (weak
gradients `DS e i j`) and `a(e + ∇φ_e) - aBar e = ∇·S_e`, the identity (6.6) (row `j` of `S_e`
has weak divergence `(a(e + ∇φ_e) - aBar e)_j`). This is what Lemma 6.1 supplies almost surely. -/
structure CorrectorData (a : CoefficientField d Λ) (aBar : Mat d) where
  /-- The potentials `φ_e`. -/
  φ : Vec d → Vec d → ℝ
  /-- Their weak gradients. -/
  Dφ : Vec d → Vec d → Vec d
  /-- The flux correctors `S_e`. -/
  S : Vec d → Vec d → Mat d
  /-- The weak gradients of the entries of `S_e`. -/
  DS : Vec d → Fin d → Fin d → Vec d → Vec d
  corrector_h1 : ∀ e, euclideanNorm e = 1 → IsH1Loc (φ e) (Dφ e)
  corrector_divergence : ∀ e, euclideanNorm e = 1 →
    HasWeakDivergence Set.univ (fun x => (a x).mulVec (e + Dφ e x)) (fun _ => 0)
  flux_h1 : ∀ e, euclideanNorm e = 1 → ∀ i j, IsH1Loc (fun x => S e x i j) (DS e i j)
  flux_skew : ∀ e, euclideanNorm e = 1 → ∀ x i j, S e x j i = -S e x i j
  flux_divergence : ∀ e, euclideanNorm e = 1 → ∀ j : Fin d,
    HasWeakDivergence Set.univ (fun x k => S e x j k)
      (fun x => ((a x).mulVec (e + Dφ e x)) j - (aBar.mulVec e) j)

/-- **The two-scale expansion** (6.19): `w^ε = u + ε ∑_k (∂_k u ∗ ζ_ε) φ^ε_{e_k}`, with the weak
gradient `Du` of `u` and the potentials `φ` indexed by the slope. -/
def twoScaleExpansion (ε : ℝ) (u : Vec d → ℝ) (Du : Vec d → Vec d) (φ : Vec d → Vec d → ℝ)
    (x : Vec d) : ℝ :=
  u x + ε * ∑ k : Fin d,
    mollifierConv ε (fun y => Du y k) x * rescaledCorrector ε (φ (unitVector k)) x

/-- The cube thickening `U + r □₀ = ⋃_{y ∈ U} □_r(y)`, with `□₀ = (-1/2, 1/2)^d`; in particular
`z + 2ε □₀ = cube z (2 ε)` and `U + 3ε □₀ = cubeThickening U (3 ε)`. -/
def cubeThickening (U : Set (Vec d)) (r : ℝ) : Set (Vec d) :=
  {x | ∃ y ∈ U, x ∈ cube y r}

/-- The exponent `2p / (p - 2)` of (6.23), (6.33), (6.34), equal to `2` for `p = ∞`. -/
def dualExponent (p : ℝ≥0∞) : ℝ :=
  if p = ⊤ then 2 else 2 * p.toReal / (p.toReal - 2)

/-- The weighted lattice norm `(ε^d ∑_{z ∈ εℤ^d ∩ U} A(z)^q)^{1/q}` of (6.23), (6.33), (6.34). -/
def latticeLqNorm (ε : ℝ) (U : Set (Vec d)) (q : ℝ) (A : Vec d → ℝ≥0∞) : ℝ≥0∞ :=
  (ENNReal.ofReal (ε ^ d) *
    ∑' z : {n : LatticeIndex d // ε • latticeShift n ∈ U}, A (ε • latticeShift z.1) ^ q) ^ (1 / q)

/-- The normalized `L²(z + 2ε □₀)` norm `‖f‖_{L̲²(z + 2ε □₀)}`. -/
def cubeMeanL2 (ε : ℝ) (f : Vec d → ℝ) (z : Vec d) : ℝ≥0∞ :=
  PDE.eLpMeanNormOn (cube z (2 * ε)) 2 f

/-- The sum over the entries of the normalized `L²(z + 2ε □₀)` norms of a matrix field. -/
def cubeMeanL2Matrix (ε : ℝ) (M : Vec d → Mat d) (z : Vec d) : ℝ≥0∞ :=
  ∑ i : Fin d, ∑ j : Fin d, cubeMeanL2 ε (fun x => M x i j) z

/-- **The fractional seminorm** `[g]_{W^{α,p}(U)}` of (B.2) for `α ∈ (0, 1)`:
`((1 - α) ∫_U ∫_U |g(x) - g(y)|^p / |x - y|^{d + αp} dx dy)^{1/p}`, and for `p = ∞` the essential
supremum of `|g(x) - g(y)| / |x - y|^α`. -/
def fractionalSeminormOn (α : ℝ) (p : ℝ≥0∞) (U : Set (Vec d)) (g : Vec d → ℝ) : ℝ≥0∞ :=
  if p = ⊤ then
    essSup (fun q : Vec d × Vec d =>
      ENNReal.ofReal (|g q.1 - g q.2| / euclideanNorm (q.1 - q.2) ^ α))
      ((volume.restrict U).prod (volume.restrict U))
  else
    (ENNReal.ofReal (1 - α) * ∫⁻ x in U, ∫⁻ y in U,
      ENNReal.ofReal (|g x - g y| ^ p.toReal /
        euclideanNorm (x - y) ^ ((d : ℝ) + α * p.toReal))) ^ (1 / p.toReal)

/-- **The seminorm `[g]_{W^{α,p}(U)}` for `α ∈ [0, 1]`**: the `L^p(U)` norm of `g` if `α = 0`,
the fractional seminorm (B.2) if `0 < α < 1`, and the `L^p(U)` norm of the Euclidean length of the
weak gradient `Dg` if `α = 1` (then `Dg` is used, otherwise it is ignored). -/
def sobolevSeminorm (α : ℝ) (p : ℝ≥0∞) (U : Set (Vec d)) (g : Vec d → ℝ) (Dg : Vec d → Vec d) :
    ℝ≥0∞ :=
  if α = 0 then eLpNorm g p (volume.restrict U)
  else if α < 1 then fractionalSeminormOn α p U g
  else eLpNorm (fun x => euclideanNorm (Dg x)) p (volume.restrict U)

/-- **The norm of `W^{1+α,p}(ℝ^d)`** of (B.3), for `α ∈ (0, 1]`, of `u` with weak gradient `Du`
and, for `α = 1`, weak second derivatives `D2u k` of `∂_k u`:
`‖u‖_{L^p} + ∑_k ‖∂_k u‖_{L^p} + ∑_k [∂_k u]_{W^{α,p}}`. -/
def sobolevOnePlusNorm (α : ℝ) (p : ℝ≥0∞) (u : Vec d → ℝ) (Du : Vec d → Vec d)
    (D2u : Fin d → Vec d → Vec d) : ℝ≥0∞ :=
  eLpNorm u p volume + ∑ k : Fin d, eLpNorm (fun x => Du x k) p volume +
    ∑ k : Fin d, sobolevSeminorm α p Set.univ (fun x => Du x k) (D2u k)

/-- **The random variable `X_{ε,p}`** of (6.23) for given potentials `φ` and flux potentials `S`:
`sup_{e ∈ ∂B₁} (ε^d ∑_z (‖S^ε_e‖_{L̲²(z + 2ε □₀)} + ‖φ^ε_e‖_{L̲²(z + 2ε □₀)})^{2p/(p-2)})^{(p-2)/(2p)}`,
the sum over `z ∈ εℤ^d ∩ (B₁ + ε □₀)`. -/
def twoScaleX (ε : ℝ) (p : ℝ≥0∞) (φ : Vec d → Vec d → ℝ) (S : Vec d → Vec d → Mat d) : ℝ≥0∞ :=
  ⨆ e : {e : Vec d // euclideanNorm e = 1},
    latticeLqNorm ε (cubeThickening (originBall d 1) ε) (dualExponent p) fun z =>
      cubeMeanL2Matrix ε (rescaledFluxCorrector ε (S e.1)) z +
        cubeMeanL2 ε (rescaledCorrector ε (φ e.1)) z

/-- **Theorem 6.4** (quantitative two-scale expansion), (6.24). For `d ≥ 2`, `α ∈ (0, 1]` and
`p ∈ (2, ∞]` there is `C(α, p, d, Λ)` such that, for every coefficient field `a` with symmetric
`aBar` of ellipticity `[1, Λ]`, correctors and flux correctors `D` (as in `CorrectorData`),
`ε ∈ (0, 1/2]`, and `u ∈ W^{1+α,p}(ℝ^d)` (weak gradient `Du`; weak second derivatives `D2u k` of
`∂_k u` if `α = 1`), every weak gradient `Dw` of the two-scale expansion `w^ε` satisfies
`‖∇·(a^ε ∇w^ε) - ∇·(aBar ∇u)‖_{H⁻¹(B₁)} ≤ C ε^α (1 + X_{ε,p}) ‖u‖_{W^{1+α,p}(ℝ^d)}`,
with the normalized `H⁻¹(B₁)` norm and `X_{ε,p}` of (6.23) as `twoScaleX`.

Differences with the print: the factor is `1 + X_{ε,p}`, not `X_{ε,p}`: the term
`(a^ε - aBar) ∇(u - ζ_ε ∗ u)` of (6.28) is bounded by `C ε^α ‖u‖` with no factor `X_{ε,p}`, and the
proof gives exactly `C ε^α (1 + X_{ε,p}) ‖u‖` (the print's (6.35) needs `X_{ε,p} ≳ 1`); the sum in
`X_{ε,p}` runs over `εℤ^d ∩ (B₁ + ε □₀)`, not `εℤ^d ∩ B₁`, as in Lemma 6.9 with `U = B₁`;
the norms of `S^ε` and `φ^ε` are the normalized `L̲²` norms, the matrix norm is the sum of the
entries' norms; `aBar` is a hypothesis (symmetric, ellipticity `[1, Λ]`) used for `|aBar| ≤ C(d, Λ)`;
`p = ∞` is allowed, as printed. -/
def theorem_6_4_statement : Prop :=
  ∀ (d : ℕ) (Λ α : ℝ) (p : ℝ≥0∞), 2 ≤ d → 0 < α → α ≤ 1 → 2 < p →
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d), aBar.transpose = aBar →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ (D : CorrectorData a aBar) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
    ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
    IsW1p Set.univ p u Du →
    (α = 1 → ∀ k : Fin d, IsW1p Set.univ p (fun x => Du x k) (D2u k)) →
    ∀ Dw : Vec d → Vec d, HasWeakGradient Set.univ (twoScaleExpansion ε u Du D.φ) Dw →
      negativeSobolevOneNorm 2 (originBall d 1) (fun _ => 0)
          (fun x => (a (ε⁻¹ • x)).mulVec (Dw x) - aBar.mulVec (Du x)) ≤
        ENNReal.ofReal (C * ε ^ α) * (1 + twoScaleX ε p D.φ D.S) *
          sobolevOnePlusNorm α p u Du D2u

end QSH
