import QuantitativeStochasticHomogenization.Ch04.Opening
import QuantitativeStochasticHomogenization.AppB.SobolevSpaces
import QuantitativeStochasticHomogenization.AppC.NegativeSobolevPairing
import QuantitativeStochasticHomogenization.Front.Assumptions

/-!
# Section 6.2: statement scaffold for Theorem 6.4 and Lemmas 6.7-6.9

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.2 (Quantitative Two-Scale Expansions Without Boundaries).

Everything here is deterministic: a coefficient field `a`, a symmetric matrix `aBar`, first-order
correctors `φ_e` and flux correctors `S_e` for the unit slopes `e` that satisfy their equations
(6.6) and the corrector equation, and a function `u`. No law and no sublinearity of the correctors
is used; the sizes of the correctors enter only through the random variable `X_{ε,p}` (6.23).

Defined here:

* the standard mollifier (0.22), its rescalings `ζ_ε` and the convolution `ζ_ε ∗ f`;
* the rescaled corrector (6.17) and flux corrector (6.18), the two-scale expansion (6.19),
  the vector field `F^ε` of (6.28), the random variable `X_{ε,p}` of (6.23);
* the seminorm `[g]_{W^{α,p}(U)}` of (B.2), extended to `α = 0` (the `L^p` norm) and to `α = 1`
  (the `L^p` norm of the weak gradient), and the norm of `W^{1+α,p}(ℝ^d)` of (B.3);
* the four statements `lemma_6_7_statement`, `lemma_6_8_statement`, `lemma_6_9_statement` and
  `theorem_6_4_statement`, as `Prop`s.

Differences with the printed statements are listed in the docstrings of the statements.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Mollifier, rescaled correctors, two-scale expansion -/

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

/-- **The vector field `F^ε`** of (6.28):
`F^ε_i = ∑_j (a^ε_{ij} - aBar_{ij}) ∂_j (u - ζ_ε ∗ u)
  + ε ∑_{j,k} ∂_j ∂_k (ζ_ε ∗ u) (-S^ε_{e_k, ij} + a^ε_{ij} φ^ε_{e_k})`, with `a^ε = a(·/ε)`. -/
def twoScaleFlux (a : CoefficientField d Λ) (aBar : Mat d) (ε : ℝ) (u : Vec d → ℝ)
    (Du : Vec d → Vec d) (φ : Vec d → Vec d → ℝ) (S : Vec d → Vec d → Mat d) (x : Vec d) :
    Vec d := fun i =>
  (∑ j : Fin d, (a (ε⁻¹ • x) i j - aBar i j) *
      (Du x j - coordinateDerivative j (mollifierConv ε u) x)) +
    ε * ∑ j : Fin d, ∑ k : Fin d,
      coordinateDerivative j (coordinateDerivative k (mollifierConv ε u)) x *
        (-rescaledFluxCorrector ε (S (unitVector k)) x i j +
          a (ε⁻¹ • x) i j * rescaledCorrector ε (φ (unitVector k)) x)

/-! ## Cubes, lattice sums, exponents, seminorms -/

/-- The cube thickening `U + r □₀ = ⋃_{y ∈ U} □_r(y)`, with `□₀ = (-1/2, 1/2)^d`; in particular
`z + 2ε □₀ = cube z (2 ε)` and `U + 3ε □₀ = cubeThickening U (3 ε)`. -/
def cubeThickening (U : Set (Vec d)) (r : ℝ) : Set (Vec d) :=
  {x | ∃ y ∈ U, x ∈ cube y r}

theorem subset_cubeThickening {U : Set (Vec d)} {r : ℝ} (hr : 0 < r) :
    U ⊆ cubeThickening U r := fun x hx =>
  show ∃ y ∈ U, x ∈ cube y r from
    ⟨x, hx, show ∀ i, |x i - x i| < r / 2 from fun i => by
      rw [sub_self, abs_zero]
      exact half_pos hr⟩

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

/-! ## The statements -/

/-- **Lemma 6.7** (6.27)-(6.29). For `ε > 0`, `d ≥ 2` and `u ∈ H¹_loc(ℝ^d)`, the two-scale
expansion `w^ε` (6.19) has a weak gradient, and if `Dw` is one, then `a^ε Dw - aBar Du - F^ε` has weak divergence
zero in `ℝ^d` (this is (6.27): `∇·(a^ε ∇w^ε - aBar ∇u) = ∇·F^ε`), and the normalized
`H⁻¹(B₁)` norm of `∇·(a^ε ∇w^ε - aBar ∇u)` is at most `C(d)` times the normalized `L²(B₁)` norm
of `|F^ε|` (6.29).

Differences with the print: `u ∈ H¹_loc(ℝ^d)` in place of `H¹(ℝ^d)` (Theorem 6.4 applies the lemma
to `u ∈ W^{1+α,p}(ℝ^d)`, `p > 2`, which need not be in `L²(ℝ^d)`; the proof is local);
the factor `a_{ij} - aBar_{ij}` of (6.28) is read as `a^ε_{ij} - aBar_{ij}`, as the proof requires;
`ε` is any positive number; the norms are the normalized ones of (0.29), which changes only `C(d)`;
`w^ε` has a weak gradient (the print takes `w^ε ∈ H¹` for granted) and every weak gradient `Dw`
satisfies (6.27) and (6.29); `Dw` is not written out. -/
def lemma_6_7_statement : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ (Λ : ℝ) (a : CoefficientField d Λ) (aBar : Mat d)
    (D : CorrectorData a aBar) (ε : ℝ), 0 < ε → ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d),
    IsH1Loc u Du →
    (∃ Dw : Vec d → Vec d, HasWeakGradient Set.univ (twoScaleExpansion ε u Du D.φ) Dw) ∧
    ∀ Dw : Vec d → Vec d,
    HasWeakGradient Set.univ (twoScaleExpansion ε u Du D.φ) Dw →
      HasWeakDivergence Set.univ
        (fun x => (a (ε⁻¹ • x)).mulVec (Dw x) - aBar.mulVec (Du x) -
          twoScaleFlux a aBar ε u Du D.φ D.S x) (fun _ => 0) ∧
      negativeSobolevOneNorm 2 (originBall d 1) (fun _ => 0)
          (fun x => (a (ε⁻¹ • x)).mulVec (Dw x) - aBar.mulVec (Du x)) ≤
        ENNReal.ofReal C * PDE.eLpMeanNormOn (originBall d 1) 2
          (fun x => euclideanNorm (twoScaleFlux a aBar ε u Du D.φ D.S x))

/-- **Lemma 6.8** (6.31)-(6.32). For `0 < α ≤ β ≤ 1` and `1 ≤ q ≤ p ≤ ∞` there is `C(α, β, p, d)`
such that, for every bounded open `U`, every `ε > 0` and every `g ∈ L^p(U + 3ε □₀)` (with weak
gradient `Dg` on `U + 3ε □₀` if `α = 1`),
`‖g - ζ_ε ∗ g‖_{L^q(U)} ≤ C |U|^{1/q - 1/p} ε^α [g]_{W^{α,p}(U + 3ε □₀)}` and
`[ζ_ε ∗ g]_{W^{β,p}(U)} ≤ C ε^{α-β} [g]_{W^{α,p}(U + 3ε □₀)}`
(for `β = 1` the left side is `‖∇(ζ_ε ∗ g)‖_{L^p(U)}`).

Differences with the print: (6.32) is for the seminorm `[ζ_ε ∗ g]_{W^{β,p}(U)}`; with the norm
`‖·‖_{W^{β,p}(U)}` it fails for a nonzero constant `g`; `p = ∞` is allowed (Theorem 6.4 needs it);
the hypothesis `g ∈ W^{α,p}(U + 2ε □₀)` is `g ∈ L^p(U + 3ε □₀)`, the set on which the right side
is taken; `U` is a bounded open set (connectedness is not used). -/
def lemma_6_8_statement : Prop :=
  ∀ (d : ℕ) (p : ℝ≥0∞) (α β : ℝ), 0 < d → 1 ≤ p → 0 < α → α ≤ β → β ≤ 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℝ≥0∞), 1 ≤ q → q ≤ p →
    ∀ (U : Set (Vec d)), IsOpen U → Bornology.IsBounded U → ∀ ε : ℝ, 0 < ε →
    ∀ (g : Vec d → ℝ) (Dg : Vec d → Vec d),
    MemLp g p (volume.restrict (cubeThickening U (3 * ε))) →
    (α = 1 → HasWeakGradient (cubeThickening U (3 * ε)) g Dg) →
      eLpNorm (fun x => g x - mollifierConv ε g x) q (volume.restrict U) ≤
        ENNReal.ofReal (C * (volume U).toReal ^ (1 / q.toReal - 1 / p.toReal) * ε ^ α) *
          sobolevSeminorm α p (cubeThickening U (3 * ε)) g Dg ∧
      sobolevSeminorm β p U (mollifierConv ε g) (gradient (mollifierConv ε g)) ≤
        ENNReal.ofReal (C * ε ^ (α - β)) *
          sobolevSeminorm α p (cubeThickening U (3 * ε)) g Dg

/-- **Lemma 6.9** (6.33)-(6.34). For `α ∈ [0, 1]` and `p ∈ (2, ∞]` there is `C(α, p, d)` such that,
for every bounded open `U`, `ε > 0` and function `f`, with `N(f) = (ε^d ∑_{z ∈ εℤ^d ∩ (U + ε □₀)}
‖f‖_{L̲²(z + 2ε □₀)}^{2p/(p-2)})^{(p-2)/(2p)}`:
`‖f |ζ_ε ∗ g|‖_{L²(U)} ≤ C N(f) ‖g‖_{L^p(U + 3ε □₀)}`;
`‖f ∇(ζ_ε ∗ g)‖_{L²(U)} ≤ C ε^{α-1} N(f) [g]_{W^{α,p}(U + 3ε □₀)}` for `g ∈ L^p(U + 3ε □₀)`
(with a weak gradient `Dg` there if `α = 1`); and the last bound also with `α = 0`, where the
seminorm is `‖g‖_{L^p(U + 3ε □₀)}`.

Differences with the print: `p = ∞` is allowed (Theorem 6.4 includes it; the exponent `2p/(p-2)`
is then `2`); `ε` is any positive number; `f` is an arbitrary function (the norms are in `[0, ∞]`,
so no integrability hypothesis on `f` is needed); `f ∈ L²(U + 2ε □₀)` of (6.33) is not
needed, and the cubes `z + 2ε □₀` with `z ∈ U + ε □₀` lie in `U + 3ε □₀`, not `U + 2ε □₀`. -/
def lemma_6_9_statement : Prop :=
  ∀ (d : ℕ) (p : ℝ≥0∞) (α : ℝ), 0 < d → 2 < p → 0 ≤ α → α ≤ 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Vec d)), IsOpen U → Bornology.IsBounded U → ∀ ε : ℝ, 0 < ε →
    ∀ (f g : Vec d → ℝ) (Dg : Vec d → Vec d),
      eLpNorm (fun x => f x * mollifierConv ε g x) 2 (volume.restrict U) ≤
        ENNReal.ofReal C *
          latticeLqNorm ε (cubeThickening U ε) (dualExponent p) (cubeMeanL2 ε f) *
          eLpNorm g p (volume.restrict (cubeThickening U (3 * ε))) ∧
      (MemLp g p (volume.restrict (cubeThickening U (3 * ε))) →
        (α = 1 → HasWeakGradient (cubeThickening U (3 * ε)) g Dg) →
        eLpNorm (fun x => f x * euclideanNorm (gradient (mollifierConv ε g) x)) 2
            (volume.restrict U) ≤
          ENNReal.ofReal (C * ε ^ (α - 1)) *
            latticeLqNorm ε (cubeThickening U ε) (dualExponent p) (cubeMeanL2 ε f) *
            sobolevSeminorm α p (cubeThickening U (3 * ε)) g Dg)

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

