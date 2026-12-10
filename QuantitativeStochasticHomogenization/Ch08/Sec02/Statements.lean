import QuantitativeStochasticHomogenization.Ch06.Sec03.Statements
import QuantitativeStochasticHomogenization.Ch08.Sec01.ParabolicSolutions
import QuantitativeStochasticHomogenization.AppB.NegativeSobolevTwo

/-!
# Section 8.2: statements of Theorem 8.3 and Lemmas 8.4–8.6

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 8, Section 8.2 (Homogenization of the Cauchy–Dirichlet Problem).

As in Sections 6.2 and 6.3 (`Ch06/Sec02/Statements.lean`, `Ch06/Sec03/Statements.lean`), the main
statements are deterministic: a coefficient field `a`, a symmetric elliptic matrix `aBar` and
first-order correctors `φ_{e_k}` with weak gradients `Dφ_{e_k}` given as data
(`IsCoordinateCorrectorFamily`). The book's random variable `E(ε)` of p. 309 is the explicit
function `cauchyDirichletCorrectorError` of the correctors; its stochastic integrability
(from Lemma 3.17) is the separate statement `section_8_2_stochastic_input_statement`, and the
printed form (8.13) is `theorem_8_3_random_statement`. The deterministic form of Theorem 8.3 is
(8.21), `theorem_8_3_statement`.

Space-time points are written `(x, t)`, space first, and `H¹_par(I × U)` is
`PDE.ParH1Function U I`, as in Section 8.1 (`Ch08/Sec01/ParabolicSolutions.lean`). The interval
is `I = (t₀, t₁)`, written `Ioo t₀ t₁`.

Defined here:

* `spaceTimeMeanLpNorm`: the volume-normalized `L^p` norm on a space-time set;
* `HasTimeDerivativeDivergence U I v G`: `∂ₜv = ∇·G` weakly in `I × U`, for any function `v`;
  `parabolicResidualNorm U I v Φ`: the norm of `∂ₜv - ∇·Φ` in `L²(I; H⁻¹(U))`, the infimum of
  `‖F‖` (`timeNegativeSobolevNorm`) over the fields `F` with `∂ₜv - ∇·Φ = ∇·F`;
  `parH1Norm`: the norm (8.3) of `H¹_par(I × U)`;
* `timeVectorNegativeSobolevNorm`: the norm of `L²(I; H⁻¹(U))` of a vector field, the sum of the
  normalized `H⁻¹(U)` norms of its components at each time;
* `IsParabolicDirichletZero U t₀ t₁ v Dv`: `v ∈ H¹_par,⊔(I × U)` (zero on the lateral boundary and
  at the initial time);
* `IsParabolicW1pData` and `parabolicSobolevNorm`: `f ∈ W^{1,p}_par(I × U)` of (8.4) with
  `∂ₜf = ∇·G`, and the norm (8.5);
* `IsCoordinateCorrectorFamily`, `cauchyDirichletCorrectorError` (the quantity `E(ε)`),
  `cubeNormalizedCorrector`, `IsCauchyDirichletCutoff` (the cutoff (8.15)) and
  `parabolicTwoScaleExpansion` (the expansion (8.14));
* the statements, as `Prop`s.

Distances are those of the supremum norm of `Vec d` (`innerParallelSet`), as in Section 6.3.
Differences with the printed statements are listed in the docstrings of the statements.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Norms on space-time cylinders -/

/-- The volume-normalized `L^p` norm `‖f‖_{L̲^p(V)}` on a space-time set `V`. -/
def spaceTimeMeanLpNorm {E : Type*} [NormedAddCommGroup E] (V : Set (Vec d × ℝ)) (p : ℝ≥0∞)
    (f : Vec d × ℝ → E) : ℝ≥0∞ :=
  eLpNorm f p ((volume V)⁻¹ • volume.restrict V)

/-- `∂ₜv = ∇·G` weakly in `I × U`: `∫ (-v ∂ₜφ + G · ∇φ) = 0` for every `C¹` test function `φ`
with compact support in `U × (I₋, I₊)`. For `v = u.toFun` this is `IsParabolicFluxSolution`. -/
def HasTimeDerivativeDivergence (U : Set (Vec d)) (I : Set ℝ) (v : Vec d × ℝ → ℝ)
    (G : Vec d × ℝ → Vec d) : Prop :=
  ∀ φ : PDE.ParTestFunction U (interior I),
    IntegrableOn (fun z => -(v z * PDE.parTimeDeriv φ.toFun z) +
      dot (G z) (PDE.parSpaceGrad φ.toFun z)) (U ×ˢ I) ∧
    ∫ z in U ×ˢ I, (-(v z * PDE.parTimeDeriv φ.toFun z) +
      dot (G z) (PDE.parSpaceGrad φ.toFun z)) = 0

/-- **The norm of `∂ₜv - ∇·Φ` in `L²(I; H⁻¹(U))`**: the infimum of
`‖F‖_{L̲²(I; H̲⁻¹(U))}` (`timeNegativeSobolevNorm`) over the fields `F` with `∂ₜv - ∇·Φ = ∇·F`
weakly in `I × U`, and `∞` if there is none. Two such fields have the same divergence at almost
every time, so the infimum is the norm of the distribution `∂ₜv - ∇·Φ`. With `Φ = a∇v` it is the
norm of `(∂ₜ - ∇·a∇)v`; with `Φ = 0` the norm of `∂ₜv`. -/
def parabolicResidualNorm (U : Set (Vec d)) (I : Set ℝ) (v : Vec d × ℝ → ℝ)
    (Φ : Vec d × ℝ → Vec d) : ℝ≥0∞ :=
  ⨅ (F : Vec d × ℝ → Vec d) (_ : HasTimeDerivativeDivergence U I v (fun z => Φ z + F z)),
    timeNegativeSobolevNorm I U F

/-- **The norm (8.3) of `H¹_par(I × U)`** of `v` with spatial gradient `Dv`:
`‖v‖_{L̲²(I × U)} + ‖Dv‖_{L̲²(I × U)} + ‖∂ₜv‖_{L̲²(I; H̲⁻¹(U))}`. The first two terms are the norm of
`L²(I; H¹(U))` up to a factor `C(U, d)`. -/
def parH1Norm (U : Set (Vec d)) (I : Set ℝ) (v : Vec d × ℝ → ℝ) (Dv : Vec d × ℝ → Vec d) :
    ℝ≥0∞ :=
  ENNReal.ofReal (scalarRms volume (U ×ˢ I) v) + ENNReal.ofReal (vectorRms volume (U ×ˢ I) Dv) +
    parabolicResidualNorm U I v 0

/-- **The norm of `L²(I; H⁻¹(U))` of a vector field** `G`:
`(⨍_I (∑_i ‖G_i(·, t)‖_{H̲⁻¹(U)})² dt)^{1/2}`, with the normalized `H⁻¹(U)` norm of (0.29) and the
sum over the components as in `vectorNegativeSobolevOneNorm`; with values in `[0, ∞]`. -/
def timeVectorNegativeSobolevNorm (I : Set ℝ) (U : Set (Vec d)) (G : Vec d × ℝ → Vec d) :
    ℝ≥0∞ :=
  ((volume I)⁻¹ * ∫⁻ t in I, vectorNegativeSobolevOneNorm 2 U (fun x => G (x, t)) ^ 2) ^
    (1 / 2 : ℝ)

/-! ## The function spaces `H¹_par,⊔` and `W^{1,p}_par` -/

/-- **`v ∈ H¹_par,⊔(I × U)`**, `I = (t₀, t₁)`, with spatial gradient `Dv`: at almost every time the
slice is in `H¹₀(U)`, and the initial trace vanishes, `∫_U v(x, t) ψ(x) dx → 0` as `t ↓ t₀` for
every `ψ ∈ L²_c(U)`. For `v ∈ H¹_par(I × U)` (which is in `C(Ī; L²(U))`) this is the closure of the
smooth functions vanishing on the parabolic boundary `({t₀} × U) ∪ (I × ∂U)`.

Difference of form (lc-chk3, 8 Dec, ra04 F5): `H¹_par,⊔` is printed as a closure of smooth functions vanishing
on `∂_⊔`, "in other words" zero trace on `I × ∂U` and on `{I₋} × U` (18762-18768); the approved definition
(RULING-8-2 item 1) is that description: `H¹₀(U)` slices and a zero weak initial trace. -/
def IsParabolicDirichletZero (U : Set (Vec d)) (t₀ t₁ : ℝ) (v : Vec d × ℝ → ℝ)
    (Dv : Vec d × ℝ → Vec d) : Prop :=
  (∀ᵐ t ∂(volume.restrict (Ioo t₀ t₁)), H01 U (PDE.parSlice v t) (PDE.parSlice Dv t)) ∧
  ∀ ψ : Vec d → ℝ, PDE.IsL2c U ψ →
    Tendsto (fun t => ∫ x in U, v (x, t) * ψ x) (𝓝[>] t₀) (𝓝 0)

/-- **`f ∈ W^{1,p}_par(I × U)`** of (8.4), with the time derivative written `∂ₜf = ∇·G`:
`f`, its spatial gradient and `G` are in `L^p(I × U)`, and `∂ₜf = ∇·G` weakly. On a bounded `U`
every element of `L^p(I; W^{-1,p}(U))` has this form. -/
def IsParabolicW1pData (U : Set (Vec d)) (I : Set ℝ) (p : ℝ≥0∞) (f : PDE.ParH1Function U I)
    (G : Vec d × ℝ → Vec d) : Prop :=
  MemLp f.toFun p (volume.restrict (U ×ˢ I)) ∧
    (∀ i : Fin d, MemLp (fun z => f.grad z i) p (volume.restrict (U ×ˢ I))) ∧
    (∀ i : Fin d, MemLp (fun z => G z i) p (volume.restrict (U ×ˢ I))) ∧
    IsParabolicFluxSolution U I f G

/-- **The norm (8.5) of `W^{1,p}_par`** of `f` with spatial gradient `Df` and `∂ₜf = ∇·G`:
`‖f‖_{L̲^p(V)} + ‖|Df|‖_{L̲^p(V)} + ‖|G|‖_{L̲^p(V)}` on the cylinder `V = U × I`. The norm of
`∂ₜf` in `L̲^p(I; W̲^{-1,p}(U))` is at most `‖|G|‖_{L̲^p(V)}`, and is comparable to the infimum of
these over the fields `G` (Hahn–Banach). -/
def parabolicSobolevNorm (V : Set (Vec d × ℝ)) (p : ℝ≥0∞) (f : Vec d × ℝ → ℝ)
    (Df G : Vec d × ℝ → Vec d) : ℝ≥0∞ :=
  spaceTimeMeanLpNorm V p f + spaceTimeMeanLpNorm V p (fun z => euclideanNorm (Df z)) +
    spaceTimeMeanLpNorm V p (fun z => euclideanNorm (G z))

/-! ## Correctors, the quantity `E(ε)`, the cutoff (8.15) and the expansion (8.14) -/

/-- **First-order correctors in the coordinate directions**: for every `k`, `φ_{e_k} ∈ H¹_loc(ℝ^d)`
with weak gradient `Dφ_{e_k}` and `-∇·a(e_k + ∇φ_{e_k}) = 0` in `ℝ^d`. The family is indexed by the
slope, as the fields `φ`, `Dφ` of `CorrectorData`. -/
def IsCoordinateCorrectorFamily {Λ : ℝ} (a : CoefficientField d Λ) (φ : Vec d → Vec d → ℝ)
    (Dφ : Vec d → Vec d → Vec d) : Prop :=
  ∀ k : Fin d, IsH1Loc (φ (unitVector k)) (Dφ (unitVector k)) ∧
    HasWeakDivergence Set.univ (fun x => (a x).mulVec (unitVector k + Dφ (unitVector k) x))
      (fun _ => 0)

/-- **The rescaled corrector with mean zero on `□₀`**: `φ(x/ε) - ⨍_{□₀} φ(·/ε)`. It replaces the
rescaled corrector `φ^ε` of (6.17) in (8.14): the bound (8.19) `‖ε φ̃^ε‖_{L̲²(□₀)} ≤ E(ε)` holds for
it by the definition of `E(ε)` (`cauchyDirichletCorrectorError`), and fails for `φ^ε` (see
`lemma_8_6_statement`).

Difference of form (lc-chk3, 8 Dec, ra04 F2): `φ^ε` of (6.17) in (8.14); with the approved E1 fix (RULING-8-2
item 2) the corrector with mean zero on `□₀` is its only counterpart. -/
def cubeNormalizedCorrector (ε : ℝ) (φ : Vec d → ℝ) (x : Vec d) : ℝ :=
  φ (ε⁻¹ • x) - ⨍ y in triadicCube d 0, φ (ε⁻¹ • y)

/-- **The quantity `E(ε)`** of p. 309, with the corrector term in the form of `E'(ε)` of (1.56):
`E(ε) = ∑_k (‖ε φ̃^ε_{e_k}‖_{L̲²(□₀)} + ‖a(·/ε)(e_k + ∇φ_{e_k}(·/ε)) - aBar e_k‖_{H̲⁻¹(□₀)})`,
with `φ̃^ε_{e_k} = φ_{e_k}(·/ε) - ⨍_{□₀} φ_{e_k}(·/ε)` (`cubeNormalizedCorrector`) and the
`H̲⁻¹(□₀)` norm of a vector field the sum of the normalized norms of its components. The print has
`‖∇φ_{e_k}(·/ε)‖_{H̲⁻¹(□₀)}` as the first term. It is at most `d` times the first term here
(integration by parts against the test functions of `□₀`); the converse bound, up to `C(d)`, is
the Nečas inequality on `□₀`, which the printed (8.19) needs (Lemma 1.13 bounds the oscillation
by the larger `Ĥ̲⁻¹(□₀)` norm).

Difference of form (lc-chk3, 8 Dec, ra04 F4): the `H⁻¹(□₀)` norm of the vector fields in `E(ε)` is the sum of
the normalized norms of the components (`vectorNegativeSobolevOneNorm`), equivalent up to `C(d)`; on `□₀` the
normalized and unnormalized norms coincide. -/
def cauchyDirichletCorrectorError {Λ : ℝ} (a : CoefficientField d Λ) (aBar : Mat d) (ε : ℝ)
    (φ : Vec d → Vec d → ℝ) (Dφ : Vec d → Vec d → Vec d) : ℝ≥0∞ :=
  ∑ k : Fin d,
    (ENNReal.ofReal (scalarRms volume (triadicCube d 0)
        (fun x => ε * cubeNormalizedCorrector ε (φ (unitVector k)) x)) +
      vectorNegativeSobolevOneNorm 2 (triadicCube d 0) (fun x =>
        (a (ε⁻¹ • x)).mulVec (unitVector k + Dφ (unitVector k) (ε⁻¹ • x)) -
          aBar.mulVec (unitVector k)))

/-- **The cutoff (8.15)** for `I = (t₀, t₁)`, the scale `r` and the constant `K`: `η` is `C²`,
`0 ≤ η ≤ 1`, `η = 1` on `U_{2r} × I_{2r}`, `η = 0` on `(U × I) \ (U_r × I_r)`, with
`I_s = (t₀ + s², t₁)` and `U_s = innerParallelSet U s`, and
`|∂ₜη| ≤ K r⁻²`, `|∂_iη| ≤ K r⁻¹`, `|∂_i∂_jη| ≤ K r⁻²`. These are the derivatives of (8.15) used
by the proofs of Lemmas 8.4 and 8.6 (the print: `C^∞` and every `∇^k ∂ₜ^l η`).

Difference of form (lc-chk3, 8 Dec, ra04 F7): (8.15) asks `η ∈ C^∞` with `|∇^k∂_t^lη| ≤ C_{k+2l}r^{−(k+2l)}`
for all `k, l`; here `η ∈ C²` with the bounds on `∂ₜη, ∇η, ∇²η` and one `K`, every order the proofs use
(`exists_cauchyDirichletCutoff` supplies such an `η`).

Difference of form (lc-chk3, 8 Dec, ra04 F8): `U_s = {x ∈ U : dist(x, ∂U) > s}` in the Euclidean distance;
`innerParallelSet` uses the sup distance of `Vec d`, with `U^{sup}_s ⊆ U^{eucl}_s ⊆ U^{sup}_{s/√d}`, which changes
only `C(d)`. -/
def IsCauchyDirichletCutoff (U : Set (Vec d)) (t₀ t₁ r K : ℝ) (η : Vec d × ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 η ∧ (∀ z, 0 ≤ η z ∧ η z ≤ 1) ∧
    (∀ z ∈ innerParallelSet U (2 * r) ×ˢ Ioo (t₀ + (2 * r) ^ 2) t₁, η z = 1) ∧
    (∀ z ∈ U ×ˢ Ioo t₀ t₁, z ∉ innerParallelSet U r ×ˢ Ioo (t₀ + r ^ 2) t₁ → η z = 0) ∧
    (∀ z, |PDE.parTimeDeriv η z| ≤ K / r ^ 2) ∧
    (∀ z i, |PDE.parSpaceGrad η z i| ≤ K / r) ∧
    (∀ z i j, |PDE.parSpaceGrad (fun w => PDE.parSpaceGrad η w i) z j| ≤ K / r ^ 2)

/-- **The two-scale expansion (8.14)**:
`w^ε(x, t) = u(x, t) + ε η(x, t) ∑_k ∂_{x_k}u(x, t) φ̃^ε_{e_k}(x)`, with the spatial gradient `Du`
of `u` and the rescaled correctors `φ̃^ε_{e_k}` of mean zero on `□₀`
(`cubeNormalizedCorrector`; the print: `φ^ε_{e_k}` of (6.17)). -/
def parabolicTwoScaleExpansion (ε : ℝ) (η : Vec d × ℝ → ℝ) (u : Vec d × ℝ → ℝ)
    (Du : Vec d × ℝ → Vec d) (φ : Vec d → Vec d → ℝ) (z : Vec d × ℝ) : ℝ :=
  u z + ε * η z * ∑ k : Fin d, Du z k * cubeNormalizedCorrector ε (φ (unitVector k)) z.1

/-! ## The statements -/

/-- **Lemma 8.4**, (8.18), deterministic form. For `d ≥ 2` and a Lipschitz domain `U ⊆ □₀` (the print: `U ⊆ B_{1/2}`)
there is `δ₀(U, d, Λ) > 0` such that for `δ ∈ (0, δ₀]`, an interval `I = (t₀, t₁) ⊆ (-1/2, 0]` and a
cutoff constant `K` there is `C(δ, I, U, K, d, Λ)` with the following property. Let `a` be a
coefficient field, `aBar` symmetric with ellipticity `[1, Λ]`, `φ_{e_k}` correctors
(`IsCoordinateCorrectorFamily`), `ε ∈ (0, 1/2]`, `r ∈ [ε, 1)`, `η` a cutoff (8.15)
(`IsCauchyDirichletCutoff`), `f ∈ W^{1,2+δ}_par(I × U)` with `∂ₜf = ∇·G`, `u ∈ f + H¹_par,⊔(I × U)` a
solution of `∂ₜu - ∇·aBar∇u = 0` in `I × U`, and `w ∈ H¹_par(I × U)` equal almost everywhere to the
two-scale expansion (8.14). Then
`‖(∂ₜ - ∇·a(·/ε)∇)w‖_{L̲²(I; H̲⁻¹(U))} ≤
C (r^{δ/(4+2δ)} + r^{-3-(2+d)/2} E(ε)) ‖f‖_{W̲^{1,2+δ}_par(I × U)}`.

Differences with the print: `δ ≤ δ₀(U, d, Λ)`, the exponent of the global parabolic Meyers
estimate (8.17) on `U` (erratum E-1.62-delta0: (1.62) and (8.17) state `δ₀(d, Λ)`, but Theorem C.7
gives `δ₀(U, d, Λ)`), which the proof uses for the theorem's `δ` (the print: any `δ > 0` and
`C(δ, d, Λ)`); `C` also depends on `I`, `U` and the cutoff constant `K`; the expansion uses the
correctors of mean zero on `□₀` (`cubeNormalizedCorrector`) in place of `φ^ε` of (6.17), see
`lemma_8_6_statement`; the corrector term of `E(ε)` is `‖ε φ̃^ε_{e_k}‖_{L̲²(□₀)}`
(`cauchyDirichletCorrectorError`); `aBar` is a hypothesis as in `theorem_6_11_statement`; the
norm of
`(∂ₜ - ∇·a(·/ε)∇)w` is `parabolicResidualNorm`; normalized norms. -/
def lemma_8_4_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d →
  ∀ U : Set (Vec d), IsLipschitzDomain U → U ⊆ triadicCube d 0 →
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
  ∀ t₀ t₁ : ℝ, -(1 / 2) ≤ t₀ → t₀ < t₁ → t₁ ≤ 0 → ∀ K : ℝ, 0 < K →
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d), aBar.transpose = aBar →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ (φ : Vec d → Vec d → ℝ) (Dφ : Vec d → Vec d → Vec d), IsCoordinateCorrectorFamily a φ Dφ →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ r : ℝ, ε ≤ r → r < 1 →
    ∀ η : Vec d × ℝ → ℝ, IsCauchyDirichletCutoff U t₀ t₁ r K η →
    ∀ (f : PDE.ParH1Function U (Ioo t₀ t₁)) (G : Vec d × ℝ → Vec d),
    IsParabolicW1pData U (Ioo t₀ t₁) (ENNReal.ofReal (2 + δ)) f G →
    ∀ u : PDE.ParH1Function U (Ioo t₀ t₁),
    IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - f.toFun z)
      (fun z => u.grad z - f.grad z) →
    IsParabolicFluxSolution U (Ioo t₀ t₁) u (fun z => aBar.mulVec (u.grad z)) →
    ∀ w : PDE.ParH1Function U (Ioo t₀ t₁),
    (∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)),
      w.toFun z = parabolicTwoScaleExpansion ε η u.toFun u.grad φ z) →
      parabolicResidualNorm U (Ioo t₀ t₁) w.toFun
          (fun z => (a (ε⁻¹ • z.1)).mulVec (w.grad z)) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (r ^ (δ / (4 + 2 * δ))) +
            ENNReal.ofReal (r ^ (-(3 + (2 + (d : ℝ)) / 2))) *
              cauchyDirichletCorrectorError a aBar ε φ Dφ) *
          parabolicSobolevNorm (U ×ˢ Ioo t₀ t₁) (ENNReal.ofReal (2 + δ)) f.toFun f.grad G

/-- **Lemma 8.5**, deterministic form. With the data of `lemma_8_4_statement` and a solution
`u^ε ∈ f + H¹_par,⊔(I × U)` of `∂ₜu^ε - ∇·a(·/ε)∇u^ε = 0` in `I × U`,
`‖u^ε - w‖_{H̲¹_par(I × U)} ≤ C (r^{δ/(4+2δ)} + r^{-3-(2+d)/2} E(ε)) ‖f‖_{W̲^{1,2+δ}_par(I × U)}`,
with the norm (8.3) of `parH1Norm`.

Differences with the print: those of `lemma_8_4_statement`. -/
def lemma_8_5_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d →
  ∀ U : Set (Vec d), IsLipschitzDomain U → U ⊆ triadicCube d 0 →
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
  ∀ t₀ t₁ : ℝ, -(1 / 2) ≤ t₀ → t₀ < t₁ → t₁ ≤ 0 → ∀ K : ℝ, 0 < K →
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d), aBar.transpose = aBar →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ (φ : Vec d → Vec d → ℝ) (Dφ : Vec d → Vec d → Vec d), IsCoordinateCorrectorFamily a φ Dφ →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ r : ℝ, ε ≤ r → r < 1 →
    ∀ η : Vec d × ℝ → ℝ, IsCauchyDirichletCutoff U t₀ t₁ r K η →
    ∀ (f : PDE.ParH1Function U (Ioo t₀ t₁)) (G : Vec d × ℝ → Vec d),
    IsParabolicW1pData U (Ioo t₀ t₁) (ENNReal.ofReal (2 + δ)) f G →
    ∀ uε u : PDE.ParH1Function U (Ioo t₀ t₁),
    IsParabolicDirichletZero U t₀ t₁ (fun z => uε.toFun z - f.toFun z)
      (fun z => uε.grad z - f.grad z) →
    IsParabolicFluxSolution U (Ioo t₀ t₁) uε (fun z => (a (ε⁻¹ • z.1)).mulVec (uε.grad z)) →
    IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - f.toFun z)
      (fun z => u.grad z - f.grad z) →
    IsParabolicFluxSolution U (Ioo t₀ t₁) u (fun z => aBar.mulVec (u.grad z)) →
    ∀ w : PDE.ParH1Function U (Ioo t₀ t₁),
    (∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)),
      w.toFun z = parabolicTwoScaleExpansion ε η u.toFun u.grad φ z) →
      parH1Norm U (Ioo t₀ t₁) (fun z => uε.toFun z - w.toFun z)
          (fun z => uε.grad z - w.grad z) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (r ^ (δ / (4 + 2 * δ))) +
            ENNReal.ofReal (r ^ (-(3 + (2 + (d : ℝ)) / 2))) *
              cauchyDirichletCorrectorError a aBar ε φ Dφ) *
          parabolicSobolevNorm (U ×ˢ Ioo t₀ t₁) (ENNReal.ofReal (2 + δ)) f.toFun f.grad G

/-- **Lemma 8.6**, (8.20), deterministic form. With the data of `lemma_8_4_statement`,
`‖w - u‖_{L̲²(I × U)} + ‖∇w - ∇u‖_{L̲²(I; H̲⁻¹(U))} + ‖a(·/ε)∇w - aBar∇u‖_{L̲²(I; H̲⁻¹(U))} ≤
C (r^{δ/(4+2δ)} + r^{-2-(2+d)/2} E(ε)) ‖f‖_{W̲^{1,2+δ}_par(I × U)}`.

Differences with the print: those of `lemma_8_4_statement`. The correctors of the expansion have
mean zero on `□₀`: with `φ^ε` of (6.17), whose additive constant is the heat-kernel average
`(φ ∗ Φ_{1/ε})(0)`, the bound (8.19) `‖ε φ^ε‖_{L²(U)} ≤ C E(ε)` and (8.20) both fail. For a
layered field `a = α(x₁) Id`, `aBar = 2 Id`, `α = 2` on `{x₁ < 1/(2ε)}` and `α = 1` elsewhere,
`φ_{e₁}(x) = (x₁ - 1/(2ε))₊` is a corrector, `E(ε) = 0`, while `ε φ^ε_{e₁}` is a nonzero constant
`-κ` on `□₀` independent of `ε`; for `f(x, t) = x₁` (then `u = f`) this gives `w - u = -κ η`, whose
`L̲²(I × U)` norm tends to `κ` as `r → 0`.
The print's step `‖w - u‖_{L²(I × U)} ≤ C ‖∇w - ∇u‖_{L²(I; H⁻¹(U))}` does not hold with `C`
independent of `r` (for `g ∈ H¹₀(U)` the `H⁻¹(U)` norm of `∇g` only sees `g - (g)_U`); the proof
bounds `‖w - u‖_{L²(I × U)}` directly by `‖∇u‖_{L^∞(supp η)} ∑_k ‖ε φ̃^ε_{e_k}‖_{L²(U)}`. The third
term of the flux identity of the proof is `(1 - η)(a(·/ε) - aBar)∇u` (the print: `(1 - η)aBar∇u`). -/
def lemma_8_6_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d →
  ∀ U : Set (Vec d), IsLipschitzDomain U → U ⊆ triadicCube d 0 →
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
  ∀ t₀ t₁ : ℝ, -(1 / 2) ≤ t₀ → t₀ < t₁ → t₁ ≤ 0 → ∀ K : ℝ, 0 < K →
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d), aBar.transpose = aBar →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ (φ : Vec d → Vec d → ℝ) (Dφ : Vec d → Vec d → Vec d), IsCoordinateCorrectorFamily a φ Dφ →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ r : ℝ, ε ≤ r → r < 1 →
    ∀ η : Vec d × ℝ → ℝ, IsCauchyDirichletCutoff U t₀ t₁ r K η →
    ∀ (f : PDE.ParH1Function U (Ioo t₀ t₁)) (G : Vec d × ℝ → Vec d),
    IsParabolicW1pData U (Ioo t₀ t₁) (ENNReal.ofReal (2 + δ)) f G →
    ∀ u : PDE.ParH1Function U (Ioo t₀ t₁),
    IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - f.toFun z)
      (fun z => u.grad z - f.grad z) →
    IsParabolicFluxSolution U (Ioo t₀ t₁) u (fun z => aBar.mulVec (u.grad z)) →
    ∀ w : PDE.ParH1Function U (Ioo t₀ t₁),
    (∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)),
      w.toFun z = parabolicTwoScaleExpansion ε η u.toFun u.grad φ z) →
      ENNReal.ofReal (scalarRms volume (U ×ˢ Ioo t₀ t₁) (fun z => w.toFun z - u.toFun z)) +
          timeVectorNegativeSobolevNorm (Ioo t₀ t₁) U (fun z => w.grad z - u.grad z) +
          timeVectorNegativeSobolevNorm (Ioo t₀ t₁) U
            (fun z => (a (ε⁻¹ • z.1)).mulVec (w.grad z) - aBar.mulVec (u.grad z)) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (r ^ (δ / (4 + 2 * δ))) +
            ENNReal.ofReal (r ^ (-(2 + (2 + (d : ℝ)) / 2))) *
              cauchyDirichletCorrectorError a aBar ε φ Dφ) *
          parabolicSobolevNorm (U ×ˢ Ioo t₀ t₁) (ENNReal.ofReal (2 + δ)) f.toFun f.grad G

/-- **Theorem 8.3, deterministic form**, (8.21). For `d ≥ 2` and a Lipschitz domain `U ⊆ □₀` (the print: `U ⊆ B_{1/2}`)
there is `δ₀(U, d, Λ) > 0` such that for `δ ∈ (0, δ₀]` and an interval `I = (t₀, t₁) ⊆ (-1/2, 0]`
there is `C(δ, I, U, d, Λ)` with the following property. For a coefficient field `a`, `aBar`
symmetric with ellipticity `[1, Λ]`, correctors `φ_{e_k}`, `ε ∈ (0, 1/2]`,
`f ∈ W^{1,2+δ}_par(I × U)` with `∂ₜf = ∇·G`, solutions `u^ε, u ∈ f + H¹_par,⊔(I × U)` of
`∂ₜu^ε - ∇·a(·/ε)∇u^ε = 0` and `∂ₜu - ∇·aBar∇u = 0` in `I × U`, and every `r ∈ [ε, 1)`,
`‖u^ε - u‖_{L̲²(I × U)} + ‖∇u^ε - ∇u‖_{L̲²(I; H̲⁻¹(U))} + ‖a(·/ε)∇u^ε - aBar∇u‖_{L̲²(I; H̲⁻¹(U))} ≤
C (r^{δ/(4+2δ)} + r^{-3-(2+d)/2} E(ε)) ‖f‖_{W̲^{1,2+δ}_par(I × U)}`.

Differences with the print: `δ ≤ δ₀(U, d, Λ)` as in `lemma_8_4_statement` (`theorem_8_3_random_statement`
has every `δ > 0`); `C` also depends on `I` and `U`; `aBar` is a hypothesis; normalized norms. -/
def theorem_8_3_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d →
  ∀ U : Set (Vec d), IsLipschitzDomain U → U ⊆ triadicCube d 0 →
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
  ∀ t₀ t₁ : ℝ, -(1 / 2) ≤ t₀ → t₀ < t₁ → t₁ ≤ 0 →
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d), aBar.transpose = aBar →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ (φ : Vec d → Vec d → ℝ) (Dφ : Vec d → Vec d → Vec d), IsCoordinateCorrectorFamily a φ Dφ →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∀ (f : PDE.ParH1Function U (Ioo t₀ t₁)) (G : Vec d × ℝ → Vec d),
    IsParabolicW1pData U (Ioo t₀ t₁) (ENNReal.ofReal (2 + δ)) f G →
    ∀ uε u : PDE.ParH1Function U (Ioo t₀ t₁),
    IsParabolicDirichletZero U t₀ t₁ (fun z => uε.toFun z - f.toFun z)
      (fun z => uε.grad z - f.grad z) →
    IsParabolicFluxSolution U (Ioo t₀ t₁) uε (fun z => (a (ε⁻¹ • z.1)).mulVec (uε.grad z)) →
    IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - f.toFun z)
      (fun z => u.grad z - f.grad z) →
    IsParabolicFluxSolution U (Ioo t₀ t₁) u (fun z => aBar.mulVec (u.grad z)) →
    ∀ r : ℝ, ε ≤ r → r < 1 →
      ENNReal.ofReal (scalarRms volume (U ×ˢ Ioo t₀ t₁) (fun z => uε.toFun z - u.toFun z)) +
          timeVectorNegativeSobolevNorm (Ioo t₀ t₁) U (fun z => uε.grad z - u.grad z) +
          timeVectorNegativeSobolevNorm (Ioo t₀ t₁) U
            (fun z => (a (ε⁻¹ • z.1)).mulVec (uε.grad z) - aBar.mulVec (u.grad z)) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (r ^ (δ / (4 + 2 * δ))) +
            ENNReal.ofReal (r ^ (-(3 + (2 + (d : ℝ)) / 2))) *
              cauchyDirichletCorrectorError a aBar ε φ Dφ) *
          parabolicSobolevNorm (U ×ˢ Ioo t₀ t₁) (ENNReal.ofReal (2 + δ)) f.toFun f.grad G

/-- **The stochastic input of Section 8.2**, from Lemma 3.17, (3.85) (the oscillation of `φ_e` and
the `Ĥ⁻¹(B_R)` norm of `a(e + ∇φ_e) - aBar e` for `R ≥ X`, rescaled from `□_{1/ε} ⊆ B_R` to
`□₀`, `R = √d/(2ε) ∨ 1/ε`): for `d ≥ 2` and `Λ > 1` there is `β(d, Λ) > 0` such that for
`s ∈ (0, d)` there is `C(s, d, Λ)` with, for every law satisfying (0.10)–(0.11), a random scale
`1 ≤ X = O_s(C)` and almost surely correctors `φ_{e_k}` with `E(ε) ≤ C ε^{β(d - s)}` for every
`ε > 0` with `ε X ≤ 1`, `aBar` the homogenized matrix. -/
def section_8_2_stochastic_input_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ → ∃ β : ℝ, 0 < β ∧
  ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
  ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ X : CoefficientField d Λ → ℝ, OsBound P X s C ∧ ∀ᵐ a ∂P, 1 ≤ X a ∧
    ∃ (φ : Vec d → Vec d → ℝ) (Dφ : Vec d → Vec d → Vec d), IsCoordinateCorrectorFamily a φ Dφ ∧
      ∀ ε : ℝ, 0 < ε → ε * X a ≤ 1 →
        cauchyDirichletCorrectorError a (homogenizedMatrix P) ε φ Dφ ≤
          ENNReal.ofReal (C * ε ^ (β * ((d : ℝ) - s)))

/-- **Theorem 8.3** as printed, (8.13): for `d ≥ 2`, `Λ > 1`, `δ > 0` and a Lipschitz domain
`U ⊆ □₀` (the print: `U ⊆ B_{1/2}`) there is `β > 0` such that for `σ ∈ (0, d)` and an interval
`I = (t₀, t₁) ⊆ (-1/2, 0]` there is `C(σ, I, U, δ, d, Λ)` with, for every law satisfying
(0.10)–(0.11), a random variable `0 ≤ X_σ = O₁(C)` such that, almost surely, for every
`ε ∈ (0, 1/2]`, `f ∈ W^{1,2+δ}_par(I × U)` with `∂ₜf = ∇·G` and solutions
`u^ε, u ∈ f + H¹_par,⊔(I × U)` of the two Cauchy–Dirichlet problems, `aBar` the homogenized matrix,
`‖u^ε - u‖_{L̲²(I × U)} + ‖∇u^ε - ∇u‖_{L̲²(I; H̲⁻¹(U))} + ‖a(·/ε)∇u^ε - aBar∇u‖_{L̲²(I; H̲⁻¹(U))} ≤
C ‖f‖_{W̲^{1,2+δ}_par(I × U)} (ε^{β(d - σ)} + X_σ ε^σ)`.

Differences with the print: `β` depends also on `U`, through the Meyers exponent `δ₀(U, d, Λ)`
of (8.17) (the print: `β(δ, d, Λ)`; the same departure as `theorem_2_18`, erratum E-1.62-delta0:
(1.62) cites Theorem C.7, which gives `δ₀(U, d, Λ)`); `Λ > 1`, the
hypothesis of the library's corrector bounds; the estimate holds almost surely; `X_σ ≥ 0`;
normalized norms, in `[0, ∞]`. -/
def theorem_8_3_random_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ → ∀ δ : ℝ, 0 < δ →
  ∀ U : Set (Vec d), IsLipschitzDomain U → U ⊆ triadicCube d 0 →
  ∃ β : ℝ, 0 < β ∧ ∀ σ : ℝ, 0 < σ → σ < d →
  ∀ t₀ t₁ : ℝ, -(1 / 2) ≤ t₀ → t₀ < t₁ → t₁ ≤ 0 →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ X : CoefficientField d Λ → ℝ, OsBound P X 1 C ∧ (∀ a, 0 ≤ X a) ∧ ∀ᵐ a ∂P,
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∀ (f : PDE.ParH1Function U (Ioo t₀ t₁)) (G : Vec d × ℝ → Vec d),
    IsParabolicW1pData U (Ioo t₀ t₁) (ENNReal.ofReal (2 + δ)) f G →
    ∀ uε u : PDE.ParH1Function U (Ioo t₀ t₁),
    IsParabolicDirichletZero U t₀ t₁ (fun z => uε.toFun z - f.toFun z)
      (fun z => uε.grad z - f.grad z) →
    IsParabolicFluxSolution U (Ioo t₀ t₁) uε (fun z => (a (ε⁻¹ • z.1)).mulVec (uε.grad z)) →
    IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - f.toFun z)
      (fun z => u.grad z - f.grad z) →
    IsParabolicFluxSolution U (Ioo t₀ t₁) u
      (fun z => (homogenizedMatrix P).mulVec (u.grad z)) →
      ENNReal.ofReal (scalarRms volume (U ×ˢ Ioo t₀ t₁) (fun z => uε.toFun z - u.toFun z)) +
          timeVectorNegativeSobolevNorm (Ioo t₀ t₁) U (fun z => uε.grad z - u.grad z) +
          timeVectorNegativeSobolevNorm (Ioo t₀ t₁) U
            (fun z => (a (ε⁻¹ • z.1)).mulVec (uε.grad z) -
              (homogenizedMatrix P).mulVec (u.grad z)) ≤
        ENNReal.ofReal C *
          parabolicSobolevNorm (U ×ˢ Ioo t₀ t₁) (ENNReal.ofReal (2 + δ)) f.toFun f.grad G *
          ENNReal.ofReal (ε ^ (β * ((d : ℝ) - σ)) + X a * ε ^ σ)

end QSH
