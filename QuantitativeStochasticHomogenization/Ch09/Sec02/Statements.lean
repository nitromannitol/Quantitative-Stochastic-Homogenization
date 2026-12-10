import QuantitativeStochasticHomogenization.Ch09.Sec01.Statements
import QuantitativeStochasticHomogenization.Ch03.Sec04FirstOrderCorrectors

/-!
# Section 9.2: statements of Theorem 9.12, Corollary 9.13, Lemmas 9.14–9.19 and Definition 9.16

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 9, Section 9.2 (Homogenization of the Green Functions: Optimal Scaling), AKM.txt 22914–24282.

Conventions (those of Section 9.1, `Ch09/Sec01/Statements.lean`, with the following additions).

* The parabolic Green function of `a` is `G a t x y` (the book's `P(t, x, y)`), with spatial
  gradients `DxG a t x y = ∇ₓP(t, x, y)` and `DyG a t x y = ∇_yP(t, x, y)`, pinned at every time
  `t > 0` as weak gradients of the slices (`IsGreenFamily`, the fields `green`, `sliceGradY`,
  `sliceGradX` of `IsSemigroupDecayData`). The letter `P` is the law.
* `ā = homogenizedMatrix P`, and `P̄(t, x)` is its heat kernel (8.45) (`homogenizedHeatKernel`);
  `∇P̄(t, x)` is the gradient of `P̄(t, ·)` at `x`.
* `Φ(t, x)` is the standard heat kernel (`euclideanHeatKernel`), and `(f ∗ Φ(t, ·))(y)` is
  `∫ f(z) Φ(t, y − z) dz`.
* The first-order correctors `φ_{e_k}` are the correctors of the law in the coordinate directions,
  `φ : (k : Fin d) → Corrector P (unitVector k)` (Section 3.4), evaluated at `a` as
  `(φ k).potential a`, with weak gradients `(φ k).grad a`. Only differences
  `φ_{e_k}(x) − (φ_{e_k} ∗ Φ(t, ·))(y)` enter, so the additive constant does not matter.
* The case distinction "if d > 2 / if d = 2" of the book is written with the factor
  `dimLog d r`, equal to `1` for `d > 2` and to `log^{1/2} r` for `d = 2` (`d ≥ 2` throughout).
* `X = O_σ(θ)` and `|X| ⩽ O_σ(θ)` are `AEOsBound P |X| σ θ`, as in Section 9.1.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Hypotheses and notation -/

/-- **`G` is the parabolic Green function of every coefficient field**, with spatial gradients
pinned at every time: for every `a`, `IsParabolicGreenFunction a (G a) (DxG a) (DyG a)`, and for
every `t > 0` the gradients `DyG a t x ·` and `DxG a t · y` are the weak gradients of the slices
`G a t x ·` and `G a t · y` in `ℝ^d` (the fields `green`, `sliceGradY`, `sliceGradX` of
`IsSemigroupDecayData`; the book uses `∇P(t, ·, ·)` at fixed times throughout the section). -/
structure IsGreenFamily (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d) : Prop where
  green : ∀ a, IsParabolicGreenFunction a (G a) (DxG a) (DyG a)
  sliceGradY : ∀ a, ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G a t x) (DyG a t x)
  sliceGradX : ∀ a, ∀ t : ℝ, 0 < t → ∀ y : Vec d,
    HasWeakGradient univ (fun z => G a t z y) (fun z => DxG a t z y)
  /-- `(a, t, x, y) ↦ G a t x y` is measurable. FILL: omitted measurability hypothesis (lc-coord
    9 Dec 02:15Z, as for Section 9.1); used by Lemma A.4 in the proof of Lemma 9.17, AKM.txt
    23466-23468 ("By Lemmas 9.15 and A.4"), and for the measurability in `a` of the random variable
    of its conclusion (through `G` and the first moment (9.58)). -/
  measurable_green : Measurable
    (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d => G p.1 p.2.1 p.2.2.1 p.2.2.2)

/-- **The standing data of Section 9.2**: a law `P` satisfying (0.10)–(0.11) and the parabolic
Green functions `G` of its coefficient fields (`IsGreenFamily`). -/
structure IsGreenFunctionData (P : Measure (CoefficientField d Λ))
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d) : Prop where
  law : LawHypotheses P
  family : IsGreenFamily G DxG DyG

/-- **The dimensional factor of the case distinction "d > 2 / d = 2"**: `1` if `d > 2`, and
`log^{1/2} r` if `d = 2`. -/
def dimLog (d : ℕ) (r : ℝ) : ℝ :=
  if 2 < d then 1 else Real.log r ^ (1 / 2 : ℝ)

/-- **The center of mass of `P(t, ·, y)` relative to `y`**, (9.58), AKM.txt 23073–23075:
"m(t, y) := ∫_{Rd} (x − y)P(t, x, y) dx." -/
def greenFirstMoment (G : ℝ → Vec d → Vec d → ℝ) (t : ℝ) (y : Vec d) : Vec d :=
  ∫ x, G t x y • (x - y)

/-- **The function `Q`**, (9.57), AKM.txt 23069–23071:
"Q(t, x, y) := P̄(t, x − y) − m(t, y) · ∇P̄(t, x − y)", with `P̄` the heat kernel of the matrix
`A` (the book's `ā`). -/
def firstMomentHeatKernel (A : Mat d) (G : ℝ → Vec d → Vec d → ℝ) (t : ℝ) (x y : Vec d) : ℝ :=
  homogenizedHeatKernel A t (x - y) -
    dot (greenFirstMoment G t y) (gradient (homogenizedHeatKernel A t) (x - y))

/-- **`(φ ∗ Φ(t, ·))(y)`**: the standard heat flow of `φ` at time `t`, evaluated at `y` (named apart from
`QSH.heatAverage` of Chapter 4, which has the arguments in another order). -/
def correctorHeatAverage (φ : Vec d → ℝ) (t : ℝ) (y : Vec d) : ℝ :=
  ∫ z, φ z * euclideanHeatKernel t (y - z)

/-- **The two-scale expansion `K` of `Q`**, (9.59), AKM.txt 23084–23088:
"K(t, x, y) := Q(t, x, y) + ∑_{k=1}^d (φ_{e_k}(x) − (φ_{e_k} ∗ Φ(t, ·))(y)) ∂_{x_k}Q(t, x, y)",
with the potentials `φ k = φ_{e_k}` of the coefficient field. -/
def twoScaleFirstMoment (A : Mat d) (G : ℝ → Vec d → Vec d → ℝ) (φ : Fin d → Vec d → ℝ)
    (t : ℝ) (x y : Vec d) : ℝ :=
  firstMomentHeatKernel A G t x y +
    ∑ k : Fin d, (φ k x - correctorHeatAverage (φ k) t y) *
      coordinateDerivative k (fun x' => firstMomentHeatKernel A G t x' y) x

/-- **The spatial gradient `∇ₓK(t, x, y)`** of the two-scale expansion (9.59), by the product rule,
with the weak gradients `Dφ k` of the potentials `φ k`:
`∇ₓQ + ∑_k (∂_{x_k}Q ∇φ_{e_k}(x) + (φ_{e_k}(x) − (φ_{e_k} ∗ Φ(t, ·))(y)) ∇ₓ∂_{x_k}Q)`. -/
def twoScaleFirstMomentGrad (A : Mat d) (G : ℝ → Vec d → Vec d → ℝ) (φ : Fin d → Vec d → ℝ)
    (Dφ : Fin d → Vec d → Vec d) (t : ℝ) (x y : Vec d) : Vec d :=
  gradient (fun x' => firstMomentHeatKernel A G t x' y) x +
    ∑ k : Fin d,
      (coordinateDerivative k (fun x' => firstMomentHeatKernel A G t x' y) x • Dφ k x +
        (φ k x - correctorHeatAverage (φ k) t y) •
          gradient (coordinateDerivative k (fun x' => firstMomentHeatKernel A G t x' y)) x)

/-- **The Frobenius norm of the Hessian** `|∇²f(x)| = (∑_{i,j} (∂_i ∂_j f(x))²)^{1/2}`. -/
def hessianNorm (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  Real.sqrt (∑ i : Fin d, ∑ j : Fin d, coordinateDerivative i (coordinateDerivative j f) x ^ 2)

/-- **The elliptic Green function obtained from a parabolic one**, (8.49)–(8.50),
AKM.txt 19906–19917:

"G(x, y) = ∫_0^∞ P(t, x, y) dt. (8.49) Actually, we see from (8.47) that the integral on the right
of (8.49) is only finite in dimensions d > 2. Therefore we need to be slightly more precise in
dimension d = 2. In this case we can define
G(x, y) := lim_{T→∞} ∫_0^T (P(t, x, y) − (P(t, ·, y) ∗ Φ(1, ·))(0)) dt. (8.50)"

The repository has no elliptic Green function yet; this definition by the book's formulas is
flagged for the audit. With `P(t, x, y) = P̄(t, x − y)` it gives the book's `Ḡ(x − y)`. -/
def ellipticGreenOf (Pt : ℝ → Vec d → Vec d → ℝ) (x y : Vec d) : ℝ :=
  if 2 < d then ∫ t in Ioi (0 : ℝ), Pt t x y
  else limUnder atTop (fun T : ℝ =>
    ∫ t in (0 : ℝ)..T, (Pt t x y - ∫ z, Pt t z y * euclideanHeatKernel 1 (0 - z)))

/-- **The additive constant of the two-dimensional Green function** (erratum C913-d2):
`c(y) = ∫_0^∞ (((P − P̄)(t, ·, y)) ∗ Φ(1, ·))(0) dt`, taken as the limit as `T → ∞` of `∫_0^T`, as
`ellipticGreenOf` takes (8.50). This is the difference between the normalizations at the origin that (8.50) gives to `G`
and to `Ḡ`. -/
def greenConstant2 (Pt Pbart : ℝ → Vec d → Vec d → ℝ) (y : Vec d) : ℝ :=
  limUnder atTop (fun T : ℝ =>
    ∫ t in (0 : ℝ)..T, ∫ z, (Pt t z y - Pbart t z y) * euclideanHeatKernel 1 (0 - z))

/-! ## Theorem 9.12 and Corollary 9.13 -/

/-- **Theorem 9.12 (Optimal convergence of parabolic Green function)**, AKM.txt 22920–22936:

"Theorem 9.12 (Optimal convergence of parabolic Green function) Fix σ ∈ (0, 2) and
α ∈ (0, Λ⁻¹). There exists C(σ, α, d, Λ) < ∞ such that, for every t ∈ [1, ∞) and x, y ∈ Rd,
|P(t, x, y) − P̄(t, x − y)| ⩽ Oσ(Ct^{−1/2−d/2} exp(−α|x − y|²/(4t))) if d > 2,
Oσ(C log^{1/2}(1 + t) t^{−1/2−d/2} exp(−α|x − y|²/(4t))) if d = 2. (9.51)" -/
def theorem_9_12_statement : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → ∀ σ ∈ Ioo (0 : ℝ) 2, ∀ α ∈ Ioo (0 : ℝ) Λ⁻¹, ∃ C : ℝ,
    ∀ (P : Measure (CoefficientField d Λ)) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsGreenFunctionData P G DxG DyG →
      ∀ t : ℝ, 1 ≤ t → ∀ x y : Vec d,
        AEOsBound P (fun a => |G a t x y - homogenizedHeatKernel (homogenizedMatrix P) t (x - y)|) σ
          (C * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * t)))

/-- **Corollary 9.13 (Optimal convergence of elliptic Green function)**, AKM.txt 22939–22948:

"Corollary 9.13 (Optimal convergence of elliptic Green function) For each σ ∈ (0, 2), there exists
a constant C(σ, d, Λ) < ∞ such that, for every t ∈ [1, ∞) and x, y ∈ Rd with |x − y| ⩾ 1,
|G(x, y) − Ḡ(x − y)| ⩽ Oσ(C|x − y|^{1−d}) if d > 2,
Oσ(C|x − y|^{−1} log^{1/2}(2 + |x − y|)) if d = 2. (9.52)"

`G` and `Ḡ` are given by (8.49)–(8.50) from `P` and `P̄` (`ellipticGreenOf`). The printed
quantifier over `t ∈ [1, ∞)` is kept although `t` does not occur in (9.52).

STATEMENT ERRATUM (erratum C913-d2): for d = 2 the printed (9.52) omits the random constant c(y). With `G` and `Ḡ`
both normalized by (8.50), `G(x, y) − Ḡ(x − y) + c(y)` has the printed decay, where
`c(y) = ∫_0^∞ (((P − P̄)(t, ·, y)) ∗ Φ(1, ·))(0) dt` (`greenConstant2`). The constant does not depend on `x` and is not
zero in general. The d = 2 branch states (9.52) for `G(x, y) − Ḡ(x − y) + c(y)`; the d > 2 branch is the printed one
(approved by lc-coord, 2026-12-09). -/
def corollary_9_13_statement : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → ∀ σ ∈ Ioo (0 : ℝ) 2, ∃ C : ℝ,
    ∀ (P : Measure (CoefficientField d Λ)) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsGreenFunctionData P G DxG DyG →
      ∀ t : ℝ, 1 ≤ t → ∀ x y : Vec d, 1 ≤ euclideanNorm (x - y) →
        if 2 < d then
          AEOsBound P (fun a => |ellipticGreenOf (G a) x y -
              ellipticGreenOf (fun s x' y' => homogenizedHeatKernel (homogenizedMatrix P) s (x' - y'))
                x y|) σ
            (C * euclideanNorm (x - y) ^ (1 - (d : ℝ)))
        else
          AEOsBound P (fun a => |ellipticGreenOf (G a) x y -
              ellipticGreenOf (fun s x' y' => homogenizedHeatKernel (homogenizedMatrix P) s (x' - y'))
                x y +
              greenConstant2 (G a)
                (fun s x' y' => homogenizedHeatKernel (homogenizedMatrix P) s (x' - y')) y|) σ
            (C * euclideanNorm (x - y) ^ (-1 : ℝ) *
              Real.log (2 + euclideanNorm (x - y)) ^ (1 / 2 : ℝ))

/-! ## Lemma 9.14 and the estimates (9.66), (9.70) -/

/-- **Lemma 9.14**, AKM.txt 23129–23144:

"Lemma 9.14 There exists a constant C(d, Λ) < ∞ such that, for t > 0 and y ∈ Rd,
|m(t, y)| + t|∂t m(t, y)| ⩽ Ct^{1/2}. (9.63) Moreover, for every σ ∈ (0, 2), there exists
C(σ, d, Λ) < ∞ such that, for every t ⩾ 1 and y ∈ Rd, |∂t m(t, y)| ⩽ Oσ(Ct^{−1/2−d/4}) (9.64) and
|m(t, y)| ⩽ Oσ(C) if d > 2, Oσ(C log^{1/2}(1 + t)) if d = 2. (9.65)"

(9.63) is deterministic: for every coefficient field `a`; it includes the differentiability of
`t ↦ m(t, y)`, which the printed `∂t m` presupposes. -/
def lemma_9_14_statement : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ →
    (∃ C : ℝ, ∀ (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsGreenFamily G DxG DyG → ∀ a, ∀ t : ℝ, 0 < t → ∀ y : Vec d,
        DifferentiableAt ℝ (fun τ => greenFirstMoment (G a) τ y) t ∧
        euclideanNorm (greenFirstMoment (G a) t y) +
            t * euclideanNorm (deriv (fun τ => greenFirstMoment (G a) τ y) t) ≤
          C * t ^ (1 / 2 : ℝ)) ∧
    ∀ σ ∈ Ioo (0 : ℝ) 2, ∃ C : ℝ,
      ∀ (P : Measure (CoefficientField d Λ)) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
        (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
        IsGreenFunctionData P G DxG DyG → ∀ t : ℝ, 1 ≤ t → ∀ y : Vec d,
          AEOsBound P (fun a => euclideanNorm (deriv (fun τ => greenFirstMoment (G a) τ y) t)) σ
              (C * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4)) ∧
            AEOsBound P (fun a => euclideanNorm (greenFirstMoment (G a) t y)) σ
              (C * dimLog d (1 + t))

/-- **The estimate (9.66) on `P̄ − Q`**, AKM.txt 23146–23164 (unnumbered statement):

"Observe that the bound (9.65) implies the following estimate on P̄ − Q: for all exponents
σ ∈ (0, 2) and α ∈ (0, Λ⁻¹), there exists C(σ, α, d, Λ) < ∞ such that, for every t > 0 and
x, y ∈ Rd, |P̄(t, x − y) − Q(t, x, y)| ⩽ Oσ(Ct^{−1/2−d/2} exp(−α|x − y|²/(4t))) if d > 2,
Oσ(C log^{1/2}(1 + t)t^{−1/2−d/2} exp(−α|x − y|²/(4t))) if d = 2. (9.66)" -/
def estimate_9_66_statement : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → ∀ σ ∈ Ioo (0 : ℝ) 2, ∀ α ∈ Ioo (0 : ℝ) Λ⁻¹, ∃ C : ℝ,
    ∀ (P : Measure (CoefficientField d Λ)) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsGreenFunctionData P G DxG DyG →
      ∀ t : ℝ, 0 < t → ∀ x y : Vec d,
        AEOsBound P (fun a => |homogenizedHeatKernel (homogenizedMatrix P) t (x - y) -
            firstMomentHeatKernel (homogenizedMatrix P) (G a) t x y|) σ
          (C * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * t)))

/-- **The deterministic decay estimate (9.70) for `Q`**, AKM.txt 23257–23266 (unnumbered
statement):

"Observe that, as a consequence of (9.63), we obtain the following deterministic decay estimate for
Q: for each α ∈ (0, Λ⁻¹), the existence of C(α, d, Λ) < ∞ such that, for every t > 0 and
x, y ∈ Rd, t|∂t Q(t, x, y)| + t|∇x² Q(t, x, y)| + √t|∇x Q(t, x, y)| + |Q(t, x, y)|
⩽ Ct^{−d/2} exp(−α|x − y|²/(4t)). (9.70)"

For every coefficient field `a`; `ā` is the homogenized matrix of the law. The Hessian norm is the
Frobenius norm (`hessianNorm`). -/
def estimate_9_70_statement : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → ∀ α ∈ Ioo (0 : ℝ) Λ⁻¹, ∃ C : ℝ,
    ∀ (P : Measure (CoefficientField d Λ)) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsGreenFunctionData P G DxG DyG →
      ∀ a, ∀ t : ℝ, 0 < t → ∀ x y : Vec d,
        t * |deriv (fun τ => firstMomentHeatKernel (homogenizedMatrix P) (G a) τ x y) t| +
            t * hessianNorm (fun x' => firstMomentHeatKernel (homogenizedMatrix P) (G a) t x' y) x +
            Real.sqrt t * euclideanNorm
              (gradient (fun x' => firstMomentHeatKernel (homogenizedMatrix P) (G a) t x' y) x) +
            |firstMomentHeatKernel (homogenizedMatrix P) (G a) t x y| ≤
          C * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t))

/-! ## Lemma 9.15 -/

/-- **Lemma 9.15**, AKM.txt 23271–23288:

"Lemma 9.15 For every σ ∈ (0, 2) and α ∈ (0, Λ⁻¹), there exists C(σ, α, d, Λ) < ∞ such that, for
every x, y ∈ Rd and t ∈ [1, ∞), |K(t, x, y) − Q(t, x, y)|
⩽ Oσ(Ct^{−1/2−d/2} exp(−α|x − y|²/(4t))) if d > 2,
Oσ(C log^{1/2}(1 + t)t^{−1/2−d/2} exp(−α|x − y|²/(4t))) if d = 2. (9.71)"

(The printed "For++" is read as "For".)

`(a, x) ↦ φ_{e_k}(a, x)` is measurable for every `k`. FILL: omitted measurability hypothesis
(lc-coord2 2026-12-09T18:09Z, as for Lemmas 9.17, 9.18 and (9.73)); used for the measurability in `a`,
at fixed points, of `|K − Q|` in the conclusion (9.71): by the proof (AKM.txt 23293-23312),
`K − Q = ∑_k (φ_{e_k}(x) − (φ_{e_k} ∗ Φ(t, ·))(y)) ∂_{x_k}Q`, which contains `φ_{e_k}(x)` and the
convolution `(φ_{e_k} ∗ Φ(t, ·))(y)`, an integral in `z` of `φ_{e_k}(z)`. A plain hypothesis:
`Corrector` is frozen and `IsGreenFunctionData` does not contain `φ`.

`φ_{e_k}` is the continuous version (scalar case, De Giorgi–Nash; Remark 3.19); the statement
evaluates it at points (formalization mismatch L915-cont, ruling lc-coord2 10 Dec 00:23Z) -/
def lemma_9_15_statement : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → ∀ σ ∈ Ioo (0 : ℝ) 2, ∀ α ∈ Ioo (0 : ℝ) Λ⁻¹, ∃ C : ℝ,
    ∀ (P : Measure (CoefficientField d Λ)) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (φ : (k : Fin d) → Corrector P (unitVector k)),
      IsGreenFunctionData P G DxG DyG →
      (∀ k : Fin d, Measurable
        (fun p : CoefficientField d Λ × Vec d => (φ k).potential p.1 p.2)) →
      (∀ k : Fin d, ∀ᵐ a ∂P, Continuous ((φ k).potential a)) →
      ∀ x y : Vec d, ∀ t : ℝ, 1 ≤ t →
        AEOsBound P (fun a =>
            |twoScaleFirstMoment (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) t x y -
              firstMomentHeatKernel (homogenizedMatrix P) (G a) t x y|) σ
          (C * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * t)))

/-! ## Definition 9.16 and the induction step (9.73) -/

/-- **The statement `S(T, C, σ, α)`**, Definition 9.16, AKM.txt 23319–23335:

"Definition 9.16 Given T ∈ [1, ∞], C ∈ [1, ∞), σ ∈ (0, 2) and α ∈ (0, Λ⁻¹), we let S(T, C, σ, α)
denote the statement that, for every t ∈ [1, T] and x, y ∈ Rd,
|(P − K)(t, x, y)| ⩽ Oσ(Ct^{−1/2−d/2} exp(−α|x − y|²/(4t))) if d > 2,
Oσ(C log^{1/2}(1 + t)t^{−1/2−d/2} exp(−α|x − y|²/(4t))) if d = 2. (9.72)"

`T ∈ [1, ∞]` is an extended nonnegative real (`T = ∞` allowed); the book's calligraphic `C` is
`Cs`. -/
def greenExpansionBound (P : Measure (CoefficientField d Λ))
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (φ : (k : Fin d) → Corrector P (unitVector k)) (T : ℝ≥0∞) (Cs σ α : ℝ) : Prop :=
  ∀ t : ℝ, 1 ≤ t → ENNReal.ofReal t ≤ T → ∀ x y : Vec d,
    AEOsBound P (fun a =>
        |G a t x y - twoScaleFirstMoment (homogenizedMatrix P) (G a) (fun k => (φ k).potential a)
          t x y|) σ
      (Cs * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
        Real.exp (-α * euclideanSq (x - y) / (4 * t)))

/-- **The induction step (9.73)**, AKM.txt 23337–23340 (unnumbered statement, proved at (9.104), AKM.txt 24193–24196):

"The main induction step in the argument is to show that, for every σ ∈ (0, 2) and
α ∈ (0, Λ⁻¹), there exists C̄(σ, α, d, Λ) < ∞ such that, for every T, C ⩾ C̄,
S(T, C, σ, α) =⇒ S(2T, C, σ, α). (9.73)"

`T` is real here (for `T = ∞` the implication is trivial).

`(a, x) ↦ φ_{e_k}(a, x)` is measurable for every `k`. FILL: omitted measurability hypothesis
(lc-coord 9 Dec 02:15Z and 04:30Z, as for Sections 9.1 and 9.2); used for the measurability in `a`,
at fixed points, of `|P − K|` in the conclusion `S(2T, C, σ, α)` (AKM.txt 23340-23374, proved at
24193-24196), `K` (9.59) containing `φ_{e_k}(x)`. A plain hypothesis: `Corrector` is frozen and
`IsGreenFunctionData` does not contain `φ`.

`φ_{e_k}` is the continuous version (scalar case, De Giorgi–Nash; Remark 3.19); the statement
evaluates it at points (formalization mismatch L915-cont, ruling lc-coord2 10 Dec 00:23Z) -/
def induction_9_73_statement : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → ∀ σ ∈ Ioo (0 : ℝ) 2, ∀ α ∈ Ioo (0 : ℝ) Λ⁻¹, ∃ C₀ : ℝ,
    ∀ (P : Measure (CoefficientField d Λ)) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (φ : (k : Fin d) → Corrector P (unitVector k)),
      IsGreenFunctionData P G DxG DyG →
      (∀ k : Fin d, Measurable
        (fun p : CoefficientField d Λ × Vec d => (φ k).potential p.1 p.2)) →
      (∀ k : Fin d, ∀ᵐ a ∂P, Continuous ((φ k).potential a)) →
      ∀ T Cs : ℝ, C₀ ≤ T → C₀ ≤ Cs →
        greenExpansionBound P G φ (ENNReal.ofReal T) Cs σ α →
          greenExpansionBound P G φ (ENNReal.ofReal (2 * T)) Cs σ α

/-! ## Lemmas 9.17 and 9.18 -/

/-- **Lemma 9.17**, AKM.txt 23375–23394:

"Lemma 9.17 Fix σ ∈ (0, 2), α ∈ (0, Λ⁻¹) and C, T ∈ [1, ∞) such that S(T, C, σ, α) is valid. There
exists M(σ, α, d, Λ) < ∞ such that, for every x, y ∈ Rd, t ∈ (1, T] and s ∈ [Mt, ∞), we have
|∫_{Rd} (P − Q)(t, z, y)P̄(s, x − z) dz|
⩽ Oσ((1/4)C(t + s)^{−1/2−d/2} exp(−α|x − y|²/(4(t + s)))) if d > 2,
Oσ((1/4)C log^{1/2}(1 + t)(t + s)^{−1/2−d/2} exp(−α|x − y|²/(4(t + s)))) if d = 2."

`M` depends only on `(σ, α, d, Λ)`, so it is chosen before the law, `C` and `T`.

`(a, x) ↦ φ_{e_k}(a, x)` is measurable for every `k`. FILL: omitted measurability hypothesis
(lc-coord 9 Dec 04:51Z, fallback (a), as for Lemma 9.18 and (9.73)); used by Lemma A.4 in the proof
(AKM.txt 23466-23468, "By Lemmas 9.15 and A.4 and the assumption that S(T, C, σ, α) is valid"),
whose integrand in `z` is `|(P − K)(t, z, y)| + |(Q − K)(t, z, y)|`, `K` (9.59) containing `φ_{e_k}(z)`.
A measurable version of the potential (route (c)) does not suffice: `S(T, C, σ, α)` and Lemma 9.15
bound random variables built from the given potential at each fixed `z`, and moving these bounds to
another version needs the joint measurability of the given potential itself (card c51 report).
A plain hypothesis: `Corrector` is frozen and `IsGreenFunctionData` does not contain `φ`.

`φ_{e_k}` is the continuous version (scalar case, De Giorgi–Nash; Remark 3.19); the statement
evaluates it at points (formalization mismatch L915-cont, ruling lc-coord2 10 Dec 00:23Z) -/
def lemma_9_17_statement : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → ∀ σ ∈ Ioo (0 : ℝ) 2, ∀ α ∈ Ioo (0 : ℝ) Λ⁻¹, ∃ M : ℝ,
    ∀ (P : Measure (CoefficientField d Λ)) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (φ : (k : Fin d) → Corrector P (unitVector k)),
      IsGreenFunctionData P G DxG DyG →
      (∀ k : Fin d, Measurable
        (fun p : CoefficientField d Λ × Vec d => (φ k).potential p.1 p.2)) →
      (∀ k : Fin d, ∀ᵐ a ∂P, Continuous ((φ k).potential a)) →
      ∀ Cs T : ℝ, 1 ≤ Cs → 1 ≤ T → greenExpansionBound P G φ (ENNReal.ofReal T) Cs σ α →
        ∀ x y : Vec d, ∀ t ∈ Ioc (1 : ℝ) T, ∀ s : ℝ, M * t ≤ s →
          AEOsBound P (fun a => |∫ z, (G a t z y -
                firstMomentHeatKernel (homogenizedMatrix P) (G a) t z y) *
              homogenizedHeatKernel (homogenizedMatrix P) s (x - z)|) σ
            ((1 / 4 : ℝ) * Cs * dimLog d (1 + t) * (t + s) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
              Real.exp (-α * euclideanSq (x - y) / (4 * (t + s))))

/-- **Lemma 9.18**, AKM.txt 23508–23519:

"Lemma 9.18 Fix σ ∈ (0, 2), α ∈ (0, Λ⁻¹) and C, T ∈ [1, ∞) such that S(T, C, σ, α) is valid. There
exist δ(σ, d, Λ) > 0 and C(σ, α, d, Λ) < ∞ such that, for every x, y ∈ Rd, t ∈ (1, T] and
s ∈ [t, ∞), we have
∫_{Rd} |(P − K)(t, z, y)| |P(s, x, z) − P̄(s, x − z)| dz
⩽ Oσ(CC (s/t)^{1/2} s^{−δ}(t + s)^{−1/2−d/2} exp(−α|x − y|²/(4(t + s)))). (9.77)"

`δ` depends on `(σ, d, Λ)` and is chosen before `α`; `C` on `(σ, α, d, Λ)`; both before the law,
`C` (here `Cs`) and `T`. The second absolute value, lost in AKM.txt, is the one of the proof
(AKM.txt 23522–23632).

`(a, x) ↦ φ_{e_k}(a, x)` is measurable for every `k`. FILL: omitted measurability hypothesis
(lc-coord 9 Dec 02:15Z and 04:30Z, as for Sections 9.1 and 9.2); used by Lemma A.4 in the proof
(AKM.txt 23531, 23568, 23610) and for the measurability in `a` of the random variable of the
conclusion, through `K` (9.59), which contains `φ_{e_k}(z)`. A plain hypothesis: `Corrector` is
frozen and `IsGreenFunctionData` does not contain `φ`.

`φ_{e_k}` is the continuous version (scalar case, De Giorgi–Nash; Remark 3.19); the statement
evaluates it at points (formalization mismatch L915-cont, ruling lc-coord2 10 Dec 00:23Z) -/
def lemma_9_18_statement : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → ∀ σ ∈ Ioo (0 : ℝ) 2, ∃ δ : ℝ, 0 < δ ∧
    ∀ α ∈ Ioo (0 : ℝ) Λ⁻¹, ∃ C : ℝ,
    ∀ (P : Measure (CoefficientField d Λ)) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (φ : (k : Fin d) → Corrector P (unitVector k)),
      IsGreenFunctionData P G DxG DyG →
      (∀ k : Fin d, Measurable
        (fun p : CoefficientField d Λ × Vec d => (φ k).potential p.1 p.2)) →
      (∀ k : Fin d, ∀ᵐ a ∂P, Continuous ((φ k).potential a)) →
      ∀ Cs T : ℝ, 1 ≤ Cs → 1 ≤ T → greenExpansionBound P G φ (ENNReal.ofReal T) Cs σ α →
        ∀ x y : Vec d, ∀ t ∈ Ioc (1 : ℝ) T, ∀ s : ℝ, t ≤ s →
          AEOsBound P (fun a => ∫ z,
              |G a t z y - twoScaleFirstMoment (homogenizedMatrix P) (G a)
                  (fun k => (φ k).potential a) t z y| *
                |G a s x z - homogenizedHeatKernel (homogenizedMatrix P) s (x - z)|) σ
            (C * Cs * (s / t) ^ (1 / 2 : ℝ) * s ^ (-δ) * (t + s) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
              Real.exp (-α * euclideanSq (x - y) / (4 * (t + s))))

/-! ## Lemma 9.19 -/

/-- **Lemma 9.19**, AKM.txt 23644–23665:

"Lemma 9.19 Fix σ ∈ (0, 2) and α ∈ (0, Λ⁻¹). There exists C(σ, α, d, Λ) < ∞ such that, for every
x, y ∈ Rd, t ∈ [1, ∞) and s ∈ [t, ∞),
|∫_t^{t+s} ∫_{Rd} (∂t − ∇z · a∇z)K(t′, z, y)P(t + s − t′, x, z) dz dt′|
⩽ Oσ(Ct^{−1/2}(t + s)^{−d/2} exp(−α|x − y|²/(4(t + s)))) if d > 2,
Oσ(C log^{1/2}(1 + t + s) t^{−1/2}(t + s)^{−d/2} exp(−α|x − y|²/(4(t + s)))) if d = 2. (9.82)"

`∇z · a∇z K` is a distribution (the correctors are only `H¹_loc`), so the space integral is read in
weak form, as the book uses it in (9.84):
`∫ (∂t − ∇z · a∇z)K(t′, z, y) P(t + s − t′, x, z) dz
  = ∫ (∂t′K(t′, z, y) P(t + s − t′, x, z) + a(z)∇zK(t′, z, y) · ∇zP(t + s − t′, x, z)) dz`,
with `∇zK` the gradient `twoScaleFirstMomentGrad` (weak gradients of the correctors) and
`∇zP(t + s − t′, x, z) = DyG a (t + s − t′) x z`.

`(a, x) ↦ φ_{e_k}(a, x)` is measurable for every `k`. FILL: omitted measurability hypothesis
(lc-coord 9 Dec 04:51Z, as for Lemmas 9.17, 9.18 and (9.73)); used by Lemma A.4 in the proof
(AKM.txt 23959, (9.98), and 24036), applied to integrands in `z` containing
`g(t′, z, y) = ∑ a_ij(z)(φ_{e_k}(z) − (φ_{e_k} ∗ Φ(t′, ·))(y))` (9.89), and for the measurability in
`a` of the random variable of the conclusion, whose integrand contains `φ_{e_k}(z)` through `K`.
A plain hypothesis: `Corrector` is frozen and `IsGreenFunctionData` does not contain `φ`. -/
def lemma_9_19_statement : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → ∀ σ ∈ Ioo (0 : ℝ) 2, ∀ α ∈ Ioo (0 : ℝ) Λ⁻¹, ∃ C : ℝ,
    ∀ (P : Measure (CoefficientField d Λ)) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (φ : (k : Fin d) → Corrector P (unitVector k)),
      IsGreenFunctionData P G DxG DyG →
      (∀ k : Fin d, Measurable
        (fun p : CoefficientField d Λ × Vec d => (φ k).potential p.1 p.2)) →
      ∀ x y : Vec d, ∀ t : ℝ, 1 ≤ t → ∀ s : ℝ, t ≤ s →
        AEOsBound P (fun a => |∫ t' in t..(t + s), ∫ z,
            (deriv (fun τ => twoScaleFirstMoment (homogenizedMatrix P) (G a)
                (fun k => (φ k).potential a) τ z y) t' * G a (t + s - t') x z +
              dot ((a z).mulVec (twoScaleFirstMomentGrad (homogenizedMatrix P) (G a)
                  (fun k => (φ k).potential a) (fun k => (φ k).grad a) t' z y))
                (DyG a (t + s - t') x z))|) σ
          (C * dimLog d (1 + t + s) * t ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * (t + s))))

end QSH
