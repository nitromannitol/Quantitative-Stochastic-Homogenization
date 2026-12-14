import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricPolynomials
import QuantitativeStochasticHomogenization.AppA.OsNotation
import QuantitativeStochasticHomogenization.Ch01.Sec03.Proposition17

/-!
# Section 8.4: statements of Theorem 8.12 (parabolic higher regularity and Liouville theorems)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 8, Section 8.4, AKM.txt 19766–19814, Theorem 8.12: the parabolic analogue of Theorem 3.8
("The following theorem is a parabolic analogue of Theorem 3.8.", AKM.txt 19783).

Space-time points are `(x, t)`, space first, and `Q_r = B_r × (-r², 0]` is `parabolicCylinder d r`,
as in Sections 8.1 and 8.3. Norms are the volume-normalized `L²` norms `scalarRms`.

The caloric polynomials `Ā_k(Q_∞)` of (8.31) are `caloricPolys` (`Ch08/Sec03/CaloricPolynomials.lean`).
Defined here:

* `IsCaloricCylinder a R u`: `u ∈ A(Q_R)`, that is `u` agrees almost everywhere on `Q_R` with a weak
  solution `w ∈ H¹_par(Q_R)` of `∂ₜw - ∇·(a∇w) = 0` in `Q_R` (`IsParabolicSolution` with `F = 0`);
* `caloricGrowthSpace a k`: `A_k(Q_∞)` of Section 8.4, the functions in `A(Q_R)` for every `R` with
  `r^{-(k+1)} ‖u‖_{L̲²(Q_r)} → 0`;
* `infiniteParabolicCylinder d`: `Q_∞ = ℝ^d × (-∞, 0]`.

The statements:

* `parabolicStatementI`, `parabolicStatementII`, `parabolicStatementIII`: `(i)_k`, `(ii)_k`, `(iii)_k`
  for one `k`, with an exponent and a random scale depending on `k` (the form of the library's
  `theorem_3_8`, `StatementI`–`StatementIII`);
* `theorem_8_12_statement`: the printed form, one exponent `δ(s, d, Λ)` and one scale `X_s` for every
  `k`, with constants `C(k, s, d, Λ)` (erratum qa-145: the constants of the printed proof depend on
  `s`);
* `caloricPolys_finrank_statement` and `caloricGrowthSpace_dimension_statement`: (8.39).

Differences with the print are listed in the docstrings.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The spaces `A(Q_R)` and `A_k(Q_∞)` -/

section CaloricSpaces

variable {Λ : ℝ}

/-- `Q_∞ = ℝ^d × (-∞, 0]`. -/
def infiniteParabolicCylinder (d : ℕ) : Set (Vec d × ℝ) :=
  univ ×ˢ Iic 0

/-- **`u ∈ A(Q_R)`**, AKM.txt 19768–19773: "Define, for every r ∈ (0, ∞],
A(Q_r) := { w ∈ H¹_par(Q_r) : ∂_t w − ∇ · (a∇w) = 0 in Q_r }".

Here, for `R ∈ (0, ∞)`: `u` agrees almost everywhere on `Q_R` with a weak solution
`w ∈ H¹_par(Q_R)` of `∂ₜw - ∇·(a∇w) = 0` in `Q_R` (Section 8.1 convention, `F = 0`). -/
def IsCaloricCylinder (a : CoefficientField d Λ) (R : ℝ) (u : Vec d × ℝ → ℝ) : Prop :=
  ∃ w : PDE.ParH1Function (ball (0 : Vec d) R) (Ioc (-R ^ 2) 0),
    IsParabolicSolution a (ball 0 R) (Ioc (-R ^ 2) 0) w (fun _ => 0) ∧
    ∀ᵐ z ∂(volume.restrict (parabolicCylinder d R)), w.toFun z = u z

/-- **The space `A_k(Q_∞)`** of Section 8.4, AKM.txt 19775–19780: "and, for every k ∈ N,
A_k(Q_∞) := { w ∈ A(Q_∞) : lim sup_{r→∞} r^{−(k+1)} ‖w‖_{L̲²(Q_r)} = 0 }".

Here: `u ∈ H¹_par,loc(Q_∞)` solves `∂ₜu - ∇·(a∇u) = 0` in `Q_∞` (that is, `u ∈ A(Q_R)` for every
`R > 0`) and `r^{-(k+1)} ‖u‖_{L̲²(Q_r)} → 0` (the `lim sup` of a nonnegative quantity is `0`).

Print slip (AKM 19771-19780): Section 8.4 defines `A(Q_r)` with `w ∈ H¹_par(Q_r)` for every
`r ∈ (0, ∞]`. For `r = ∞` that would require `w ∈ L²(Q_∞)`. A caloric `w` on `Q_∞` has
`t ↦ ‖w(t, ·)‖_{L²}` nonincreasing, so `w ∈ L²(Q_∞)` forces `w = 0`, and `A_k(Q_∞) = {0}`
contradicts (8.39). The intended space is `H¹_par,loc(Q_∞)`, as in the definition of Section 8.3
(19632-19640), which is the one used here. -/
def caloricGrowthSpace (a : CoefficientField d Λ) (k : ℕ) : Set (Vec d × ℝ → ℝ) :=
  {u | (∀ R : ℝ, 0 < R → IsCaloricCylinder a R u) ∧
    Tendsto (fun r : ℝ => (r ^ (k + 1))⁻¹ * scalarRms volume (parabolicCylinder d r) u) atTop
      (𝓝 0)}

end CaloricSpaces

/-! ## Theorem 8.12 -/

section Statements

/-- **Theorem 8.12 `(i)_k`**, (8.37), for one `k`, above a random scale. AKM.txt 19785–19796:
"Theorem 8.12 (Parabolic higher regularity theory) Fix s ∈ (0, d). There exist an exponent
δ(s, d, Λ) ∈ (0, ½] and a random variable X_s satisfying the estimate X_s ⩽ O_s(C(s, d, Λ)) (8.36)
such that the following statements hold, for every k ∈ N: (i)_k There exists C(k, d, Λ) < ∞ such
that, for every u ∈ A_k(Q_∞), there exists p ∈ Ā_k(Q_∞) such that, for every R ⩾ X_s,
‖u − p‖_{L̲²(Q_R)} ⩽ C R^{−δ} ‖p‖_{L̲²(Q_R)}. (8.37)"

For `d ≥ 2`, `Λ > 1`, `s ∈ (0, d)`: there are `δ ∈ (0, ½]`, `C` and `C_X` such that for every law `P`
satisfying the standing assumptions there is a random scale `X ≥ 1` with `X ≤ O_s(C_X)` such that,
almost surely, every `u ∈ A_k(Q_∞)` has a `p ∈ Ā_k(Q_∞)` (the `ā`-caloric polynomials,
`ā = homogenizedMatrix P`) with `‖u - p‖_{L̲²(Q_R)} ≤ C R^{-δ} ‖p‖_{L̲²(Q_R)}` for every `R ≥ X`.

Differences with the print: `δ`, `C` and `X` depend on `k` (the print: one `δ(s, d, Λ)` and one
`X_s` for every `k`, the printed form being `theorem_8_12_statement`); `Λ > 1` and `X` real valued,
as the library's `theorem_3_8`; the constant `C` depends on `s` (erratum qa-145, as in
`theorem_8_12_statement`). -/
def parabolicStatementI (d : ℕ) (Λ s : ℝ) (k : ℕ) : Prop :=
  2 ≤ d → 1 < Λ → 0 < s → s < d →
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ C CX : ℝ, 0 ≤ C ∧ 0 < CX ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
      ∀ u ∈ caloricGrowthSpace a k, ∃ p ∈ caloricPolys (homogenizedMatrix P) k,
        ∀ R : ℝ, X a ≤ R → scalarRms volume (parabolicCylinder d R) (fun z => u z - p z) ≤
          C * R ^ (-δ) * scalarRms volume (parabolicCylinder d R) p

/-- **Theorem 8.12 `(ii)_k`** for one `k`, above a random scale. AKM.txt 19798–19799: "(ii)_k For
every p ∈ Ā_k(Q_∞), there exists u ∈ A_k(Q_∞) satisfying (8.37) for every R ⩾ X_s."

Almost surely, every `p ∈ Ā_k(Q_∞)` has a `u ∈ A_k(Q_∞)` satisfying (8.37) for every `R ≥ X`.
Differences with the print as in `parabolicStatementI`. -/
def parabolicStatementII (d : ℕ) (Λ s : ℝ) (k : ℕ) : Prop :=
  2 ≤ d → 1 < Λ → 0 < s → s < d →
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ C CX : ℝ, 0 ≤ C ∧ 0 < CX ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
      ∀ p ∈ caloricPolys (homogenizedMatrix P) k, ∃ u ∈ caloricGrowthSpace a k,
        ∀ R : ℝ, X a ≤ R → scalarRms volume (parabolicCylinder d R) (fun z => u z - p z) ≤
          C * R ^ (-δ) * scalarRms volume (parabolicCylinder d R) p

/-- **Theorem 8.12 `(iii)_k`**, (8.38), for one `k`, above a random scale. AKM.txt 19800–19805:
"(iii)_k There exists C(k, d, Λ) < ∞ such that, for every R ⩾ X_s and u ∈ A(Q_R), there exists
φ ∈ A_k(Q_∞) such that, for every r ∈ [X_s, R], we have the estimate
‖u − φ‖_{L̲²(Q_r)} ⩽ C (r/R)^{k+1} ‖u‖_{L̲²(Q_R)}. (8.38)"

Almost surely, for every `R ≥ X` and `u ∈ A(Q_R)` there is `φ ∈ A_k(Q_∞)` with
`‖u - φ‖_{L̲²(Q_r)} ≤ C (r/R)^{k+1} ‖u‖_{L̲²(Q_R)}` for every `r ∈ [X, R]`. Differences with the
print as in `parabolicStatementI` (no exponent `δ` here). -/
def parabolicStatementIII (d : ℕ) (Λ s : ℝ) (k : ℕ) : Prop :=
  2 ≤ d → 1 < Λ → 0 < s → s < d →
  ∃ C CX : ℝ, 0 ≤ C ∧ 0 < CX ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
      ∀ R : ℝ, X a ≤ R → ∀ u, IsCaloricCylinder a R u → ∃ φ ∈ caloricGrowthSpace a k,
        ∀ r : ℝ, X a ≤ r → r ≤ R →
          scalarRms volume (parabolicCylinder d r) (fun z => u z - φ z) ≤
            C * (r / R) ^ (k + 1) * scalarRms volume (parabolicCylinder d R) u

/-- **Theorem 8.12, (i)–(iii) as printed** (AKM.txt 19785–19805; the sentences are quoted in
`parabolicStatementI`–`III`): for `d ≥ 2`, `Λ > 1` and `s ∈ (0, d)` there are one exponent
`δ(s, d, Λ) ∈ (0, ½]`, constants `C(k, s, d, Λ)` for every `k` and `C_X`, such that for every law `P`
satisfying the standing assumptions there is one random scale `X_s ≥ 1`, `X_s ≤ O_s(C_X)`, for
which, almost surely, `(i)_k`, `(ii)_k` and `(iii)_k` hold for every `k`.

Erratum qa-145 (the constants depend on `s`): the print has `C(k, d, Λ)` in `(i)_k` and `(iii)_k`.
The printed proof of Theorem 8.12 is that of Theorem 3.8, AKM.txt 19812–19814: "The proof of
Theorem 8.12 is almost the same as that of Theorem 3.8. With Lemma 8.11 in hand, we just needs to
replace balls by parabolic cylinders in the argument." That proof fixes `r₀ := H ∨ X_s` (3.43) and
enlarges the constants by the prefactor `H^{d/2}`, with `H` depending on `s, k, d, Λ`
(AKM.txt 5974–5984: "if X_s ⩽ H, we may simply enlarge the constant in each statement by the
prefactor H^{d/2} to obtain the result. ... in the end it can be chosen to depend only on
s, k, d, Λ"). The constants come from the same place here, so they depend on `s`, and `C` is
chosen after `s`.

Other differences with the print: `Λ > 1`; `X_s` real valued. For one `k` this implies
`parabolicStatementI`–`III` (take the same `δ`, `C k` and `X_s`). The one-scale form is proved
for Theorem 3.8 (`theorem_3_8_uniform`) and for Theorem 8.12 (`theorem_8_12`, module
`Ch08/Sec04/Theorem812UniformScale.lean`). -/
def theorem_8_12_statement (d : ℕ) (Λ s : ℝ) : Prop :=
  2 ≤ d → 1 < Λ → 0 < s → s < d →
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ (C : ℕ → ℝ) (CX : ℝ), (∀ k, 0 ≤ C k) ∧ 0 < CX ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P, ∀ k : ℕ,
      (∀ u ∈ caloricGrowthSpace a k, ∃ p ∈ caloricPolys (homogenizedMatrix P) k,
        ∀ R : ℝ, X a ≤ R → scalarRms volume (parabolicCylinder d R) (fun z => u z - p z) ≤
          C k * R ^ (-δ) * scalarRms volume (parabolicCylinder d R) p) ∧
      (∀ p ∈ caloricPolys (homogenizedMatrix P) k, ∃ u ∈ caloricGrowthSpace a k,
        ∀ R : ℝ, X a ≤ R → scalarRms volume (parabolicCylinder d R) (fun z => u z - p z) ≤
          C k * R ^ (-δ) * scalarRms volume (parabolicCylinder d R) p) ∧
      (∀ R : ℝ, X a ≤ R → ∀ u, IsCaloricCylinder a R u → ∃ φ ∈ caloricGrowthSpace a k,
        ∀ r : ℝ, X a ≤ r → r ≤ R →
          scalarRms volume (parabolicCylinder d r) (fun z => u z - φ z) ≤
            C k * (r / R) ^ (k + 1) * scalarRms volume (parabolicCylinder d R) u)

/-- **(8.39), the deterministic half**, AKM.txt 19806–19809: "In particular, P-almost surely, we
have for every k ∈ N that dim(A_k(Q_∞)) = dim(Ā_k(Q_∞)) = (d+k choose d). (8.39)"

`dim Ā_k(Q_∞) = (d + k choose d)`, for every matrix `A`. (`P ↦ P(·, 0)` is a bijection from the
`A`-caloric polynomials of parabolic degree at most `k` onto the spatial polynomials of degree at
most `k`, with inverse `q ↦ ∑ₘ tᵐ (∑ Aᵢⱼ∂ᵢⱼ)ᵐ q / m!`.) -/
def caloricPolys_finrank_statement (d k : ℕ) : Prop :=
  ∀ A : Mat d, Module.finrank ℝ (Submodule.span ℝ (caloricPolys A k)) = (d + k).choose d

/-- **(8.39), the random half**, AKM.txt 19806–19809 (quoted in `caloricPolys_finrank_statement`):
almost surely, for every `k`, `A_k(Q_∞)` has dimension `(d + k choose d)`, functions being
identified when they agree almost everywhere on `Q_∞`: there are `(d + k choose d)` elements of
`A_k(Q_∞)` which are linearly independent modulo almost-everywhere equality on `Q_∞`, and every
element of `A_k(Q_∞)` agrees almost everywhere on `Q_∞` with one of their linear combinations.

Differences with the print: `Λ > 1`, `d ≥ 2`; dimension modulo almost-everywhere equality (the
print: of a space of functions in `H¹_par,loc(Q_∞)`, which are classes). -/
def caloricGrowthSpace_dimension_statement (d : ℕ) (Λ : ℝ) : Prop :=
  2 ≤ d → 1 < Λ →
  ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ᵐ a ∂P, ∀ k : ℕ,
    ∃ b : Fin ((d + k).choose d) → Vec d × ℝ → ℝ, (∀ i, b i ∈ caloricGrowthSpace a k) ∧
      (∀ c : Fin ((d + k).choose d) → ℝ,
        (∀ᵐ z ∂(volume.restrict (infiniteParabolicCylinder d)), ∑ i, c i * b i z = 0) →
          c = 0) ∧
      ∀ u ∈ caloricGrowthSpace a k, ∃ c : Fin ((d + k).choose d) → ℝ,
        ∀ᵐ z ∂(volume.restrict (infiniteParabolicCylinder d)), u z = ∑ i, c i * b i z

end Statements

end QSH
