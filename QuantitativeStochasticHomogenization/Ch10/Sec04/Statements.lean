import QuantitativeStochasticHomogenization.Ch10.Sec03.HatNegativeEstimate
import QuantitativeStochasticHomogenization.Ch10.Sec03.Lemma1017
import QuantitativeStochasticHomogenization.Ch10.Sec02.CoarseBridge
import QuantitativeStochasticHomogenization.Ch02.Sec03.LipschitzTheorem218

/-!
# Section 10.4: the statements of Proposition 10.19 and Theorem 10.20

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 10, Section 10.4.

* `effectiveMeanVec P X X* = Ā⁻¹X* - X`: the constant `S(X, X*)` of Section 10.4, the limit of the
  averages `⨍_{□_m} S(·, □_m, X, X*) = A*(□_m)⁻¹X* - X` of Lemma 10.10
  (`lemma_10_10_average_fst_general`, `lemma_10_10_average_snd_general`).
* `proposition_10_19_statement`: (10.62), the weak convergence of `S(·, □_m, X, X*)` to `S(X, X*)`
  and of `AS(·, □_m, X, X*)` to `ĀS(X, X*)` in `Ĥ̲⁻¹(□_m)`, the analogue of Theorem 2.17
  (`theorem_2_17`).
* `theorem_10_20_statement`: (10.71)-(10.73), the quantitative homogenization of the Dirichlet
  problem for a nonsymmetric field, the analogue of Theorem 2.18
  (`theorem_2_18_of_isLipschitzDomain`).

## Conventions and differences from the printed text

* The printed notation is `S(X, X*) := X - Ā⁻¹X*`. The averages of Lemma 10.10 are
  `⨍ S = A*(U)⁻¹X* - X` and `⨍ AS = X* - A(U)X`, whose limits are `Ā⁻¹X* - X` and
  `X* - ĀX = Ā(Ā⁻¹X* - X)`; this is also the sign of (2.66) (`ā⁻¹q - p`, `q - āp`) and the sign
  that gives `∇u_{e,n} ≈ e` in (10.66) from (10.63)-(10.65). The constant is therefore
  `Ā⁻¹X* - X` (`effectiveMeanVec`).
* (10.62) is printed with squared norms; the statement has the norms of (2.66), not squared: the
  proof of Theorem 2.17 bounds the norms themselves, (10.66) uses them unsquared, and the
  `Ĥ̲⁻¹(□_m)` norm of a bounded field is of order `3^m`.
* The field `AS(·, □_m, X, X*)` is `A(x)(S₁(x), S₂(x))` with `A(x)` the block matrix (10.19) of
  `a(x)`, the coarse-graining library's `blockMatrixField` (`blockVecDot_blockMatrixField`); the
  `Ĥ̲⁻¹` norm of an `ℝ^{2d}`-valued field is the sum of the norms of its two blocks
  (`hatNegativeBlockNorm`).
* As in `theorem_2_17` and `theorem_2_18`, `d ≥ 2`, one random variable serves for every
  `X, X* ∈ B₁` and every maximizer, and the domain of Theorem 10.20 is a Lipschitz domain
  `U ⊆ □_0` (the book: `U ⊆ B₁`) on which `β` may depend.
* The matrix `ā` of Theorem 10.20 is the matrix of Lemma 10.17 (`lemma_10_17_statement`): every
  matrix represented by `½ X·ĀX` in the sense of Definition 10.2; it exists by `lemma_10_17_holds`
  and is unique. The estimate (10.73) has the three terms of the print, with the `Ĥ̲⁻¹(U)` norms
  of (2.72).
-/

open MeasureTheory

noncomputable section

namespace QSH

open _root_.Homogenization (BlockVec blockVecDot blockMatVecMul)
open _root_.Homogenization.Book.Ch02 (blockMatInv blockMatrixField)

variable {d : ℕ} {Λ : ℝ}

/-- **The constant `S(X, X*)` of Section 10.4**: `Ā⁻¹X* - X`, the limit of the averages
`⨍_{□_m} S(·, □_m, X, X*) = A*(□_m)⁻¹X* - X` of Lemma 10.10. The book prints `X - Ā⁻¹X*`; the sign
here is the one of the averages of Lemma 10.10 and of (2.66). -/
def effectiveMeanVec (P : Measure (GeneralCoefficientField d Λ)) (X Xs : BlockVec d) :
    BlockVec d :=
  blockMatVecMul (blockMatInv (effectiveBlockMatrix P)) Xs - X

/-- **Proposition 10.19**, (10.62), the analogue of Theorem 2.17: for `d ≥ 2` there is
`α(d, Λ) ∈ (0, 1/d]` such that for every `s ∈ (0, d)` there is `C(s, d, Λ) < ∞` with, for every law
satisfying (0.10)-(0.11) and every `m ∈ ℕ`, a random variable `Y ≤ O₁(C 3^{m - ms})` such that for
every coefficient field `a`, every `X, X* ∈ B₁` and every maximizer `S = S(·, □_m, X, X*)` of
`J(□_m, X, X*)`,
`‖S - S(X, X*)‖_{Ĥ̲⁻¹(□_m)} + ‖AS - Ā S(X, X*)‖_{Ĥ̲⁻¹(□_m)} ≤ C 3^{m - mα(d-s)} + Y`,
with `S(X, X*) = Ā⁻¹X* - X` (`effectiveMeanVec`) and `AS = A(x)S(x)` for the block matrix `A(x)`
of (10.19). -/
def proposition_10_19_statement (d : ℕ) (Λ : ℝ) : Prop :=
  2 ≤ d →
  ∃ α : ℝ, 0 < α ∧ α ≤ 1 / d ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (GeneralCoefficientField d Λ), GeneralLawHypotheses P → ∀ m : ℕ,
      ∃ Y : GeneralCoefficientField d Λ → ℝ, OsBound P Y 1 (C * (3 : ℝ) ^ ((m : ℝ) - m * s)) ∧
        ∀ a : GeneralCoefficientField d Λ, ∀ X ∈ blockUnitBall d, ∀ Xs ∈ blockUnitBall d,
        ∀ S₁ S₂ : Vec d → Vec d,
          a.IsResponseMaximizer (triadicCube d m) X.1 X.2 Xs.1 Xs.2 S₁ S₂ →
          hatNegativeBlockNorm (triadicCube d m) S₁ S₂ (effectiveMeanVec P X Xs) +
              hatNegativeBlockNorm (triadicCube d m)
                (fun x => (blockMatVecMul
                  (blockMatrixField (a.toCGCoeffOn (triadicCubeDomain d m)) x) (S₁ x, S₂ x)).1)
                (fun x => (blockMatVecMul
                  (blockMatrixField (a.toCGCoeffOn (triadicCubeDomain d m)) x) (S₁ x, S₂ x)).2)
                (blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs)) ≤
            ENNReal.ofReal (C * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) + Y a)

/-- **Theorem 10.20**, (10.71)-(10.73), the analogue of Theorem 2.18 for nonsymmetric fields: for
`d ≥ 2`, a Lipschitz domain `U ⊆ □_0` and `δ > 0` there is `β > 0` such that for every
`s ∈ (0, d)` there is `C < ∞` with, for every law satisfying (0.10)-(0.11) and the matrix `ā` of
Lemma 10.17 (represented by `½ X·ĀX`), a random variable `0 ≤ X ≤ O₁(C)` (so `X = O₁(C)`, (10.71))
such that, for almost every coefficient field `a`, every `ε ∈ (0, 1]`, every `f ∈ W^{1,2+δ}(U)` of
gradient `∇f` and the solutions `u^ε, u ∈ f + H¹₀(U)` of (10.72),
`‖u^ε - u‖²_{L̲²(U)} + ‖∇u^ε - ∇u‖²_{Ĥ̲⁻¹(U)} + ‖a(·/ε)∇u^ε - ā∇u‖²_{Ĥ̲⁻¹(U)}
≤ C ‖∇f‖²_{L̲^{2+δ}(U)} (ε^{β(d-s)} + X ε^s)`. -/
def theorem_10_20_statement (d : ℕ) (Λ : ℝ) : Prop :=
  2 ≤ d → ∀ U : Set (Vec d), IsLipschitzDomain U → U ⊆ triadicCube d 0 → ∀ δ : ℝ, 0 < δ →
  ∃ β : ℝ, 0 < β ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (GeneralCoefficientField d Λ), GeneralLawHypotheses P →
    ∀ abar : Mat d,
      VariationallyRepresents
        (fun p q : Vec d => (1 / 2 : ℝ) * blockVecDot (p, q)
          (blockMatVecMul (effectiveBlockMatrix P) (p, q)))
        (fun p => abar.mulVec p) →
      ∃ X : GeneralCoefficientField d Λ → ℝ, OsBound P X 1 C ∧ (∀ a, 0 ≤ X a) ∧ ∀ᵐ a ∂P,
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∀ (f : Vec d → ℝ) (F : Vec d → Vec d), IsW1p U (ENNReal.ofReal (2 + δ)) f F →
        ∀ (uε u : Vec d → ℝ) (gε g : Vec d → Vec d),
        H01 U (fun x => uε x - f x) (fun x => gε x - F x) →
        HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gε x)) (fun _ => 0) →
        H01 U (fun x => u x - f x) (fun x => g x - F x) →
        HasWeakDivergence U (fun x => abar.mulVec (g x)) (fun _ => 0) →
        ENNReal.ofReal (scalarRms volume U (fun x => uε x - u x)) ^ 2 +
            vectorHatNegativeSobolevNorm U (fun x => gε x - g x) ^ 2 +
            vectorHatNegativeSobolevNorm U
              (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - abar.mulVec (g x)) ^ 2 ≤
          ENNReal.ofReal C *
            PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x)) ^ 2 *
            ENNReal.ofReal (ε ^ (β * ((d : ℝ) - s)) + X a * ε ^ s)

end QSH
