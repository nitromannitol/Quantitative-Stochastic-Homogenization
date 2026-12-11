import QuantitativeStochasticHomogenization.Ch06.Sec04.DualRegularityConvex

/-!
# Section 6.4: the regularity (6.78) of the dual problem on bounded `C^{1,1}` domains

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.4, (6.76)-(6.78) in the proof of Proposition 6.19, and Proposition 6.19 and
Theorem 6.17 on bounded `C^{1,1}` domains.

* `dualRegularity_c11`: on a bounded `C^{1,1}` domain `U` (`d ≥ 2`) there is `C₀` with
  `DualRegularity U Λ C₀`, the `C^{1,1}` case of `dualRegularity_convexOrC11`
  (`Ch06/Sec04/DualRegularityConvex.lean`), whose proof is the one of the book: for a solution
  `ψ ∈ H¹₀(U)` of `-∇·(A∇ψ) = h`, Proposition B.18 (matrix form, here
  `proposition_B_18_matrix_c11`) gives `‖ψ‖_{H²(U)} ≤ C ‖h‖_{L²(U)}` (6.77); Proposition B.14 (`H²`
  case, here `proposition_B_14_H2_c11`) gives an extension `Ψ = Ext ψ ∈ H²(ℝ^d)` vanishing outside a
  ball `B_R` with `‖Ψ‖_{H²(ℝ^d)} ≤ C ‖ψ‖_{H²(U)}`; and the fractional embedding `H¹ ⊆ W^{3/4, p₁}`
  for functions vanishing outside `B_R` (`exists_eLpNorm_add_sobolevSeminorm_le_dualProblem`),
  applied to `Ψ` and to each `∂_k Ψ`, gives `‖Ψ‖_{W^{1+3/4, p₁}(ℝ^d)} ≤ 2 C ‖Ψ‖_{H²(ℝ^d)}` (6.78).
* `proposition_6_19_c11` and `theorem_6_17_c11`: `proposition_6_19_statement` and
  `theorem_6_17_statement` with the hypothesis `IsConvexOrC11Domain U` replaced by
  `IsCkAlphaDomain 1 1 U`, from `proposition_6_19_of_dual_regularity` and
  `theorem_6_17_of_dual_regularity`. These are the `C^{1,1}` cases of the two statements, which are
  `proposition_6_19` and `theorem_6_17` (`Ch06/Sec04/DualRegularityConvex.lean`).
-/

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The regularity (6.78) of the dual problem on bounded `C^{1,1}` domains**: for `d ≥ 2`, a
bounded `C^{1,1}` domain `U` and `Λ`, there is `C₀` with `DualRegularity U Λ C₀`. The `C^{1,1}` case
of `dualRegularity_convexOrC11`, whose proof on a `C^{1,1}` domain uses Proposition B.18 (matrix
form, `proposition_B_18_matrix_c11`), Proposition B.14 (`H²`, `proposition_B_14_H2_c11`) and the
fractional embedding `H¹ ⊆ W^{3/4, p₁}`. -/
theorem dualRegularity_c11 (hd : 2 ≤ d) (Λ : ℝ) {U : Set (Vec d)} (hUb : Bornology.IsBounded U)
    (hU : IsCkAlphaDomain 1 1 U) : ∃ C₀ : ℝ, DualRegularity U Λ C₀ :=
  dualRegularity_convexOrC11 hd Λ hUb (Or.inr hU)

/-- **Proposition 6.19** (6.71), deterministic form, **on bounded `C^{1,1}` domains**: the body of
`proposition_6_19_statement` with `IsCkAlphaDomain 1 1 U` in place of `IsConvexOrC11Domain U`. From
`proposition_6_19_of_dual_regularity` and the regularity (6.78) of the dual problem
(`dualRegularity_c11`). -/
theorem proposition_6_19_c11 :
    ∀ (d : ℕ) (Λ α γ : ℝ) (p : ℝ≥0∞), 2 ≤ d → 0 < α → α ≤ 1 → 2 < p → 0 ≤ γ →
      γ ≤ 1 / p.toReal → γ < α →
    ∀ U : Set (Vec d), Bornology.IsBounded U → IsCkAlphaDomain 1 1 U →
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d), aBar.transpose = aBar →
      (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
        dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
      ∀ (D : CorrectorData a aBar) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
      IsW1p Set.univ p u Du → (α = 1 → ∀ k : Fin d, IsW1p Set.univ p (fun x => Du x k) (D2u k)) →
      ∀ Dw : Vec d → Vec d, HasWeakGradient U (twoScaleExpansion ε u Du D.φ) Dw →
      ∀ (vε : Vec d → ℝ) (gv : Vec d → Vec d),
      H01 U (fun x => vε x - (twoScaleExpansion ε u Du D.φ x - u x))
        (fun x => gv x - (Dw x - Du x)) →
      HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gv x)) (fun _ => 0) →
        eLpNorm vε 2 (volume.restrict U) +
            eLpNorm (fun x => boundaryWeight U ε x * euclideanNorm (gv x)) 2 (volume.restrict U) ≤
          ENNReal.ofReal C * boundaryLayerSolutionX U ε p α γ D.φ D.Dφ D.S *
            sobolevOnePlusNorm α p u Du D2u := by
  intro d Λ α γ p hd hα0 hα1 hp hγ0 hγp hγα U hUb hU
  exact proposition_6_19_of_dual_regularity d Λ α γ p hd hα0 hα1 hp hγ0 hγp hγα U hUb
    (isLipschitzDomain_of_isConvexOrC11Domain hUb (Or.inr hU)) (dualRegularity_c11 hd Λ hUb hU)

/-- **Theorem 6.17** (6.59)-(6.60), deterministic form, **on bounded `C^{1,1}` domains**: the body of
`theorem_6_17_statement` with `IsCkAlphaDomain 1 1 U` in place of `IsConvexOrC11Domain U`. From
`theorem_6_17_of_dual_regularity` and the regularity (6.78) of the dual problem
(`dualRegularity_c11`). -/
theorem theorem_6_17_c11 :
    ∀ (d : ℕ) (Λ α γ : ℝ) (p : ℝ≥0∞), 2 ≤ d → 0 < α → α ≤ 1 → 2 < p → 0 ≤ γ →
      γ ≤ 1 / p.toReal → γ < α →
    ∀ U : Set (Vec d), Bornology.IsBounded U → IsCkAlphaDomain 1 1 U →
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d), aBar.transpose = aBar →
      (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
        dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
      ∀ (D : CorrectorData a aBar) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
      IsW1p Set.univ p u Du → (α = 1 → ∀ k : Fin d, IsW1p Set.univ p (fun x => Du x k) (D2u k)) →
      ∀ (uε : Vec d → ℝ) (gε : Vec d → Vec d),
      H01 U (fun x => uε x - u x) (fun x => gε x - Du x) →
      HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - aBar.mulVec (Du x))
        (fun _ => 0) →
      eLpNorm (fun x => uε x - u x) 2 (volume.restrict U) ≤
          ENNReal.ofReal C * optimalErrorX U ε p α γ D.φ D.Dφ D.S *
            sobolevOnePlusNorm α p u Du D2u ∧
        ∀ Dw : Vec d → Vec d, HasWeakGradient U (twoScaleExpansion ε u Du D.φ) Dw →
          eLpNorm (fun x => boundaryWeight U ε x * euclideanNorm (gε x - Dw x)) 2
              (volume.restrict U) ≤
            ENNReal.ofReal C * optimalErrorX U ε p α γ D.φ D.Dφ D.S *
              sobolevOnePlusNorm α p u Du D2u := by
  intro d Λ α γ p hd hα0 hα1 hp hγ0 hγp hγα U hUb hU
  exact theorem_6_17_of_dual_regularity d Λ α γ p hd hα0 hα1 hp hγ0 hγp hγα U hUb
    (isLipschitzDomain_of_isConvexOrC11Domain hUb (Or.inr hU)) (dualRegularity_c11 hd Λ hUb hU)

end QSH
