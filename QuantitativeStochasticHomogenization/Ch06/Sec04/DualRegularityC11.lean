import QuantitativeStochasticHomogenization.Ch06.Sec04.Theorem617
import QuantitativeStochasticHomogenization.AppB.PropositionB18C11
import QuantitativeStochasticHomogenization.AppB.ExtensionH2C11
import QuantitativeStochasticHomogenization.AppB.FractionalEmbedding

/-!
# Section 6.4: the regularity (6.78) of the dual problem on bounded `C^{1,1}` domains

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.4, (6.76)-(6.78) in the proof of Proposition 6.19, and Proposition 6.19 and
Theorem 6.17 on bounded `C^{1,1}` domains.

* `dualRegularity_c11`: on a bounded `C^{1,1}` domain `U` (`d ≥ 2`) there is `C₀` with
  `DualRegularity U Λ C₀`. The proof is the one of the book: for a solution `ψ ∈ H¹₀(U)` of
  `-∇·(A∇ψ) = h`, Proposition B.18 (matrix form, `proposition_B_18_matrix_c11`) gives
  `‖ψ‖_{H²(U)} ≤ C ‖h‖_{L²(U)}` (6.77); Proposition B.14 (`H²` case, `proposition_B_14_H2_c11`)
  gives an extension `Ψ = Ext ψ ∈ H²(ℝ^d)` vanishing outside a ball `B_R` with
  `‖Ψ‖_{H²(ℝ^d)} ≤ C ‖ψ‖_{H²(U)}`; and the fractional embedding `H¹ ⊆ W^{3/4, p₁}` for functions
  vanishing outside `B_R` (`exists_eLpNorm_add_sobolevSeminorm_le_dualProblem`), applied to `Ψ` and
  to each `∂_k Ψ`, gives `‖Ψ‖_{W^{1+3/4, p₁}(ℝ^d)} ≤ 2 C ‖Ψ‖_{H²(ℝ^d)}` (6.78).
* `proposition_6_19_c11` and `theorem_6_17_c11`: `proposition_6_19_statement` and
  `theorem_6_17_statement` with the hypothesis `IsConvexOrC11Domain U` replaced by
  `IsCkAlphaDomain 1 1 U`, from `proposition_6_19_of_dual_regularity` and
  `theorem_6_17_of_dual_regularity`. These are the `C^{1,1}` cases of the two statements; the convex
  case needs Propositions B.18 and B.14 on convex domains.
-/

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The seminorm `sobolevSeminorm` at `α = 3/4` is the fractional seminorm, and does not depend on
the second argument. -/
private theorem sobolevSeminorm_threeQuarters_congr (p : ℝ≥0∞) (U : Set (Vec d)) (g : Vec d → ℝ)
    (Dg Dg' : Vec d → Vec d) :
    sobolevSeminorm (3 / 4) p U g Dg = sobolevSeminorm (3 / 4) p U g Dg' := by
  have h0 : (3 / 4 : ℝ) ≠ 0 := by norm_num
  have h1 : (3 / 4 : ℝ) < 1 := by norm_num
  simp [sobolevSeminorm, h0, h1]

/-- The two `W^{1,2}` norms of `Ψ` and of the `∂_k Ψ` together are at most twice the `H²` norm. -/
private theorem add_add_le_two_mul (a S T : ℝ≥0∞) : a + S + (S + T) ≤ 2 * (a + S + T) := by
  calc a + S + (S + T) ≤ (a + S + T) + (a + S + T) :=
        add_le_add le_self_add (by rw [add_assoc]; exact le_add_self)
    _ = 2 * (a + S + T) := (two_mul _).symm

/-- **The regularity (6.78) of the dual problem on bounded `C^{1,1}` domains**: for `d ≥ 2`, a
bounded `C^{1,1}` domain `U` and `Λ`, there is `C₀` with `DualRegularity U Λ C₀`. By Proposition
B.18 (matrix form) for `ψ`, Proposition B.14 (`H²`) for its extension `Ψ = Ext ψ`, and the
fractional embedding `H¹ ⊆ W^{3/4, p₁}` for `Ψ` and each `∂_k Ψ`, which vanish outside a ball. -/
theorem dualRegularity_c11 (hd : 2 ≤ d) (Λ : ℝ) {U : Set (Vec d)} (hUb : Bornology.IsBounded U)
    (hU : IsCkAlphaDomain 1 1 U) : ∃ C₀ : ℝ, DualRegularity U Λ C₀ := by
  obtain ⟨C18, hC18, h18⟩ := proposition_B_18_matrix_c11 hd Λ U hUb hU
  obtain ⟨R, C14, Ext, hC14, h14⟩ := proposition_B_14_H2_c11 hUb hU
  obtain ⟨CE, hCE, hE⟩ := exists_eLpNorm_add_sobolevSeminorm_le_dualProblem hd R
  refine ⟨2 * CE * C14 * C18, ?_⟩
  intro A hA hell h hh ψ Dψ hψ
  obtain ⟨D2ψ, hψ2, hψN⟩ := h18 A hA hell h hh ψ Dψ hψ.1 hψ.2.2
  obtain ⟨DΨ, D2Ψ, hΨ2, hae, hzero, hΨN⟩ := h14 ψ Dψ D2ψ hψ2
  -- the fractional embedding for `Ψ` and for each `∂_k Ψ`
  have hE0 := hE (Ext ψ) DΨ hΨ2.1 fun x hx => (hzero x hx).1
  have hEk : ∀ k : Fin d, eLpNorm (fun x => DΨ x k) (dualProblemExponent d) volume +
      sobolevSeminorm (3 / 4) (dualProblemExponent d) Set.univ (fun x => DΨ x k) (fun _ => 0) ≤
        ENNReal.ofReal CE * w1pNorm Set.univ 2 (fun x => DΨ x k) (D2Ψ k) := fun k => by
    have := hE (fun x => DΨ x k) (D2Ψ k) (hΨ2.2 k) fun x hx => by
      simp only [(hzero x hx).2.1, Pi.zero_apply]
    rwa [sobolevSeminorm_threeQuarters_congr _ _ _ (D2Ψ k) (fun _ => 0)] at this
  -- the two `W^{1,2}` norms against the `H²` norm
  have hsum : w1pNorm Set.univ 2 (Ext ψ) DΨ +
      ∑ k : Fin d, w1pNorm Set.univ 2 (fun x => DΨ x k) (D2Ψ k) ≤
        2 * w2pNorm Set.univ 2 (Ext ψ) DΨ D2Ψ := by
    unfold w1pNorm w2pNorm
    rw [Finset.sum_add_distrib]
    exact add_add_le_two_mul _ _ _
  have hbound : sobolevOnePlusNorm (3 / 4) (dualProblemExponent d) (Ext ψ) DΨ (fun _ _ => 0) ≤
      ENNReal.ofReal (2 * CE * C14 * C18) * eLpNorm h 2 (volume.restrict U) := by
    unfold sobolevOnePlusNorm
    calc _ ≤ (eLpNorm (Ext ψ) (dualProblemExponent d) volume +
            sobolevSeminorm (3 / 4) (dualProblemExponent d) Set.univ (Ext ψ) DΨ) +
          ∑ k : Fin d, (eLpNorm (fun x => DΨ x k) (dualProblemExponent d) volume +
            sobolevSeminorm (3 / 4) (dualProblemExponent d) Set.univ (fun x => DΨ x k)
              (fun _ => 0)) := by
          rw [Finset.sum_add_distrib, ← add_assoc]
          exact add_le_add (add_le_add le_self_add le_rfl) le_rfl
      _ ≤ ENNReal.ofReal CE * w1pNorm Set.univ 2 (Ext ψ) DΨ +
          ∑ k : Fin d, ENNReal.ofReal CE * w1pNorm Set.univ 2 (fun x => DΨ x k) (D2Ψ k) :=
          add_le_add hE0 (Finset.sum_le_sum fun k _ => hEk k)
      _ = ENNReal.ofReal CE * (w1pNorm Set.univ 2 (Ext ψ) DΨ +
          ∑ k : Fin d, w1pNorm Set.univ 2 (fun x => DΨ x k) (D2Ψ k)) := by
          rw [mul_add, Finset.mul_sum]
      _ ≤ ENNReal.ofReal CE * (2 * (ENNReal.ofReal C14 *
          (ENNReal.ofReal C18 * eLpNorm h 2 (volume.restrict U)))) :=
          mul_le_mul' le_rfl (hsum.trans (mul_le_mul' le_rfl (hΨN.trans (mul_le_mul' le_rfl hψN))))
      _ = ENNReal.ofReal (2 * CE * C14 * C18) * eLpNorm h 2 (volume.restrict U) := by
          rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg zero_le_two hCE.le) hC14),
            ENNReal.ofReal_mul (mul_nonneg zero_le_two hCE.le),
            ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
          ring
  have hfin : sobolevOnePlusNorm (3 / 4) (dualProblemExponent d) (Ext ψ) DΨ (fun _ _ => 0) < ⊤ :=
    hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh)
  refine ⟨Ext ψ, DΨ, ?_, ⟨?_, ?_, hΨ2.1.2.2⟩, hbound⟩
  · filter_upwards [hae] with x hx using ⟨hx.1, hx.2.1⟩
  · rw [Measure.restrict_univ]
    refine lt_of_le_of_lt ?_ hfin
    unfold sobolevOnePlusNorm
    exact le_self_add.trans le_self_add
  · rw [Measure.restrict_univ]
    refine MemLp.of_eval fun k => lt_of_le_of_lt ?_ hfin
    unfold sobolevOnePlusNorm
    refine ((Finset.single_le_sum (f := fun i : Fin d =>
      eLpNorm (fun x => DΨ x i) (dualProblemExponent d) volume) (fun i _ => zero_le)
        (Finset.mem_univ k)).trans le_add_self).trans le_self_add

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
