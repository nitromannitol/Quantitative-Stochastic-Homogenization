import QuantitativeStochasticHomogenization.Ch06.Sec04.DualRegularityC11
import QuantitativeStochasticHomogenization.AppB.KadlecApproximation
import QuantitativeStochasticHomogenization.AppB.PropositionB18ConvexMatrix
import QuantitativeStochasticHomogenization.AppB.PropositionB14Convex

/-!
# Section 6.4: the regularity (6.78) of the dual problem on bounded convex or `C^{1,1}` domains

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.4, (6.76)-(6.78) in the proof of Proposition 6.19, and Proposition 6.19 and
Theorem 6.17 on bounded convex or `C^{1,1}` domains.

* `proposition_B_18_matrix`: `proposition_B_18_matrix_statement`, from
  `proposition_B_18_matrix_of_kadlec` and Kadlec's inequality on bounded smooth convex domains
  (`kadlecInequality_of_isSmoothConvexDomain`).
* `dualRegularity_convexOrC11` and `dual_regularity_convexOrC11`: on a bounded convex or `C^{1,1}`
  domain `U` (`d ≥ 2`) there is `C₀` with `DualRegularity U Λ C₀`
  (`dual_regularity_convexOrC11_statement`). The proof is the one of the book (AKM, (6.76)-(6.78))
  and the one of `dualRegularity_c11`, with the full statements: for a solution `ψ ∈ H¹₀(U)` of
  `-∇·(A∇ψ) = h`, Proposition B.18 (matrix form, `proposition_B_18_matrix`) gives
  `‖ψ‖_{H²(U)} ≤ C ‖h‖_{L²(U)}` (6.77); Proposition B.14 (`H²` case, `proposition_B_14_H2`) gives
  an extension `Ψ = Ext ψ ∈ H²(ℝ^d)` vanishing outside a ball `B_R` with
  `‖Ψ‖_{H²(ℝ^d)} ≤ C ‖ψ‖_{H²(U)}`; and the fractional embedding `H¹ ⊆ W^{3/4, p₁}` for functions
  vanishing outside `B_R` (`exists_eLpNorm_add_sobolevSeminorm_le_dualProblem`), applied to `Ψ` and
  to each `∂_k Ψ`, gives `‖Ψ‖_{W^{1+3/4, p₁}(ℝ^d)} ≤ 2 C ‖Ψ‖_{H²(ℝ^d)}` (6.78).
* `proposition_6_19` and `theorem_6_17`: `proposition_6_19_statement` and `theorem_6_17_statement`,
  from `proposition_6_19_of_dual_regularity_convexOrC11` and
  `theorem_6_17_of_dual_regularity_convexOrC11`.
-/

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace QSH

/-! ## Proposition B.18 for `-∇·A∇` -/

/-- **Proposition B.18 for `-∇·A∇`** (`proposition_B_18_matrix_statement`, the form used in (6.77))
on bounded convex or `C^{1,1}` domains: `proposition_B_18_matrix_of_kadlec` with Kadlec's inequality
on bounded smooth convex domains (`kadlecInequality_of_isSmoothConvexDomain`). -/
theorem proposition_B_18_matrix : proposition_B_18_matrix_statement :=
  proposition_B_18_matrix_of_kadlec fun _ _ hW hb => kadlecInequality_of_isSmoothConvexDomain hW hb

/-! ## The regularity (6.78) of the dual problem -/

variable {d : ℕ}

/-- The seminorm `sobolevSeminorm` at `α = 3/4` is the fractional seminorm, and does not depend on
the second argument. -/
private theorem sobolevSeminorm_threeQuarters_congr_convex (p : ℝ≥0∞) (U : Set (Vec d))
    (g : Vec d → ℝ) (Dg Dg' : Vec d → Vec d) :
    sobolevSeminorm (3 / 4) p U g Dg = sobolevSeminorm (3 / 4) p U g Dg' := by
  have h0 : (3 / 4 : ℝ) ≠ 0 := by norm_num
  have h1 : (3 / 4 : ℝ) < 1 := by norm_num
  simp [sobolevSeminorm, h0, h1]

/-- The two `W^{1,2}` norms of `Ψ` and of the `∂_k Ψ` together are at most twice the `H²` norm. -/
private theorem add_add_le_two_mul_convex (a S T : ℝ≥0∞) : a + S + (S + T) ≤ 2 * (a + S + T) := by
  calc a + S + (S + T) ≤ (a + S + T) + (a + S + T) :=
        add_le_add le_self_add (by rw [add_assoc]; exact le_add_self)
    _ = 2 * (a + S + T) := (two_mul _).symm

/-- **The regularity (6.78) of the dual problem on bounded convex or `C^{1,1}` domains** (AKM,
(6.76)-(6.78)): for `d ≥ 2`, a bounded convex or `C^{1,1}` domain `U` and `Λ`, there is `C₀` with
`DualRegularity U Λ C₀`. By Proposition B.18 (matrix form, `proposition_B_18_matrix`) for `ψ`,
Proposition B.14 (`H²`, `proposition_B_14_H2`) for its extension `Ψ = Ext ψ`, and the fractional
embedding `H¹ ⊆ W^{3/4, p₁}` for `Ψ` and each `∂_k Ψ`, which vanish outside a ball; the proof of
`dualRegularity_c11` with the statements on convex or `C^{1,1}` domains. -/
theorem dualRegularity_convexOrC11 (hd : 2 ≤ d) (Λ : ℝ) {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) (hU : IsConvexOrC11Domain U) :
    ∃ C₀ : ℝ, DualRegularity U Λ C₀ := by
  obtain ⟨C18, hC18, h18⟩ := proposition_B_18_matrix d hd Λ U hUb hU
  obtain ⟨R, C14, Ext, hC14, h14⟩ := proposition_B_14_H2 d hd U hUb hU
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
    rwa [sobolevSeminorm_threeQuarters_congr_convex _ _ _ (D2Ψ k) (fun _ => 0)] at this
  -- the two `W^{1,2}` norms against the `H²` norm
  have hsum : w1pNorm Set.univ 2 (Ext ψ) DΨ +
      ∑ k : Fin d, w1pNorm Set.univ 2 (fun x => DΨ x k) (D2Ψ k) ≤
        2 * w2pNorm Set.univ 2 (Ext ψ) DΨ D2Ψ := by
    unfold w1pNorm w2pNorm
    rw [Finset.sum_add_distrib]
    exact add_add_le_two_mul_convex _ _ _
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

/-- **The regularity (6.78) of the dual problem on bounded convex or `C^{1,1}` domains**,
`dual_regularity_convexOrC11_statement` (`dualRegularity_convexOrC11`). -/
theorem dual_regularity_convexOrC11 : dual_regularity_convexOrC11_statement :=
  fun _ hd Λ _ hUb hU => dualRegularity_convexOrC11 hd Λ hUb hU

/-! ## Proposition 6.19 and Theorem 6.17 -/

/-- **Proposition 6.19** (6.71), deterministic form (`proposition_6_19_statement`): from
`proposition_6_19_of_dual_regularity_convexOrC11` and the regularity (6.78) of the dual problem
(`dual_regularity_convexOrC11`). -/
theorem proposition_6_19 : proposition_6_19_statement :=
  proposition_6_19_of_dual_regularity_convexOrC11 dual_regularity_convexOrC11

/-- **Theorem 6.17** (6.59)-(6.60), deterministic form (`theorem_6_17_statement`): from
`theorem_6_17_of_dual_regularity_convexOrC11` and the regularity (6.78) of the dual problem
(`dual_regularity_convexOrC11`). -/
theorem theorem_6_17 : theorem_6_17_statement :=
  theorem_6_17_of_dual_regularity_convexOrC11 dual_regularity_convexOrC11

end QSH
