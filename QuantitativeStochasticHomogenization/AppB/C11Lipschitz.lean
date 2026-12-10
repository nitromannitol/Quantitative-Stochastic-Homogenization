import QuantitativeStochasticHomogenization.AppB.ConvexLipschitz
import QuantitativeStochasticHomogenization.Ch06.Sec04.Statements

/-!
# Bounded `C^{1,1}` domains are Lipschitz domains

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Definition B.1: a `C^{1,α}` domain is a Lipschitz domain
(`isLipschitzDomain_of_isCkAlphaDomain_one`),
and an open set with `C^{1,α}` boundary has Lipschitz boundary (`isCkAlphaOpenSet_zero_one_of_one`).
At a boundary point the chart function `γ` is `C¹` on an open set of horizontal coordinates, so its
derivative is continuous and bounded on a small ball around the chart point; the mean value
inequality makes `γ` Lipschitz on that convex ball, and the chart neighborhood is cut down to the
points whose horizontal coordinates lie in the ball.

Together with `isLipschitzDomain_of_convex`, a bounded convex or `C^{1,1}` domain is a Lipschitz
domain (`isLipschitzDomain_of_isConvexOrC11Domain`).
-/

open Set
open scoped Matrix NNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **An open set with `C^{1,α}` boundary has Lipschitz boundary**: the charts of Definition B.1,
cut down to a small ball of horizontal coordinates, are Lipschitz. Connectedness is not used. -/
theorem isCkAlphaOpenSet_zero_one_of_one {U : Set (Vec d)} {α : ℝ≥0}
    (h : IsCkAlphaOpenSet 1 α U) : IsCkAlphaOpenSet 0 1 U := by
  refine ⟨h.1, fun x hx => ?_⟩
  obtain ⟨N, hNo, hxN, Q, hQ, i, γ, W, hWo, hNW, ⟨hγ, -⟩, hUN⟩ := h.2 x hx
  set p : {j : Fin d // j ≠ i} → ℝ := coordsExcept i (Q *ᵥ x) with hp
  have hpW : p ∈ W := hNW hxN
  have hcont : ContinuousAt (fderiv ℝ γ) p :=
    (hγ.continuousOn_fderiv_of_isOpen hWo (by exact_mod_cast le_rfl)).continuousAt
      (hWo.mem_nhds hpW)
  have hev : ∀ᶠ q in nhds p, q ∈ W ∧ ‖fderiv ℝ γ q‖ < ‖fderiv ℝ γ p‖ + 1 :=
    (show ∀ᶠ q in nhds p, q ∈ W from hWo.mem_nhds hpW).and (hcont.norm.eventually (eventually_lt_nhds (lt_add_one _)))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hev
  have hLip : LipschitzOnWith (‖fderiv ℝ γ p‖₊ + 1) γ (Metric.ball p ε) :=
    (convex_ball p ε).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun q hq => (hγ.differentiableOn (by simp) q (hball hq).1).differentiableAt
        (hWo.mem_nhds (hball hq).1))
      (fun q hq => by
        rw [← NNReal.coe_le_coe]
        simpa using (hball hq).2.le)
  have hQc : Continuous fun y : Vec d => Q *ᵥ y := continuous_const.matrix_mulVec continuous_id
  refine ⟨N ∩ {y | coordsExcept i (Q *ᵥ y) ∈ Metric.ball p ε}, hNo.inter
    (Metric.isOpen_ball.preimage ((continuous_coordsExcept i).comp hQc)),
    ⟨hxN, Metric.mem_ball_self hε⟩, Q, hQ, i, γ, Metric.ball p ε, Metric.isOpen_ball,
    fun y hy => hy.2, isCkAlphaOn_zero_one_iff.2 ⟨_, hLip⟩, ?_⟩
  ext y
  simp only [mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hyU, hyN, hyb⟩
    exact ⟨⟨hyN, hyb⟩, (hUN.subset ⟨hyU, hyN⟩).2⟩
  · rintro ⟨⟨hyN, hyb⟩, hlt⟩
    exact ⟨(hUN.superset ⟨hyN, hlt⟩).1, hyN, hyb⟩

/-- **A `C^{1,α}` domain is a Lipschitz domain.** -/
theorem isLipschitzDomain_of_isCkAlphaDomain_one {U : Set (Vec d)} {α : ℝ≥0}
    (h : IsCkAlphaDomain 1 α U) : IsLipschitzDomain U :=
  isCkAlphaDomain_iff.2 ⟨isCkAlphaOpenSet_zero_one_of_one h.isCkAlphaOpenSet, h.2.1⟩

/-- **A bounded convex or `C^{1,1}` domain is a Lipschitz domain.** -/
theorem isLipschitzDomain_of_isConvexOrC11Domain {U : Set (Vec d)} (hb : Bornology.IsBounded U)
    (h : IsConvexOrC11Domain U) : IsLipschitzDomain U := by
  rcases h with ⟨ho, hne, hc⟩ | h
  · exact isLipschitzDomain_of_convex ho hne hc hb
  · exact isLipschitzDomain_of_isCkAlphaDomain_one h

end QSH
