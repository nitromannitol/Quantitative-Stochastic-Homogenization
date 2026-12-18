import QuantitativeStochasticHomogenization.Ch07.Sec02.BoundaryScaleMax
import QuantitativeStochasticHomogenization.Ch07.Sec02.BoundaryComponentEstimate

/-!
# A single scale for both domains of Theorem 7.7

The scale on connected domains comes from the uniform form of Theorem 3.26.
No connectedness assumption on the auxiliary open set is needed.
-/

open MeasureTheory Set
open scoped NNReal

namespace QSH

open UtildeDomain

/-- The existence conjunct of Theorem 7.7 from the boundary scale on connected
domains. The same jointly measurable X works on both U and V. -/
theorem exists_boundaryLipschitzScale_pair_at
    {d : ℕ} {Λ s : ℝ} {γ : ℝ≥0} {U V : Set (Vec d)}
    (hscale : boundaryLipschitzScaleAt d Λ) (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    (hs : 0 < s) (hs2 : s < 2) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hU : IsCkAlphaDomain 1 γ U) (hb : Bornology.IsBounded U)
    (hv : IsLemma715Domain γ U V) :
    ∃ CX CL : ℝ, 0 < CX ∧ 0 < CL ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
        ∃ X : ℝ → CoefficientField d Λ → Vec d → ℝ,
          IsBoundaryLipschitzScale P U (s * d / 2) CX CL X ∧
          IsBoundaryLipschitzScale P V (s * d / 2) CX CL X := by
  have hd0 : 0 < d := by omega
  let : NeZero d := ⟨hd0.ne'⟩
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hs' : s * d / 2 < d := by nlinarith
  have hsub : V ⊆ ball 0 1 := hv.2.2.1.trans inter_subset_left
  have hV := BoundaryComponents.chart_form hv.1
  have hvb := hb.subset (hv.2.2.1.trans inter_subset_right)
  have hne : V ≠ univ := by
    intro heq
    let y : Vec d := fun _ => 2
    have hym : y ∈ V := heq.symm ▸ mem_univ y
    have hy : ‖y‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        (ball_subset_closedBall 0 1 (hsub hym))
    have := (norm_le_pi_norm y ⟨0, hd0⟩).trans hy
    norm_num [y] at this
  have hf := finite_components hV hvb hne
  have hD : ∀ W ∈ components V, IsCkAlphaDomain 1 γ W ∧ Bornology.IsBounded W := by
    rintro W ⟨y, hy, rfl⟩
    exact ⟨isCkAlphaDomain_component hV hy, hvb.subset (connectedComponentIn_subset _ _)⟩
  obtain ⟨A, C, hA, hC, common⟩ := exists_boundaryLipschitzScale_finite hscale
    (by positivity) hs' hγ hγ1 hU hb hf hD
  obtain ⟨D, hCD, htrans⟩ := BoundaryComponents.estimate hv.1 hsub hf hC
  refine ⟨A, D, hA, hC.trans_le hCD, fun P hP => ?_⟩
  obtain ⟨X, hX, hW⟩ := common P hP
  have hu : IsBoundaryLipschitzScale P U (s * d / 2) A D X := by
    refine ⟨hX.1, fun ε hε hε2 => ?_⟩
    filter_upwards [hX.2 ε hε hε2] with a ha
    exact ⟨ha.1.mono (fun _ => le_rfl) hCD, fun z hz =>
      BoundaryLipschitzEstimateAt.mono (ha.2 z hz) le_rfl hCD⟩
  refine ⟨X, hu, hu.1, fun ε hε hε2 => ?_⟩
  have haW : ∀ᵐ a ∂P, ∀ W ∈ components V, BoundaryLipschitzEstimateAbove
      (fun x => a.field (ε⁻¹ • x)) W (fun x => ε * X ε a (ε⁻¹ • x)) C :=
    (ae_ball_iff hf.countable).mpr fun W hw => ((hW W hw).2 ε hε hε2).mono fun _ ha => ha.2
  filter_upwards [hu.2 ε hε hε2, haW] with a ha hcomp
  exact ⟨ha.1, htrans (IsSymmetricEllipticField.of_coefficientField hΛ a hε) _ hcomp⟩

theorem exists_boundaryLipschitzScale_pair (h : boundaryLipschitzScale_exists_statement)
    {d : ℕ} {Λ s : ℝ} {γ : ℝ≥0} {U V : Set (Vec d)}
    (hd : 2 ≤ d) (hΛ : 1 < Λ) (hs : 0 < s) (hs2 : s < 2) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hU : IsCkAlphaDomain 1 γ U) (hb : Bornology.IsBounded U)
    (hv : IsLemma715Domain γ U V) :
    ∃ CX CL : ℝ, 0 < CX ∧ 0 < CL ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
        ∃ X : ℝ → CoefficientField d Λ → Vec d → ℝ,
          IsBoundaryLipschitzScale P U (s * d / 2) CX CL X ∧
          IsBoundaryLipschitzScale P V (s * d / 2) CX CL X :=
  exists_boundaryLipschitzScale_pair_at
    (boundaryLipschitzScale_exists_statement_iff_forall.mp h d Λ hd hΛ)
    hd hΛ.le hs hs2 hγ hγ1 hU hb hv

theorem exists_boundaryLipschitzScale_pair_of_one_le
    (h : boundaryLipschitzScale_exists_statement_of_one_le)
    {d : ℕ} {Λ s : ℝ} {γ : ℝ≥0} {U V : Set (Vec d)}
    (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) (hs : 0 < s) (hs2 : s < 2) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hU : IsCkAlphaDomain 1 γ U) (hb : Bornology.IsBounded U)
    (hv : IsLemma715Domain γ U V) :
    ∃ CX CL : ℝ, 0 < CX ∧ 0 < CL ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
        ∃ X : ℝ → CoefficientField d Λ → Vec d → ℝ,
          IsBoundaryLipschitzScale P U (s * d / 2) CX CL X ∧
          IsBoundaryLipschitzScale P V (s * d / 2) CX CL X :=
  exists_boundaryLipschitzScale_pair_at (fun t β W => h d Λ t β W hd hΛ)
    hd hΛ hs hs2 hγ hγ1 hU hb hv

end QSH
