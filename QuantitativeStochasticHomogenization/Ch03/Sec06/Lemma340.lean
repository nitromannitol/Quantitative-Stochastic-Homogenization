import QuantitativeStochasticHomogenization.Ch03.Sec06.CheckerboardSolution
import QuantitativeStochasticHomogenization.Ch03.Sec03.Implication348
import QuantitativeStochasticHomogenization.Ch03.Sec01.BallScaling
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleSetup

/-!
# Lemma 3.40

Armstrong–Kuusi–Mourrat, Section 3.6, Lemma 3.40: in `d = 2`, for the coefficient field `ã` of
(3.152), there is a solution `u ∈ H¹_loc(ℝ²) ∩ L^∞_loc(ℝ²)` of `-∇·(ã∇u) = 0` with
`u(λx) = λ^α u(x)`, `α = π / (2 arccos(-3/5)) ≈ 0.7094 < 1`. The solution is
`checkerboardSolution` (`Ch03/Sec06/CheckerboardSolution.lean`).
-/

open MeasureTheory Set

noncomputable section

namespace QSH

private theorem checkerboardMatrix_entry (i j : Fin 2) :
    (fun x => checkerboardMatrix x i j) =
      fun x => {y : Vec 2 | y 0 * y 1 < 0}.indicator (fun _ => checkerboardA2 i j) x +
        {y : Vec 2 | y 0 * y 1 < 0}ᶜ.indicator (fun _ => checkerboardA1 i j) x := by
  funext x
  by_cases h : x 0 * x 1 < 0 <;> simp [checkerboardMatrix, h]

/-- **The coefficient field `ã` of (3.152)** in the set `Ω` of (0.6)-(0.7), with `d = 2` and
`Λ = 4`: `a₁` where `x₁ x₂ > 0`, `a₂` where `x₁ x₂ < 0` (`a₁` on the axes). -/
def checkerboardField : CoefficientField 2 4 where
  field := checkerboardMatrix
  locally_integrable i j := by
    have hS : MeasurableSet {y : Vec 2 | y 0 * y 1 < 0} :=
      measurableSet_lt (by fun_prop) measurable_const
    rw [checkerboardMatrix_entry]
    exact ((locallyIntegrable_const _).indicator hS).add
      ((locallyIntegrable_const _).indicator hS.compl)
  symmetric x := by
    unfold checkerboardMatrix
    split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [checkerboardA1, checkerboardA2]
  elliptic x ξ := by
    unfold checkerboardMatrix
    split_ifs <;>
      simp [euclideanSq, dot, Matrix.mulVec, dotProduct, Fin.sum_univ_two, checkerboardA1,
        checkerboardA2] <;>
      constructor <;> nlinarith [sq_nonneg (ξ 0 + ξ 1), sq_nonneg (ξ 0 - ξ 1)]

/-- **Lemma 3.40.** There is a solution `u ∈ H¹_loc(ℝ²) ∩ L^∞_loc(ℝ²)` of `-∇·(ã∇u) = 0` in `ℝ²`
(`ã` of (3.152)) such that, with `α := π / (2 arccos(-3/5)) ≈ 0.7094 < 1`, `u(λx) = λ^α u(x)`.

"Solution in `ℝ²`, `u ∈ H¹_loc`" is `IsSolutionBall ã R u` for every `R > 0` (as in the definition
of `A_k`, `solutionGrowthSpace`); `L^∞_loc` is `u ∈ L^∞(B_R)` for every `R`. The homogeneity is
for `λ > 0` and at every point. The statement adds that `u` is not almost everywhere zero (the book
leaves it implicit; `u = 0` satisfies the rest, and the use after the lemma needs `∇u ≠ 0`). -/
theorem lemma_3_40 :
    (0 < checkerboardExponent ∧ checkerboardExponent < 1) ∧
    ∃ u : Vec 2 → ℝ,
      (∀ R : ℝ, 0 < R →
        IsSolutionBall checkerboardField R u ∧ MemLp u ⊤ (volume.restrict (ball 0 R))) ∧
      (∀ t : ℝ, 0 < t → ∀ x : Vec 2, u (t • x) = t ^ checkerboardExponent * u x) ∧
      ¬ (u =ᵐ[volume] 0) := by
  refine ⟨⟨checkerboardExponent_pos, checkerboardExponent_lt_one⟩, checkerboardSolution,
    fun R _ => ?_, fun t ht x => checkerboardSolution_smul ht x,
    checkerboardSolution_not_ae_zero⟩
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : Vec 2) R)) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top' 0 R)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vec 2) R).exists_bound_of_continuousOn
    continuous_checkerboardSolution.continuousOn
  have hb : ∀ᵐ x ∂volume.restrict (ball (0 : Vec 2) R), ‖checkerboardSolution x‖ ≤ C := by
    refine ae_restrict_of_forall_mem (measurableSet_ball' 0 R) fun x hx => hC x ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx' : euclideanNorm x < R := by simpa [ball] using hx
    exact le_trans TwoScale.euclideanNorm_le_of_norm hx'.le
  have hm : AEStronglyMeasurable checkerboardSolution (volume.restrict (ball (0 : Vec 2) R)) :=
    continuous_checkerboardSolution.aestronglyMeasurable
  refine ⟨⟨MemLp.of_bound hm C hb, gradient checkerboardSolution,
    memLp_gradient_checkerboardSolution R, hasWeakGradient_checkerboardSolution _,
    hasWeakDivergence_checkerboardSolution _⟩, MemLp.of_bound hm C hb⟩

end QSH
