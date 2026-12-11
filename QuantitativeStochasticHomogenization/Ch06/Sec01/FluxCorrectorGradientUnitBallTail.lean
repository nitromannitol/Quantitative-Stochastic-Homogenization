import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorGradientComponentTail
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorGradientRms

/-!
# Stretched-exponential bounds for flux-corrector gradients

The local scalar estimates imply the normalized unit-ball estimate (6.8).
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

/-- For every unit slope, a common stretched-exponential random variable controls
all normalized unit-ball flux-corrector gradient components. Step 1 of Lemma 6.1 as printed
(AKM 15426-15440): the times `t ≥ 1` are bounded through (6.11) and Lemma A.4
(`exists_fluxCorrector_gradient_component_bound_largeTime`). -/
theorem exists_fluxCorrector_gradient_unitBall_tail (d : ℕ) (hd : 2 ≤ d)
    (K : ℝ) (hK : 1 < K) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
        ∃ W : CoefficientField d K → ℝ,
          (∀ a, 0 ≤ W a) ∧ OsBound P W (2 + δ) C ∧
          ∀ e : Vec d, euclideanNorm e = 1 → ∀ (φ : Corrector P e)
            (S : FluxCorrector φ), ∀ᵐ a ∂P, ∀ i j : Fin d,
              vectorRms volume (ball 0 1) (S.grad a i j) ≤ W a := by
  obtain ⟨ε, C, δ, Cw, A₀, hε, hC, hδ, hCw, hA₀, hcomp⟩ :=
    exists_fluxCorrector_gradient_component_bound_largeTime d hd K hK
  let r : ℝ := min ε δ / 2
  let q : ℝ := 2 + r
  have hr : 0 < r := by dsimp [r]; have := lt_min hε hδ; linarith
  have hq : 0 < q := by dsimp [q]; linarith
  have hq1 : 1 ≤ q := by dsimp [q]; linarith
  have hqε : q ≤ 2 + ε := by dsimp [q, r]; have := min_le_left ε δ; linarith
  have hqδ : q ≤ 2 + δ := by dsimp [q, r]; have := min_le_right ε δ; linarith
  let D : ℝ := (2 * Real.exp 1 - 1) ^ q⁻¹ * C
  let E : ℝ := 1 / Real.log 2 ^ q⁻¹
  let Dw : ℝ := (2 * Real.exp 1 - 1) ^ q⁻¹ * Cw
  have hexp : 0 < 2 * Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hD : 0 < D := mul_pos (Real.rpow_pos_of_pos hexp _) hC
  have hE : 0 < E := by dsimp [E]; positivity
  have hDw : 0 < Dw := mul_pos (Real.rpow_pos_of_pos hexp _) hCw
  have hV : 0 < unitBallVectorRmsConstant d :=
    unitBallVectorRmsConstant_pos (by omega)
  refine ⟨r, unitBallVectorRmsConstant d * (A₀ * (D + E) + 2 * Dw), hr, by positivity, ?_⟩
  intro P hP
  let : IsProbabilityMeasure P := hP.1
  obtain ⟨Y, W, hY, hW0, hWo, hcomp⟩ := hcomp P hP
  let Ypos : CoefficientField d K → ℝ := fun a => max (Y a) 0
  have hYpos : OsBound P Ypos (2 + ε) C := by
    refine ⟨hY.1.max measurable_const, hY.2.1, hY.2.2.1, ?_⟩
    simpa only [Ypos, max_assoc, max_self] using hY.2.2.2
  have hYpos0 : ∀ a, 0 ≤ Ypos a := fun a => le_max_right _ _
  have hYq : OsBound P Ypos q D := hYpos.mono_exponent hq hqε
  have hone : OsBound P (fun _ : CoefficientField d K => (1 : ℝ)) q E :=
    osBound_of_le_const measurable_const hq zero_lt_one (Eventually.of_forall fun _ => le_rfl)
  have hbase : OsBound P (fun a => 1 + Ypos a) q (D + E) := by
    simpa only [add_comm] using osBound_add hYq hone hq1
  have hWq : OsBound P W q Dw := hWo.mono_exponent hq hqδ
  have hsum : OsBound P (fun a => A₀ * (1 + Ypos a) + 2 * W a) q (A₀ * (D + E) + 2 * Dw) :=
    osBound_add (hbase.const_mul hA₀) (hWq.const_mul two_pos) hq1
  have hWfin0 : ∀ a, 0 ≤ A₀ * (1 + Ypos a) + 2 * W a := fun a => by
    have := hYpos0 a
    have := hW0 a
    positivity
  refine ⟨fun a => unitBallVectorRmsConstant d * (A₀ * (1 + Ypos a) + 2 * W a),
    fun a => mul_nonneg hV.le (hWfin0 a), hsum.const_mul hV, ?_⟩
  intro e he φ S
  filter_upwards [hcomp e he φ S, S.locally_square_integrable] with a ha hlocal
  have hYeq : Ypos a = Y a := max_eq_left ha.1
  intro i j
  refine S.vectorRms_grad_unitBall_le a i j (hWfin0 a) (hlocal 1 zero_lt_one i j).2 ?_
  intro k
  rw [hYeq]
  exact ha.2 i j k

end QSH
