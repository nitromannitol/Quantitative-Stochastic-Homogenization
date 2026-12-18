import QuantitativeStochasticHomogenization.Ch04.Sec03.AveragesFromEnergy
import QuantitativeStochasticHomogenization.AppD.RemarkD6Statements

/-!
# The scale endpoint for dual norms in (4.126)

Moving the dilation to each smooth test function gives continuity of all
pairings for a locally integrable field. The supremum of the absolute pairings
is lower semicontinuous. Fatou's lemma for counting measure preserves this
inequality under both component sums.
-/

open MeasureTheory Filter Metric Set
open scoped Topology ENNReal

namespace QSH.CorrectorHalf

variable {d : ℕ} {ε : ℕ → ℝ} {f ψ : Vec d → ℝ}

/-- Change variables before taking the scale limit. The test functions on
the right all vanish off a single compact ball. -/
theorem tendsto_pairing (hf : LocallyIntegrable f volume)
    (hψ : IsSpatialTest (originBall d 1) ψ)
    (hε : ∀ n, 1 / 4 ≤ ε n) (ht : Tendsto ε atTop (𝓝 (1 / 2))) :
    Tendsto (fun n => ∫ x in originBall d 1, f ((ε n)⁻¹ • x) * ψ x) atTop
      (𝓝 (∫ x in originBall d 1, f ((1 / 2 : ℝ)⁻¹ • x) * ψ x)) := by
  let K := closedBall (0 : Vec d) 4
  have hK : IsCompact K := isCompact_closedBall _ _
  have hfi : IntegrableOn f K := hf.integrableOn_isCompact hK
  have hchange (r : ℝ) (hr : 1 / 4 ≤ r) :
      (∫ x in originBall d 1, f (r⁻¹ • x) * ψ x) =
        r ^ d * ∫ y in K, f y * ψ (r • y) := by
    have hr0 : 0 < r := by linarith
    have hzero : ∀ x ∉ originBall d 1, f (r⁻¹ • x) * ψ x = 0 := by
      intro x hx
      apply mul_eq_zero_of_right
      by_contra h
      exact hx (hψ.2.2 (subset_tsupport ψ h))
    have hKzero : ∀ y ∉ K, f y * ψ (r • y) = 0 := by
      intro y hy
      apply mul_eq_zero_of_right
      by_contra h
      have hlt : euclideanNorm (r • y) < 1 :=
        hψ.2.2 (subset_tsupport ψ (show r • y ∈ Function.support ψ from h))
      have hnorm := (norm_le_euclideanNorm _).trans_lt hlt
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0] at hnorm
      apply hy
      rw [mem_closedBall, dist_zero_right]
      nlinarith [norm_nonneg y]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      setIntegral_eq_integral_of_forall_compl_eq_zero hKzero]
    simpa only [smul_inv_smul₀ hr0.ne', Module.finrank_fin_fun, smul_eq_mul] using
      Measure.integral_comp_inv_smul_of_nonneg volume (fun y => f y * ψ (r • y)) hr0.le
  obtain ⟨M, hM⟩ := hψ.2.1.exists_bound_of_continuousOn hψ.1.continuous.continuousOn
  have hb : ∀ z, ‖ψ z‖ ≤ max M 0 := by
    intro z
    by_cases h : ψ z = 0
    · rw [h, norm_zero]
      exact le_max_right _ _
    exact (hM z (subset_tsupport ψ h)).trans (le_max_left _ _)
  simp only [fun n => hchange (ε n) (hε n), hchange (1 / 2) (by norm_num)]
  refine (ht.pow d).mul ?_
  refine tendsto_integral_of_dominated_convergence (fun y => ‖f y‖ * max M 0)
    (fun n => hfi.aestronglyMeasurable.mul
      (hψ.1.continuous.comp ((continuous_const (y := ε n)).smul continuous_id)).aestronglyMeasurable)
    (hfi.norm.mul_const _) (fun n => Eventually.of_forall fun y => ?_)
    (Eventually.of_forall fun y => ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  · exact tendsto_const_nhds.mul ((hψ.1.continuous.tendsto _).comp
      (ht.smul tendsto_const_nhds))

theorem integer_le_liminf (hf : LocallyIntegrable f volume) (m : ℕ)
    (hε : ∀ n, 1 / 4 ≤ ε n) (ht : Tendsto ε atTop (𝓝 (1 / 2))) :
    negativeIntegerSobolevNorm m (originBall d 1) (fun x => f ((1 / 2 : ℝ)⁻¹ • x)) ≤
      liminf (fun n => negativeIntegerSobolevNorm m (originBall d 1)
        (fun x => f ((ε n)⁻¹ • x))) atTop := by
  unfold negativeIntegerSobolevNorm
  refine iSup_le fun ψ => ?_
  simp only [average_eq, smul_eq_mul]
  exact (ENNReal.tendsto_ofReal
    ((tendsto_pairing hf ψ.2.1 hε ht).const_mul _).abs).liminf_eq.symm.trans_le
      (liminf_le_liminf (Eventually.of_forall fun n => le_iSup_of_le ψ le_rfl))

theorem fractional_le_liminf (hf : LocallyIntegrable f volume) (α : ℝ)
    (hε : ∀ n, 1 / 4 ≤ ε n) (ht : Tendsto ε atTop (𝓝 (1 / 2))) :
    negativeSobolevNormBall α 2 (fun x => f ((1 / 2 : ℝ)⁻¹ • x)) ≤
      liminf (fun n => negativeSobolevNormBall α 2 (fun x => f ((ε n)⁻¹ • x))) atTop := by
  unfold negativeSobolevNormBall
  exact iSup_le fun ψ => (ENNReal.tendsto_ofReal
    (tendsto_pairing hf ψ.2.1 hε ht).abs).liminf_eq.symm.trans_le
      (liminf_le_liminf (Eventually.of_forall fun n => le_iSup_of_le ψ le_rfl))

/-- The two sums of component norms are a single integral against counting measure. -/
theorem sum_add_sum_le_liminf {I : Type*} [Fintype I] {A B : I → ℝ≥0∞}
    {a b : ℕ → I → ℝ≥0∞} (ha : ∀ i, A i ≤ liminf (fun n => a n i) atTop)
    (hb : ∀ i, B i ≤ liminf (fun n => b n i) atTop) :
    (∑ i, A i) + ∑ i, B i ≤ liminf (fun n => (∑ i, a n i) + ∑ i, b n i) atTop := by
  let : MeasurableSpace (I ⊕ I) := ⊤
  have : MeasurableSingletonClass (I ⊕ I) := ⟨fun _ => trivial⟩
  let F : ℕ → I ⊕ I → ℝ≥0∞ := fun n => Sum.elim (a n) (b n)
  have aux : (∫⁻ i, Sum.elim A B i ∂Measure.count) ≤
      liminf (fun n => ∫⁻ i, F n i ∂Measure.count) atTop := by
    refine le_trans (lintegral_mono ?_)
      (lintegral_liminf_le' (f := F) fun n => (measurable_of_finite _).aemeasurable)
    rintro (i|i)
    · exact ha i
    · exact hb i
  simpa only [lintegral_count, tsum_fintype, Fintype.sum_sum_type, F,
    Sum.elim_inl, Sum.elim_inr] using aux

end QSH.CorrectorHalf
