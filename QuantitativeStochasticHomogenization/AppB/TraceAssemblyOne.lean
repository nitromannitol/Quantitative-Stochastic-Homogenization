import QuantitativeStochasticHomogenization.AppB.TraceAssembly
import QuantitativeStochasticHomogenization.AppB.TraceGradientStrips

/-!
# Proposition B.15 at order one

The distance-strip estimates for the gradient supply the two dyadic sums in
one chart. The chart assembly gives the bound with the supremum distance,
then the comparison of the two distance kernels gives the Besov estimate.
Combined with the fractional estimate this is the statement in the
range `1/p < α ≤ 1`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section
namespace QSH

variable {d : ℕ}

/-- The boundary estimate in the supremum distance at order one. -/
theorem exists_frontier_sup_le_gradient {U : Set (Vec d)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) (hd : 1 ≤ d) {q : ℝ} (hq : 1 < q) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (f : Vec d → ℝ) (Df : Vec d → Vec d),
      Continuous f → HasWeakGradient U f Df →
      ∫⁻ x in frontier U, ‖f x‖ₑ ^ q ∂μH[(d : ℝ) - 1] +
        ∫⁻ x in frontier U, ∫⁻ y in frontier U, ‖f x - f y‖ₑ ^ q *
          ENNReal.ofReal (dist x y) ^ (-((d : ℝ) - 1 + (q - 1))) ∂μH[(d : ℝ) - 1] ∂μH[(d : ℝ) - 1] ≤
        K * ((∫⁻ z in U, ‖f z‖ₑ ^ q) + ∫⁻ z in U, ‖euclideanNorm (Df z)‖ₑ ^ q) := by
  obtain ⟨J, L, x, ρ, Q, i, γ, r₀, -, hQ, hγ, hch, hr₀, h8, hcov⟩ := exists_coneChartData hU hUb
  obtain ⟨C, hC0, hC⟩ := exists_hausdorff_frontier_inter_cube_le hU hUb
  let t₀ := r₀ / (2 * ((d : ℝ) * (1 + (L : ℝ))) + 2)
  have hT : 0 < 2 * ((d : ℝ) * (1 + (L : ℝ))) + 2 := by positivity
  have ht₀ : 0 < t₀ := div_pos hr₀ hT
  have ht₀r : t₀ ≤ r₀ := by
    apply div_le_self hr₀.le
    have : 0 ≤ (d : ℝ) * (1 + (L : ℝ)) := by positivity
    linarith
  have htρ (j : Fin J) : t₀ ≤ ρ j / 4 := by linarith [h8 j]
  have htρ' (j : Fin J) : (2 * ((d : ℝ) * (1 + (L : ℝ))) + 2) * t₀ ≤ ρ j / 4 := by
    have he : (2 * ((d : ℝ) * (1 + (L : ℝ))) + 2) * t₀ = r₀ := by
      dsimp only [t₀]
      field_simp
    rw [he]
    linarith [h8 j]
  have hcov' : ∀ z ∈ frontier U, ∃ j, Metric.ball z (4 * t₀) ⊆ Metric.ball (x j) (ρ j / 4) := by
    intro z hz
    obtain ⟨j, hj⟩ := hcov z hz
    exact ⟨j, (Metric.ball_subset_ball (by linarith)).trans hj⟩
  have hfin := (hausdorff_frontier_lt_top hU hUb).ne
  let β := 1 - 1 / q
  have hβ : 0 < β := sub_pos.2 ((div_lt_one (by linarith : 0 < q)).2 hq)
  have hβq : β * q = q - 1 := by dsimp [β]; field_simp
  let Data := (Vec d → ℝ) × (Vec d → Vec d)
  let F : Data → Vec d → ℝ := Prod.fst
  let P : Data → Prop := fun u => Continuous u.1 ∧ HasWeakGradient U u.1 u.2
  let Y : Data → ℝ≥0∞ := fun u => ∫⁻ z in U, ‖euclideanNorm (u.2 z)‖ₑ ^ q
  have hP : ∀ u, P u → Continuous (F u) := fun u hu => hu.1
  choose K₂ hK₂ hK₂f using fun j => exists_tsum_lintegral_coneIncrement_le_gradient
    hU.1 (hQ j) (hγ j) (hch j) ht₀ (htρ j) hfin hC0.le hC hd hq
  choose K₃ hK₃ hK₃f using fun j => exists_tsum_lintegral_lintegral_coneMean_sub_le_gradient
    hU.1 (hQ j) (hγ j) (hch j) ht₀ (htρ' j) hfin hC0.le hC hd hq
  choose K7 hK7 hK7f using fun j => exists_lintegral_boundary_chart_le_of hU.1 (hQ j) (hγ j)
    (hch j) ht₀ (htρ j) hfin hC hq.le hβ F hP Y (hK₂ j) (fun u hu => by
      rw [hβq]; exact hK₂f j u.1 u.2 hu.1 hu.2)
  choose K3 hK3 hK3f using fun j => exists_lintegral_lintegral_near_chart_le_of (hQ j) (i j) L
    ht₀ hfin hC hd hq.le hβ F hP Y (hK₂ j) (fun u hu => by
      rw [hβq]; exact hK₂f j u.1 u.2 hu.1 hu.2) (hK₃ j) (fun u hu => by
      rw [hβq]; exact hK₃f j u.1 u.2 hu.1 hu.2)
  obtain ⟨K, hK, hKf⟩ := exists_frontier_sup_le_of_chartBounds hfin x ρ ht₀ hcov' hd hq.le hβ
    F hP Y K7 K3 hK7 hK3 hK7f hK3f
  refine ⟨K, hK, fun f Df hf hDf => ?_⟩
  simpa only [F, Y, hβq] using hKf (f,Df) ⟨hf, hDf⟩

/-- The endpoint `α = 1` of the Besov trace statement. -/
theorem proposition_B_15_one (d : ℕ) (U : Set (Vec d)) (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) (p : ℝ≥0∞) (hp1 : 1 < p) (hpt : p ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Vec d → ℝ) (Df : Vec d → Vec d), Continuous f →
      HasWeakGradient U f Df →
      besovNorm (1 - 1 / p.toReal) p (frontier U) f ≤
        ENNReal.ofReal C * (eLpNorm f p (volume.restrict U) + sobolevSeminorm 1 p U f Df) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  set q := p.toReal with hqdef
  have hq1 : 1 < q := by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).2 hp1
  have hq0 : 0 < q := by linarith
  have hiq : 0 < 1 / q := one_div_pos.2 hq0
  set β := 1 - 1 / q with hβdef
  have hβ : 0 < β := sub_pos.2 ((div_lt_one hq0).2 hq1)
  have hβq : β * q = q - 1 := by rw [hβdef]; field_simp
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hfr : frontier U = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => ?_
      obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨z, hz.1⟩
      rw [Subsingleton.elim z y] at hz
      exact hz.2 (hU.1.interior_eq.symm ▸ hy)
    refine ⟨1, one_pos, fun f Df hf hDf => ?_⟩
    rw [besovNorm, besovSeminorm, hfr]
    simp only [Measure.restrict_empty, eLpNorm_measure_zero, lintegral_zero_measure, mul_zero,
      zero_add, ← hqdef, ENNReal.zero_rpow_of_pos hiq]
    exact bot_le
  obtain ⟨K, hK, hKf⟩ := exists_frontier_sup_le_gradient hU hUb hd hq1
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set s := (d : ℝ) - 1 + β * q with hs
  have hs0 : 0 < s := by nlinarith [mul_pos hβ hq0]
  have hKt : 2 * K ^ (1 / q) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hiq.le hK)
  refine ⟨(2 * K ^ (1 / q)).toReal + 1, by positivity, fun f Df hf hDf => ?_⟩
  simp only [besovNorm, besovSeminorm, sobolevSeminorm, one_ne_zero, ite_false, lt_self_iff_false]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hf.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hf.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt
      (aestronglyMeasurable_euclideanNorm_of_hasWeakGradient hDf), ← hqdef]
  set A := ∫⁻ x in frontier U, ‖f x‖ₑ ^ q ∂μH[(d : ℝ) - 1]
  set I := ∫⁻ z in U, ‖f z‖ₑ ^ q
  set E := ∫⁻ z in U, ‖euclideanNorm (Df z)‖ₑ ^ q
  set BE := ∫⁻ x in frontier U, ∫⁻ y in frontier U, ENNReal.ofReal (|f x - f y| ^ q /
    euclideanNorm (x - y) ^ s) ∂μH[(d : ℝ) - 1] ∂μH[(d : ℝ) - 1]
  have hmain : A + BE ≤ K * (I + E) := by
    refine le_trans ?_ (hKf f Df hf hDf)
    refine add_le_add le_rfl ?_
    apply lintegral_mono
    intro x
    apply lintegral_mono
    intro y
    change ENNReal.ofReal (|f x-f y|^q / euclideanNorm (x-y)^s) ≤
      ‖f x-f y‖ₑ^q * ENNReal.ofReal (dist x y)^(-(↑d-1+(q-1)))
    rw [dist_eq_norm, ← hβq]
    exact ofReal_div_euclideanNorm_rpow_le _ _ hq0 hs0
  have hBE : ENNReal.ofReal (1 - β) * BE ≤ A + BE :=
    (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (by linarith))).trans le_add_self
  calc A ^ (1 / q) + (ENNReal.ofReal (1 - β) * BE) ^ (1 / q)
      ≤ (A + BE) ^ (1 / q) + (A + BE) ^ (1 / q) := by gcongr; exact le_self_add
    _ ≤ 2 * (K * (I + E)) ^ (1 / q) := by rw [← two_mul]; gcongr
    _ = 2 * K ^ (1 / q) * (I + E) ^ (1 / q) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hiq.le, mul_assoc]
    _ ≤ 2 * K ^ (1 / q) * (I ^ (1 / q) + E ^ (1 / q)) := by
        gcongr
        exact ENNReal.rpow_add_le_add_rpow _ _ hiq.le (by rw [div_le_one hq0]; linarith)
    _ ≤ _ := by
        gcongr
        rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_toReal hKt]
        exact le_self_add

/-- Proposition B.15 in its range, including the order-one endpoint. -/
theorem proposition_B_15 : proposition_B_15_statement := by
  intro d U hU hUb α p hα1 hp1 hpt hαp
  rcases hα1.lt_or_eq with hα | rfl
  · obtain ⟨C, hC, h⟩ := proposition_B_15_of_lt_one d U hU hUb α p hα hp1 hpt hαp
    exact ⟨C, hC, fun f Df hf _ => h f Df hf⟩
  · obtain ⟨C, hC, h⟩ := proposition_B_15_one d U hU hUb p hp1 hpt
    exact ⟨C, hC, fun f Df hf hDf => h f Df hf (hDf rfl)⟩

/-- The form with the ambient Sobolev norm follows by restriction. -/
theorem proposition_B_15_rd : proposition_B_15_rd_statement := by
  intro d U hU hUb α p hα1 hp1 hpt hαp
  rcases hα1.lt_or_eq with hα | rfl
  · obtain ⟨C, hC, h⟩ := proposition_B_15_rd_of_lt_one d U hU hUb α p hα hp1 hpt hαp
    exact ⟨C, hC, fun f Df hf _ => h f Df hf⟩
  · obtain ⟨C, hC, h⟩ := proposition_B_15_one d U hU hUb p hp1 hpt
    refine ⟨C, hC, fun f Df hf hDf => (h f Df hf (hasWeakGradient_mono (subset_univ U) (hDf rfl))).trans ?_⟩
    refine mul_le_mul' le_rfl (add_le_add (eLpNorm_mono_measure f Measure.restrict_le_self) ?_)
    simp only [sobolevSeminorm, one_ne_zero, ite_false, lt_self_iff_false, Measure.restrict_univ]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self

end QSH
