import QuantitativeStochasticHomogenization.AppB.TraceNearPairs

/-!
# Near pairs for `α < 1`: the middle term

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B, Proposition B.15 (Sobolev trace theorem, (B.10) with the Besov norm). No printed proof
(p. 470: a special case of [82, Chap. VII, Theorem 1], see also [94]; neither source
available); the proof formalized here is a standard argument, reconstructed, not compared with the
sources (no deviation row): averages over cubes in the cones of the Lipschitz charts.

* `lintegral_lintegral_setAverage_coneCube_sub_rpow_le`: on the boundary points
  `Γ = ∂U ∩ B_{ρ/4}(x₀)` of one chart, for `0 < t ≤ ρ/4` and
  `μH[d − 1](∂U ∩ cube z (4t)) ≤ M` for every `z`,
  `∫_Γ ∫_Γ 1_{|x − y| ≤ t} |(f)_{Q_t⁺(x)} − (f)_{Q_t⁺(y)}|^q
    ≤ |Q_t⁺|⁻² M² ∫_U ∫_U 1_{|z − w| ≤ 5t} |f(z) − f(w)|^q`.

It is the Tonelli bound `lintegral_setAverage_sub_rpow_le` on the pairs `(x, y)`. Distances are
those of the supremum norm of `Vec d`.
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The middle term at one scale.** In a chart `U ∩ B_ρ(x₀) = {γ(y') < (Q y)_i}` of the open set
`U`, with `0 < t ≤ ρ/4`, `μH[d − 1](∂U) < ∞` and `μH[d − 1](∂U ∩ cube z (4t)) ≤ M` for every
`z`, on `Γ = ∂U ∩ B_{ρ/4}(x₀)`:
`∫_Γ ∫_Γ 1_{|x − y| ≤ t} |(f)_{Q_t⁺(x)} − (f)_{Q_t⁺(y)}|^q
  ≤ |Q_t⁺|⁻² M² ∫_U ∫_U 1_{|z − w| ≤ 5t} |f(z) − f(w)|^q`. -/
theorem lintegral_lintegral_setAverage_coneCube_sub_rpow_le {U : Set (Vec d)} (hUo : IsOpen U)
    {x₀ : Vec d} {ρ : ℝ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d} {L : ℝ≥0}
    {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hγ : LipschitzWith L γ)
    (hch : U ∩ Metric.ball x₀ ρ =
      {y ∈ Metric.ball x₀ ρ | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i})
    {t : ℝ} (ht : 0 < t) (htρ : t ≤ ρ / 4) (hfin : μH[(d : ℝ) - 1] (frontier U) ≠ ⊤)
    {M : ℝ≥0∞} (hM : ∀ z, μH[(d : ℝ) - 1] (frontier U ∩ cube z (4 * t)) ≤ M)
    {q : ℝ} (hq : 1 ≤ q) {f : Vec d → ℝ} (hf : Continuous f) :
    ∫⁻ x in frontier U ∩ Metric.ball x₀ (ρ / 4), ∫⁻ y in frontier U ∩ Metric.ball x₀ (ρ / 4),
        {p : Vec d × Vec d | dist p.1 p.2 ≤ t}.indicator (fun p =>
          ‖(⨍ z in coneCube Q i L p.1 t, f z) - ⨍ w in coneCube Q i L p.2 t, f w‖ₑ ^ q) (x, y)
        ∂μH[(d : ℝ) - 1] ∂μH[(d : ℝ) - 1] ≤
      (volume (cube (0 : Vec d) (coneRatio d L * t)))⁻¹ *
        ((volume (cube (0 : Vec d) (coneRatio d L * t)))⁻¹ * (M * M *
          ∫⁻ z in U, ∫⁻ w in U, {p : Vec d × Vec d | dist p.1 p.2 ≤ 5 * t}.indicator
            (fun p => ‖f p.1 - f p.2‖ₑ ^ q) (z, w))) := by
  set Γ := frontier U ∩ Metric.ball x₀ (ρ / 4) with hΓ
  have hΓm : MeasurableSet Γ :=
    isClosed_frontier.measurableSet.inter Metric.isOpen_ball.measurableSet
  set σ : Measure (Vec d) := (μH[(d : ℝ) - 1] : Measure (Vec d)).restrict Γ with hσ
  have : IsFiniteMeasure σ :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left))
  set T := {p : Vec d × Vec d | dist p.1 p.2 ≤ t} with hT
  have hTm : MeasurableSet T := (isClosed_le continuous_dist continuous_const).measurableSet
  have hκ : 0 < coneRatio d L * t := mul_pos (coneRatio_pos d L) ht
  have hmean := measurable_setAverage_coneCube Q i L t hf
  have hFm : Measurable fun p : Vec d × Vec d =>
      ‖(⨍ z in coneCube Q i L p.1 t, f z) - ⨍ w in coneCube Q i L p.2 t, f w‖ₑ ^ q :=
    ((hmean.comp measurable_fst).sub (hmean.comp measurable_snd)).enorm.pow_const _
  rw [← lintegral_prod _ (hFm.indicator hTm).aemeasurable, lintegral_indicator hTm]
  -- the pairs `(x, y)` with both points in `Γ` and `|x − y| ≤ t`
  have hae : ∀ᵐ p ∂(σ.prod σ).restrict T, p.1 ∈ Γ ∧ p.2 ∈ Γ ∧ p ∈ T := by
    have h1 : ∀ᵐ p ∂σ.prod σ, p.1 ∈ Γ :=
      (Measure.quasiMeasurePreserving_fst (μ := σ) (ν := σ)).ae (ae_restrict_mem hΓm)
    have h2 : ∀ᵐ p ∂σ.prod σ, p.2 ∈ Γ :=
      (Measure.quasiMeasurePreserving_snd (μ := σ) (ν := σ)).ae (ae_restrict_mem hΓm)
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae h2, ae_restrict_mem hTm] with p hp1
      hp2 hp3
    exact ⟨hp1, hp2, hp3⟩
  have hsub : ∀ x ∈ Γ, coneCube Q i L x t ⊆ U := fun x hx =>
    coneCube_subset hUo hQ hγ hch hx.1 (Metric.mem_ball.1 hx.2) ht htρ
  have hmA : ∀ {g : Vec d × Vec d → Vec d}, Continuous g →
      MeasurableSet {p : (Vec d × Vec d) × Vec d | p.2 ∈ coneCube Q i L (g p.1) t} :=
    fun hg => ((isOpen_setOf_mem_coneCube Q i L t).preimage
      ((hg.comp continuous_fst).prodMk continuous_snd)).measurableSet
  have hvol : ∀ x : Vec d, volume (coneCube Q i L x t) =
      volume (cube (0 : Vec d) (coneRatio d L * t)) := fun x => by
    simp only [coneCube, volume_cube_eq_ofReal_pow]
  refine lintegral_setAverage_sub_rpow_le (X := Vec d × Vec d) (σ := (σ.prod σ).restrict T)
    (a := volume (cube (0 : Vec d) (coneRatio d L * t)))
    (b := volume (cube (0 : Vec d) (coneRatio d L * t))) (S := U) (R := 5 * t) (M := M * M)
    (A := fun p => coneCube Q i L p.1 t)
    (B := fun p => coneCube Q i L p.2 t) (volume_cube_ne_zero _ hκ) (volume_cube_lt_top _ _).ne
    (volume_cube_ne_zero _ hκ) (volume_cube_lt_top _ _).ne (fun p => hvol p.1)
    (fun p => hvol p.2) (hmA continuous_fst) (hmA continuous_snd) hUo.measurableSet
    (hae.mono fun p hp => hsub _ hp.1) (hae.mono fun p hp => hsub _ hp.2.1) ?_ ?_ hq hf
    (fun p => continuous_integrableOn_cube hf _ hκ.le)
    (fun p => continuous_integrableOn_cube hf _ hκ.le)
  · filter_upwards [hae] with p hp z w hz hw
    have := dist_le_of_mem_coneCube hQ i L ht hz hw
    have h3 : dist p.1 p.2 ≤ t := hp.2.2
    linarith
  · -- `σ ⊗ σ {(x, y) : z ∈ Q_t⁺(x), |x − y| ≤ t} ≤ M²`
    intro z
    have hcube : ∀ {x y : Vec d}, x ∈ coneCube Q i L y t → x ∈ cube y (4 * t) :=
      fun hx => coneCube_subset_cube hQ i L _ ht hx
    have hs : MeasurableSet ({p : Vec d × Vec d | z ∈ coneCube Q i L p.1 t} ∩ T) :=
      (((isOpen_setOf_mem_coneCube Q i L t).preimage
        (continuous_fst.prodMk continuous_const)).measurableSet).inter hTm
    rw [Measure.restrict_apply' hTm, Measure.prod_apply hs]
    calc ∫⁻ x, σ (Prod.mk x ⁻¹' ({p : Vec d × Vec d | z ∈ coneCube Q i L p.1 t} ∩ T)) ∂σ
        ≤ ∫⁻ x, {x | z ∈ coneCube Q i L x t}.indicator (fun _ => M) x ∂σ := by
          refine lintegral_mono fun x => ?_
          by_cases hzx : z ∈ coneCube Q i L x t
          · rw [indicator_of_mem (show x ∈ {x | z ∈ coneCube Q i L x t} from hzx),
              hσ, Measure.restrict_apply' hΓm]
            refine le_trans (measure_mono ?_) (hM x)
            intro y hy
            refine ⟨hy.2.1, ?_⟩
            have h1 : dist x y ≤ t := hy.1.2
            intro l
            have := (dist_le_pi_dist x y l).trans h1
            rw [Real.dist_eq, abs_sub_comm] at this
            linarith
          · have : Prod.mk x ⁻¹' ({p : Vec d × Vec d | z ∈ coneCube Q i L p.1 t} ∩ T) = ∅ :=
              eq_empty_iff_forall_notMem.2 fun y hy => hzx hy.1
            rw [this, measure_empty]
            exact bot_le
      _ ≤ M * σ {x | z ∈ coneCube Q i L x t} := lintegral_indicator_const_le _ _
      _ ≤ M * M := by
          gcongr
          rw [hσ, Measure.restrict_apply' hΓm]
          refine le_trans (measure_mono ?_) (hM z)
          intro x hx
          refine ⟨hx.2.1, ?_⟩
          rw [mem_cube_comm]
          exact hcube hx.1

end QSH
