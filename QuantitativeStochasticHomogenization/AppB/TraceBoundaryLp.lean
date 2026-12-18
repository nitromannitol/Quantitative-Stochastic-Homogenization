import QuantitativeStochasticHomogenization.AppB.TraceNearChart

/-!
# The one-sided `L^p(∂U)` part on one chart

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B, Proposition B.15 (Sobolev trace theorem, (B.10) with the Besov norm). No printed proof
(p. 470: a special case of [82, Chap. VII, Theorem 1], see also [94]; neither source
available); the proof formalized here is a standard argument, reconstructed, not compared with the
sources (no deviation row).

* `lintegral_enorm_setAverage_coneCube_rpow_le`: `∫ |(f)_{Q_t⁺(x)}|^q dσ ≤ |Q_t⁺|⁻¹ M ∫_U |f|^q`
  for `σ{x : z ∈ Q_t⁺(x)} ≤ M` (Jensen and Tonelli);
* `exists_lintegral_boundary_chart_le`: on `Γ = ∂U ∩ B_{ρ/4}(x₀)`,
  `∫_Γ |f|^q dσ ≤ K (∫_U |f|^q + ∫_U ∫_U |f(z) − f(w)|^q (5 t₀/|z − w|)^{d + 1 + βq})`,
  from `|f(x)| ≤ |(f)_{Q_0⁺(x)}| + ∑_j a_j⁺(x)` and Hardy at `k = 0`. The cone cubes lie in `U`,
  so only the values of `f` in `U` enter.

Distances are those of the supremum norm of `Vec d`.
-/

open MeasureTheory Set Function
open scoped ENNReal NNReal Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The averages on the base cubes.** For a finite measure `σ` carried by points `x` with
`Q_t⁺(x) ⊆ U`, and `σ{x : z ∈ Q_t⁺(x)} ≤ M` for every `z`:
`∫ |(f)_{Q_t⁺(x)}|^q dσ ≤ |Q_t⁺|⁻¹ M ∫_U |f|^q`. -/
theorem lintegral_enorm_setAverage_coneCube_rpow_le {σ : Measure (Vec d)} [IsFiniteMeasure σ]
    {U : Set (Vec d)} (hU : MeasurableSet U) (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d)
    (L : ℝ≥0) {t : ℝ} (ht : 0 < t) (hsub : ∀ᵐ x ∂σ, coneCube Q i L x t ⊆ U) {M : ℝ≥0∞}
    (hM : ∀ z, σ {x | z ∈ coneCube Q i L x t} ≤ M) {q : ℝ} (hq : 1 ≤ q) {f : Vec d → ℝ}
    (hf : Continuous f) :
    ∫⁻ x, ‖⨍ z in coneCube Q i L x t, f z‖ₑ ^ q ∂σ ≤
      (volume (cube (0 : Vec d) (coneRatio d L * t)))⁻¹ * (M * ∫⁻ z in U, ‖f z‖ₑ ^ q) := by
  have hκ : 0 < coneRatio d L * t := mul_pos (coneRatio_pos d L) ht
  have hvol : ∀ x, volume (coneCube Q i L x t) = volume (cube (0 : Vec d) (coneRatio d L * t)) :=
    fun x => by simp only [coneCube, volume_cube_eq_ofReal_pow]
  set h : Vec d → ℝ≥0∞ := U.indicator fun z => ‖f z‖ₑ ^ q with hh
  have hm : Measurable h := (hf.measurable.enorm.pow_const q).indicator hU
  have hS := isOpen_setOf_mem_coneCube Q i L t
  have hAx : ∀ x, MeasurableSet (coneCube Q i L x t) := fun x =>
    hS.measurableSet.preimage measurable_prodMk_left
  have hpt : ∀ᵐ x ∂σ, ‖⨍ z in coneCube Q i L x t, f z‖ₑ ^ q ≤
      (volume (cube (0 : Vec d) (coneRatio d L * t)))⁻¹ *
        ∫⁻ z, (coneCube Q i L x t).indicator h z := by
    filter_upwards [hsub] with x hx
    have hJ := enorm_sub_setAverage_rpow_le (Q := coneCube Q i L x t)
      (by rw [hvol]; exact volume_cube_ne_zero _ hκ)
      (by rw [hvol]; exact (volume_cube_lt_top _ _).ne) hq
      (continuous_integrableOn_cube hf _ hκ.le) 0
    rw [zero_sub, enorm_neg, hvol] at hJ
    refine hJ.trans ?_
    rw [lintegral_indicator (hAx x)]
    gcongr _ * ?_
    refine setLIntegral_mono' (hAx x) fun z hz => ?_
    rw [hh, indicator_of_mem (hx hz), zero_sub, enorm_neg]
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (volume_cube_ne_zero _ hκ))]
  gcongr
  have hH : Measurable (uncurry fun x z => (coneCube Q i L x t).indicator h z) := by
    have e : (uncurry fun x z => (coneCube Q i L x t).indicator h z) =
        {p : Vec d × Vec d | p.2 ∈ coneCube Q i L p.1 t}.indicator (fun p => h p.2) := by
      ext ⟨x, z⟩
      rfl
    rw [e]
    exact (hm.comp measurable_snd).indicator hS.measurableSet
  rw [lintegral_lintegral_swap hH.aemeasurable]
  calc ∫⁻ z, ∫⁻ x, (coneCube Q i L x t).indicator h z ∂σ ≤ ∫⁻ z, h z * M := by
        refine lintegral_mono fun z => ?_
        calc ∫⁻ x, (coneCube Q i L x t).indicator h z ∂σ =
              ∫⁻ x, {x | z ∈ coneCube Q i L x t}.indicator (fun _ => h z) x ∂σ := rfl
          _ ≤ h z * σ {x | z ∈ coneCube Q i L x t} := lintegral_indicator_const_le _ _
          _ ≤ h z * M := by gcongr; exact hM z
    _ = M * ∫⁻ z in U, ‖f z‖ₑ ^ q := by
        rw [lintegral_mul_const _ hm, mul_comm, hh, lintegral_indicator hU]

/-- **The one-sided `L^p(∂U)` part on one chart, generic right side.** Let `P` be a class of
admissible functions, all continuous, and `Y f ∈ [0, ∞]` any quantity with
`∑_j b^j ∫_Γ (a_j⁺)^q ≤ K₂ Y f` (`b = 2^{βq}`). Then on `Γ = ∂U ∩ B_{ρ/4}(x₀)`
`∫_Γ |f|^q dσ ≤ K (∫_U |f|^q + Y f)`, `K < ∞` independent of `f`, from
`|f(x)| ≤ |(f)_{Q_0⁺(x)}| + ∑_j a_j⁺(x)` and Hardy at `k = 0`. -/
theorem exists_lintegral_boundary_chart_le_of {U : Set (Vec d)} (hUo : IsOpen U)
    {x₀ : Vec d} {ρ : ℝ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d} {L : ℝ≥0}
    {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hγ : LipschitzWith L γ)
    (hch : U ∩ Metric.ball x₀ ρ =
      {y ∈ Metric.ball x₀ ρ | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i})
    {t₀ : ℝ} (ht₀ : 0 < t₀) (ht₀ρ : t₀ ≤ ρ / 4) (hfin : μH[(d : ℝ) - 1] (frontier U) ≠ ⊤)
    {C : ℝ} (hC : ∀ (z : Vec d) (r : ℝ), 0 ≤ r →
      μH[(d : ℝ) - 1] (frontier U ∩ cube z r) ≤ ENNReal.ofReal C * ENNReal.ofReal r ^ (d - 1))
    {q : ℝ} (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β)
    {X : Type*} (F : X → Vec d → ℝ) {P : X → Prop}
    (hP : ∀ u, P u → Continuous (F u)) (Y : X → ℝ≥0∞)
    {K₂ : ℝ≥0∞} (hK₂ : K₂ ≠ ⊤)
    (hK₂f : ∀ u, P u → ∑' j, ((2 : ℝ≥0∞) ^ (β * q)) ^ j *
      ∫⁻ x in frontier U ∩ Metric.ball x₀ (ρ / 4), coneIncrement Q i L t₀ (F u) x j ^ q
        ∂μH[(d : ℝ) - 1] ≤ K₂ * Y u) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ u : X, P u →
      ∫⁻ x in frontier U ∩ Metric.ball x₀ (ρ / 4), ‖F u x‖ₑ ^ q ∂μH[(d : ℝ) - 1] ≤
        K * ((∫⁻ z in U, ‖F u z‖ₑ ^ q) + Y u) := by
  set Γ := frontier U ∩ Metric.ball x₀ (ρ / 4) with hΓ
  have hΓm : MeasurableSet Γ :=
    isClosed_frontier.measurableSet.inter Metric.isOpen_ball.measurableSet
  set σ : Measure (Vec d) := (μH[(d : ℝ) - 1] : Measure (Vec d)).restrict Γ with hσ
  have : IsFiniteMeasure σ :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left))
  have hq0 : 0 < q := by linarith
  have hb1 : 1 < (2 : ℝ≥0∞) ^ (β * q) := ENNReal.one_lt_rpow (by norm_num) (mul_pos hβ hq0)
  have hbt : (2 : ℝ≥0∞) ^ (β * q) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (mul_pos hβ hq0).le (by norm_num)
  set H := traceHardyConst ((2 : ℝ≥0∞) ^ (β * q)) q with hH
  set M : ℝ≥0∞ := ENNReal.ofReal C * ENNReal.ofReal (4 * t₀) ^ (d - 1) with hM
  set a := (volume (cube (0 : Vec d) (coneRatio d L * t₀)))⁻¹ with ha
  set E : ℝ≥0∞ := 2 ^ (q - 1) with hE
  have hat : a ≠ ⊤ := ENNReal.inv_ne_top.2 (volume_cube_ne_zero _ (mul_pos (coneRatio_pos d L) ht₀))
  have hMt : M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hEt : E ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
  refine ⟨E * (a * M + H * K₂), ENNReal.mul_ne_top hEt (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top hat hMt, ENNReal.mul_ne_top (traceHardyConst_ne_top hb1 hq0) hK₂⟩),
    fun u hu => ?_⟩
  let f := F u
  have hf : Continuous f := hP u hu
  set m : Vec d → ℝ≥0∞ := fun x => ‖⨍ z in coneCube Q i L x t₀, f z‖ₑ ^ q with hm
  set S : Vec d → ℝ≥0∞ := fun x => (∑' j, coneIncrement Q i L t₀ f x (0 + j)) ^ q with hS
  have hmm : Measurable m := (measurable_setAverage_coneCube Q i L t₀ hf).enorm.pow_const q
  -- the base averages
  have h1 : ∫⁻ x, m x ∂σ ≤ a * (M * ∫⁻ z in U, ‖f z‖ₑ ^ q) := by
    refine lintegral_enorm_setAverage_coneCube_rpow_le hUo.measurableSet Q i L ht₀
      (ae_restrict_of_forall_mem hΓm fun x hx =>
        coneCube_subset hUo hQ hγ hch hx.1 (Metric.mem_ball.1 hx.2) ht₀ ht₀ρ) (fun z => ?_) hq hf
    rw [Measure.restrict_apply' hΓm]
    refine le_trans (measure_mono ?_) (hC z _ (by positivity))
    intro x hx
    refine ⟨hx.2.1, ?_⟩
    rw [mem_cube_comm]
    exact coneCube_subset_cube hQ i L x ht₀ hx.1
  -- the increments: Hardy at `k = 0`, then `hK₂f`
  have h2 : ∫⁻ x, S x ∂σ ≤ H * (K₂ * Y u) := by
    calc ∫⁻ x, S x ∂σ = ((2 : ℝ≥0∞) ^ (β * q)) ^ 0 * ∫⁻ x, S x ∂σ := by rw [pow_zero, one_mul]
      _ ≤ ∑' k, ((2 : ℝ≥0∞) ^ (β * q)) ^ k *
          ∫⁻ x, (∑' j, coneIncrement Q i L t₀ f x (k + j)) ^ q ∂σ :=
          ENNReal.le_tsum (f := fun k => ((2 : ℝ≥0∞) ^ (β * q)) ^ k *
            ∫⁻ x, (∑' j, coneIncrement Q i L t₀ f x (k + j)) ^ q ∂σ) 0
      _ ≤ H * ∑' j, ((2 : ℝ≥0∞) ^ (β * q)) ^ j * ∫⁻ x, coneIncrement Q i L t₀ f x j ^ q ∂σ :=
          tsum_mul_lintegral_tsum_rpow_le σ (fun j => measurable_coneIncrement Q i L t₀ hf j) hq
            hb1 hbt
      _ ≤ H * (K₂ * Y u) := by gcongr; exact hK₂f u hu
  -- pointwise: `|f x| ≤ |(f)_{Q_0⁺(x)}| + ∑_j a_j⁺(x)`
  have hpt : ∀ x, ‖f x‖ₑ ^ q ≤ E * (m x + S x) := fun x => by
    have h := enorm_sub_coneMean_le hQ i L ht₀ hf x 0
    have hle : ‖f x‖ₑ ≤ ‖⨍ z in coneCube Q i L x t₀, f z‖ₑ +
        ∑' j, coneIncrement Q i L t₀ f x (0 + j) := by
      calc ‖f x‖ₑ = ‖(f x - coneMean Q i L t₀ f x 0) + coneMean Q i L t₀ f x 0‖ₑ := by
            rw [sub_add_cancel]
        _ ≤ ‖f x - coneMean Q i L t₀ f x 0‖ₑ + ‖coneMean Q i L t₀ f x 0‖ₑ := enorm_add_le _ _
        _ ≤ _ := by
            rw [add_comm]
            gcongr
            · simp [coneMean]
    exact (ENNReal.rpow_le_rpow hle hq0.le).trans (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq)
  calc ∫⁻ x, ‖f x‖ₑ ^ q ∂σ ≤ ∫⁻ x, E * (m x + S x) ∂σ := lintegral_mono hpt
    _ = E * (∫⁻ x, m x ∂σ + ∫⁻ x, S x ∂σ) := by
        rw [lintegral_const_mul' _ _ hEt, lintegral_add_left hmm]
    _ ≤ E * (a * (M * ∫⁻ z in U, ‖f z‖ₑ ^ q) + H * (K₂ * Y u)) := by gcongr
    _ ≤ E * ((a * M + H * K₂) * ((∫⁻ z in U, ‖f z‖ₑ ^ q) + Y u)) := by
        rw [mul_add (a * M + H * K₂), ← mul_assoc a, ← mul_assoc H]
        gcongr E * (?_ + ?_)
        · exact mul_le_mul_of_nonneg_right (le_self_add : a * M ≤ a * M + H * K₂) (by positivity)
        · exact mul_le_mul_of_nonneg_right (le_add_self : H * K₂ ≤ a * M + H * K₂) (by positivity)
    _ = _ := by rw [mul_assoc]

/-- **The one-sided `L^p(∂U)` part on one chart.** See the module docstring. -/
theorem exists_lintegral_boundary_chart_le {U : Set (Vec d)} (hUo : IsOpen U)
    {x₀ : Vec d} {ρ : ℝ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d} {L : ℝ≥0}
    {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hγ : LipschitzWith L γ)
    (hch : U ∩ Metric.ball x₀ ρ =
      {y ∈ Metric.ball x₀ ρ | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i})
    {t₀ : ℝ} (ht₀ : 0 < t₀) (ht₀ρ : t₀ ≤ ρ / 4) (hfin : μH[(d : ℝ) - 1] (frontier U) ≠ ⊤)
    {C : ℝ} (hC : ∀ (z : Vec d) (r : ℝ), 0 ≤ r →
      μH[(d : ℝ) - 1] (frontier U ∩ cube z r) ≤ ENNReal.ofReal C * ENNReal.ofReal r ^ (d - 1))
    (hd : 1 ≤ d) {q : ℝ} (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ f : Vec d → ℝ, Continuous f →
      ∫⁻ x in frontier U ∩ Metric.ball x₀ (ρ / 4), ‖f x‖ₑ ^ q ∂μH[(d : ℝ) - 1] ≤
        K * ((∫⁻ z in U, ‖f z‖ₑ ^ q) + ∫⁻ z in U, ∫⁻ w in U, ‖f z - f w‖ₑ ^ q *
          ENNReal.ofReal (5 * t₀ / dist z w) ^ ((d : ℝ) + 1 + β * q)) := by
  obtain ⟨K₂, hK₂, hK₂f⟩ :=
    exists_tsum_lintegral_coneIncrement_le hUo hQ hγ hch ht₀ ht₀ρ hfin hC hd hq hβ
  exact exists_lintegral_boundary_chart_le_of hUo hQ hγ hch ht₀ ht₀ρ hfin hC hq hβ
    id (P := Continuous) (fun _ hf => hf)
    (fun f => ∫⁻ z in U, ∫⁻ w in U, ‖f z - f w‖ₑ ^ q *
      ENNReal.ofReal (5 * t₀ / dist z w) ^ ((d : ℝ) + 1 + β * q)) hK₂ hK₂f

end QSH
