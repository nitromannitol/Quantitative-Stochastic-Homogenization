import QuantitativeStochasticHomogenization.AppB.TraceTelescope

/-!
# Near pairs for `α < 1`: Jensen and Tonelli over the cone cubes

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B, Proposition B.15 (Sobolev trace theorem, (B.10) with the Besov norm). No printed proof
(p. 470: a special case of [82, Chap. VII, Theorem 1], see also [94]; neither source
available); the proof formalized here is a standard argument, reconstructed, not compared with the
sources (no deviation row): averages over cubes in the cones of the Lipschitz charts.

* `enorm_sub_setAverage_rpow_le`: `|c − (g)_Q|^q ≤ ⨍_Q |c − g|^q` (`q ≥ 1`);
* `enorm_setAverage_sub_setAverage_rpow_le` (Jensen):
  `|(f)_A − (f)_B|^q ≤ |A|⁻¹ |B|⁻¹ ∫_A ∫_B |f(z) − f(w)|^q`;
* `lintegral_setAverage_sub_rpow_le` (Tonelli): for families of sets `A(x)`, `B(x)` of volumes `a`,
  `b`, inside `S`, with `|z − w| ≤ R` for `z ∈ A(x)`, `w ∈ B(x)`, and `σ{x : z ∈ A(x)} ≤ M`,
  `∫ |(f)_{A(x)} − (f)_{B(x)}|^q dσ(x) ≤ a⁻¹ b⁻¹ M ∫_S ∫_S 1_{|z − w| ≤ R} |f(z) − f(w)|^q`;
* `lintegral_coneIncrement_rpow_le`: the case of the cone cubes, `A(x) = Q_{j+1}⁺(x)`,
  `B(x) = Q_j⁺(x)`, `S = U`, `R = 3 t₀ 2^{-j}`, on the boundary points of one chart.

Distances are those of the supremum norm of `Vec d`.
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `|c − (g)_Q|^q ≤ |Q|⁻¹ ∫_Q |c − g|^q` for `q ≥ 1`. -/
theorem enorm_sub_setAverage_rpow_le {Q : Set (Vec d)} (hQ0 : volume Q ≠ 0) (hQt : volume Q ≠ ⊤)
    {q : ℝ} (hq : 1 ≤ q) {g : Vec d → ℝ} (hg : IntegrableOn g Q) (c : ℝ) :
    ‖c - ⨍ y in Q, g y‖ₑ ^ q ≤ (volume Q)⁻¹ * ∫⁻ y in Q, ‖c - g y‖ₑ ^ q := by
  have hq0 : 0 < q := by linarith
  have hp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hq
  have h := enorm_sub_setAverage_le hQ0 hQt hp hg c
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq0.le] at h
  swap
  · exact (aestronglyMeasurable_const.sub hg.aestronglyMeasurable)
  calc ‖c - ⨍ y in Q, g y‖ₑ ^ q
      ≤ ((volume Q)⁻¹ ^ (1 / q) * (∫⁻ y in Q, ‖c - g y‖ₑ ^ q) ^ (1 / q)) ^ q :=
        ENNReal.rpow_le_rpow h hq0.le
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hq0.ne', ENNReal.rpow_one, ENNReal.rpow_one]

/-- **Jensen for two averages**: `|(f)_A − (f)_B|^q ≤ |A|⁻¹ |B|⁻¹ ∫_A ∫_B |f(z) − f(w)|^q`. -/
theorem enorm_setAverage_sub_setAverage_rpow_le {A B : Set (Vec d)} (hA0 : volume A ≠ 0)
    (hAt : volume A ≠ ⊤) (hB0 : volume B ≠ 0) (hBt : volume B ≠ ⊤) {q : ℝ} (hq : 1 ≤ q)
    {f : Vec d → ℝ} (hfA : IntegrableOn f A) (hfB : IntegrableOn f B) :
    ‖(⨍ z in A, f z) - ⨍ w in B, f w‖ₑ ^ q ≤
      (volume A)⁻¹ * ((volume B)⁻¹ * ∫⁻ z in A, ∫⁻ w in B, ‖f z - f w‖ₑ ^ q) := by
  rw [enorm_sub_rev]
  refine (enorm_sub_setAverage_rpow_le hA0 hAt hq hfA _).trans ?_
  rw [← lintegral_const_mul' (volume B)⁻¹ _ (ENNReal.inv_ne_top.2 hB0)]
  gcongr with z
  calc ‖(⨍ w in B, f w) - f z‖ₑ ^ q = ‖f z - ⨍ w in B, f w‖ₑ ^ q := by rw [enorm_sub_rev]
    _ ≤ _ := enorm_sub_setAverage_rpow_le hB0 hBt hq hfB (f z)

/-- **Tonelli over a family of averages.** Let `A(x)`, `B(x)` (`x` in a measure space) be sets
of volumes `a`, `b` (measurable in `(x, z)`), inside `S` for `σ`-a.e. `x`, with `|z − w| ≤ R`
for `z ∈ A(x)`, `w ∈ B(x)` and `σ`-a.e. `x`, and `σ{x : z ∈ A(x)} ≤ M` for every `z`. Then
`∫ |(f)_{A(x)} − (f)_{B(x)}|^q dσ(x) ≤ a⁻¹ b⁻¹ M ∫_S ∫_S 1_{|z − w| ≤ R} |f(z) − f(w)|^q`. -/
theorem lintegral_setAverage_sub_rpow_le {X : Type*} [MeasurableSpace X] {σ : Measure X}
    [IsFiniteMeasure σ] {A B : X → Set (Vec d)} {a b : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤)
    (hb0 : b ≠ 0) (hbt : b ≠ ⊤) (hA : ∀ x, volume (A x) = a) (hB : ∀ x, volume (B x) = b)
    (hAm : MeasurableSet {p : X × Vec d | p.2 ∈ A p.1})
    (hBm : MeasurableSet {p : X × Vec d | p.2 ∈ B p.1})
    {S : Set (Vec d)} (hS : MeasurableSet S) (hAS : ∀ᵐ x ∂σ, A x ⊆ S) (hBS : ∀ᵐ x ∂σ, B x ⊆ S)
    {R : ℝ} (hR : ∀ᵐ x ∂σ, ∀ z w, z ∈ A x → w ∈ B x → dist z w ≤ R)
    {M : ℝ≥0∞} (hM : ∀ z, σ {x | z ∈ A x} ≤ M) {q : ℝ} (hq : 1 ≤ q) {f : Vec d → ℝ}
    (hf : Continuous f) (hfA : ∀ x, IntegrableOn f (A x)) (hfB : ∀ x, IntegrableOn f (B x)) :
    ∫⁻ x, ‖(⨍ z in A x, f z) - ⨍ w in B x, f w‖ₑ ^ q ∂σ ≤
      a⁻¹ * (b⁻¹ * (M * ∫⁻ z in S, ∫⁻ w in S,
        {p : Vec d × Vec d | dist p.1 p.2 ≤ R}.indicator
          (fun p => ‖f p.1 - f p.2‖ₑ ^ q) (z, w))) := by
  set K : Vec d × Vec d → ℝ≥0∞ := {p : Vec d × Vec d | dist p.1 p.2 ≤ R}.indicator
    (fun p => ‖f p.1 - f p.2‖ₑ ^ q) with hK
  have hKm : Measurable K := by
    refine Measurable.indicator ?_ (isClosed_le continuous_dist continuous_const).measurableSet
    exact ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).measurable.enorm.pow_const _
  set G : Vec d → ℝ≥0∞ := S.indicator fun z => ∫⁻ w in S, K (z, w) with hG
  have hGm : Measurable G := (hKm.lintegral_prod_right' (ν := volume.restrict S)).indicator hS
  have hAx : ∀ x, MeasurableSet (A x) := fun x => hAm.preimage measurable_prodMk_left
  have hBx : ∀ x, MeasurableSet (B x) := fun x => hBm.preimage measurable_prodMk_left
  -- pointwise: Jensen, then the inner integral is at most `G z`
  have hpt : ∀ᵐ x ∂σ, ‖(⨍ z in A x, f z) - ⨍ w in B x, f w‖ₑ ^ q ≤
      a⁻¹ * (b⁻¹ * ∫⁻ z, (A x).indicator G z) := by
    filter_upwards [hAS, hBS, hR] with x hxA hxB hxR
    have hJ := enorm_setAverage_sub_setAverage_rpow_le (by rw [hA]; exact ha0)
      (by rw [hA]; exact hat) (by rw [hB]; exact hb0) (by rw [hB]; exact hbt) hq (hfA x) (hfB x)
    rw [hA, hB] at hJ
    refine hJ.trans ?_
    rw [lintegral_indicator (hAx x)]
    gcongr _ * (_ * ?_)
    refine setLIntegral_mono' (hAx x) fun z hz => ?_
    have hzS : z ∈ S := hxA hz
    rw [hG, indicator_of_mem hzS]
    calc ∫⁻ w in B x, ‖f z - f w‖ₑ ^ q ≤ ∫⁻ w in B x, K (z, w) :=
          setLIntegral_mono' (hBx x) fun w hw => by
            rw [hK, indicator_of_mem (show (z, w) ∈ {p : Vec d × Vec d | dist p.1 p.2 ≤ R} from
              hxR z w hz hw)]
      _ ≤ ∫⁻ w in S, K (z, w) := lintegral_mono_set hxB
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 ha0),
    lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hb0)]
  gcongr
  -- Tonelli
  have hH : Measurable (uncurry fun x z => (A x).indicator G z) := by
    have e : (uncurry fun x z => (A x).indicator G z) =
        {p : X × Vec d | p.2 ∈ A p.1}.indicator (fun p => G p.2) := by
      ext ⟨x, z⟩
      rfl
    rw [e]
    exact (hGm.comp measurable_snd).indicator hAm
  rw [lintegral_lintegral_swap hH.aemeasurable]
  calc ∫⁻ z, ∫⁻ x, (A x).indicator G z ∂σ ≤ ∫⁻ z, G z * M := by
        refine lintegral_mono fun z => ?_
        calc ∫⁻ x, (A x).indicator G z ∂σ = ∫⁻ x, {x | z ∈ A x}.indicator (fun _ => G z) x ∂σ :=
              rfl
          _ ≤ G z * σ {x | z ∈ A x} := lintegral_indicator_const_le _ _
          _ ≤ G z * M := by gcongr; exact hM z
    _ = M * ∫⁻ z in S, ∫⁻ w in S, K (z, w) := by
        rw [lintegral_mul_const _ hGm, mul_comm, hG, lintegral_indicator hS]

/-- **One scale for the cone cubes.** In a chart `U ∩ B_ρ(x₀) = {γ(y') < (Q y)_i}` of the open set
`U`, with `0 < t₀ ≤ ρ/4`, `t = t₀ 2^{-j}`, `μH[d − 1](∂U) < ∞` and
`μH[d − 1](∂U ∩ cube z (2t)) ≤ M` for every `z`, the increments `a_j⁺` on `Γ = ∂U ∩ B_{ρ/4}(x₀)`
satisfy `∫_Γ (a_j⁺)^q dσ ≤ |Q_{j+1}⁺|⁻¹ |Q_j⁺|⁻¹ M ∫_U ∫_U 1_{|z − w| ≤ 3t} |f(z) − f(w)|^q`. -/
theorem lintegral_coneIncrement_rpow_le {U : Set (Vec d)} (hUo : IsOpen U) {x₀ : Vec d} {ρ : ℝ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d}
    {L : ℝ≥0} {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hγ : LipschitzWith L γ)
    (hch : U ∩ Metric.ball x₀ ρ =
      {y ∈ Metric.ball x₀ ρ | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i})
    {t₀ : ℝ} (ht₀ : 0 < t₀) (ht₀ρ : t₀ ≤ ρ / 4)
    (hfin : μH[(d : ℝ) - 1] (frontier U) ≠ ⊤) (j : ℕ) {M : ℝ≥0∞}
    (hM : ∀ z, μH[(d : ℝ) - 1] (frontier U ∩ cube z (2 * (t₀ * (2⁻¹ : ℝ) ^ j))) ≤ M)
    {q : ℝ} (hq : 1 ≤ q) {f : Vec d → ℝ} (hf : Continuous f) :
    ∫⁻ x in frontier U ∩ Metric.ball x₀ (ρ / 4), coneIncrement Q i L t₀ f x j ^ q
        ∂μH[(d : ℝ) - 1] ≤
      (volume (cube (0 : Vec d) (coneRatio d L * (t₀ * (2⁻¹ : ℝ) ^ (j + 1)))))⁻¹ *
        ((volume (cube (0 : Vec d) (coneRatio d L * (t₀ * (2⁻¹ : ℝ) ^ j))))⁻¹ *
          (M * ∫⁻ z in U, ∫⁻ w in U,
            {p : Vec d × Vec d | dist p.1 p.2 ≤ 3 * (t₀ * (2⁻¹ : ℝ) ^ j)}.indicator
              (fun p => ‖f p.1 - f p.2‖ₑ ^ q) (z, w))) := by
  set t := t₀ * (2⁻¹ : ℝ) ^ j with ht
  set s := t₀ * (2⁻¹ : ℝ) ^ (j + 1) with hs
  have hts : s = t / 2 := by rw [hs, ht, pow_succ]; ring
  have htpos : 0 < t := by positivity
  have hspos : 0 < s := by positivity
  set Γ := frontier U ∩ Metric.ball x₀ (ρ / 4) with hΓ
  have hΓm : MeasurableSet Γ :=
    isClosed_frontier.measurableSet.inter Metric.isOpen_ball.measurableSet
  have : IsFiniteMeasure ((μH[(d : ℝ) - 1] : Measure (Vec d)).restrict Γ) :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left))
  have hsub : ∀ {r : ℝ}, 0 < r → r ≤ ρ / 4 →
      ∀ᵐ x ∂(μH[(d : ℝ) - 1] : Measure (Vec d)).restrict Γ, coneCube Q i L x r ⊆ U :=
    fun hr hrρ => ae_restrict_of_forall_mem hΓm fun x hx =>
      coneCube_subset hUo hQ hγ hch hx.1 (Metric.mem_ball.1 hx.2) hr hrρ
  have htρ : t ≤ ρ / 4 := by
    have : (2⁻¹ : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  refine (lintegral_setAverage_sub_rpow_le (σ := (μH[(d : ℝ) - 1] : Measure (Vec d)).restrict Γ)
    (A := fun x => coneCube Q i L x s) (B := fun x => coneCube Q i L x t)
    (volume_cube_ne_zero _ (mul_pos (coneRatio_pos d L) hspos)) (volume_cube_lt_top _ _).ne
    (volume_cube_ne_zero _ (mul_pos (coneRatio_pos d L) htpos)) (volume_cube_lt_top _ _).ne
    (fun x => by simp only [coneCube, volume_cube_eq_ofReal_pow])
    (fun x => by simp only [coneCube, volume_cube_eq_ofReal_pow])
    (isOpen_setOf_mem_coneCube Q i L s).measurableSet
    (isOpen_setOf_mem_coneCube Q i L t).measurableSet hUo.measurableSet
    (hsub hspos (by linarith)) (hsub htpos htρ) (R := 3 * t) ?_ (M := M) ?_ hq hf
    (fun x => continuous_integrableOn_cube hf _ (mul_pos (coneRatio_pos d L) hspos).le)
    (fun x => continuous_integrableOn_cube hf _ (mul_pos (coneRatio_pos d L) htpos).le)).trans'
    le_rfl
  · refine Eventually.of_forall fun x z w hz hw => ?_
    have hz' := coneCube_subset_cube hQ i L x hspos hz
    have hw' := coneCube_subset_cube hQ i L x htpos hw
    refine (dist_pi_le_iff (by positivity)).2 fun l => ?_
    rw [Real.dist_eq]
    obtain ⟨h1, h2⟩ := abs_lt.1 (hz' l)
    obtain ⟨h3, h4⟩ := abs_lt.1 (hw' l)
    rw [abs_le]
    constructor <;> linarith
  · intro z
    rw [Measure.restrict_apply' hΓm]
    refine le_trans (measure_mono ?_) (hM z)
    intro x hx
    obtain ⟨hzx, hxf, -⟩ := hx
    refine ⟨hxf, ?_⟩
    have := coneCube_subset_cube hQ i L x hspos hzx
    rw [mem_cube_comm]
    exact cube_subset_cube_of_le _ (by linarith) this

end QSH
