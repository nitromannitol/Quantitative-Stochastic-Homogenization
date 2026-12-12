import Mathlib

/-!
# The `L^q` norm tested against smooth compactly supported functions

A generic duality statement used for the observation of the proof of Proposition D.5
(`AppD/LiftingObservationInteger.lean`): for `q ∈ (1, ∞)`, an open set `U` of a finite-dimensional
real normed space with an additive Haar measure `μ`, and `G` locally integrable on `U`,
`‖G‖_{L^q(U)} ≤ sup {|∫ G h dμ| : h ∈ C_c^∞(U), ‖h‖_{L^{q/(q-1)}} ≤ 1}`, both sides in `[0, ∞]`
(`eLpNorm_restrict_le_testSup`). It is stated once, generically, so that it applies on `ℝ^d`
and on open subsets of `ℝ^d × ℝ^d`.

The proof: a bounded measurable `ψ` with compact support in `U` is approximated by its
mollifications `ρ_ε ∗ ψ ∈ C_c^∞(U)` (almost everywhere, with a common bound and a common compact
support), which gives `|∫ G ψ| ≤ S ‖ψ‖_{L^{q'}}` for the supremum `S`
(`abs_integral_mul_le_testSup_of_bounded`); then `ψ = sgn(G) |G|^{q-1}` truncated to
`{|G| ≤ n} ∩ K_n`, `K_n` compact sets exhausting `U`, and monotone convergence.
-/

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ContDiff Convolution

noncomputable section

namespace QSH

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The supremum of `|∫ G h dμ|` over `h ∈ C_c^∞(U)` with `‖h‖_{L^{q/(q-1)}(μ)} ≤ 1`. -/
def testSup (μ : Measure E) (U : Set E) (q : ℝ) (G : E → ℝ) : ℝ≥0∞ :=
  ⨆ h : {h : E → ℝ // ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ U ∧
      eLpNorm h (ENNReal.ofReal (q / (q - 1))) μ ≤ 1},
    ENNReal.ofReal |∫ x, G x * h.1 x ∂μ|

omit [FiniteDimensional ℝ E] in
/-- **Scaling**: `|∫ G h| ≤ S ‖h‖_{L^{q'}}` for every `h ∈ C_c^∞(U)`. -/
theorem ofReal_abs_integral_mul_le_testSup {U : Set E} {q : ℝ} (hq : 1 < q) (G : E → ℝ)
    {h : E → ℝ} (hh : ContDiff ℝ ∞ h) (hch : HasCompactSupport h) (hU : tsupport h ⊆ U) :
    ENNReal.ofReal |∫ x, G x * h x ∂μ| ≤
      testSup μ U q G * eLpNorm h (ENNReal.ofReal (q / (q - 1))) μ := by
  set p' := ENNReal.ofReal (q / (q - 1)) with hp'
  have hq1 : 0 < q - 1 := by linarith
  have hp'0 : p' ≠ 0 := by
    rw [hp']
    exact (ENNReal.ofReal_pos.mpr (div_pos (by linarith) hq1)).ne'
  have hmem : MemLp h p' μ := hh.continuous.memLp_of_hasCompactSupport hch
  set a := eLpNorm h p' μ with ha
  have hatop : a ≠ ⊤ := hmem.eLpNorm_ne_top
  by_cases ha0 : a = 0
  · have hz : h =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff hp'0).mp ha0
    have hI : ∫ x, G x * h x ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hz] with x hx
      simp [hx]
    simp [hI]
  · set c : ℝ := (a.toReal)⁻¹ with hc
    have hapos : 0 < a.toReal := ENNReal.toReal_pos ha0 hatop
    have hc0 : 0 < c := inv_pos.mpr hapos
    have hadm : ContDiff ℝ ∞ (c • h) ∧ HasCompactSupport (c • h) ∧ tsupport (c • h) ⊆ U ∧
        eLpNorm (c • h) p' μ ≤ 1 := by
      refine ⟨hh.const_smul c, hch.smul_left,
        fun x hx => hU (tsupport_smul_subset_right (fun _ => c) h hx), ?_⟩
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_pos hc0, hc,
        ENNReal.ofReal_inv_of_pos hapos, ENNReal.ofReal_toReal hatop, ← ha,
        ENNReal.inv_mul_cancel ha0 hatop]
    have h1 : ENNReal.ofReal |∫ x, G x * (c • h) x ∂μ| ≤ testSup μ U q G :=
      le_iSup (fun h : {h : E → ℝ // ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ U ∧
        eLpNorm h p' μ ≤ 1} => ENNReal.ofReal |∫ x, G x * h.1 x ∂μ|) ⟨c • h, hadm⟩
    have hint : ∫ x, G x * (c • h) x ∂μ = c * ∫ x, G x * h x ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hint, abs_mul, abs_of_pos hc0, ENNReal.ofReal_mul hc0.le] at h1
    have hca : ENNReal.ofReal c * a = 1 := by
      rw [hc, ENNReal.ofReal_inv_of_pos hapos, ENNReal.ofReal_toReal hatop,
        ENNReal.inv_mul_cancel ha0 hatop]
    calc ENNReal.ofReal |∫ x, G x * h x ∂μ|
        = a * (ENNReal.ofReal c * ENNReal.ofReal |∫ x, G x * h x ∂μ|) := by
          rw [← mul_assoc, mul_comm a, hca, one_mul]
      _ ≤ a * testSup μ U q G := mul_le_mul' le_rfl h1
      _ = testSup μ U q G * a := mul_comm _ _

/-- The mollification of a bounded function with support in `K` is bounded by the same bound. -/
theorem abs_normed_convolution_le {φ : ContDiffBump (0 : E)} {ψ : E → ℝ} {M : ℝ}
    (hψm : AEStronglyMeasurable ψ μ) (hψ : ∀ x, |ψ x| ≤ M) (x : E) :
    |(φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ψ) x| ≤ M := by
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hM : 0 ≤ M := (abs_nonneg _).trans (hψ x)
  have hint : Integrable (fun t => φ.normed μ t * ψ (x - t)) μ := by
    refine (φ.integrable_normed).mul_bdd (c := M) ?_ ?_
    · exact hψm.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_left μ x)
    · exact Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hψ _
  calc |∫ t, φ.normed μ t * ψ (x - t) ∂μ|
      ≤ ∫ t, |φ.normed μ t * ψ (x - t)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ t, φ.normed μ t * M ∂μ := by
        refine integral_mono hint.abs (φ.integrable_normed.mul_const M) fun t => ?_
        simp only
        rw [abs_mul, abs_of_nonneg (φ.nonneg_normed t)]
        exact mul_le_mul_of_nonneg_left (hψ _) (φ.nonneg_normed t)
    _ = M := by rw [integral_mul_const, φ.integral_normed, one_mul]

/-- The support of the mollification of `ψ` with support in `K` is in the `rOut`-thickening. -/
theorem support_normed_convolution_subset {φ : ContDiffBump (0 : E)} {ψ : E → ℝ} {K : Set E}
    (hψK : ∀ x, x ∉ K → ψ x = 0) :
    Function.support (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ψ) ⊆
      thickening φ.rOut K := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hx
  rw [φ.support_normed_eq] at ha
  have hbK : b ∈ K := by
    by_contra hb'
    exact hb (hψK b hb')
  refine mem_thickening_iff.mpr ⟨b, hbK, ?_⟩
  rw [dist_eq_norm, add_sub_cancel_right]
  simpa using ha

/-- **Bounded functions**: `|∫ G ψ| ≤ S ‖ψ‖_{L^{q'}}` for `ψ` measurable, bounded, vanishing
outside a compact `K ⊆ U`, and `G` locally integrable on `U`. -/
theorem abs_integral_mul_le_testSup_of_bounded {U : Set E} (hU : IsOpen U) {q : ℝ} (hq : 1 < q)
    {G : E → ℝ} (hG : LocallyIntegrableOn G U μ) {ψ : E → ℝ} (hψm : AEStronglyMeasurable ψ μ)
    {M : ℝ} (hψ : ∀ x, |ψ x| ≤ M) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U)
    (hψK : ∀ x, x ∉ K → ψ x = 0) :
    ENNReal.ofReal |∫ x, G x * ψ x ∂μ| ≤
      testSup μ U q G * eLpNorm ψ (ENNReal.ofReal (q / (q - 1))) μ := by
  set p' := ENNReal.ofReal (q / (q - 1)) with hp'
  have hq1 : 0 < q - 1 := by linarith
  have hp'pos : 0 < q / (q - 1) := div_pos (by linarith) hq1
  have hM : 0 ≤ M := (abs_nonneg _).trans (hψ 0)
  -- a compact neighbourhood `K' = cthickening δ K ⊆ U`
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  set K' := cthickening δ K with hK'
  have hK'c : IsCompact K' := hK.cthickening
  have hGK' : IntegrableOn G K' μ := hG.integrableOn_compact_subset hδU hK'c
  -- the mollifiers, radii `δ / (n + 2)`
  set r : ℕ → ℝ := fun n => δ / (n + 2) with hr
  have hr0 : ∀ n, 0 < r n := fun n => div_pos hδ (by positivity)
  let φ : ℕ → ContDiffBump (0 : E) := fun n =>
    ⟨r n / 2, r n, half_pos (hr0 n), half_lt_self (hr0 n)⟩
  have hrlt : ∀ n, r n < δ := fun n => by
    simp only [hr]
    rw [div_lt_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  set ψn : ℕ → E → ℝ := fun n => (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ψ
    with hψn
  have hψloc : LocallyIntegrable ψ μ := by
    refine (Integrable.locallyIntegrable ?_)
    refine (integrableOn_iff_integrable_of_support_subset (s := K) ?_).mp ?_
    · intro x hx
      by_contra h'
      exact hx (hψK x h')
    · exact Measure.integrableOn_of_bounded (M := M) hK.measure_lt_top.ne hψm
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hψ x)
  -- properties of the mollifications
  have hsupp : ∀ n x, x ∉ K' → ψn n x = 0 := by
    intro n x hx
    by_contra h'
    have hx' := support_normed_convolution_subset (μ := μ) (φ := φ n) hψK h'
    exact hx (thickening_subset_cthickening_of_le (hrlt n).le K hx')
  have hsmooth : ∀ n, ContDiff ℝ ∞ (ψn n) := fun n =>
    ((φ n).hasCompactSupport_normed).contDiff_convolution_left _ (φ n).contDiff_normed hψloc
  have hcpt : ∀ n, HasCompactSupport (ψn n) := fun n =>
    HasCompactSupport.intro hK'c (fun x hx => hsupp n x hx)
  have htsupp : ∀ n, tsupport (ψn n) ⊆ U := fun n =>
    (closure_minimal (fun x hx => by
      by_contra h'
      exact hx (hsupp n x h')) isClosed_cthickening).trans hδU
  have hbd : ∀ n x, |ψn n x| ≤ M := fun n x => abs_normed_convolution_le hψm hψ x
  have hae : ∀ᵐ x ∂μ, Tendsto (fun n => ψn n x) atTop (𝓝 (ψ x)) := by
    refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) ?_ ?_ hψloc
    · have h : Tendsto (fun n : ℕ => δ / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        refine tendsto_const_nhds.div_atTop ?_
        exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
      exact h
    · exact Eventually.of_forall fun n => by
        change r n ≤ 2 * (r n / 2)
        linarith
  -- the inequality for each mollification
  have hn : ∀ n, ENNReal.ofReal |∫ x, G x * ψn n x ∂μ| ≤ testSup μ U q G * eLpNorm (ψn n) p' μ :=
    fun n => ofReal_abs_integral_mul_le_testSup hq G (hsmooth n) (hcpt n) (htsupp n)
  -- the limit of the left side
  have hindK' : ∀ n x, ψn n x = K'.indicator (ψn n) x := fun n x => by
    by_cases hx : x ∈ K'
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hsupp n x hx]
  have hψK' : ∀ x, ψ x = K'.indicator ψ x := fun x => by
    by_cases hx : x ∈ K'
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hψK x (fun h => hx (self_subset_cthickening K h))]
  have hL : Tendsto (fun n => ∫ x, G x * ψn n x ∂μ) atTop (𝓝 (∫ x, G x * ψ x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => K'.indicator (fun x => |G x| * M) x)
      ?_ ?_ ?_ ?_
    · intro n
      have heq : (fun x => G x * ψn n x) = K'.indicator (fun x => G x * ψn n x) := by
        funext x
        by_cases hx : x ∈ K'
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx, hsupp n x hx, mul_zero]
      rw [heq, aestronglyMeasurable_indicator_iff isClosed_cthickening.measurableSet]
      exact hGK'.1.mul (hsmooth n).continuous.aestronglyMeasurable
    · exact (show IntegrableOn (fun x => |G x| * M) K' μ
        from hGK'.abs.mul_const M).integrable_indicator
        isClosed_cthickening.measurableSet
    · intro n
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs]
      by_cases hx : x ∈ K'
      · rw [indicator_of_mem hx, abs_mul]
        exact mul_le_mul_of_nonneg_left (hbd n x) (abs_nonneg _)
      · rw [indicator_of_notMem hx, hsupp n x hx, mul_zero, abs_zero]
    · filter_upwards [hae] with x hx
      exact tendsto_const_nhds.mul hx
  -- the limit of the right side
  have hp'pos' : 0 < p'.toReal := by rw [hp', ENNReal.toReal_ofReal hp'pos.le]; exact hp'pos
  have hR : Tendsto (fun n => eLpNorm (ψn n) p' μ) atTop (𝓝 (eLpNorm ψ p' μ)) := by
    have hp'0 : p' ≠ 0 := by rw [hp']; exact (ENNReal.ofReal_pos.mpr hp'pos).ne'
    have e : ∀ n, eLpNorm (ψn n) p' μ = (∫⁻ x, ‖ψn n x‖ₑ ^ p'.toReal ∂μ) ^ (1 / p'.toReal) :=
      fun n => eLpNorm_eq_lintegral_rpow_enorm_toReal hp'0 ENNReal.ofReal_ne_top
        (hsmooth n).continuous.aestronglyMeasurable
    rw [show (fun n => eLpNorm (ψn n) p' μ) = fun n =>
        (∫⁻ x, ‖ψn n x‖ₑ ^ p'.toReal ∂μ) ^ (1 / p'.toReal) from funext e,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp'0 ENNReal.ofReal_ne_top hψm]
    refine (ENNReal.continuous_rpow_const.tendsto _).comp ?_
    refine tendsto_lintegral_of_dominated_convergence
      (K'.indicator fun _ => ENNReal.ofReal M ^ p'.toReal) (fun n => ?_) (fun n => ?_) ?_ ?_
    · exact ((hsmooth n).continuous.measurable.enorm.pow_const _)
    · refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ K'
      · rw [indicator_of_mem hx]
        refine ENNReal.rpow_le_rpow ?_ hp'pos'.le
        rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hbd n x)
      · show ‖ψn n x‖ₑ ^ p'.toReal ≤ _
        rw [indicator_of_notMem hx, hsupp n x hx, enorm_zero, ENNReal.zero_rpow_of_pos hp'pos']
    · rw [lintegral_indicator isClosed_cthickening.measurableSet, setLIntegral_const]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp'pos'.le ENNReal.ofReal_ne_top)
        hK'c.measure_lt_top.ne
    · filter_upwards [hae] with x hx
      exact ((ENNReal.continuous_rpow_const.comp continuous_enorm).tendsto _).comp hx
  -- pass to the limit
  by_cases hψ0 : eLpNorm ψ p' μ = 0
  · have hp'0 : p' ≠ 0 := by rw [hp']; exact (ENNReal.ofReal_pos.mpr hp'pos).ne'
    have hz : ψ =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff hp'0).mp hψ0
    have hI : ∫ x, G x * ψ x ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hz] with x hx
      simp [hx]
    simp [hI]
  by_cases hStop : testSup μ U q G = ⊤
  · rw [hStop, ENNReal.top_mul hψ0]
    exact le_top
  refine le_of_tendsto_of_tendsto' ?_ (ENNReal.Tendsto.const_mul hR (Or.inr hStop)) hn
  exact ((ENNReal.continuous_ofReal.comp continuous_abs).tendsto _).comp hL

/-- `a (a |a|^{q-2}) = |a|^q` and `|a |a|^{q-2}| = |a|^{q-1}` for `q > 1`. -/
theorem mul_mul_abs_rpow_sub_two {q : ℝ} (hq : 1 < q) (a : ℝ) :
    a * (a * |a| ^ (q - 2)) = |a| ^ q ∧ |a * |a| ^ (q - 2)| = |a| ^ (q - 1) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [Real.zero_rpow (by linarith : q ≠ 0), Real.zero_rpow (by linarith : q - 1 ≠ 0)]
  · have hpos : 0 < |a| := abs_pos.mpr ha
    constructor
    · rw [← mul_assoc, ← sq, ← sq_abs, ← Real.rpow_natCast, ← Real.rpow_add hpos]
      norm_num
    · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) _),
        ← Real.rpow_one_add' (abs_nonneg a) (by linarith)]
      congr 1
      ring

/-- The compact sets `K_n = B̄(0, n) \ (1/(n+1))`-neighbourhood of `Uᶜ`, exhausting `U`. -/
def exhaustSet (U : Set E) (n : ℕ) : Set E :=
  closedBall (0 : E) n ∩ (thickening (1 / ((n : ℝ) + 1)) Uᶜ)ᶜ

omit [MeasurableSpace E] [BorelSpace E] in
theorem isCompact_exhaustSet (U : Set E) (n : ℕ) : IsCompact (exhaustSet U n) :=
  (isCompact_closedBall _ _).inter_right isOpen_thickening.isClosed_compl

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem exhaustSet_subset (U : Set E) (n : ℕ) : exhaustSet U n ⊆ U := by
  intro x hx
  by_contra h
  exact hx.2 (self_subset_thickening (by positivity) _ h)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem exhaustSet_mono (U : Set E) {m n : ℕ} (hmn : m ≤ n) : exhaustSet U m ⊆ exhaustSet U n := by
  intro x hx
  refine ⟨closedBall_subset_closedBall (by exact_mod_cast hmn) hx.1, fun h => hx.2 ?_⟩
  refine thickening_mono ?_ _ h
  have : (m : ℝ) ≤ n := by exact_mod_cast hmn
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem exists_mem_exhaustSet {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    ∃ N, ∀ n, N ≤ n → x ∈ exhaustSet U n := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge ‖x‖
  refine ⟨max N₁ N₂, fun n hn => ⟨?_, ?_⟩⟩
  · rw [mem_closedBall, dist_zero_right]
    exact hN₂.trans (by exact_mod_cast (le_max_right _ _).trans hn)
  · intro h
    obtain ⟨z, hz, hdz⟩ := mem_thickening_iff.mp h
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by have : (N₁ : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
            linarith)
    exact hz (hball (by rw [mem_ball, dist_comm]; linarith))

/-- **The `L^q` norm tested against `C_c^∞(U)`**: for `q ∈ (1, ∞)`, `U` open and `G` locally
integrable on `U`, `‖G‖_{L^q(U)} ≤ sup {|∫ G h| : h ∈ C_c^∞(U), ‖h‖_{L^{q/(q-1)}} ≤ 1}` in
`[0, ∞]`. -/
theorem eLpNorm_restrict_le_testSup {U : Set E} (hU : IsOpen U) {q : ℝ} (hq : 1 < q)
    {G : E → ℝ} (hG : LocallyIntegrableOn G U μ) :
    eLpNorm G (ENNReal.ofReal q) (μ.restrict U) ≤ testSup μ U q G := by
  set S := testSup μ U q G with hS
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hUm : MeasurableSet U := hU.measurableSet
  -- a measurable version of `G` on `U`
  have hGm : AEStronglyMeasurable G (μ.restrict U) := hG.aestronglyMeasurable
  set G' := hGm.mk G with hG'
  have hG'm : StronglyMeasurable G' := hGm.stronglyMeasurable_mk
  have hGG' : ∀ᵐ x ∂μ, x ∈ U → G x = G' x := (ae_restrict_iff' hUm).mp hGm.ae_eq_mk
  -- the sets `A n` and the functions `ψ n`
  set A : ℕ → Set E := fun n => exhaustSet U n ∩ {x | |G' x| ≤ n} with hA
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    (isCompact_exhaustSet U n).isClosed.measurableSet.inter
      (measurableSet_le hG'm.measurable.abs measurable_const)
  have hAmono : Monotone A := fun m n hmn => inter_subset_inter (exhaustSet_mono U hmn)
    fun x (hx : |G' x| ≤ m) => (show |G' x| ≤ n from hx.trans (by exact_mod_cast hmn))
  set J : ℕ → ℝ≥0∞ := fun n => ∫⁻ x, (A n).indicator (fun x => ‖G' x‖ₑ ^ q) x ∂μ with hJ
  -- each `J n ≤ S ^ q`
  have hJS : ∀ n, J n ≤ S ^ q := by
    intro n
    set ψ : E → ℝ := (A n).indicator (fun x => G' x * |G' x| ^ (q - 2)) with hψ
    have hψm : AEStronglyMeasurable ψ μ :=
      ((hG'm.measurable.mul
        ((continuous_abs.measurable.comp hG'm.measurable).pow_const _)).indicator
        (hAm n)).aestronglyMeasurable
    have hψb : ∀ x, |ψ x| ≤ (n : ℝ) ^ (q - 1) := by
      intro x
      by_cases hx : x ∈ A n
      · rw [hψ, indicator_of_mem hx, (mul_mul_abs_rpow_sub_two hq (G' x)).2]
        exact Real.rpow_le_rpow (abs_nonneg _) hx.2 hq1.le
      · rw [hψ, indicator_of_notMem hx, abs_zero]
        positivity
    have hψK : ∀ x, x ∉ exhaustSet U n → ψ x = 0 := fun x hx =>
      indicator_of_notMem (fun h => hx h.1) _
    have hmain := abs_integral_mul_le_testSup_of_bounded hU hq hG hψm hψb
      (isCompact_exhaustSet U n) (exhaustSet_subset U n) hψK
    -- the left side is `J n`
    have hGψ : (fun x => G x * ψ x) =ᵐ[μ] (A n).indicator (fun x => |G' x| ^ q) := by
      filter_upwards [hGG'] with x hx
      by_cases hxA : x ∈ A n
      · rw [hψ, indicator_of_mem hxA, indicator_of_mem hxA,
          hx (exhaustSet_subset U n hxA.1), (mul_mul_abs_rpow_sub_two hq (G' x)).1]
      · rw [hψ, indicator_of_notMem hxA, indicator_of_notMem hxA, mul_zero]
    have hJfin : J n ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ((n : ℝ≥0∞) ^ q) * μ (exhaustSet U n)) ?_ ?_
      · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0.le (ENNReal.natCast_ne_top n))
          (isCompact_exhaustSet U n).measure_lt_top.ne
      · calc J n ≤ ∫⁻ x, (exhaustSet U n).indicator (fun _ => (n : ℝ≥0∞) ^ q) x ∂μ := by
              refine lintegral_mono fun x => ?_
              by_cases hxA : x ∈ A n
              · rw [indicator_of_mem hxA, indicator_of_mem hxA.1]
                refine ENNReal.rpow_le_rpow ?_ hq0.le
                rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_natCast]
                exact ENNReal.ofReal_le_ofReal hxA.2
              · rw [indicator_of_notMem hxA]
                exact bot_le
          _ = _ := by
              rw [lintegral_indicator (isCompact_exhaustSet U n).isClosed.measurableSet,
                setLIntegral_const]
    have hint : ∫ x, G x * ψ x ∂μ = (J n).toReal := by
      rw [integral_congr_ae hGψ, integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun x =>
          indicator_nonneg (fun x _ => Real.rpow_nonneg (abs_nonneg (G' x)) q) x)
        (show Measurable ((A n).indicator (fun x => |G' x| ^ q)) from
          ((continuous_abs.measurable.comp hG'm.measurable).pow_const q).indicator
            (hAm n)).aestronglyMeasurable]
      congr 1
      simp only [hJ]
      refine lintegral_congr fun x => ?_
      by_cases hxA : x ∈ A n
      · rw [indicator_of_mem hxA, indicator_of_mem hxA, Real.enorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
      · rw [indicator_of_notMem hxA, indicator_of_notMem hxA, ENNReal.ofReal_zero]
    -- the right side is `S J n^{(q-1)/q}`
    have hp'0 : 0 < q / (q - 1) := div_pos hq0 hq1
    have hnorm : eLpNorm ψ (ENNReal.ofReal (q / (q - 1))) μ = J n ^ ((q - 1) / q) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp'0).ne'
        ENNReal.ofReal_ne_top hψm,
        ENNReal.toReal_ofReal hp'0.le, one_div_div]
      congr 1
      refine lintegral_congr fun x => ?_
      by_cases hxA : x ∈ A n
      · rw [hψ, indicator_of_mem hxA, indicator_of_mem hxA, Real.enorm_eq_ofReal_abs,
          (mul_mul_abs_rpow_sub_two hq (G' x)).2, Real.enorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hp'0.le,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le, ← Real.rpow_mul (abs_nonneg _)]
        congr 2
        field_simp
      · rw [hψ, indicator_of_notMem hxA, indicator_of_notMem hxA, enorm_zero,
          ENNReal.zero_rpow_of_pos hp'0]
    rw [hint, hnorm, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hJfin] at hmain
    -- conclude `J n ≤ S ^ q`
    by_cases hJ0 : J n = 0
    · rw [hJ0]
      exact bot_le
    have hsplit : J n = J n ^ (1 / q) * J n ^ ((q - 1) / q) := by
      rw [← ENNReal.rpow_add _ _ hJ0 hJfin,
        show 1 / q + (q - 1) / q = (1 : ℝ) by field_simp; ring, ENNReal.rpow_one]
    have hpos : J n ^ ((q - 1) / q) ≠ 0 :=
      (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hJ0) hJfin).ne'
    have hfin : J n ^ ((q - 1) / q) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (div_nonneg hq1.le hq0.le) hJfin
    have hmain' : J n ^ (1 / q) * J n ^ ((q - 1) / q) ≤ S * J n ^ ((q - 1) / q) := by
      rw [← hsplit]
      exact hmain
    have h1 : J n ^ (1 / q) ≤ S := by
      calc J n ^ (1 / q) = J n ^ (1 / q) * J n ^ ((q - 1) / q) * (J n ^ ((q - 1) / q))⁻¹ := by
            rw [mul_assoc, ENNReal.mul_inv_cancel hpos hfin, mul_one]
        _ ≤ S * J n ^ ((q - 1) / q) * (J n ^ ((q - 1) / q))⁻¹ := mul_le_mul' hmain' le_rfl
        _ = S := by rw [mul_assoc, ENNReal.mul_inv_cancel hpos hfin, mul_one]
    calc J n = (J n ^ (1 / q)) ^ q := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
      _ ≤ S ^ q := ENNReal.rpow_le_rpow h1 hq0.le
  -- monotone convergence
  have hlim : ∫⁻ x in U, ‖G x‖ₑ ^ q ∂μ = ⨆ n, J n := by
    rw [← lintegral_iSup (fun n => ((hG'm.measurable.enorm.pow_const q).indicator (hAm n)))
      (fun m n hmn x => indicator_le_indicator_of_subset (hAmono hmn) (fun _ => bot_le) x),
      ← lintegral_indicator hUm]
    refine lintegral_congr_ae ?_
    filter_upwards [hGG'] with x hx
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU, hx hxU]
      obtain ⟨N, hN⟩ := exists_mem_exhaustSet hU hxU
      obtain ⟨N', hN'⟩ := exists_nat_ge |G' x|
      refine le_antisymm ?_ (iSup_le fun n => indicator_le_self _ _ x)
      refine le_iSup_of_le (max N N') ?_
      rw [indicator_of_mem (show x ∈ A (max N N') from ⟨hN _ (le_max_left _ _),
        show |G' x| ≤ (max N N' : ℕ) from hN'.trans (by exact_mod_cast le_max_right _ _)⟩)]
    · rw [indicator_of_notMem hxU]
      refine (iSup_eq_bot.mpr fun n => ?_).symm
      exact indicator_of_notMem (fun h => hxU (exhaustSet_subset U n h.1)) _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
    ENNReal.ofReal_ne_top hGm,
    ENNReal.toReal_ofReal hq0.le, hlim]
  calc (⨆ n, J n) ^ (1 / q) ≤ (S ^ q) ^ (1 / q) :=
        ENNReal.rpow_le_rpow (iSup_le hJS) (by positivity)
    _ = S := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

end QSH
