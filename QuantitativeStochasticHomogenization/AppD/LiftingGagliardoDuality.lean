import QuantitativeStochasticHomogenization.AppD.LiftingFractionalSeminorm
import QuantitativeStochasticHomogenization.AppD.LpTestDuality

/-!
# Appendix D, the observation of Proposition D.5, `α ∉ ℕ`: the Gagliardo seminorm by duality

Part of the filled gap d5l, conjunct F (`α = m + β`, `β ∈ (0, 1)`) of `liftingObservation_statement`
(AKM.txt 30018-30020; FILL ROUTE check lc-chk2 d5l: SOUND), step (F3) of the route: the seminorm
`[G]_{β,q}` is `(1 - β)^{1/q}` times the `L^q` norm on `ℝ^d × ℝ^d` of the quotient
`(G x - G y) / |x - y|^{d/q + β}` (`fractionalSeminorm_eq_lintegral_prod`), which vanishes on the
diagonal; the generic duality `eLpNorm_restrict_le_testSup` on the open set `{x ≠ y}` bounds it by
the pairings with `H ∈ C_c^∞({x ≠ y})`, `‖H‖_{L^{q'}} ≤ 1` (`fractionalSeminorm_le_testSup`); and
each pairing is `∫ G · T H` with `T H (x) = ∫ (κ(x, y) - κ(y, x)) dy`, `κ = H / |x - y|^{d/q + β}`
(`integral_gagliardoQuotient_mul_eq`), a test in `C_c^∞(ℝ^d)` (`contDiff_gagliardoDual`,
`hasCompactSupport_gagliardoDual`; the parametric integral is a convolution with the constant `1`).
The constant `(1 - β)^{1/q}` is that of `fractionalSeminorm` (checked before this step).
-/

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Convolution Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The open set `{(x, y) : x ≠ y}` of `ℝ^d × ℝ^d`. -/
def offDiagonal (d : ℕ) : Set (Vec d × Vec d) := {p | p.1 ≠ p.2}

theorem isOpen_offDiagonal : IsOpen (offDiagonal d) :=
  isOpen_ne_fun continuous_fst continuous_snd

/-- `w ↦ |w|^e` is smooth away from `0`. -/
theorem contDiffAt_euclideanNorm_rpow {w : Vec d} (hw : w ≠ 0) (e : ℝ) :
    ContDiffAt ℝ ∞ (fun w : Vec d => euclideanNorm w ^ e) w := by
  have hsq : ContDiff ℝ ∞ (euclideanSq : Vec d → ℝ) := by
    unfold euclideanSq dot
    fun_prop
  have hpos : 0 < euclideanSq w := by
    have h := euclideanNorm_pos_of_ne_zero hw
    rw [euclideanNorm] at h
    exact Real.sqrt_pos.mp h
  have h1 : ContDiffAt ℝ ∞ (fun w : Vec d => Real.sqrt (euclideanSq w)) w :=
    hsq.contDiffAt.sqrt hpos.ne'
  exact h1.rpow_const_of_ne (Real.sqrt_pos.mpr hpos).ne'

/-- The weighted test `κ(x, y) = H(x, y) / |x - y|^{(d + βq)/q}`. -/
def gagliardoWeight (β q : ℝ) (H : Vec d × Vec d → ℝ) (p : Vec d × Vec d) : ℝ :=
  H p / euclideanNorm (p.1 - p.2) ^ (((d : ℝ) + β * q) / q)

theorem contDiff_gagliardoWeight (β q : ℝ) {H : Vec d × Vec d → ℝ} (hH : ContDiff ℝ ∞ H)
    (hsupp : tsupport H ⊆ offDiagonal d) : ContDiff ℝ ∞ (gagliardoWeight β q H) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases hp : p ∈ tsupport H
  · have hne : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr (hsupp hp)
    have hr : ContDiffAt ℝ ∞ (fun p : Vec d × Vec d =>
        euclideanNorm (p.1 - p.2) ^ (((d : ℝ) + β * q) / q)) p :=
      (contDiffAt_euclideanNorm_rpow hne _).comp p (contDiffAt_fst.sub contDiffAt_snd)
    exact hH.contDiffAt.div hr (Real.rpow_pos_of_pos (euclideanNorm_pos_of_ne_zero hne) _).ne'
  · have h0 : gagliardoWeight β q H =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport H).isOpen_compl.mem_nhds hp] with p' hp'
      simp [gagliardoWeight, image_eq_zero_of_notMem_tsupport hp']
    exact contDiffAt_const.congr_of_eventuallyEq h0

theorem hasCompactSupport_gagliardoWeight (β q : ℝ) {H : Vec d × Vec d → ℝ}
    (hH : HasCompactSupport H) : HasCompactSupport (gagliardoWeight β q H) :=
  hH.mono fun p hp => by
    by_contra h
    exact hp (by simp [gagliardoWeight, Function.notMem_support.mp h])

/-- `x ↦ ∫ K(x, y) dy` is smooth for `K ∈ C_c^∞(ℝ^d × ℝ^d)`: a convolution with the constant `1`
depending smoothly on the parameter `x`. -/
theorem contDiff_integral_snd {K : Vec d × Vec d → ℝ} (hK : ContDiff ℝ ∞ K)
    (hKc : HasCompactSupport K) : ContDiff ℝ ∞ (fun x => ∫ y, K (x, y)) := by
  set g : Vec d → Vec d → ℝ := fun p t => K (p, -t) with hg
  set k : Set (Vec d) := (fun t => -t) '' (Prod.snd '' tsupport K) with hk
  have hkc : IsCompact k := (hKc.isCompact.image continuous_snd).image continuous_neg
  have hgs : ∀ p, ∀ x, p ∈ (univ : Set (Vec d)) → x ∉ k → g p x = 0 := by
    intro p x _ hx
    show K (p, -x) = 0
    exact image_eq_zero_of_notMem_tsupport fun hmem => hx ⟨-x, ⟨(p, -x), hmem, rfl⟩, neg_neg x⟩
  have hgd : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry g) (univ ×ˢ univ) :=
    (hK.comp (contDiff_fst.prodMk contDiff_snd.neg)).contDiffOn
  have h := contDiffOn_convolution_right_with_param_comp (μ := volume)
    (ContinuousLinearMap.lsmul ℝ ℝ) (v := fun _ : Vec d => (0 : Vec d)) contDiffOn_const
    (f := fun _ : Vec d => (1 : ℝ)) isOpen_univ hkc hgs (locallyIntegrable_const 1) hgd
  have heq : (fun x => ((fun _ : Vec d => (1 : ℝ)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g x)
      ((fun _ : Vec d => (0 : Vec d)) x)) = fun x => ∫ y, K (x, y) := by
    funext x
    simp [convolution_def, hg]
  rw [heq] at h
  exact contDiffOn_univ.1 h

/-- The operator `T H (x) = ∫ (κ(x, y) - κ(y, x)) dy` (`κ = gagliardoWeight β q H`). -/
def gagliardoDual (β q : ℝ) (H : Vec d × Vec d → ℝ) (x : Vec d) : ℝ :=
  ∫ y, (gagliardoWeight β q H (x, y) - gagliardoWeight β q H (y, x))

theorem contDiff_gagliardoDual (β q : ℝ) {H : Vec d × Vec d → ℝ} (hH : ContDiff ℝ ∞ H)
    (hHc : HasCompactSupport H) (hsupp : tsupport H ⊆ offDiagonal d) :
    ContDiff ℝ ∞ (gagliardoDual β q H) := by
  have hw := contDiff_gagliardoWeight β q hH hsupp
  have hwc := hasCompactSupport_gagliardoWeight β q hHc
  have hws : ContDiff ℝ ∞ (fun p : Vec d × Vec d => gagliardoWeight β q H p.swap) :=
    hw.comp (contDiff_snd.prodMk contDiff_fst)
  have hwsc : HasCompactSupport (fun p : Vec d × Vec d => gagliardoWeight β q H p.swap) :=
    hwc.comp_homeomorph (Homeomorph.prodComm _ _)
  exact contDiff_integral_snd (hw.sub hws) (hwc.sub hwsc)

theorem hasCompactSupport_gagliardoDual (β q : ℝ) {H : Vec d × Vec d → ℝ}
    (hHc : HasCompactSupport H) : HasCompactSupport (gagliardoDual β q H) := by
  have hwc := hasCompactSupport_gagliardoWeight β q hHc
  set K := tsupport (gagliardoWeight β q H) with hK
  refine HasCompactSupport.intro ((hwc.isCompact.image continuous_fst).union
    (hwc.isCompact.image continuous_snd)) fun x hx => ?_
  have h1 : ∀ y, gagliardoWeight β q H (x, y) = 0 := fun y =>
    image_eq_zero_of_notMem_tsupport fun hm => hx (Or.inl ⟨(x, y), hm, rfl⟩)
  have h2 : ∀ y, gagliardoWeight β q H (y, x) = 0 := fun y =>
    image_eq_zero_of_notMem_tsupport fun hm => hx (Or.inr ⟨(y, x), hm, rfl⟩)
  simp [gagliardoDual, h1, h2]

/-- `G(x) κ(x, y)` is integrable on `ℝ^d × ℝ^d` for `G` locally integrable and `κ` continuous with
compact support. -/
theorem integrable_mul_fst_of_locallyIntegrable {G : Vec d → ℝ} (hG : LocallyIntegrable G volume)
    {κ : Vec d × Vec d → ℝ} (hκ : Continuous κ) (hκc : HasCompactSupport κ) :
    Integrable (fun p : Vec d × Vec d => G p.1 * κ p) (volume.prod volume) := by
  set K₁ := Prod.fst '' tsupport κ with hK₁
  set K₂ := Prod.snd '' tsupport κ with hK₂
  have hK₁c : IsCompact K₁ := hκc.isCompact.image continuous_fst
  have hK₂c : IsCompact K₂ := hκc.isCompact.image continuous_snd
  obtain ⟨M, hM⟩ := hκ.bounded_above_of_compact_support hκc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have h1 : Integrable (K₁.indicator fun x => M * |G x|) volume :=
    IntegrableOn.integrable_indicator (s := K₁) (f := fun x => M * |G x|)
      (((hG.integrableOn_isCompact hK₁c).abs).const_mul M) hK₁c.measurableSet
  have h2 : Integrable (K₂.indicator fun _ => (1 : ℝ)) volume :=
    IntegrableOn.integrable_indicator (integrableOn_const hK₂c.measure_lt_top.ne)
      hK₂c.measurableSet
  refine (h1.mul_prod h2).mono' ((hG.aestronglyMeasurable.comp_quasiMeasurePreserving
    Measure.quasiMeasurePreserving_fst).mul hκ.aestronglyMeasurable) (Eventually.of_forall
      fun p => ?_)
  by_cases hp : p ∈ tsupport κ
  · have hp1 : p.1 ∈ K₁ := ⟨p, hp, rfl⟩
    have hp2 : p.2 ∈ K₂ := ⟨p, hp, rfl⟩
    rw [indicator_of_mem hp1, indicator_of_mem hp2, mul_one, norm_mul, Real.norm_eq_abs,
      mul_comm]
    exact mul_le_mul_of_nonneg_right (hM p) (abs_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hp, mul_zero, norm_zero]
    exact mul_nonneg (indicator_nonneg (fun x _ => by positivity) _)
      (indicator_nonneg (fun _ _ => zero_le_one) _)

/-- **The pairing with the quotient** (Fubini): for `G` locally integrable and
`H ∈ C_c^∞({x ≠ y})`, `∫∫ (G x - G y) / |x - y|^{d/q+β} H(x, y) = ∫ G · T H`. -/
theorem integral_gagliardoQuotient_mul_eq (β q : ℝ) {G : Vec d → ℝ}
    (hG : LocallyIntegrable G volume) {H : Vec d × Vec d → ℝ} (hH : ContDiff ℝ ∞ H)
    (hHc : HasCompactSupport H) (hsupp : tsupport H ⊆ offDiagonal d) :
    ∫ p, gagliardoQuotient β q G p * H p ∂(volume.prod volume) =
      ∫ x, G x * gagliardoDual β q H x := by
  set κ := gagliardoWeight β q H with hκ
  have hκs : Continuous κ := (contDiff_gagliardoWeight β q hH hsupp).continuous
  have hκc : HasCompactSupport κ := hasCompactSupport_gagliardoWeight β q hHc
  have hκs' : Continuous fun p : Vec d × Vec d => κ p.swap := hκs.comp continuous_swap
  have hκc' : HasCompactSupport fun p : Vec d × Vec d => κ p.swap :=
    hκc.comp_homeomorph (Homeomorph.prodComm _ _)
  have hI1 := integrable_mul_fst_of_locallyIntegrable hG hκs hκc
  have hI2 := integrable_mul_fst_of_locallyIntegrable hG hκs' hκc'
  have hI2' : Integrable (fun p : Vec d × Vec d => G p.2 * κ p) (volume.prod volume) := by
    have := hI2.swap
    simpa [Function.comp_def] using this
  have hpt : ∀ p : Vec d × Vec d, gagliardoQuotient β q G p * H p = G p.1 * κ p - G p.2 * κ p := by
    intro p
    simp only [gagliardoQuotient, hκ, gagliardoWeight]
    ring
  simp_rw [hpt]
  rw [integral_sub hI1 hI2']
  have hswap : ∫ p, G p.2 * κ p ∂(volume.prod volume) =
      ∫ p, G p.1 * κ p.swap ∂(volume.prod volume) := by
    rw [← integral_prod_swap (fun p : Vec d × Vec d => G p.2 * κ p)]
    rfl
  rw [hswap, ← integral_sub hI1 hI2,
    integral_prod (fun p : Vec d × Vec d => G p.1 * κ p - G p.1 * κ p.swap) (hI1.sub hI2)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [gagliardoDual, ← hκ, Prod.swap_prod_mk]
  rw [← integral_const_mul]
  congr 1
  funext y
  ring

/-- The quotient of `G ∈ L^1_loc` is locally integrable on `{x ≠ y}`. -/
theorem locallyIntegrableOn_gagliardoQuotient {β q : ℝ} (hβ : 0 < β) (hq : 0 < q) {G : Vec d → ℝ}
    (hG : LocallyIntegrable G volume) :
    LocallyIntegrableOn (gagliardoQuotient β q G) (offDiagonal d) (volume.prod volume) := by
  rw [locallyIntegrableOn_iff isOpen_offDiagonal.isLocallyClosed]
  intro K hKU hK
  rcases K.eq_empty_or_nonempty with hK0 | hKne
  · simp [hK0]
  set r : Vec d × Vec d → ℝ := fun p => euclideanNorm (p.1 - p.2) with hr
  have hrc : Continuous r := euclideanNorm_continuous.comp (continuous_fst.sub continuous_snd)
  obtain ⟨p₀, hp₀K, hp₀⟩ := hK.exists_isMinOn hKne hrc.continuousOn
  set δ := r p₀ with hδ
  have hδ0 : 0 < δ := euclideanNorm_pos_of_ne_zero (sub_ne_zero.mpr (hKU hp₀K))
  set e : ℝ := ((d : ℝ) + β * q) / q with he
  have he0 : 0 < e := by positivity
  -- `G p.1` and `G p.2` on `K`
  have hbox : K ⊆ (Prod.fst '' K) ×ˢ (Prod.snd '' K) := fun p hp => ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
  have hK1 : IsCompact (Prod.fst '' K) := hK.image continuous_fst
  have hK2 : IsCompact (Prod.snd '' K) := hK.image continuous_snd
  have : IsFiniteMeasure (volume.restrict (Prod.fst '' K)) :=
    ⟨by simpa using hK1.measure_lt_top⟩
  have : IsFiniteMeasure (volume.restrict (Prod.snd '' K)) :=
    ⟨by simpa using hK2.measure_lt_top⟩
  have hfst : IntegrableOn (fun p : Vec d × Vec d => G p.1) K (volume.prod volume) := by
    refine IntegrableOn.mono_set ?_ hbox
    rw [IntegrableOn, ← Measure.prod_restrict (Prod.fst '' K) (Prod.snd '' K)]
    exact (hG.integrableOn_isCompact hK1).comp_fst _
  have hsnd : IntegrableOn (fun p : Vec d × Vec d => G p.2) K (volume.prod volume) := by
    refine IntegrableOn.mono_set ?_ hbox
    rw [IntegrableOn, ← Measure.prod_restrict (Prod.fst '' K) (Prod.snd '' K)]
    exact (hG.integrableOn_isCompact hK2).comp_snd _
  refine ((hfst.norm.add hsnd.norm).const_mul (δ ^ e)⁻¹).mono'
    ((aemeasurable_gagliardoQuotient β q
      hG.aestronglyMeasurable.aemeasurable).aestronglyMeasurable.restrict)
    ((ae_restrict_iff' hK.measurableSet).mpr (Eventually.of_forall fun p hp => ?_))
  have hrp : δ ≤ r p := hp₀ hp
  have hrpos : 0 < r p := hδ0.trans_le hrp
  simp only [gagliardoQuotient, Real.norm_eq_abs, abs_div, Pi.add_apply]
  rw [abs_of_pos (Real.rpow_pos_of_pos hrpos _), div_eq_inv_mul]
  exact mul_le_mul (inv_anti₀ (Real.rpow_pos_of_pos hδ0 _) (Real.rpow_le_rpow hδ0.le hrp he0.le))
    (abs_sub _ _) (abs_nonneg _) (inv_nonneg.mpr (Real.rpow_nonneg hδ0.le _))

/-- **(F3) The seminorm by duality on `ℝ^d × ℝ^d`**: for `G ∈ L^q(ℝ^d)`,
`[G]_{β,q} ≤ (1 - β)^{1/q} sup {|∫∫ (G x - G y)/|x - y|^{d/q+β} H| : H ∈ C_c^∞({x ≠ y}),
‖H‖_{L^{q'}} ≤ 1}`. -/
theorem fractionalSeminorm_le_testSup {β q : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hq : 1 < q)
    {G : Vec d → ℝ} (hG : MemLp G (ENNReal.ofReal q) volume) :
    fractionalSeminorm β q G ≤ ENNReal.ofReal ((1 - β) ^ (1 / q)) *
      testSup (volume.prod volume) (offDiagonal d) q (gagliardoQuotient β q G) := by
  have hq0 : 0 < q := by linarith
  have hGl : LocallyIntegrable G volume := hG.locallyIntegrable (by
    rw [ENNReal.one_le_ofReal]; exact hq.le)
  have hsupp : Function.support (gagliardoQuotient β q G) ⊆ offDiagonal d := by
    intro p hp h
    apply hp
    simp only [gagliardoQuotient]
    rw [show p.1 = p.2 from h, sub_self, zero_div]
  have hm := aemeasurable_gagliardoQuotient β q hG.aestronglyMeasurable.aemeasurable
  rw [fractionalSeminorm_eq_lintegral_prod hq0 hG.aestronglyMeasurable.aemeasurable,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by linarith) (by positivity)]
  gcongr
  have hpT : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp0' : ENNReal.ofReal q ≠ 0 := by simp [hq0]
  have : (volume.prod volume : Measure (Vec d × Vec d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hL := eLpNorm_restrict_le_testSup (μ := volume.prod volume) isOpen_offDiagonal hq
    (locallyIntegrableOn_gagliardoQuotient hβ hq0 hGl)
  rw [eLpNorm_restrict_eq_of_support_subset hm.aestronglyMeasurable hsupp,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0' hpT hm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le] at hL
  exact hL

end QSH
