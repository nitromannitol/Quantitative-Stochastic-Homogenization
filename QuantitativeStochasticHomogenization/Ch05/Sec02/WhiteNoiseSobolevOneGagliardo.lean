import QuantitativeStochasticHomogenization.Ch05.Sec02.WhiteNoiseSobolevOneMollify
import QuantitativeStochasticHomogenization.Ch04.Sec06.MollifiedCorrectorLp

/-!
# Proposition 5.14 on `W^{α,1}` tests: the Gagliardo seminorm under mollification

For `h ∈ L¹(ℝ^d)`, `[h]_{W^{σ,1}} = (1 - σ) ‖H_h‖_{L¹(ℝ^d × ℝ^d)}` with the Gagliardo quotient
`H_h(x, y) = (h x - h y) / |x - y|^{d+σ}`, and `H_{ζ_ε ∗ h}(q) = ∫ ζ_ε(z) H_h(q - (z, z)) dz`.
Hence `[ζ_ε ∗ h]_{W^{σ,1}} ≤ [h]_{W^{σ,1}}` and, for `σ < 1`, `[ζ_{ε_n} ∗ h - h]_{W^{σ,1}} → 0`
by continuity of translation in `L¹`, which is in Mathlib
(`MeasureTheory.Lp.instContinuousVAddDomAddAct`, `Mathlib/MeasureTheory/Function/LpSpace/DomAct/
Continuous.lean`). With `tendsto_wkpNorm_mollifierConv_sub`, for `f ∈ W^{α,1}(ℝ^d)` with compact support,
`‖ζ_ε ∗ f‖_{W^{α,1}} ≤ ‖f‖_{W^{α,1}}` and `‖ζ_{ε_n} ∗ f - f‖_{W^{α,1}} → 0`: the Gagliardo part
of the density of smooth functions, the filled gap marked on `tendsto_wkpNorm_mollifierConv_sub`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ} {ε : ℝ}

private theorem isAddHaarMeasure_volume_pair :
    (volume : Measure (Vec d × Vec d)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure _ _

attribute [local instance] isAddHaarMeasure_volume_pair

/-- **Continuity of translation in `L¹(ℝ^d × ℝ^d)`**: `‖H(c + ·) - H‖_{L¹} → 0` as `c → 0`. This is
Mathlib's continuous action of `Xᵈᵃᵃ` on `Lp` (`Lp.instContinuousVAddDomAddAct`). -/
theorem tendsto_eLpNorm_one_translate_pair {H : Vec d × Vec d → ℝ} (hH : Integrable H) :
    Tendsto (fun c : Vec d × Vec d => eLpNorm (fun q => H (c + q) - H q) 1 volume) (𝓝 0)
      (𝓝 0) := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have hm : MemLp H 1 volume := memLp_one_iff_integrable.2 hH
  have := Lp.instContinuousVAddDomAddAct (X := Vec d × Vec d) (M := Vec d × Vec d) (E := ℝ)
    (μ := volume) (p := 1)
  have hc : Continuous fun c : Vec d × Vec d =>
      (DomAddAct.mk c +ᵥ hm.toLp H : Lp ℝ 1 (volume : Measure (Vec d × Vec d))) :=
    continuous_vadd.comp (DomAddAct.continuous_mk.prodMk continuous_const)
  have h := (hc.tendsto 0).edist (tendsto_const_nhds (x := hm.toLp H))
  simp only [DomAddAct.mk_zero, zero_vadd, edist_self] at h
  refine h.congr fun c => ?_
  rw [DomAddAct.mk_vadd_toLp, Lp.edist_toLp_toLp]
  rfl

/-- **The Gagliardo quotient** `(v x - v y) / |x - y|^{d+σ}` on `ℝ^d × ℝ^d`. -/
def gagliardoQuotientOne (σ : ℝ) (v : Vec d → ℝ) (q : Vec d × Vec d) : ℝ :=
  (v q.1 - v q.2) / euclideanNorm (q.1 - q.2) ^ ((d : ℝ) + σ)

theorem measurable_gagliardoQuotientOne {v : Vec d → ℝ} (hv : Measurable v) (σ : ℝ) :
    Measurable (gagliardoQuotientOne σ v) :=
  ((hv.comp measurable_fst).sub (hv.comp measurable_snd)).div
    ((mollifier_continuous_euclideanNorm.measurable.comp
      (measurable_fst.sub measurable_snd)).pow_const _)

theorem aemeasurable_gagliardoQuotientOne {v : Vec d → ℝ} (hv : AEMeasurable v) (σ : ℝ) :
    AEMeasurable (gagliardoQuotientOne σ v) := by
  rw [Measure.volume_eq_prod]
  exact ((hv.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
    (hv.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).div
    ((mollifier_continuous_euclideanNorm.measurable.comp
      (measurable_fst.sub measurable_snd)).pow_const _).aemeasurable

theorem gagliardoQuotientOne_congr_ae {σ : ℝ} {v v' : Vec d → ℝ} (h : v =ᵐ[volume] v') :
    gagliardoQuotientOne σ v =ᵐ[volume] gagliardoQuotientOne σ v' := by
  rw [Measure.volume_eq_prod]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp h,
    Measure.quasiMeasurePreserving_snd.ae_eq_comp h] with q h1 h2
  simp only [gagliardoQuotientOne, Function.comp_apply] at h1 h2 ⊢
  rw [h1, h2]

/-- **The seminorm `[v]_{W^{σ,1}(ℝ^d)}` is `(1 - σ) ‖H_v‖_{L¹(ℝ^d × ℝ^d)}`.** -/
theorem fractionalSeminormOn_univ_one_eq {σ : ℝ} {v : Vec d → ℝ} (hv : AEMeasurable v) :
    fractionalSeminormOn σ 1 univ v =
      ENNReal.ofReal (1 - σ) * eLpNorm (gagliardoQuotientOne σ v) 1 volume := by
  have hG := aemeasurable_gagliardoQuotientOne hv σ
  have hm : AEMeasurable (fun q : Vec d × Vec d => ‖gagliardoQuotientOne σ v q‖ₑ)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hG.enorm
  rw [eLpNorm_one_eq_lintegral_enorm hG.aestronglyMeasurable, Measure.volume_eq_prod,
    lintegral_prod _ hm]
  simp only [fractionalSeminormOn, ENNReal.one_ne_top, ↓reduceIte, ENNReal.toReal_one,
    Real.rpow_one, mul_one, div_one, ENNReal.rpow_one, Measure.restrict_univ]
  refine congrArg _ (lintegral_congr fun x => lintegral_congr fun y => ?_)
  dsimp only [gagliardoQuotientOne]
  rw [Real.enorm_eq_ofReal_abs, abs_div, abs_of_nonneg
    (Real.rpow_nonneg (show 0 ≤ euclideanNorm (x - y) from Real.sqrt_nonneg _) _)]

theorem mollifierConv_eq_integral_comp_sub (h : Vec d → ℝ) (x : Vec d) :
    mollifierConv ε h x = ∫ z, scaledMollifier ε z * h (x - z) := by
  unfold mollifierConv
  rw [← integral_sub_left_eq_self (fun z => scaledMollifier ε z * h (x - z)) volume x]
  simp only [sub_sub_cancel]

theorem integrable_scaledMollifier_mul_comp (hε : 0 < ε) {h : Vec d → ℝ}
    (hh : Integrable h) (x : Vec d) : Integrable (fun z => scaledMollifier ε z * h (x - z)) :=
  (hh.comp_sub_left x).bdd_mul contDiff_scaledMollifier.continuous.aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (scaledMollifier_nonneg hε z)]
      exact scaledMollifier_le hε z)

private theorem integrable_scaledMollifier_mul_gagliardoQuotientOne (hε : 0 < ε) {h : Vec d → ℝ}
    (hh : Integrable h) (σ : ℝ) (q : Vec d × Vec d) :
    Integrable (fun z => scaledMollifier ε z * gagliardoQuotientOne σ h (q - (z, z))) := by
  refine (((integrable_scaledMollifier_mul_comp hε hh q.1).sub
    (integrable_scaledMollifier_mul_comp hε hh q.2)).div_const
      (euclideanNorm (q.1 - q.2) ^ ((d : ℝ) + σ))).congr (Eventually.of_forall fun z => ?_)
  simp only [gagliardoQuotientOne, Prod.fst_sub, Prod.snd_sub, sub_sub_sub_cancel_right,
    Pi.sub_apply]
  ring

/-- **`H_{ζ_ε ∗ h}(q) = ∫ ζ_ε(z) H_h(q - (z, z)) dz`**: the joint shift keeps `x - y`. -/
theorem gagliardoQuotientOne_mollifierConv (hε : 0 < ε) {h : Vec d → ℝ} (hh : Integrable h)
    (σ : ℝ) (q : Vec d × Vec d) :
    gagliardoQuotientOne σ (mollifierConv ε h) q =
      ∫ z, scaledMollifier ε z * gagliardoQuotientOne σ h (q - (z, z)) := by
  rw [gagliardoQuotientOne, mollifierConv_eq_integral_comp_sub, mollifierConv_eq_integral_comp_sub,
    ← integral_sub (integrable_scaledMollifier_mul_comp hε hh _)
      (integrable_scaledMollifier_mul_comp hε hh _), ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [gagliardoQuotientOne, Prod.fst_sub, Prod.snd_sub, sub_sub_sub_cancel_right]
  ring

theorem gagliardoQuotientOne_mollifierConv_sub (hε : 0 < ε) {h : Vec d → ℝ} (hh : Integrable h)
    (σ : ℝ) (q : Vec d × Vec d) :
    gagliardoQuotientOne σ (fun x => mollifierConv ε h x - h x) q =
      ∫ z, scaledMollifier ε z *
        (gagliardoQuotientOne σ h (q - (z, z)) - gagliardoQuotientOne σ h q) := by
  have h1 : gagliardoQuotientOne σ (fun x => mollifierConv ε h x - h x) q =
      gagliardoQuotientOne σ (mollifierConv ε h) q - gagliardoQuotientOne σ h q := by
    simp only [gagliardoQuotientOne]
    ring
  simp only [mul_sub]
  rw [h1, integral_sub (integrable_scaledMollifier_mul_gagliardoQuotientOne hε hh σ q)
    ((integrable_scaledMollifier hε).mul_const _), integral_mul_const, integral_scaledMollifier hε,
    one_mul, gagliardoQuotientOne_mollifierConv hε hh]

private theorem lintegral_ofReal_scaledMollifier (hε : 0 < ε) :
    ∫⁻ z : Vec d, ENNReal.ofReal (scaledMollifier ε z) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_scaledMollifier hε)
    (Eventually.of_forall (scaledMollifier_nonneg hε)), integral_scaledMollifier hε,
    ENNReal.ofReal_one]

private theorem measurable_ofReal_scaledMollifier :
    Measurable fun z : Vec d => ENNReal.ofReal (scaledMollifier ε z) :=
  ENNReal.measurable_ofReal.comp contDiff_scaledMollifier.continuous.measurable

/-- **Minkowski's inequality for the mollifier**: if `F q = ∫ ζ_ε(z) Φ(q, z) dz`, then
`‖F‖_{L¹} ≤ ∫ ζ_ε(z) ‖Φ(·, z)‖_{L¹} dz`. -/
private theorem eLpNorm_le_lintegral_scaledMollifier (hε : 0 < ε)
    {F : Vec d × Vec d → ℝ} {Φ : Vec d × Vec d → Vec d → ℝ}
    (hFm : AEStronglyMeasurable F volume) (hF : ∀ q, F q = ∫ z, scaledMollifier ε z * Φ q z)
    (hΦ : Measurable (Function.uncurry Φ)) :
    eLpNorm F 1 volume ≤ ∫⁻ z, ENNReal.ofReal (scaledMollifier ε z) * ∫⁻ q, ‖Φ q z‖ₑ := by
  rw [eLpNorm_one_eq_lintegral_enorm hFm]
  calc ∫⁻ q, ‖F q‖ₑ
      ≤ ∫⁻ q, ∫⁻ z, ENNReal.ofReal (scaledMollifier ε z) * ‖Φ q z‖ₑ :=
        lintegral_mono fun q => by
          rw [hF q]
          refine (enorm_integral_le_lintegral_enorm _).trans
            (le_of_eq (lintegral_congr fun z => ?_))
          rw [enorm_mul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (scaledMollifier_nonneg hε z)]
    _ = ∫⁻ z, ∫⁻ q, ENNReal.ofReal (scaledMollifier ε z) * ‖Φ q z‖ₑ :=
        lintegral_lintegral_swap
          ((measurable_ofReal_scaledMollifier.comp measurable_snd).mul hΦ.enorm).aemeasurable
    _ = _ := lintegral_congr fun z =>
        lintegral_const_mul _ (hΦ.comp (measurable_id.prodMk measurable_const)).enorm

private theorem measurable_comp_sub_diag {H : Vec d × Vec d → ℝ} (hH : Measurable H) :
    Measurable (Function.uncurry fun (q : Vec d × Vec d) (z : Vec d) => H (q - (z, z))) :=
  hH.comp (continuous_fst.sub (continuous_snd.prodMk continuous_snd)).measurable

theorem eLpNorm_gagliardoQuotientOne_mollifierConv_le (hε : 0 < ε) {h : Vec d → ℝ}
    (hh : Integrable h) (hhm : Measurable h) (σ : ℝ) :
    eLpNorm (gagliardoQuotientOne σ (mollifierConv ε h)) 1 volume ≤
      eLpNorm (gagliardoQuotientOne σ h) 1 volume := by
  have hm := measurable_gagliardoQuotientOne hhm σ
  refine (eLpNorm_le_lintegral_scaledMollifier hε (measurable_gagliardoQuotientOne
    (contDiff_mollifierConv hε hh.locallyIntegrable).continuous.measurable σ).aestronglyMeasurable
    (gagliardoQuotientOne_mollifierConv hε hh σ) (measurable_comp_sub_diag hm)).trans (le_of_eq ?_)
  rw [eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable]
  calc ∫⁻ z, ENNReal.ofReal (scaledMollifier ε z) *
        ∫⁻ q, ‖gagliardoQuotientOne σ h (q - (z, z))‖ₑ
      = ∫⁻ z, ENNReal.ofReal (scaledMollifier ε z) * ∫⁻ q, ‖gagliardoQuotientOne σ h q‖ₑ :=
        lintegral_congr fun z => congrArg _ (by
          simpa only [sub_eq_neg_add] using
            lintegral_add_left_eq_self (fun q => ‖gagliardoQuotientOne σ h q‖ₑ) (-(z, z)))
    _ = _ := by
        rw [lintegral_mul_const _ measurable_ofReal_scaledMollifier,
          lintegral_ofReal_scaledMollifier hε, one_mul]

theorem tendsto_eLpNorm_gagliardoQuotientOne_mollifierConv_sub {h : Vec d → ℝ} (hh : Integrable h)
    (hhm : Measurable h) {σ : ℝ} (hH : eLpNorm (gagliardoQuotientOne σ h) 1 volume ≠ ⊤)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (gagliardoQuotientOne σ (fun x => mollifierConv (ε n) h x - h x)) 1
      volume) atTop (𝓝 0) := by
  have hm := measurable_gagliardoQuotientOne hhm σ
  have hHm : MemLp (gagliardoQuotientOne σ h) 1 volume := lt_top_iff_ne_top.2 hH
  have hHi : Integrable (gagliardoQuotientOne σ h) := memLp_one_iff_integrable.1 hHm
  have hdiag : Tendsto (fun z : Vec d => -((z, z) : Vec d × Vec d)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun z : Vec d => -((z, z) : Vec d × Vec d) :=
      (continuous_id.prodMk continuous_id).neg
    simpa only [Prod.mk_zero_zero, neg_zero] using hc.tendsto 0
  have hT := (tendsto_eLpNorm_one_translate_pair hHi).comp hdiag
  rw [ENNReal.tendsto_nhds_zero] at hT ⊢
  intro η hη
  obtain ⟨δ, hδ, hδT⟩ := Metric.eventually_nhds_iff.1 (hT η hη)
  filter_upwards [hε0.eventually (gt_mem_nhds hδ)] with n hn
  refine (eLpNorm_le_lintegral_scaledMollifier (hε n) (measurable_gagliardoQuotientOne
    ((contDiff_mollifierConv (hε n) hh.locallyIntegrable).continuous.measurable.sub hhm)
      σ).aestronglyMeasurable (gagliardoQuotientOne_mollifierConv_sub (hε n) hh σ)
    ((measurable_comp_sub_diag hm).sub (hm.comp measurable_fst))).trans ?_
  calc ∫⁻ z, ENNReal.ofReal (scaledMollifier (ε n) z) *
        ∫⁻ q, ‖gagliardoQuotientOne σ h (q - (z, z)) - gagliardoQuotientOne σ h q‖ₑ
      ≤ ∫⁻ z, ENNReal.ofReal (scaledMollifier (ε n) z) * η := lintegral_mono fun z => by
        by_cases hz : scaledMollifier (ε n) z = 0
        · simp [hz]
        gcongr
        have hzε : euclideanNorm z < ε n := lt_of_not_ge fun hle =>
          hz (scaledMollifier_eq_zero_of_le (hε n) hle)
        have hzδ : dist z 0 < δ := by
          rw [dist_zero_right]
          exact ((mollifier_norm_le_euclideanNorm z).trans_lt hzε).trans hn
        have := hδT hzδ
        simp only [Function.comp_apply, neg_add_eq_sub] at this
        have hA : AEStronglyMeasurable (fun q => gagliardoQuotientOne σ h (q - (z, z)) -
            gagliardoQuotientOne σ h q) volume :=
          ((hm.comp (measurable_id.sub_const _)).sub hm).aestronglyMeasurable
        exact (eLpNorm_one_eq_lintegral_enorm hA).symm.le.trans this
    _ = η := by
        rw [lintegral_mul_const _ measurable_ofReal_scaledMollifier,
          lintegral_ofReal_scaledMollifier (hε n), one_mul]

/-- **`[ζ_ε ∗ h]_{W^{σ,1}(ℝ^d)} ≤ [h]_{W^{σ,1}(ℝ^d)}`** for `h ∈ L¹`. -/
theorem fractionalSeminormOn_mollifierConv_le (hε : 0 < ε) {h : Vec d → ℝ} (hh : Integrable h)
    (σ : ℝ) :
    fractionalSeminormOn σ 1 univ (mollifierConv ε h) ≤ fractionalSeminormOn σ 1 univ h := by
  set h' := hh.aestronglyMeasurable.mk h
  have hae : h =ᵐ[volume] h' := hh.aestronglyMeasurable.ae_eq_mk
  have hhm : Measurable h' := hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  rw [mollifierConv_congr_ae hae,
    fractionalSeminormOn_univ_one_eq (contDiff_mollifierConv hε
      (hh.congr hae).locallyIntegrable).continuous.aemeasurable,
    fractionalSeminormOn_univ_one_eq hh.aemeasurable,
    eLpNorm_congr_ae (gagliardoQuotientOne_congr_ae (σ := σ) hae)]
  exact mul_le_mul_of_nonneg_left
    (eLpNorm_gagliardoQuotientOne_mollifierConv_le hε (hh.congr hae) hhm σ) bot_le

/-- **`[ζ_{ε_n} ∗ h - h]_{W^{σ,1}(ℝ^d)} → 0`** for `h ∈ L¹` with `[h]_{W^{σ,1}} < ∞`, `σ < 1`. -/
theorem tendsto_fractionalSeminormOn_mollifierConv_sub {h : Vec d → ℝ} (hh : Integrable h) {σ : ℝ}
    (hfin : fractionalSeminormOn σ 1 univ h ≠ ⊤) (hσ : σ < 1) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => fractionalSeminormOn σ 1 univ (fun x => mollifierConv (ε n) h x - h x)) atTop
      (𝓝 0) := by
  set h' := hh.aestronglyMeasurable.mk h
  have hae : h =ᵐ[volume] h' := hh.aestronglyMeasurable.ae_eq_mk
  have hhm : Measurable h' := hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hh' : Integrable h' := hh.congr hae
  have hc : ENNReal.ofReal (1 - σ) ≠ 0 := (ENNReal.ofReal_pos.2 (sub_pos.2 hσ)).ne'
  have hH : eLpNorm (gagliardoQuotientOne σ h') 1 volume ≠ ⊤ := by
    rw [fractionalSeminormOn_univ_one_eq hh.aemeasurable,
      eLpNorm_congr_ae (gagliardoQuotientOne_congr_ae (σ := σ) hae)] at hfin
    exact fun htop => hfin (by rw [htop, ENNReal.mul_top hc])
  have key := ENNReal.Tendsto.const_mul
    (tendsto_eLpNorm_gagliardoQuotientOne_mollifierConv_sub hh' hhm hH hε hε0)
    (Or.inr (ENNReal.ofReal_ne_top (r := 1 - σ)))
  rw [mul_zero] at key
  refine key.congr fun n => ?_
  have hae' : (fun x => mollifierConv (ε n) h' x - h' x) =ᵐ[volume]
      (fun x => mollifierConv (ε n) h x - h x) := by
    filter_upwards [hae] with x hx
    rw [mollifierConv_congr_ae hae, hx]
  rw [fractionalSeminormOn_univ_one_eq (v := fun x => mollifierConv (ε n) h x - h x)
    ((contDiff_mollifierConv (hε n)
      hh.locallyIntegrable).continuous.aemeasurable.sub hh.aemeasurable),
    eLpNorm_congr_ae (gagliardoQuotientOne_congr_ae (σ := σ) hae')]

theorem wAlphaOneNorm_congr {α : ℝ} {g g' : List (Fin d) → Vec d → ℝ}
    (h : ∀ l : List (Fin d), l.length ≤ ⌊α⌋₊ → g l = g' l) :
    wAlphaOneNorm α g = wAlphaOneNorm α g' := by
  have hw : ∀ j ∈ Finset.range (⌊α⌋₊ + 1), ∀ w : Fin j → Fin d,
      g (List.ofFn w) = g' (List.ofFn w) := fun j hj w =>
    h _ (by rw [List.length_ofFn]; exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  have hk : wkpNorm univ 1 ⌊α⌋₊ g = wkpNorm univ 1 ⌊α⌋₊ g' :=
    Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun w _ => by rw [hw j hj w]
  unfold wAlphaOneNorm fractionalSobolevNormOn
  split_ifs
  · exact hk
  · rw [hk]
    exact congrArg _ (Finset.sum_congr rfl fun w _ => by rw [h _ List.length_ofFn.le])

/-- **Young's inequality on `W^{α,1}(ℝ^d)`**: `‖ζ_ε ∗ g‖_{W^{α,1}} ≤ ‖g‖_{W^{α,1}}`. -/
theorem wAlphaOneNorm_mollifierConv_le (hε : 0 < ε) {α : ℝ} {f : Vec d → ℝ}
    {g : List (Fin d) → Vec d → ℝ} (hg : IsWAlphaOne α f g) :
    wAlphaOneNorm α (fun l => mollifierConv ε (g l)) ≤ wAlphaOneNorm α g := by
  have hk := hg.isWkp
  unfold wAlphaOneNorm fractionalSobolevNormOn
  split_ifs
  · exact wkpNorm_mollifierConv_le hε hk
  · exact add_le_add (wkpNorm_mollifierConv_le hε hk) (Finset.sum_le_sum fun w _ =>
      fractionalSeminormOn_mollifierConv_le hε (hk.integrable List.length_ofFn.le) _)

/-- **`‖ζ_{ε_n} ∗ g - g‖_{W^{α,1}(ℝ^d)} → 0`** for `ε_n → 0`: the `W^{⌊α⌋,1}` part by
`tendsto_wkpNorm_mollifierConv_sub` (the density mark is there), the Gagliardo part by
`tendsto_fractionalSeminormOn_mollifierConv_sub`. -/
theorem tendsto_wAlphaOneNorm_mollifierConv_sub {α : ℝ} {f : Vec d → ℝ}
    {g : List (Fin d) → Vec d → ℝ} (hg : IsWAlphaOne α f g) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => wAlphaOneNorm α (fun l x => mollifierConv (ε n) (g l) x - g l x)) atTop
      (𝓝 0) := by
  have hk := hg.isWkp
  unfold wAlphaOneNorm fractionalSobolevNormOn
  split_ifs with h
  · exact tendsto_wkpNorm_mollifierConv_sub hk hε hε0
  · have hfrac : IsWkαp univ 1 ⌊α⌋₊ (α - ⌊α⌋₊) f g := by
      simpa only [IsWAlphaOne, h, ↓reduceIte] using hg
    have hσ : α - ⌊α⌋₊ < 1 := by linarith [Nat.lt_floor_add_one α]
    have := (tendsto_wkpNorm_mollifierConv_sub hk hε hε0).add (tendsto_finsetSum Finset.univ
      fun w _ => tendsto_fractionalSeminormOn_mollifierConv_sub
        (hk.integrable List.length_ofFn.le) (hfrac.2 w).ne hσ hε hε0)
    simpa only [Finset.sum_const_zero, add_zero] using this

/-- **The mollified tests do not increase the norm**: `‖ζ_ε ∗ f‖_{W^{α,1}} ≤ ‖f‖_{W^{α,1}}`. -/
theorem wAlphaOneNorm_mollifiedTest_le (hε : 0 < ε) {α : ℝ} {f : Vec d → ℝ}
    {g : List (Fin d) → Vec d → ℝ} (hg : IsWAlphaOne α f g) (hfc : HasCompactSupport f) :
    wAlphaOneNorm α (fun l => listDerivative l (mollifiedTest ε f)) ≤ wAlphaOneNorm α g := by
  rw [wAlphaOneNorm_congr fun l hl => listDerivative_mollifiedTest hε hg hfc hl]
  exact wAlphaOneNorm_mollifierConv_le hε hg

/-- **The mollified tests converge in `W^{α,1}(ℝ^d)`**: `‖ζ_{ε_n} ∗ f - f‖_{W^{α,1}} → 0`. -/
theorem tendsto_wAlphaOneNorm_mollifiedTest_sub {α : ℝ} {f : Vec d → ℝ}
    {g : List (Fin d) → Vec d → ℝ} (hg : IsWAlphaOne α f g) (hfc : HasCompactSupport f)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => wAlphaOneNorm α
      (fun l x => listDerivative l (mollifiedTest (ε n) f) x - g l x)) atTop (𝓝 0) := by
  refine (tendsto_wAlphaOneNorm_mollifierConv_sub hg hε hε0).congr fun n =>
    (wAlphaOneNorm_congr fun l hl => ?_).symm
  rw [listDerivative_mollifiedTest (hε n) hg hfc hl]

end QSH.WhiteNoise
