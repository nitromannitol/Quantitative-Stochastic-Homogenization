import QuantitativeStochasticHomogenization.AppC.GehringIntegration
import QuantitativeStochasticHomogenization.AppC.BallLebesgueDifferentiation
import QuantitativeStochasticHomogenization.AppC.VitaliCovering
import QuantitativeStochasticHomogenization.Ch08.Sec02.Statements
import Mathlib.Topology.MetricSpace.Snowflaking

/-!
# Gehring's lemma on parabolic cylinders

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.2: the global parabolic Meyers estimate (8.17) is cited from [7, Prop. B.2]; its proof
by the parabolic Gehring route needs Gehring's lemma on parabolic cylinders. This file proves it in
the global form (for the zero extension of a function to `ℝ^d × ℝ`, all cylinders):

if `g ∈ L²(ℝ^d × ℝ)` and, for every centered parabolic cylinder
`C_r(x, t) = B_r(x) × (t - r², t + r²)`,
`‖g‖_{L̲²(C_r)} ≤ K (‖g‖_{L̲^q(C_{Lr})} + ‖f‖_{L̲²(C_{Lr})})` with `1 ≤ q < 2`, `K, L ≥ 1`,
then `∫ |g|^{2+ε} ≤ C ∫ |f|^{2+ε}` for every `ε ∈ (0, δ]`, with `δ, C` depending on
`(q, K, L, d)` (`parabolicGehring`).

The proof is the one of Lemma C.4 (`AppC/GehringLemma.lean`), on parabolic cylinders and without
the localization: the Lebesgue differentiation theorem along parabolic cylinders comes from the
doubling measure on `ℝ^d × ℝ` with the metric `max(|x - y|_∞, |t - s|^{1/2})`, written with the
snowflaking of the time axis (`ParabolicTimeAxis`, `parabolicMeasure`); a stopping radius among the
dyadic radii and the Vitali covering lemma give the level set estimate (`parabolicLevelSet_estimate`);
the layer cake formula with the truncation `|g| ∧ m` and the absorption give the bound.
The book does not prove this lemma (ruling RULING-8-2, item 7: any standard proof).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Centered parabolic cylinders -/

/-- The centered parabolic cylinder `C_r(x, t) = B_r(x) × (t - r², t + r²)`, space first. -/
def centeredCylinder (z : Vec d × ℝ) (r : ℝ) : Set (Vec d × ℝ) :=
  ball z.1 r ×ˢ Ioo (z.2 - r ^ 2) (z.2 + r ^ 2)

theorem isOpen_centeredCylinder (z : Vec d × ℝ) (r : ℝ) : IsOpen (centeredCylinder z r) :=
  (isOpen_ball_vitali z.1 r).prod isOpen_Ioo

theorem measurableSet_centeredCylinder (z : Vec d × ℝ) (r : ℝ) :
    MeasurableSet (centeredCylinder z r) :=
  (isOpen_centeredCylinder z r).measurableSet

theorem mem_centeredCylinder_self (z : Vec d × ℝ) {r : ℝ} (hr : 0 < r) :
    z ∈ centeredCylinder z r :=
  ⟨mem_ball_self_of_pos z.1 hr, by linarith [pow_pos hr 2], by linarith [pow_pos hr 2]⟩

theorem centeredCylinder_mono (z : Vec d × ℝ) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    centeredCylinder z r ⊆ centeredCylinder z s := by
  rintro y ⟨hy1, hy2, hy3⟩
  have h2 : r ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hr hrs 2
  refine ⟨?_, by linarith, by linarith⟩
  change euclideanNorm (y.1 - z.1) < s
  exact lt_of_lt_of_le hy1 hrs

/-- Two meeting cylinders `C_a(z)`, `C_b(w)` with `a ≤ 2b` satisfy `C_a(z) ⊆ C_{5b}(w)`. -/
theorem centeredCylinder_subset_of_inter {z w : Vec d × ℝ} {a b : ℝ} (hab : a ≤ 2 * b)
    (h : (centeredCylinder z a ∩ centeredCylinder w b).Nonempty) :
    centeredCylinder z a ⊆ centeredCylinder w (5 * b) := by
  obtain ⟨p, ⟨hp1, hp2, hp3⟩, hp4, hp5, hp6⟩ := h
  change euclideanNorm (p.1 - z.1) < a at hp1
  change euclideanNorm (p.1 - w.1) < b at hp4
  have ha0 : 0 < a := lt_of_le_of_lt (euclideanNorm_nonneg' _) hp1
  have hb0 : 0 < b := lt_of_le_of_lt (euclideanNorm_nonneg' _) hp4
  have ha2 : a ^ 2 ≤ 4 * b ^ 2 := by nlinarith
  have h25 : (5 * b) ^ 2 = 25 * b ^ 2 := by ring
  rintro y ⟨hy1, hy2, hy3⟩
  change euclideanNorm (y.1 - z.1) < a at hy1
  refine ⟨?_, ?_, ?_⟩
  · change euclideanNorm (y.1 - w.1) < 5 * b
    have h1 := euclideanNorm_sub_le_add y.1 z.1 w.1
    have h2 := euclideanNorm_sub_le_add z.1 p.1 w.1
    have h3 := euclideanNorm_sub_comm' z.1 p.1
    linarith
  · rw [h25]; nlinarith
  · rw [h25]; nlinarith

/-- The volume of the unit cylinder, `2 |B_1|`. -/
def cylinderUnitVolume (d : ℕ) : ℝ≥0∞ :=
  volume (PDE.euclideanBall (0 : Vec d) 1) * 2

theorem cylinderUnitVolume_ne_zero : cylinderUnitVolume d ≠ 0 := by
  have h := volume_ball_ne_zero' (0 : Vec d) one_pos
  rw [volume_ball_eq_unit (0 : Vec d) one_pos, one_pow, ENNReal.ofReal_one, one_mul] at h
  exact mul_ne_zero h two_ne_zero

theorem cylinderUnitVolume_ne_top : cylinderUnitVolume d ≠ ⊤ := by
  have h := volume_ball_ne_top' (0 : Vec d) 1
  rw [volume_ball_eq_unit (0 : Vec d) one_pos, one_pow, ENNReal.ofReal_one, one_mul] at h
  exact ENNReal.mul_ne_top h ENNReal.ofNat_ne_top

theorem volume_centeredCylinder (z : Vec d × ℝ) {r : ℝ} (hr : 0 < r) :
    volume (centeredCylinder z r) = ENNReal.ofReal (r ^ (d + 2)) * cylinderUnitVolume d := by
  rw [centeredCylinder, Measure.volume_eq_prod, Measure.prod_prod, volume_ball_eq_unit z.1 hr,
    Real.volume_Ioo, cylinderUnitVolume,
    show z.2 + r ^ 2 - (z.2 - r ^ 2) = 2 * r ^ 2 by ring, ENNReal.ofReal_mul (by norm_num),
    pow_add, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
  ring

theorem volume_centeredCylinder_ne_zero (z : Vec d × ℝ) {r : ℝ} (hr : 0 < r) :
    volume (centeredCylinder z r) ≠ 0 := by
  rw [volume_centeredCylinder z hr]
  exact mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' cylinderUnitVolume_ne_zero

theorem volume_centeredCylinder_ne_top (z : Vec d × ℝ) {r : ℝ} (hr : 0 < r) :
    volume (centeredCylinder z r) ≠ ⊤ := by
  rw [volume_centeredCylinder z hr]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top cylinderUnitVolume_ne_top

/-! ## Lebesgue points along parabolic cylinders -/

/-- The time axis with the metric `|t - s|^{1/2}`. -/
abbrev ParabolicTimeAxis : Type := Metric.Snowflaking ℝ (1 / 2) (by norm_num) (by norm_num)

instance : MeasurableSpace ParabolicTimeAxis := borel ParabolicTimeAxis

instance : BorelSpace ParabolicTimeAxis := ⟨rfl⟩

/-- `ℝ^d × ℝ` with the parabolic metric `max(|x - y|_∞, |t - s|^{1/2})`. -/
def toParabolic : Vec d × ℝ ≃ᵐ Vec d × ParabolicTimeAxis :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
    (Metric.Snowflaking.homeomorph : ParabolicTimeAxis ≃ₜ ℝ).symm.toMeasurableEquiv

theorem toParabolic_apply (z : Vec d × ℝ) :
    toParabolic z = (z.1, Metric.Snowflaking.toSnowflaking z.2) := rfl

/-- The Lebesgue measure of `ℝ^d × ℝ` on the parabolic metric space. -/
def parabolicMeasure (d : ℕ) : Measure (Vec d × ParabolicTimeAxis) :=
  Measure.map toParabolic volume

theorem preimage_toParabolic_closedBall (z : Vec d × ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    toParabolic ⁻¹' Metric.closedBall (toParabolic z) ρ =
      Metric.closedBall z.1 ρ ×ˢ Metric.closedBall z.2 (ρ ^ 2) := by
  rw [toParabolic_apply z, ← closedBall_prod_same]
  ext x
  have h := Set.ext_iff.mp (Metric.Snowflaking.preimage_toSnowflaking_closedBall
    (Metric.Snowflaking.toSnowflaking z.2 : ParabolicTimeAxis) hρ) x.2
  simp only [mem_preimage, Metric.Snowflaking.ofSnowflaking_toSnowflaking] at h
  simp only [mem_preimage, mem_prod, toParabolic_apply, h,
    show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num, Real.rpow_two]

theorem parabolicMeasure_closedBall (p : Vec d × ParabolicTimeAxis) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    parabolicMeasure d (Metric.closedBall p ρ) = ENNReal.ofReal ((2 * ρ) ^ d * (2 * ρ ^ 2)) := by
  rw [parabolicMeasure, MeasurableEquiv.map_apply, ← toParabolic.apply_symm_apply p,
    preimage_toParabolic_closedBall _ hρ, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_pi_closedBall _ hρ, Real.volume_closedBall, Fintype.card_fin,
    ← ENNReal.ofReal_mul (by positivity)]

instance : IsLocallyFiniteMeasure (parabolicMeasure d) :=
  ⟨fun p => ⟨_, Metric.closedBall_mem_nhds p one_pos, by
    rw [parabolicMeasure_closedBall p zero_le_one]; exact ENNReal.ofReal_lt_top⟩⟩

instance : IsUnifLocDoublingMeasure (parabolicMeasure d) where
  exists_measure_closedBall_le_mul'' := by
    refine ⟨2 ^ (d + 2), eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) p => le_of_eq ?_⟩
    rw [parabolicMeasure_closedBall p (by positivity), parabolicMeasure_closedBall p hε.le,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    rw [mul_pow (2 : ℝ) (2 * ε) d]
    ring

theorem setAverage_parabolicMeasure (B : Set (Vec d × ParabolicTimeAxis))
    (G : Vec d × ParabolicTimeAxis → ℝ) :
    ⨍ y in B, G y ∂parabolicMeasure d = ⨍ x in toParabolic ⁻¹' B, G (toParabolic x) := by
  rw [parabolicMeasure, setAverage_eq, setAverage_eq, measureReal_def, measureReal_def,
    MeasurableEquiv.map_apply, toParabolic.measurableEmbedding.restrict_map, integral_map_equiv]

/-- The average of a nonnegative function over `s ⊆ t` is at most `|t|/|s|` times its average
over `t` (space-time sets). -/
theorem setAverage_le_mul_setAverage_of_subset_spaceTime {s t : Set (Vec d × ℝ)} (hst : s ⊆ t)
    (hs : 0 < volume.real s) (htfin : volume t ≠ ⊤) {h : Vec d × ℝ → ℝ} (hh : ∀ x, 0 ≤ h x)
    (hint : IntegrableOn h t) :
    ⨍ x in s, h x ∂volume ≤ (volume.real t / volume.real s) * ⨍ x in t, h x ∂volume := by
  have ht : 0 < volume.real t := hs.trans_le (measureReal_mono hst htfin)
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have h1 : ∫ x in s, h x ≤ ∫ x in t, h x :=
    setIntegral_mono_set hint (Eventually.of_forall fun x => hh x) (Eventually.of_forall hst)
  calc (volume.real s)⁻¹ * ∫ x in s, h x ≤ (volume.real s)⁻¹ * ∫ x in t, h x :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hs.le)
    _ = volume.real t / volume.real s * ((volume.real t)⁻¹ * ∫ x in t, h x) := by
        field_simp

theorem volume_real_centeredCylinder (z : Vec d × ℝ) {r : ℝ} (hr : 0 < r) :
    volume.real (centeredCylinder z r) =
      r ^ d * (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal * (2 * r ^ 2) := by
  rw [measureReal_def, centeredCylinder, Measure.volume_eq_prod, Measure.prod_prod,
    ENNReal.toReal_mul, ← measureReal_def, volume_real_ball_eq_unit z.1 hr, Real.volume_Ioo,
    show z.2 + r ^ 2 - (z.2 - r ^ 2) = 2 * r ^ 2 by ring, ENNReal.toReal_ofReal (by positivity)]

/-- **Lebesgue differentiation along parabolic cylinders**: for an integrable `f`, almost every
`z` satisfies `⨍_{C_ρ(z)} |f - f(z)| → 0` as `ρ → 0⁺`. -/
theorem ae_tendsto_cylinderAverage_abs_sub {f : Vec d × ℝ → ℝ} (hf : Integrable f) :
    ∀ᵐ z, Tendsto (fun ρ => ⨍ y in centeredCylinder z ρ, |f y - f z|) (𝓝[>] 0) (𝓝 0) := by
  set F : Vec d × ParabolicTimeAxis → ℝ := f ∘ (toParabolic (d := d)).symm with hF
  have hFf : F ∘ toParabolic = f := by
    funext z; simp [hF]
  have hFi : Integrable F (parabolicMeasure d) := by
    rw [parabolicMeasure, integrable_map_equiv, hFf]
    exact hf
  have hL := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (μ := parabolicMeasure d)
    hFi.locallyIntegrable 1
  change ∀ᵐ x ∂(Measure.map toParabolic volume), _ at hL
  rw [toParabolic.measurableEmbedding.ae_map_iff] at hL
  filter_upwards [hL] with z hz
  have hc := hz (l := 𝓝[>] (0 : ℝ)) (fun _ => toParabolic z) id tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact Metric.mem_closedBall_self (by simp only [id, one_mul]; linarith))
  set ω := (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal with hω
  have hω0 : 0 < ω := PDE.volume_euclideanBall_toReal_pos 0 one_pos
  have hc' := hc.const_mul ((2 : ℝ) ^ d / ω)
  rw [mul_zero] at hc'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc' ?_ ?_
  · filter_upwards with ρ
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (integral_nonneg fun y => abs_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    have hP := preimage_toParabolic_closedBall z hρ.le
    have hPfin : volume (Metric.closedBall z.1 ρ ×ˢ Metric.closedBall z.2 (ρ ^ 2)) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne
    have hsub : centeredCylinder z ρ ⊆
        Metric.closedBall z.1 ρ ×ˢ Metric.closedBall z.2 (ρ ^ 2) := by
      rintro y ⟨hy1, hy2, hy3⟩
      refine ⟨ball_subset_metric_closedBall z.1 ρ hy1, ?_⟩
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith
    have : IsFiniteMeasure
        (volume.restrict (Metric.closedBall z.1 ρ ×ˢ Metric.closedBall z.2 (ρ ^ 2))) :=
      isFiniteMeasure_restrict.mpr hPfin
    have hint : IntegrableOn (fun y => |f y - f z|)
        (Metric.closedBall z.1 ρ ×ˢ Metric.closedBall z.2 (ρ ^ 2)) :=
      (hf.integrableOn.sub (integrable_const _)).abs
    have hpos : 0 < volume.real (centeredCylinder z ρ) := by
      rw [volume_real_centeredCylinder z hρ]; positivity
    have h := setAverage_le_mul_setAverage_of_subset_spaceTime hsub hpos hPfin
      (fun y => abs_nonneg (f y - f z)) hint
    have hratio : volume.real (Metric.closedBall z.1 ρ ×ˢ Metric.closedBall z.2 (ρ ^ 2)) /
        volume.real (centeredCylinder z ρ) = (2 : ℝ) ^ d / ω := by
      rw [volume_real_centeredCylinder z hρ, measureReal_def, Measure.volume_eq_prod,
        Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
        volume_real_metric_closedBall z.1 hρ.le, measureReal_def, Real.volume_closedBall,
        ENNReal.toReal_ofReal (by positivity), mul_pow, ← hω]
      field_simp
    rw [hratio] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    rw [setAverage_parabolicMeasure]
    simp only [id]
    rw [hP]
    simp only [Real.norm_eq_abs]
    congr 1

/-- At almost every point `z`, every level `l < |f(z)|` is exceeded by the averages of `|f|`
over all small cylinders `C_ρ(z)`. -/
theorem ae_eventually_lt_cylinderAverage_abs {f : Vec d × ℝ → ℝ} (hf : Integrable f) :
    ∀ᵐ z, ∀ l : ℝ, l < |f z| → ∀ᶠ ρ in 𝓝[>] 0, l < ⨍ y in centeredCylinder z ρ, |f y| := by
  filter_upwards [ae_tendsto_cylinderAverage_abs_sub hf] with z hz l hl
  have hev := hz (Iio_mem_nhds (sub_pos.mpr hl))
  filter_upwards [hev, self_mem_nhdsWithin] with ρ hρ (hρpos : 0 < ρ)
  have hρ' : ⨍ y in centeredCylinder z ρ, |f y - f z| < |f z| - l := hρ
  have hpos : 0 < volume.real (centeredCylinder z ρ) := by
    rw [volume_real_centeredCylinder z hρpos]
    have := PDE.volume_euclideanBall_toReal_pos (0 : Vec d) one_pos
    positivity
  have : IsFiniteMeasure (volume.restrict (centeredCylinder z ρ)) :=
    isFiniteMeasure_restrict.mpr (volume_centeredCylinder_ne_top z hρpos)
  have hint1 : IntegrableOn (fun y => |f y|) (centeredCylinder z ρ) := hf.abs.integrableOn
  have hint2 : IntegrableOn (fun y => |f y - f z|) (centeredCylinder z ρ) :=
    (hf.integrableOn.sub (integrable_const _)).abs
  have hmono : ∫ y in centeredCylinder z ρ, (|f z| - |f y - f z|) ≤
      ∫ y in centeredCylinder z ρ, |f y| := by
    refine integral_mono ((integrable_const _).sub hint2) hint1 fun y => ?_
    have := abs_sub_abs_le_abs_sub (f z) (f y)
    rw [abs_sub_comm (f z) (f y)] at this
    linarith
  rw [integral_sub (integrable_const _) hint2, setIntegral_const, smul_eq_mul] at hmono
  rw [setAverage_eq, smul_eq_mul] at hρ' ⊢
  have h2 : (volume.real (centeredCylinder z ρ))⁻¹ * (volume.real (centeredCylinder z ρ) * |f z| -
      ∫ y in centeredCylinder z ρ, |f y - f z|) ≤
        (volume.real (centeredCylinder z ρ))⁻¹ * ∫ y in centeredCylinder z ρ, |f y| :=
    mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hpos.le)
  rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at h2
  linarith

/-! ## Normalized norms on cylinders -/

theorem spaceTimeMeanLpNorm_eq {V : Set (Vec d × ℝ)} {s : ℝ} (hs : 0 < s)
    {h : Vec d × ℝ → ℝ} (hh : Measurable h) :
    spaceTimeMeanLpNorm V (ENNReal.ofReal s) h =
      ((volume V)⁻¹ * ∫⁻ x in V, ‖h x‖ₑ ^ s) ^ (1 / s) := by
  rw [spaceTimeMeanLpNorm, eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hs)
    ENNReal.ofReal_ne_top hh.aestronglyMeasurable, lintegral_smul_measure,
    ENNReal.toReal_ofReal hs.le, smul_eq_mul]

theorem ofReal_lt_meanPow_iff {s c : ℝ} (hs : 0 < s) (hc : 0 ≤ c) {V I : ℝ≥0∞} (hV0 : V ≠ 0)
    (hVt : V ≠ ⊤) :
    ENNReal.ofReal c < (V⁻¹ * I) ^ (1 / s) ↔ ENNReal.ofReal (c ^ s) * V < I := by
  rw [← ENNReal.div_eq_inv_mul, ← ENNReal.lt_div_iff_mul_lt (Or.inl hV0) (Or.inl hVt)]
  have : ENNReal.ofReal c = ENNReal.ofReal (c ^ s) ^ (1 / s) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul hc,
      mul_one_div_cancel hs.ne', Real.rpow_one]
  rw [this, ENNReal.rpow_lt_rpow_iff (by positivity)]

/-- **One branch of the reverse Hölder inequality**: if `‖h‖_{L̲^s(W)} > c` with `s ≥ 1`, then
`|W| ≤ 2 c^{-s} ∫_{W ∩ {4|h| > c}} |h|^s`. -/
theorem volume_le_of_lt_meanPow {s c : ℝ} (hs : 1 ≤ s) (hc : 0 < c) {W : Set (Vec d × ℝ)}
    (hW0 : volume W ≠ 0) (hWt : volume W ≠ ⊤) {h : Vec d × ℝ → ℝ}
    (hh : Measurable h)
    (hlt : ENNReal.ofReal c < ((volume W)⁻¹ * ∫⁻ x in W, ‖h x‖ₑ ^ s) ^ (1 / s)) :
    volume W ≤ ENNReal.ofReal (2 * c ^ (-s)) * ∫⁻ x in W ∩ {x | c < 4 * |h x|}, ‖h x‖ₑ ^ s := by
  have hs0 : 0 < s := by linarith
  rw [ofReal_lt_meanPow_iff hs0 hc.le hW0 hWt] at hlt
  set S : Set (Vec d × ℝ) := {x | c < 4 * |h x|} with hS
  have hSm : MeasurableSet S := measurableSet_lt measurable_const (measurable_const.mul hh.abs)
  set J := ∫⁻ x in W ∩ S, ‖h x‖ₑ ^ s with hJ
  -- `∫_W |h|^s ≤ J + (c/4)^s |W|`
  have hsplit : ∫⁻ x in W, ‖h x‖ₑ ^ s ≤ J + ENNReal.ofReal ((c / 4) ^ s) * volume W := by
    have hpt : ∀ x, ‖h x‖ₑ ^ s ≤ S.indicator (fun x => ‖h x‖ₑ ^ s) x +
        ENNReal.ofReal ((c / 4) ^ s) := by
      intro x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]; exact le_self_add
      · rw [indicator_of_notMem hx, zero_add, enorm_rpow_eq_ofReal _ hs0.le]
        have hx' : 4 * |h x| ≤ c := not_lt.mp hx
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow (abs_nonneg _) (by linarith) hs0.le)
    calc ∫⁻ x in W, ‖h x‖ₑ ^ s
        ≤ ∫⁻ x in W, (S.indicator (fun x => ‖h x‖ₑ ^ s) x + ENNReal.ofReal ((c / 4) ^ s)) :=
          lintegral_mono hpt
      _ = J + ENNReal.ofReal ((c / 4) ^ s) * volume W := by
          rw [lintegral_add_right _ measurable_const, lintegral_indicator hSm,
            Measure.restrict_restrict hSm, inter_comm, setLIntegral_const, mul_comm]
  by_cases hJt : J = ⊤
  · rw [hJt, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  have hV : volume W = ENNReal.ofReal (volume W).toReal := (ENNReal.ofReal_toReal hWt).symm
  have hJ' : J = ENNReal.ofReal J.toReal := (ENNReal.ofReal_toReal hJt).symm
  have hlt2 := hlt.trans_le hsplit
  rw [hV, hJ', ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)] at hlt2
  have hlt3 := ((ENNReal.ofReal_lt_ofReal_iff').mp hlt2).1
  set v := (volume W).toReal
  set j := J.toReal
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  have hc4 : (c / 4) ^ s ≤ c ^ s / 4 := by
    rw [Real.div_rpow hc.le (by norm_num)]
    have h4 : (4 : ℝ) ≤ 4 ^ s := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hs
    have hcs : 0 < c ^ s := Real.rpow_pos_of_pos hc s
    exact div_le_div_of_nonneg_left hcs.le (by norm_num) h4
  have hcs : 0 < c ^ s := Real.rpow_pos_of_pos hc s
  have hkey : c ^ s * v ≤ 2 * j := by nlinarith [mul_le_mul_of_nonneg_right hc4 hv0]
  rw [hV, hJ', ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_neg hc.le]
  calc v = (c ^ s)⁻¹ * (c ^ s * v) := by field_simp
    _ ≤ (c ^ s)⁻¹ * (2 * j) := mul_le_mul_of_nonneg_left hkey (inv_nonneg.mpr hcs.le)
    _ = 2 * (c ^ s)⁻¹ * j := by ring

/-! ## The level set estimate -/

theorem ofReal_mul_volume_lt_of_lt_setAverage {V : Set (Vec d × ℝ)} (hVt : volume V ≠ ⊤)
    {h : Vec d × ℝ → ℝ} (hh : IntegrableOn h V) (hh0 : ∀ x, 0 ≤ h x) {l : ℝ} (hl : 0 ≤ l)
    (hlt : l < ⨍ x in V, h x) :
    ENNReal.ofReal l * volume V < ∫⁻ x in V, ENNReal.ofReal (h x) := by
  rw [setAverage_eq, smul_eq_mul] at hlt
  have hv : 0 < volume.real V := by
    rcases (measureReal_nonneg (μ := volume) (s := V)).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', inv_zero, zero_mul] at hlt; linarith
  have hI : l * volume.real V < ∫ x in V, h x := by
    have := mul_lt_mul_of_pos_left hlt hv
    rwa [← mul_assoc, mul_inv_cancel₀ hv.ne', one_mul, mul_comm] at this
  rw [← ofReal_integral_eq_lintegral_ofReal hh (Eventually.of_forall hh0),
    show volume V = ENNReal.ofReal (volume.real V) from (ENNReal.ofReal_toReal hVt).symm,
    ← ENNReal.ofReal_mul hl]
  exact (ENNReal.ofReal_lt_ofReal_iff (by nlinarith)).mpr hI

theorem enorm_rpow_two_eq (x : ℝ) : ‖x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal |x ^ 2| := by
  rw [enorm_rpow_eq_ofReal _ (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two, sq_abs, abs_of_nonneg (sq_nonneg x)]

/-- **The level set estimate.** Under the reverse Hölder inequality on every centered cylinder,
for every `λ > 0`,
`∫_{|g| > λ} g² ≤ c₁ λ^{2-q} ∫_{8K|g| > λ} |g|^q + c₁ ∫_{8K|f| > λ} f²`. The stopping radius
is the largest dyadic radius `2^k` with `⨍_{C_{2^k}(z)} g² > λ²`; the Vitali covering lemma sums
the bounds over a disjoint subfamily. -/
theorem parabolicLevelSet_estimate {q K L : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2) (hK : 1 ≤ K)
    (hL : 1 ≤ L) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ f g : Vec d × ℝ → ℝ, Measurable f → Measurable g → MemLp g 2 volume →
      (∀ (z : Vec d × ℝ) (r : ℝ), 0 < r →
        spaceTimeMeanLpNorm (centeredCylinder z r) 2 g ≤ ENNReal.ofReal K *
          (spaceTimeMeanLpNorm (centeredCylinder z (L * r)) (ENNReal.ofReal q) g +
            spaceTimeMeanLpNorm (centeredCylinder z (L * r)) 2 f)) →
      ∀ l : ℝ, 0 < l →
        ∫⁻ x in {x | l < |g x|}, ‖g x‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (c₁ * l ^ (2 - q)) * (∫⁻ x in {x | l < 8 * K * |g x|}, ‖g x‖ₑ ^ q) +
            ENNReal.ofReal c₁ * ∫⁻ x in {x | l < 8 * K * |f x|}, ‖f x‖ₑ ^ (2 : ℝ) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (5 * L) (by norm_num : (1 : ℝ) < 2)
  set c₁ : ℝ := (2 : ℝ) ^ (N * (d + 2)) * 2 * (2 * K) ^ 2 with hc₁
  have hK0 : 0 < K := by linarith
  have hL0 : 0 < L := by linarith
  refine ⟨c₁, by positivity, fun f g hfm hgm hg hRH l hl => ?_⟩
  have hint2 : Integrable (fun x => g x ^ 2) := hg.integrable_sq
  set I₂ := ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) with hI₂
  have hI₂t : I₂ ≠ ⊤ := by
    have h := hint2.lintegral_lt_top
    rw [hI₂]
    refine ne_top_of_le_ne_top h.ne (lintegral_mono fun x => ?_)
    rw [enorm_rpow_two_eq, abs_of_nonneg (sq_nonneg _)]
  -- the radius bound: `λ² |C_{2^k}| ≥ I₂` for `k ≥ k₀`
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (I₂.toReal / (l ^ 2 * (cylinderUnitVolume d).toReal))
    (by norm_num : (1 : ℝ) < 2)
  have hcU : 0 < (cylinderUnitVolume d).toReal :=
    ENNReal.toReal_pos cylinderUnitVolume_ne_zero cylinderUnitVolume_ne_top
  have hbig : ∀ k : ℤ, (k₀ : ℤ) ≤ k →
      I₂ ≤ ENNReal.ofReal (l ^ 2) * volume (centeredCylinder (0 : Vec d × ℝ) ((2 : ℝ) ^ k)) := by
    intro k hk
    rw [volume_centeredCylinder _ (zpow_pos (by norm_num) k),
      ← ENNReal.ofReal_toReal cylinderUnitVolume_ne_top, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_toReal hI₂t]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (2 : ℝ) ^ k₀ ≤ (2 : ℝ) ^ k := by
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) hk
    have h2 : (2 : ℝ) ^ k ≤ ((2 : ℝ) ^ k) ^ (d + 2) :=
      le_self_pow₀ (one_le_zpow₀ (by norm_num) (le_trans (Nat.cast_nonneg _) hk)) (by omega)
    have h3 := (div_lt_iff₀ (by positivity)).mp (hk₀.trans_le (h1.trans h2))
    nlinarith
  -- the stopping radius at a good point
  have hstop : ∀ z : Vec d × ℝ, l < |g z| →
      (∀ m : ℝ, m < |g z ^ 2| → ∀ᶠ ρ in 𝓝[>] 0, m < ⨍ y in centeredCylinder z ρ, |g y ^ 2|) →
      ∃ r : ℝ, 0 < r ∧ L * r ≤ L * (2 : ℝ) ^ k₀ ∧
        ∫⁻ x in centeredCylinder z (5 * (L * r)), ‖g x‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (c₁ * l ^ (2 - q)) *
              (∫⁻ x in centeredCylinder z (L * r) ∩ {x | l < 8 * K * |g x|}, ‖g x‖ₑ ^ q) +
            ENNReal.ofReal c₁ *
              ∫⁻ x in centeredCylinder z (L * r) ∩ {x | l < 8 * K * |f x|}, ‖f x‖ₑ ^ (2 : ℝ) := by
    intro z hz hLeb
    set P : ℤ → Prop := fun k => ENNReal.ofReal (l ^ 2) *
      volume (centeredCylinder z ((2 : ℝ) ^ k)) < ∫⁻ x in centeredCylinder z ((2 : ℝ) ^ k),
        ‖g x‖ₑ ^ (2 : ℝ) with hP
    have hvol_z : ∀ k : ℤ, volume (centeredCylinder z ((2 : ℝ) ^ k)) =
        volume (centeredCylinder (0 : Vec d × ℝ) ((2 : ℝ) ^ k)) := by
      intro k
      rw [volume_centeredCylinder _ (zpow_pos (by norm_num) k),
        volume_centeredCylinder _ (zpow_pos (by norm_num) k)]
    have hPbdd : ∀ k, P k → k < k₀ := by
      intro k hk
      by_contra hcon
      have h1 := hbig k (not_lt.mp hcon)
      rw [← hvol_z] at h1
      exact absurd (hk.trans_le (setLIntegral_le_lintegral _ _)) (not_lt.mpr h1)
    -- small radii
    have hl2 : l ^ 2 < |g z ^ 2| := by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (g z)]
      exact pow_lt_pow_left₀ hz hl.le (by norm_num)
    have hev := (hLeb (l ^ 2) hl2).and self_mem_nhdsWithin
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhdsWithin_zero_of_lt_one
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).eventually hev).exists
    have hPn : P (-(n : ℤ)) := by
      have hρ : (2 : ℝ) ^ (-(n : ℤ)) = (1 / 2) ^ n := by
        rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      change _ < _
      rw [hρ]
      have hpos : (0 : ℝ) < (1 / 2) ^ n := by positivity
      have h := ofReal_mul_volume_lt_of_lt_setAverage (volume_centeredCylinder_ne_top z hpos)
        (hint2.abs.integrableOn) (fun x => abs_nonneg _) (sq_nonneg l) hn.1
      simpa only [enorm_rpow_two_eq] using h
    have hne : {k | P k}.Nonempty := ⟨_, hPn⟩
    have hbdd : BddAbove {k | P k} := ⟨k₀, fun k hk => (hPbdd k hk).le⟩
    set k := sSup {k | P k} with hkdef
    have hk : P k := Int.csSup_mem hne hbdd
    have hkN : ¬ P (k + N) := by
      intro h
      have := le_csSup hbdd h
      have hN0 : (0 : ℤ) < N := by
        have : (1 : ℝ) < 2 ^ N := by linarith
        exact_mod_cast (Nat.pos_of_ne_zero (by rintro rfl; simp at this))
      omega
    set r : ℝ := (2 : ℝ) ^ k with hr
    have hr0 : 0 < r := zpow_pos (by norm_num) k
    have hLr0 : 0 < L * r := mul_pos hL0 hr0
    refine ⟨r, hr0, ?_, ?_⟩
    · refine mul_le_mul_of_nonneg_left ?_ hL0.le
      rw [hr, ← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) (hPbdd k hk).le
    -- the bound on the enlarged cylinder
    have h2N : (2 : ℝ) ^ (k + N) = 2 ^ N * r := by
      rw [zpow_add₀ (by norm_num), zpow_natCast, mul_comm]
    have hA : ∫⁻ x in centeredCylinder z (5 * (L * r)), ‖g x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (l ^ 2 * (2 : ℝ) ^ (N * (d + 2))) *
          volume (centeredCylinder z (L * r)) := by
      have hsub : centeredCylinder z (5 * (L * r)) ⊆ centeredCylinder z ((2 : ℝ) ^ (k + N)) := by
        refine centeredCylinder_mono z (by positivity) ?_
        rw [h2N, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hN.le hr0.le
      have h1 := not_lt.mp hkN
      have hvol : volume (centeredCylinder z ((2 : ℝ) ^ (k + N))) =
          ENNReal.ofReal ((2 : ℝ) ^ (N * (d + 2))) * volume (centeredCylinder z r) := by
        rw [h2N, volume_centeredCylinder z (by positivity), volume_centeredCylinder z hr0,
          ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_pow, ← pow_mul]
      calc ∫⁻ x in centeredCylinder z (5 * (L * r)), ‖g x‖ₑ ^ (2 : ℝ)
          ≤ ∫⁻ x in centeredCylinder z ((2 : ℝ) ^ (k + N)), ‖g x‖ₑ ^ (2 : ℝ) :=
            lintegral_mono_set hsub
        _ ≤ ENNReal.ofReal (l ^ 2) * volume (centeredCylinder z ((2 : ℝ) ^ (k + N))) := h1
        _ = ENNReal.ofReal (l ^ 2 * (2 : ℝ) ^ (N * (d + 2))) * volume (centeredCylinder z r) := by
            rw [hvol, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (l ^ 2 * (2 : ℝ) ^ (N * (d + 2))) *
              volume (centeredCylinder z (L * r)) := by
            gcongr
            exact centeredCylinder_mono z hr0.le (le_mul_of_one_le_left hr0.le hL)
    -- the reverse Hölder inequality at the stopping radius
    have hW0 := volume_centeredCylinder_ne_zero z hLr0
    have hWt := volume_centeredCylinder_ne_top z hLr0
    have hlam : ENNReal.ofReal l < spaceTimeMeanLpNorm (centeredCylinder z r) 2 g := by
      rw [← ENNReal.ofReal_ofNat 2, spaceTimeMeanLpNorm_eq two_pos hgm,
        ofReal_lt_meanPow_iff two_pos hl.le (volume_centeredCylinder_ne_zero z hr0)
          (volume_centeredCylinder_ne_top z hr0), Real.rpow_two]
      exact hk
    have hRH' := hRH z r hr0
    rw [← ENNReal.ofReal_ofNat 2, spaceTimeMeanLpNorm_eq two_pos hgm,
      spaceTimeMeanLpNorm_eq two_pos hfm, spaceTimeMeanLpNorm_eq (by linarith : (0 : ℝ) < q) hgm]
      at hRH'
    rw [← ENNReal.ofReal_ofNat 2, spaceTimeMeanLpNorm_eq two_pos hgm] at hlam
    set c : ℝ := l / (2 * K) with hcdef
    have hc0 : 0 < c := by positivity
    have hcases : ENNReal.ofReal c < ((volume (centeredCylinder z (L * r)))⁻¹ *
          ∫⁻ x in centeredCylinder z (L * r), ‖g x‖ₑ ^ q) ^ (1 / q) ∨
        ENNReal.ofReal c < ((volume (centeredCylinder z (L * r)))⁻¹ *
          ∫⁻ x in centeredCylinder z (L * r), ‖f x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
      by_contra hcon
      simp only [not_or, not_lt] at hcon
      have h1 := hlam.trans_le hRH'
      have h2 : ENNReal.ofReal K * (ENNReal.ofReal c + ENNReal.ofReal c) = ENNReal.ofReal l := by
        rw [← ENNReal.ofReal_add hc0.le hc0.le, ← ENNReal.ofReal_mul hK0.le, hcdef]
        congr 1
        field_simp
        ring
      exact absurd (h1.trans_le ((mul_le_mul_right (add_le_add hcon.1 hcon.2) _).trans h2.le))
        (lt_irrefl _)
    have hset : ∀ h : Vec d × ℝ → ℝ, {x | c < 4 * |h x|} = {x | l < 8 * K * |h x|} := by
      intro h
      ext x
      simp only [mem_ofPred_eq, hcdef, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * K)]
      constructor <;> intro hx <;> linarith
    have hV : volume (centeredCylinder z (L * r)) ≤
        ENNReal.ofReal (2 * c ^ (-q)) *
            (∫⁻ x in centeredCylinder z (L * r) ∩ {x | l < 8 * K * |g x|}, ‖g x‖ₑ ^ q) +
          ENNReal.ofReal (2 * c ^ (-(2 : ℝ))) *
            ∫⁻ x in centeredCylinder z (L * r) ∩ {x | l < 8 * K * |f x|}, ‖f x‖ₑ ^ (2 : ℝ) := by
      rcases hcases with h | h
      · have := volume_le_of_lt_meanPow hq1 hc0 hW0 hWt hgm h
        rw [hset] at this
        exact le_add_right this
      · have := volume_le_of_lt_meanPow (by norm_num : (1 : ℝ) ≤ 2) hc0 hW0 hWt hfm h
        rw [hset] at this
        exact le_add_left this
    -- the coefficients
    have hcoef_g : l ^ 2 * (2 : ℝ) ^ (N * (d + 2)) * (2 * c ^ (-q)) ≤ c₁ * l ^ (2 - q) := by
      have h1 : c ^ (-q) = (2 * K) ^ q * l ^ (-q) := by
        rw [hcdef, Real.div_rpow hl.le (by positivity), Real.rpow_neg hl.le,
          Real.rpow_neg (by positivity), div_inv_eq_mul, mul_comm]
      have h2 : l ^ 2 * l ^ (-q) = l ^ (2 - q) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hl]; norm_num [sub_eq_add_neg]
      have h3 : (2 * K) ^ q ≤ (2 * K) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hq2.le
      rw [Real.rpow_two] at h3
      have hlq : 0 ≤ l ^ (2 - q) := Real.rpow_nonneg hl.le _
      calc l ^ 2 * (2 : ℝ) ^ (N * (d + 2)) * (2 * c ^ (-q))
          = (2 : ℝ) ^ (N * (d + 2)) * 2 * (2 * K) ^ q * (l ^ 2 * l ^ (-q)) := by rw [h1]; ring
        _ = (2 : ℝ) ^ (N * (d + 2)) * 2 * (2 * K) ^ q * l ^ (2 - q) := by rw [h2]
        _ ≤ (2 : ℝ) ^ (N * (d + 2)) * 2 * (2 * K) ^ 2 * l ^ (2 - q) := by gcongr
        _ = c₁ * l ^ (2 - q) := by rw [hc₁]
    have hcoef_f : l ^ 2 * (2 : ℝ) ^ (N * (d + 2)) * (2 * c ^ (-(2 : ℝ))) = c₁ := by
      rw [hc₁, hcdef, Real.rpow_neg (by positivity), Real.rpow_two]
      field_simp
    calc ∫⁻ x in centeredCylinder z (5 * (L * r)), ‖g x‖ₑ ^ (2 : ℝ)
        ≤ ENNReal.ofReal (l ^ 2 * (2 : ℝ) ^ (N * (d + 2))) *
            volume (centeredCylinder z (L * r)) := hA
      _ ≤ ENNReal.ofReal (l ^ 2 * (2 : ℝ) ^ (N * (d + 2))) *
            (ENNReal.ofReal (2 * c ^ (-q)) *
                (∫⁻ x in centeredCylinder z (L * r) ∩ {x | l < 8 * K * |g x|}, ‖g x‖ₑ ^ q) +
              ENNReal.ofReal (2 * c ^ (-(2 : ℝ))) *
                ∫⁻ x in centeredCylinder z (L * r) ∩ {x | l < 8 * K * |f x|},
                  ‖f x‖ₑ ^ (2 : ℝ)) := mul_le_mul_right hV _
      _ = ENNReal.ofReal (l ^ 2 * (2 : ℝ) ^ (N * (d + 2)) * (2 * c ^ (-q))) *
                (∫⁻ x in centeredCylinder z (L * r) ∩ {x | l < 8 * K * |g x|}, ‖g x‖ₑ ^ q) +
              ENNReal.ofReal (l ^ 2 * (2 : ℝ) ^ (N * (d + 2)) * (2 * c ^ (-(2 : ℝ)))) *
                ∫⁻ x in centeredCylinder z (L * r) ∩ {x | l < 8 * K * |f x|},
                  ‖f x‖ₑ ^ (2 : ℝ) := by
          have hA0 : 0 ≤ l ^ 2 * (2 : ℝ) ^ (N * (d + 2)) := by positivity
          rw [ENNReal.ofReal_mul hA0, ENNReal.ofReal_mul hA0]
          ring
      _ ≤ _ := by
          rw [hcoef_f]
          gcongr
  -- the good points and the Vitali covering
  have hLebAll := ae_eventually_lt_cylinderAverage_abs hint2
  set T : Set (Vec d × ℝ) := {z | l < |g z| ∧
    ∀ m : ℝ, m < |g z ^ 2| → ∀ᶠ ρ in 𝓝[>] 0, m < ⨍ y in centeredCylinder z ρ, |g y ^ 2|} with hT
  choose! rr hrr0 hrrR hrrA using fun z (hz : z ∈ T) => hstop z hz.1 hz.2
  obtain ⟨u, huT, hudisj, hucov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun z => centeredCylinder z (L * rr z)) T (fun z => L * rr z) 2 (by norm_num)
    (fun z hz => (mul_pos hL0 (hrr0 z hz)).le) (L * (2 : ℝ) ^ k₀) (fun z hz => hrrR z hz)
    (fun z hz => ⟨z, mem_centeredCylinder_self z (mul_pos hL0 (hrr0 z hz))⟩)
  have hucount : u.Countable :=
    hudisj.countable_of_isOpen (fun z _ => isOpen_centeredCylinder z _)
      (fun z hz => ⟨z, mem_centeredCylinder_self z (mul_pos hL0 (hrr0 z (huT hz)))⟩)
  have hcover : T ⊆ ⋃ b ∈ u, centeredCylinder b (5 * (L * rr b)) := by
    intro a ha
    obtain ⟨b, hbu, hinter, hab⟩ := hucov a ha
    exact mem_biUnion hbu (centeredCylinder_subset_of_inter hab hinter
      (mem_centeredCylinder_self a (mul_pos hL0 (hrr0 a ha))))
  have hae : {x | l < |g x|} ≤ᵐ[volume] ⋃ b ∈ u, centeredCylinder b (5 * (L * rr b)) := by
    filter_upwards [hLebAll] with x hx hxS
    exact hcover ⟨hxS, hx⟩
  have := hucount.to_subtype
  set Sg : Set (Vec d × ℝ) := {x | l < 8 * K * |g x|}
  set Sf : Set (Vec d × ℝ) := {x | l < 8 * K * |f x|}
  have hSg : MeasurableSet Sg := measurableSet_lt measurable_const (measurable_const.mul hgm.abs)
  have hSf : MeasurableSet Sf := measurableSet_lt measurable_const (measurable_const.mul hfm.abs)
  have hdisj : ∀ S : Set (Vec d × ℝ), u.PairwiseDisjoint fun b => centeredCylinder b (L * rr b) ∩ S :=
    fun S => hudisj.mono fun b => inter_subset_left
  have hsum : ∀ (S : Set (Vec d × ℝ)), MeasurableSet S → ∀ (w : Vec d × ℝ → ℝ≥0∞),
      ∑' b : u, ∫⁻ x in centeredCylinder b (L * rr b) ∩ S, w x ≤ ∫⁻ x in S, w x := by
    intro S hS w
    rw [← lintegral_biUnion hucount (fun b _ => (measurableSet_centeredCylinder b _).inter hS)
      (hdisj S)]
    exact lintegral_mono_set (iUnion₂_subset fun b _ => inter_subset_right)
  calc ∫⁻ x in {x | l < |g x|}, ‖g x‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ x in ⋃ b ∈ u, centeredCylinder b (5 * (L * rr b)), ‖g x‖ₑ ^ (2 : ℝ) :=
        lintegral_mono_set' hae
    _ ≤ ∑' b : u, ∫⁻ x in centeredCylinder b (5 * (L * rr b)), ‖g x‖ₑ ^ (2 : ℝ) := by
        rw [biUnion_eq_iUnion]
        exact lintegral_iUnion_le _ _
    _ ≤ ∑' b : u, (ENNReal.ofReal (c₁ * l ^ (2 - q)) *
            (∫⁻ x in centeredCylinder b (L * rr b) ∩ Sg, ‖g x‖ₑ ^ q) +
          ENNReal.ofReal c₁ * ∫⁻ x in centeredCylinder b (L * rr b) ∩ Sf, ‖f x‖ₑ ^ (2 : ℝ)) :=
        ENNReal.tsum_le_tsum fun b => hrrA b (huT b.2)
    _ = ENNReal.ofReal (c₁ * l ^ (2 - q)) *
            (∑' b : u, ∫⁻ x in centeredCylinder b (L * rr b) ∩ Sg, ‖g x‖ₑ ^ q) +
          ENNReal.ofReal c₁ *
            ∑' b : u, ∫⁻ x in centeredCylinder b (L * rr b) ∩ Sf, ‖f x‖ₑ ^ (2 : ℝ) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ _ := by
        gcongr
        · exact hsum Sg hSg _
        · exact hsum Sf hSf _

/-! ## Integration of the level set estimate -/

/-- The layer cake formula `∫ w φ^p = p ∫_0^∞ (∫_{φ > t} w) t^{p-1} dt` on `ℝ^d × ℝ`. -/
theorem lintegral_mul_ofReal_rpow_eq_spaceTime {w : Vec d × ℝ → ℝ≥0∞} (hw : Measurable w)
    {φ : Vec d × ℝ → ℝ} (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, w x * ENNReal.ofReal (φ x ^ p) =
      ENNReal.ofReal p * ∫⁻ t in Ioi 0, (∫⁻ x in {x | t < φ x}, w x) *
        ENNReal.ofReal (t ^ (p - 1)) := by
  have h := lintegral_rpow_eq_lintegral_meas_lt_mul (volume.withDensity w)
    (Eventually.of_forall hφ0) hφ.aemeasurable hp
  have hmeas : Measurable fun x => ENNReal.ofReal (φ x ^ p) :=
    ENNReal.measurable_ofReal.comp (hφ.pow_const p)
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hmeas] at h
  have hset : ∀ t : ℝ, volume.withDensity w {a | t < φ a} = ∫⁻ x in {x | t < φ x}, w x :=
    fun t => withDensity_apply _ (measurableSet_lt measurable_const hφ)
  simp_rw [hset, Pi.mul_apply] at h
  exact h

theorem measurable_lintegral_levelSet_spaceTime {w : Vec d × ℝ → ℝ≥0∞} {φ : Vec d × ℝ → ℝ} :
    Measurable fun t : ℝ => ∫⁻ x in {x | t < φ x}, w x := by
  refine Antitone.measurable fun s t hst => lintegral_mono_set ?_
  intro x hx
  exact lt_of_le_of_lt hst hx

/-- **Gehring's lemma on parabolic cylinders**, global form. Fix `1 ≤ q < 2`, `K ≥ 1`, `L ≥ 1`.
There are `δ ∈ (0, 1]` and `C > 0` (depending on `q, K, L, d`) such that, for measurable `f, g`
on `ℝ^d × ℝ` with `g ∈ L²` and the reverse Hölder inequality
`‖g‖_{L̲²(C_r(z))} ≤ K (‖g‖_{L̲^q(C_{Lr}(z))} + ‖f‖_{L̲²(C_{Lr}(z))})` on every centered parabolic
cylinder, `∫ |g|^{2+ε} ≤ C ∫ |f|^{2+ε}` for every `ε ∈ (0, δ]`. -/
theorem parabolicGehring {q K L : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2) (hK : 1 ≤ K) (hL : 1 ≤ L) :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧ ∀ f g : Vec d × ℝ → ℝ, Measurable f → Measurable g →
      MemLp g 2 volume →
      (∀ (z : Vec d × ℝ) (r : ℝ), 0 < r →
        spaceTimeMeanLpNorm (centeredCylinder z r) 2 g ≤ ENNReal.ofReal K *
          (spaceTimeMeanLpNorm (centeredCylinder z (L * r)) (ENNReal.ofReal q) g +
            spaceTimeMeanLpNorm (centeredCylinder z (L * r)) 2 f)) →
      ∀ ε : ℝ, 0 < ε → ε ≤ δ →
        ∫⁻ x, ‖g x‖ₑ ^ (2 + ε) ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ ^ (2 + ε) := by
  obtain ⟨c₁, hc₁, hLS⟩ := parabolicLevelSet_estimate (d := d) hq1 hq2 hK hL
  have h8K : 1 ≤ 8 * K := by linarith
  set δ : ℝ := min 1 ((2 - q) / (2 * c₁ * (8 * K) ^ (2 : ℝ))) with hδdef
  have hδ0 : 0 < δ := lt_min one_pos (div_pos (by linarith) (by positivity))
  refine ⟨δ, 2 * (c₁ * (8 * K)), hδ0, min_le_left _ _, by positivity,
    fun f g hfm hgm hg hRH ε hε hεδ => ?_⟩
  have hε1 : ε ≤ 1 := hεδ.trans (min_le_left _ _)
  have hp : 0 < 2 + ε - q := by linarith
  set b := ENNReal.ofReal (c₁ * (8 * K) ^ ε) * ∫⁻ x, ‖f x‖ₑ ^ (2 + ε) with hb
  -- the truncated estimate
  have htrunc : ∀ m : ℝ, 0 < m →
      ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (min |g x| m ^ ε) ≤ 2 * b := by
    intro m hm
    set Ψ := ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (min |g x| m ^ ε) with hΨ
    have hΨt : Ψ ≠ ⊤ := by
      have hI : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ≠ ⊤ := by
        refine ne_top_of_le_ne_top hg.integrable_sq.lintegral_lt_top.ne (lintegral_mono fun x => ?_)
        rw [enorm_rpow_two_eq, abs_of_nonneg (sq_nonneg _)]
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hI (ENNReal.ofReal_ne_top (r := m ^ ε))) ?_
      rw [← lintegral_mul_const _ (hgm.enorm.pow_const _)]
      exact lintegral_mono fun x => mul_le_mul_right
        (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_min (abs_nonneg _) hm.le)
          (min_le_right _ _) hε.le)) _
    have hφm : Measurable fun x => min |g x| m := hgm.abs.min measurable_const
    have hlc := lintegral_mul_ofReal_rpow_eq_spaceTime (hgm.enorm.pow_const (2 : ℝ)) hφm
      (fun x => le_min (abs_nonneg _) hm.le) hε
    -- pointwise in `t`, the level set estimate
    have hpt : ∀ t ∈ Ioi (0 : ℝ), (∫⁻ x in {x | t < min |g x| m}, ‖g x‖ₑ ^ (2 : ℝ)) *
          ENNReal.ofReal (t ^ (ε - 1)) ≤
        ENNReal.ofReal c₁ * ((∫⁻ x in univ ∩ {x | t < min (8 * K * |g x|) m}, ‖g x‖ₑ ^ q) *
            ENNReal.ofReal (t ^ (2 + ε - q - 1))) +
          ENNReal.ofReal c₁ * ((∫⁻ x in univ ∩ {x | t < 8 * K * |f x|}, ‖f x‖ₑ ^ (2 : ℝ)) *
            ENNReal.ofReal (t ^ (ε - 1))) := by
      intro t (ht : 0 < t)
      by_cases htm : t < m
      · have hset1 : {x | t < min |g x| m} = {x | t < |g x|} := by
          ext x; simp [lt_min_iff, htm]
        have hset2 : univ ∩ {x | t < min (8 * K * |g x|) m} = {x | t < 8 * K * |g x|} := by
          ext x; simp [lt_min_iff, htm]
        rw [hset1, hset2, univ_inter]
        have hpow : t ^ (2 - q) * t ^ (ε - 1) = t ^ (2 + ε - q - 1) := by
          rw [← Real.rpow_add ht]; ring_nf
        calc (∫⁻ x in {x | t < |g x|}, ‖g x‖ₑ ^ (2 : ℝ)) * ENNReal.ofReal (t ^ (ε - 1))
            ≤ (ENNReal.ofReal (c₁ * t ^ (2 - q)) *
                  (∫⁻ x in {x | t < 8 * K * |g x|}, ‖g x‖ₑ ^ q) +
                ENNReal.ofReal c₁ * ∫⁻ x in {x | t < 8 * K * |f x|}, ‖f x‖ₑ ^ (2 : ℝ)) *
                ENNReal.ofReal (t ^ (ε - 1)) :=
              mul_le_mul_left (hLS f g hfm hgm hg hRH t ht) _
          _ = _ := by
              rw [add_mul, ENNReal.ofReal_mul hc₁.le, ← hpow,
                ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
              ring
      · have hset1 : {x | t < min |g x| m} = ∅ := by
          refine eq_empty_iff_forall_notMem.mpr fun x hx => htm ?_
          exact lt_of_lt_of_le hx (min_le_right _ _)
        rw [hset1, Measure.restrict_empty, lintegral_zero_measure, zero_mul]
        exact bot_le
    have hmeasF : Measurable fun t : ℝ => ENNReal.ofReal c₁ *
        ((∫⁻ x in univ ∩ {x | t < min (8 * K * |g x|) m}, ‖g x‖ₑ ^ q) *
          ENNReal.ofReal (t ^ (2 + ε - q - 1))) := by
      refine measurable_const.mul (Measurable.mul ?_ (ENNReal.measurable_ofReal.comp
        (measurable_id.pow_const _)))
      simp only [univ_inter]
      exact measurable_lintegral_levelSet_spaceTime
    have hfterm : ENNReal.ofReal ε * ∫⁻ t in Ioi 0, ENNReal.ofReal c₁ *
        ((∫⁻ x in univ ∩ {x | t < min (8 * K * |g x|) m}, ‖g x‖ₑ ^ q) *
          ENNReal.ofReal (t ^ (2 + ε - q - 1))) ≤
        ENNReal.ofReal (ε / (2 + ε - q) * (c₁ * (8 * K) ^ (2 + ε - q))) * Ψ := by
      have hφ2 : Measurable fun x => min (8 * K * |g x|) m :=
        (measurable_const.mul hgm.abs).min measurable_const
      have hlc2 := lintegral_mul_ofReal_rpow_eq_spaceTime (hgm.enorm.pow_const q) hφ2
        (fun x => le_min (by have := abs_nonneg (g x); positivity) hm.le) hp
      have hmeasT : Measurable fun t : ℝ =>
          (∫⁻ x in {x | t < min (8 * K * |g x|) m}, ‖g x‖ₑ ^ q) *
            ENNReal.ofReal (t ^ (2 + ε - q - 1)) :=
        measurable_lintegral_levelSet_spaceTime.mul
          (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
      simp only [univ_inter]
      rw [lintegral_const_mul _ hmeasT]
      have hcoef : ENNReal.ofReal ε * ENNReal.ofReal c₁ =
          ENNReal.ofReal (ε / (2 + ε - q) * c₁) * ENNReal.ofReal (2 + ε - q) := by
        rw [← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
      rw [← mul_assoc, hcoef, mul_assoc, ← hlc2]
      have hpt2 : ∀ x, ‖g x‖ₑ ^ q * ENNReal.ofReal (min (8 * K * |g x|) m ^ (2 + ε - q)) ≤
          ENNReal.ofReal ((8 * K) ^ (2 + ε - q)) *
            (‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (min |g x| m ^ ε)) := by
        intro x
        rw [enorm_rpow_eq_ofReal _ (by linarith : (0 : ℝ) ≤ q), enorm_rpow_eq_ofReal _ (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal
          (rpow_mul_min_rpow_le (abs_nonneg _) h8K hm.le hq2 hε)
      have hmeasΨ : Measurable fun x => ‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (min |g x| m ^ ε) :=
        (hgm.enorm.pow_const _).mul
          (ENNReal.measurable_ofReal.comp ((hgm.abs.min measurable_const).pow_const _))
      calc ENNReal.ofReal (ε / (2 + ε - q) * c₁) *
            ∫⁻ x, ‖g x‖ₑ ^ q * ENNReal.ofReal (min (8 * K * |g x|) m ^ (2 + ε - q))
          ≤ ENNReal.ofReal (ε / (2 + ε - q) * c₁) * ∫⁻ x, ENNReal.ofReal ((8 * K) ^ (2 + ε - q)) *
              (‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (min |g x| m ^ ε)) :=
            mul_le_mul_right (lintegral_mono fun x => hpt2 x) _
        _ = ENNReal.ofReal (ε / (2 + ε - q) * (c₁ * (8 * K) ^ (2 + ε - q))) * Ψ := by
            rw [lintegral_const_mul _ hmeasΨ, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            ring
    have hgterm : ENNReal.ofReal ε * ∫⁻ t in Ioi 0, ENNReal.ofReal c₁ *
        ((∫⁻ x in univ ∩ {x | t < 8 * K * |f x|}, ‖f x‖ₑ ^ (2 : ℝ)) *
          ENNReal.ofReal (t ^ (ε - 1))) ≤ b := by
      have hφ3 : Measurable fun x => 8 * K * |f x| := measurable_const.mul hfm.abs
      have hlc3 := lintegral_mul_ofReal_rpow_eq_spaceTime (hfm.enorm.pow_const (2 : ℝ)) hφ3
        (fun x => by have := abs_nonneg (f x); positivity) hε
      have hmeasT : Measurable fun t : ℝ =>
          (∫⁻ x in {x | t < 8 * K * |f x|}, ‖f x‖ₑ ^ (2 : ℝ)) * ENNReal.ofReal (t ^ (ε - 1)) :=
        measurable_lintegral_levelSet_spaceTime.mul
          (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
      simp only [univ_inter]
      rw [lintegral_const_mul _ hmeasT, mul_left_comm, ← hlc3]
      have hpt3 : ∀ x, ‖f x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal ((8 * K * |f x|) ^ ε) ≤
          ENNReal.ofReal ((8 * K) ^ ε) * ‖f x‖ₑ ^ (2 + ε) := by
        intro x
        rw [enorm_rpow_eq_ofReal _ (by norm_num : (0 : ℝ) ≤ 2), enorm_rpow_eq_ofReal _ (by linarith : (0 : ℝ) ≤ 2 + ε),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        rw [Real.mul_rpow (by linarith) (abs_nonneg _), Real.rpow_add' (abs_nonneg _) (by linarith : (0 : ℝ) < 2 + ε).ne']
        ring
      calc ENNReal.ofReal c₁ * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal ((8 * K * |f x|) ^ ε)
          ≤ ENNReal.ofReal c₁ * ∫⁻ x, ENNReal.ofReal ((8 * K) ^ ε) * ‖f x‖ₑ ^ (2 + ε) :=
            mul_le_mul_right (lintegral_mono fun x => hpt3 x) _
        _ = b := by
            rw [lintegral_const_mul _ (hfm.enorm.pow_const _), ← mul_assoc,
              ← ENNReal.ofReal_mul hc₁.le, hb]
    -- the absorption
    have hstep : Ψ ≤ ENNReal.ofReal (ε / (2 + ε - q) * (c₁ * (8 * K) ^ (2 + ε - q))) * Ψ + b := by
      calc Ψ = ENNReal.ofReal ε * ∫⁻ t in Ioi 0,
            (∫⁻ x in {x | t < min |g x| m}, ‖g x‖ₑ ^ (2 : ℝ)) * ENNReal.ofReal (t ^ (ε - 1)) := hlc
        _ ≤ ENNReal.ofReal ε * ∫⁻ t in Ioi 0, (ENNReal.ofReal c₁ *
              ((∫⁻ x in univ ∩ {x | t < min (8 * K * |g x|) m}, ‖g x‖ₑ ^ q) *
                ENNReal.ofReal (t ^ (2 + ε - q - 1))) +
            ENNReal.ofReal c₁ * ((∫⁻ x in univ ∩ {x | t < 8 * K * |f x|}, ‖f x‖ₑ ^ (2 : ℝ)) *
              ENNReal.ofReal (t ^ (ε - 1)))) :=
            mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi hpt) _
        _ = ENNReal.ofReal ε * (∫⁻ t in Ioi 0, ENNReal.ofReal c₁ *
              ((∫⁻ x in univ ∩ {x | t < min (8 * K * |g x|) m}, ‖g x‖ₑ ^ q) *
                ENNReal.ofReal (t ^ (2 + ε - q - 1)))) +
            ENNReal.ofReal ε * ∫⁻ t in Ioi 0, ENNReal.ofReal c₁ *
              ((∫⁻ x in univ ∩ {x | t < 8 * K * |f x|}, ‖f x‖ₑ ^ (2 : ℝ)) *
                ENNReal.ofReal (t ^ (ε - 1))) := by
            rw [lintegral_add_left hmeasF, mul_add]
        _ ≤ _ := add_le_add hfterm hgterm
    set a := ε / (2 + ε - q) * (c₁ * (8 * K) ^ (2 + ε - q)) with ha
    have ha2 : a ≤ 1 / 2 := by
      have h1 : (8 * K) ^ (2 + ε - q) ≤ (8 * K) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h8K (by linarith)
      have h2 : ε ≤ (2 - q) / (2 * c₁ * (8 * K) ^ (2 : ℝ)) := hεδ.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h2
      rw [ha, div_mul_eq_mul_div, div_le_iff₀ hp]
      have h3 : 0 ≤ (8 * K) ^ (2 + ε - q) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ε * c₁)]
    by_cases hbt : b = ⊤
    · rw [hbt, ENNReal.mul_top two_ne_zero]; exact le_top
    have hΨ' : Ψ = ENNReal.ofReal Ψ.toReal := (ENNReal.ofReal_toReal hΨt).symm
    have hb' : b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal hbt).symm
    rw [hΨ', hb', ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      ENNReal.toReal_nonneg] at hstep
    have hstep' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hstep
    rw [hΨ', hb', ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hΨ0 : 0 ≤ Ψ.toReal := ENNReal.toReal_nonneg
    nlinarith [mul_le_mul_of_nonneg_right ha2 hΨ0]
  -- the truncation is removed by monotone convergence
  have hmono : Monotone fun n : ℕ => fun x =>
      ‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (min |g x| ((n : ℝ) + 1) ^ ε) := by
    intro n n' hnn' x
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_min (abs_nonneg _)
      (by positivity)) (min_le_min le_rfl (by have := (Nat.cast_le (α := ℝ)).mpr hnn'; linarith)) hε.le)) _
  have hsup : ∀ x, ‖g x‖ₑ ^ (2 + ε) =
      ⨆ n : ℕ, ‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (min |g x| ((n : ℝ) + 1) ^ ε) := by
    intro x
    obtain ⟨n, hn⟩ := exists_nat_ge |g x|
    refine le_antisymm (le_iSup_of_le n (le_of_eq ?_)) (iSup_le fun n' => ?_)
    · rw [min_eq_left (by linarith), enorm_rpow_eq_ofReal _ (by linarith : (0 : ℝ) ≤ 2 + ε),
        enorm_rpow_eq_ofReal _ (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_mul (by positivity),
        ← Real.rpow_add' (abs_nonneg _) (by linarith : (0 : ℝ) < 2 + ε).ne']
    · rw [enorm_rpow_eq_ofReal _ (by linarith : (0 : ℝ) ≤ 2 + ε), enorm_rpow_eq_ofReal _ (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_add' (abs_nonneg _) (by linarith : (0 : ℝ) < 2 + ε).ne']
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_min (abs_nonneg _) (by positivity))
        (min_le_left _ _) hε.le) (by positivity)
  have hmeasn : ∀ n : ℕ, Measurable fun x =>
      ‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (min |g x| ((n : ℝ) + 1) ^ ε) := fun n =>
    (hgm.enorm.pow_const _).mul
      (ENNReal.measurable_ofReal.comp ((hgm.abs.min measurable_const).pow_const _))
  calc ∫⁻ x, ‖g x‖ₑ ^ (2 + ε)
      = ∫⁻ x, ⨆ n : ℕ, ‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (min |g x| ((n : ℝ) + 1) ^ ε) :=
        lintegral_congr fun x => hsup x
    _ = ⨆ n : ℕ, ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (min |g x| ((n : ℝ) + 1) ^ ε) :=
        lintegral_iSup hmeasn hmono
    _ ≤ 2 * b := iSup_le fun n => htrunc _ (by positivity)
    _ ≤ ENNReal.ofReal (2 * (c₁ * (8 * K))) * ∫⁻ x, ‖f x‖ₑ ^ (2 + ε) := by
        rw [hb, ← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
        gcongr
        exact Real.rpow_le_self_of_one_le h8K hε1

end QSH
