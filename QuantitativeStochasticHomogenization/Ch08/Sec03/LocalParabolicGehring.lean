import QuantitativeStochasticHomogenization.Ch08.Sec02.GlobalMeyers

/-!
# Gehring's lemma on `Q_R`, with truncated cylinders: the level set estimate

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Lemma C.4 (Gehring's lemma) with Lemma C.6, on parabolic cylinders, in the local form used for the
interior parabolic Meyers estimate: the reverse Hölder inequality is assumed only on cylinders
inside `Q_R = B_R × (-R², 0]`, and the higher integrability is concluded on `Q_{R/2}`.

**Why truncated cylinders.** The top face `{t = 0}` of `Q_R` is part of its boundary, and
`Q_{R/2}` reaches it. A centered cylinder `C_ρ(x, t) = B_ρ(x) × (t - ρ², t + ρ²)` around a point
with `t` close to `0` fits in `Q_R` only for `ρ ≤ √(-t)`, so a hypothesis on centered cylinders
inside `Q_R` says nothing at the larger scales near the top, and the conclusion then fails: for
`g(x, t) = h(-t)`, `h(s) = s^{-1/2} / log(1/s)` and `R² ≤ e^{-2}`, the reverse Hölder inequality
holds with `K = 2` on all such cylinders while `∫_{Q_{R/2}} |g|^{2+δ} = ∞` for every `δ > 0`. The
hypothesis is therefore stated on the truncated cylinders
`D_ρ(z) = C_ρ(z) ∩ {t ≤ 0}` (`truncatedCylinder`), for `z` with `t ≤ 0` and `D_{Lρ}(z) ⊆ Q_R`
(equivalently `B_{Lρ}(x) ⊆ B_R` and `t - (Lρ)² ≥ -R²`). For a solution on `Q_R`, `D_{Lρ}(z)` is a
cylinder `B × (t₁, t₂]` inside `Q_R`, closed at its top, on which the Caccioppoli and the slice
Sobolev–Poincaré inequalities apply as on a backward cylinder.

The proof is the printed one of Lemma C.4 on these cylinders. The changes are:
* `|C_ρ(z)| ≤ 2 |D_ρ(z)|` for `t ≤ 0`, so the doubling constant gets a factor `2`;
* the Vitali covering is done with the full cylinders `C_ρ`, whose disjointness passes to `D_ρ`;
* the Lebesgue points are those of `C_ρ`: almost every point has `t < 0`, and there `D_ρ = C_ρ`
  for small `ρ`;
* the stopping radius is the printed (C.8): with
  `E(z, r) = ‖g‖_{L̲²(D_r(z))} + ‖f‖_{L̲²(D_{Lr}(z))}` (`stoppingE`, the pair of radii of the
  hypothesis in place of the print's `B_{r/2}`, `B_r`) and the top radius `ρ₂ = (τ - σ)R/(5L)`,
  `r_z = sup {r ∈ (0, ρ₂] : λ ≤ E(z, r)}`; then `E(z, r) < λ` on `(r_z, ρ₂]` and `λ ≤ E(z, r_z)`
  by the continuity of `r ↦ E(z, r)` from the left (`tendsto_stoppingE_left`), which is the part of
  the printed continuity the proof uses. The level `λ₀` is the one for which
  `∫_{Q_R} g² ≤ λ₀² (ρ₂/5)^{d+2} |B_1|`, and the doubling constant is `5^{d+2} · 2`.

This file proves the level set estimate on `Q_{σR}` for `λ ≥ λ₀`
(`localParabolicLevelSet_estimate`); the integration and the iteration (Lemma C.6) are in
`LocalParabolicGehringIntegration.lean`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

noncomputable section

namespace QSH.LocalGehring

variable {d : ℕ}

/-! ## Truncated cylinders -/

/-- The truncated centered cylinder `D_r(z) = C_r(z) ∩ {t ≤ 0}`. -/
def truncatedCylinder (z : Vec d × ℝ) (r : ℝ) : Set (Vec d × ℝ) :=
  centeredCylinder z r ∩ {w | w.2 ≤ 0}

theorem measurableSet_truncatedCylinder (z : Vec d × ℝ) (r : ℝ) :
    MeasurableSet (truncatedCylinder z r) :=
  (measurableSet_centeredCylinder z r).inter (measurableSet_le measurable_snd measurable_const)

theorem truncatedCylinder_mono (z : Vec d × ℝ) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    truncatedCylinder z r ⊆ truncatedCylinder z s :=
  inter_subset_inter_left _ (centeredCylinder_mono z hr hrs)

theorem volume_unitBall_ne_zero : volume (PDE.euclideanBall (0 : Vec d) 1) ≠ 0 := by
  have h := volume_ball_ne_zero' (0 : Vec d) one_pos
  rw [volume_ball_eq_unit (0 : Vec d) one_pos, one_pow, ENNReal.ofReal_one, one_mul] at h
  exact h

theorem volume_truncatedCylinder_le (z : Vec d × ℝ) {r : ℝ} (hr : 0 < r) :
    volume (truncatedCylinder z r) ≤ ENNReal.ofReal (r ^ (d + 2)) * cylinderUnitVolume d :=
  (measure_mono inter_subset_left).trans_eq (volume_centeredCylinder z hr)

/-- For `t ≤ 0`, `D_r(z)` contains `B_r(x) × (t - r², t)`, of volume `r^{d+2} |B_1|`, half the
volume of `C_r(z)`. -/
theorem volume_truncatedCylinder_ge {z : Vec d × ℝ} (hz : z.2 ≤ 0) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ (d + 2)) * volume (PDE.euclideanBall (0 : Vec d) 1) ≤
      volume (truncatedCylinder z r) := by
  have hsub : ball z.1 r ×ˢ Ioo (z.2 - r ^ 2) z.2 ⊆ truncatedCylinder z r := by
    rintro y ⟨hy1, hy2, hy3⟩
    exact ⟨⟨hy1, hy2, by linarith [sq_nonneg r]⟩, show y.2 ≤ 0 by linarith⟩
  calc ENNReal.ofReal (r ^ (d + 2)) * volume (PDE.euclideanBall (0 : Vec d) 1)
      = volume (ball z.1 r ×ˢ Ioo (z.2 - r ^ 2) z.2) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, volume_ball_eq_unit z.1 hr,
          Real.volume_Ioo, show z.2 - (z.2 - r ^ 2) = r ^ 2 by ring, pow_add,
          ENNReal.ofReal_mul (by positivity)]
        ring
    _ ≤ volume (truncatedCylinder z r) := measure_mono hsub

theorem volume_truncatedCylinder_ne_zero {z : Vec d × ℝ} (hz : z.2 ≤ 0) {r : ℝ} (hr : 0 < r) :
    volume (truncatedCylinder z r) ≠ 0 :=
  ((ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' volume_unitBall_ne_zero).trans_le
    (volume_truncatedCylinder_ge hz hr)).ne'

theorem volume_truncatedCylinder_ne_top (z : Vec d × ℝ) {r : ℝ} (hr : 0 < r) :
    volume (truncatedCylinder z r) ≠ ⊤ :=
  ne_top_of_le_ne_top (volume_centeredCylinder_ne_top z hr) (measure_mono inter_subset_left)

theorem mem_parabolicCylinder_snd_nonpos {z : Vec d × ℝ} {a : ℝ}
    (hz : z ∈ parabolicCylinder d a) : z.2 ≤ 0 := by
  obtain ⟨-, -, h⟩ := hz
  exact h

theorem parabolicCylinder_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    parabolicCylinder d a ⊆ parabolicCylinder d b := by
  rintro y ⟨hy1, hy2, hy3⟩
  change euclideanNorm (y.1 - 0) < a at hy1
  have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
  exact ⟨show euclideanNorm (y.1 - 0) < b by linarith, by linarith, hy3⟩

/-- `D_r(z) ⊆ Q_{a + r}` for `z ∈ Q_a`. -/
theorem truncatedCylinder_subset_parabolicCylinder {z : Vec d × ℝ} {a r : ℝ}
    (hz : z ∈ parabolicCylinder d a) (ha : 0 ≤ a) (hr : 0 ≤ r) :
    truncatedCylinder z r ⊆ parabolicCylinder d (a + r) := by
  obtain ⟨hz1, hz2, -⟩ := hz
  change euclideanNorm (z.1 - 0) < a at hz1
  rintro y ⟨⟨hy1, hy2, -⟩, hy4⟩
  change euclideanNorm (y.1 - z.1) < r at hy1
  change y.2 ≤ 0 at hy4
  refine ⟨?_, ?_, hy4⟩
  · change euclideanNorm (y.1 - 0) < a + r
    have h1 := euclideanNorm_sub_le_add y.1 z.1 0
    linarith
  · nlinarith [mul_nonneg ha hr]

/-! ## The hypothesis -/

/-- **The reverse Hölder inequality on the truncated cylinders inside `Q_R`**, with an absorbed
term: for every `z` with `t ≤ 0` and every `r > 0` with `D_{Lr}(z) ⊆ Q_R`,
`‖g‖_{L̲²(D_r(z))} ≤ θ₀ ‖g‖_{L̲²(D_{Lr}(z))} + K (‖g‖_{L̲^q(D_{Lr}(z))} + ‖f‖_{L̲²(D_{Lr}(z))})`. -/
def IsTruncatedReverseHolder (R θ₀ q K L : ℝ) (f g : Vec d × ℝ → ℝ) : Prop :=
  ∀ (z : Vec d × ℝ) (r : ℝ), 0 < r → z.2 ≤ 0 →
    truncatedCylinder z (L * r) ⊆ parabolicCylinder d R →
    spaceTimeMeanLpNorm (truncatedCylinder z r) 2 g ≤
      ENNReal.ofReal θ₀ * spaceTimeMeanLpNorm (truncatedCylinder z (L * r)) 2 g +
      ENNReal.ofReal K *
        (spaceTimeMeanLpNorm (truncatedCylinder z (L * r)) (ENNReal.ofReal q) g +
          spaceTimeMeanLpNorm (truncatedCylinder z (L * r)) 2 f)

/-! ## The stopping quantity and its left continuity -/

theorem truncatedCylinder_eq_empty {z : Vec d × ℝ} {r : ℝ} (hr : r ≤ 0) :
    truncatedCylinder z r = ∅ := by
  refine eq_empty_of_forall_notMem fun w hw => ?_
  have h1 : euclideanNorm (w.1 - z.1) < r := hw.1.1
  have h2 : 0 ≤ euclideanNorm (w.1 - z.1) := Real.sqrt_nonneg _
  linarith

theorem truncatedCylinder_monotone (z : Vec d × ℝ) : Monotone (truncatedCylinder z) := by
  intro r s hrs
  rcases le_or_gt r 0 with hr | hr
  · rw [truncatedCylinder_eq_empty hr]
    exact empty_subset _
  · exact truncatedCylinder_mono z hr.le hrs

/-- `D_{r₀}(z)` is the increasing union of the `D_r(z)`, `r < r₀`. -/
theorem iUnion_truncatedCylinder (z : Vec d × ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ⋃ n : ℕ, truncatedCylinder z (r₀ - r₀ / ((n : ℝ) + 2)) = truncatedCylinder z r₀ := by
  refine Subset.antisymm (iUnion_subset fun n => truncatedCylinder_monotone z ?_) fun w hw => ?_
  · have : 0 < r₀ / ((n : ℝ) + 2) := by positivity
    linarith
  · obtain ⟨⟨hw1, hw2, hw3⟩, hw4⟩ := hw
    change euclideanNorm (w.1 - z.1) < r₀ at hw1
    change z.2 - r₀ ^ 2 < w.2 at hw2
    change w.2 < z.2 + r₀ ^ 2 at hw3
    have ha0 : 0 ≤ euclideanNorm (w.1 - z.1) := Real.sqrt_nonneg _
    have hb0 : 0 ≤ Real.sqrt |w.2 - z.2| := Real.sqrt_nonneg _
    have hbsq : Real.sqrt |w.2 - z.2| ^ 2 = |w.2 - z.2| := Real.sq_sqrt (abs_nonneg _)
    have habs : |w.2 - z.2| < r₀ ^ 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    have hb : Real.sqrt |w.2 - z.2| < r₀ := (Real.sqrt_lt' hr₀).2 habs
    obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = max (euclideanNorm (w.1 - z.1)) (Real.sqrt |w.2 - z.2|) :=
      ⟨_, rfl⟩
    have hm : m < r₀ := by rw [hmdef]; exact max_lt hw1 hb
    have ham : euclideanNorm (w.1 - z.1) ≤ m := by rw [hmdef]; exact le_max_left _ _
    have hbm : Real.sqrt |w.2 - z.2| ≤ m := by rw [hmdef]; exact le_max_right _ _
    have hpos : 0 < r₀ - m := by linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (r₀ / (r₀ - m))
    have hn' : r₀ < n * (r₀ - m) := (div_lt_iff₀ hpos).1 hn
    have hlt : r₀ / ((n : ℝ) + 2) < r₀ - m := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    refine mem_iUnion.2 ⟨n, ?_⟩
    obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = r₀ - r₀ / ((n : ℝ) + 2) := ⟨_, rfl⟩
    rw [← hrdef]
    have hmr : m < r := by rw [hrdef]; linarith
    have hb2 : |w.2 - z.2| < r ^ 2 := by
      rw [← hbsq]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt hbm hmr) hb0 (by norm_num)
    obtain ⟨h1, h2⟩ := abs_lt.1 hb2
    exact ⟨⟨show euclideanNorm (w.1 - z.1) < r by linarith,
      show z.2 - r ^ 2 < w.2 by linarith, show w.2 < z.2 + r ^ 2 by linarith⟩, hw4⟩

/-- `r ↦ μ(D_r(z))` is left continuous, by the continuity of measures along increasing unions. -/
theorem tendsto_measure_truncatedCylinder_left (μ : Measure (Vec d × ℝ)) (z : Vec d × ℝ)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    Tendsto (fun r => μ (truncatedCylinder z r)) (𝓝[<] r₀) (𝓝 (μ (truncatedCylinder z r₀))) := by
  have hmono : Monotone fun r => μ (truncatedCylinder z r) :=
    fun r s h => measure_mono (truncatedCylinder_monotone z h)
  have hseq : Monotone fun n : ℕ => truncatedCylinder z (r₀ - r₀ / ((n : ℝ) + 2)) := by
    intro n m hnm
    refine truncatedCylinder_monotone z (sub_le_sub_left ?_ _)
    have : (n : ℝ) ≤ m := Nat.cast_le.2 hnm
    exact div_le_div_of_nonneg_left hr₀.le (by positivity) (by linarith)
  have heq : sSup ((fun r => μ (truncatedCylinder z r)) '' Iio r₀) =
      μ (truncatedCylinder z r₀) := by
    refine le_antisymm (csSup_le ⟨_, mem_image_of_mem _ (show r₀ - 1 ∈ Iio r₀ from
      show r₀ - 1 < r₀ by linarith)⟩ ?_) ?_
    · rintro _ ⟨r, hr, rfl⟩
      exact hmono (le_of_lt hr)
    · rw [← iUnion_truncatedCylinder z hr₀, hseq.measure_iUnion]
      refine iSup_le fun n => le_csSup (OrderTop.bddAbove _) (mem_image_of_mem _ ?_)
      show r₀ - r₀ / ((n : ℝ) + 2) < r₀
      have : 0 < r₀ / ((n : ℝ) + 2) := by positivity
      linarith
  have h := hmono.tendsto_nhdsLT r₀
  rwa [heq] at h

/-- The mean `‖h‖_{L̲²(D_{cr}(z))}` is left continuous in `r`. -/
theorem tendsto_meanSq_truncatedCylinder_left {z : Vec d × ℝ} (hz : z.2 ≤ 0) {c : ℝ}
    (hc : 0 < c) (h : Vec d × ℝ → ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    Tendsto (fun r => ((volume (truncatedCylinder z (c * r)))⁻¹ *
        ∫⁻ x in truncatedCylinder z (c * r), ‖h x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) (𝓝[<] r₀)
      (𝓝 (((volume (truncatedCylinder z (c * r₀)))⁻¹ *
        ∫⁻ x in truncatedCylinder z (c * r₀), ‖h x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)))) := by
  have hcr : 0 < c * r₀ := mul_pos hc hr₀
  have hsc : Tendsto (fun r => c * r) (𝓝[<] r₀) (𝓝[<] (c * r₀)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_const.mul continuous_id).tendsto r₀).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_lt_mul_of_pos_left hr hc
  have hV := (tendsto_measure_truncatedCylinder_left volume z hcr).comp hsc
  have hI := (tendsto_measure_truncatedCylinder_left
    (volume.withDensity fun x => ‖h x‖ₑ ^ (2 : ℝ)) z hcr).comp hsc
  simp only [Function.comp_def, withDensity_apply'] at hV hI
  have hV0 := volume_truncatedCylinder_ne_zero hz hcr
  have hVt := volume_truncatedCylinder_ne_top z hcr
  have hinv := tendsto_inv_iff.2 hV
  have hmul := ENNReal.Tendsto.mul hinv (Or.inl (ENNReal.inv_ne_zero.2 hVt)) hI
    (Or.inr (ENNReal.inv_ne_top.2 hV0))
  exact (ENNReal.continuous_rpow_const.tendsto _).comp hmul

/-- The stopping quantity of (C.8) on the truncated cylinders,
`E(z, r) = ‖g‖_{L̲²(D_r(z))} + ‖f‖_{L̲²(D_{Lr}(z))}` (the pair of radii of the hypothesis
`IsTruncatedReverseHolder` in place of the print's `B_{r/2}`, `B_r`). -/
def stoppingE (L : ℝ) (f g : Vec d × ℝ → ℝ) (z : Vec d × ℝ) (r : ℝ) : ℝ≥0∞ :=
  ((volume (truncatedCylinder z r))⁻¹ * ∫⁻ x in truncatedCylinder z r, ‖g x‖ₑ ^ (2 : ℝ)) ^
      (1 / (2 : ℝ)) +
    ((volume (truncatedCylinder z (L * r)))⁻¹ *
      ∫⁻ x in truncatedCylinder z (L * r), ‖f x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))

theorem tendsto_stoppingE_left {L : ℝ} (hL : 0 < L) (f g : Vec d × ℝ → ℝ) {z : Vec d × ℝ}
    (hz : z.2 ≤ 0) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    Tendsto (stoppingE L f g z) (𝓝[<] r₀) (𝓝 (stoppingE L f g z r₀)) := by
  have h1 := tendsto_meanSq_truncatedCylinder_left hz one_pos g hr₀
  simp only [one_mul] at h1
  exact h1.add (tendsto_meanSq_truncatedCylinder_left hz hL f hr₀)

/-! ## The stopping radius at one point -/

/-- **The stopping radius (C.8).** Let `ρ₁ = 5Lρ₂`, `A = 5^{d+2} · 2` and `θ₀ = 1/(8A)`. Let `z`
with `t < 0` be a Lebesgue point of `g²` with `|g(z)| > λ`, where
`∫_{D_{ρ₁}(z)} g² ≤ λ² (ρ₂/5)^{d+2} |B_1|` (the level `λ` is above `λ₀`). Then
`r_z = sup {r ∈ (0, ρ₂] : λ ≤ E(z, r)}` satisfies `λ ≤ E(z, r_z)`, by the left continuity of
`r ↦ E(z, r)`, and `E(z, r) < λ` for `r ∈ (r_z, ρ₂]`. So `∫_{D_{5Lr_z}} g² ≤ A λ² |D_{Lr_z}|`
(from `E(z, 5Lr_z) < λ` if `5Lr_z ≤ ρ₂`, and from the level `λ` otherwise), and the reverse
Hölder inequality at `r_z`, whose absorbed term is at most `λ/8`, gives
`∫_{D_{5Lr_z}} g² ≤ c₁ λ^{2-q} ∫_{D_{Lr_z} ∩ {16K|g| > λ}} |g|^q + c₁ ∫_{D_{Lr_z} ∩ {16K|f| > λ}} f²`. -/
theorem truncatedCylinder_stopping {q K L R l ρ₁ ρ₂ : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2)
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hl : 0 < l) (hρ₂ : 0 < ρ₂) (hρ : 5 * L * ρ₂ = ρ₁)
    {f g : Vec d × ℝ → ℝ} (hfm : Measurable f) (hgm : Measurable g) (hg : MemLp g 2 volume)
    (hRH : IsTruncatedReverseHolder R (1 / (8 * ((5 : ℝ) ^ (d + 2) * 2))) q K L f g)
    {z : Vec d × ℝ} (hz0 : z.2 < 0) (hzR : truncatedCylinder z ρ₁ ⊆ parabolicCylinder d R)
    (htop : ∫⁻ x in truncatedCylinder z ρ₁, ‖g x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (l ^ 2 * (ρ₂ / 5) ^ (d + 2)) * volume (PDE.euclideanBall (0 : Vec d) 1))
    (hlz : l < |g z|)
    (hLeb : ∀ m : ℝ, m < |g z ^ 2| →
      ∀ᶠ ρ in 𝓝[>] 0, m < ⨍ y in centeredCylinder z ρ, |g y ^ 2|) :
    ∃ r : ℝ, 0 < r ∧ 5 * (L * r) ≤ ρ₁ ∧
      ∫⁻ x in truncatedCylinder z (5 * (L * r)), ‖g x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal ((5 : ℝ) ^ (d + 2) * 2 * 2 * (4 * K) ^ 2 * l ^ (2 - q)) *
            (∫⁻ x in truncatedCylinder z (L * r) ∩ {x | l < 16 * K * |g x|}, ‖g x‖ₑ ^ q) +
          ENNReal.ofReal ((5 : ℝ) ^ (d + 2) * 2 * 2 * (4 * K) ^ 2) *
            ∫⁻ x in truncatedCylinder z (L * r) ∩ {x | l < 16 * K * |f x|},
              ‖f x‖ₑ ^ (2 : ℝ) := by
  classical
  set A : ℝ := (5 : ℝ) ^ (d + 2) * 2 with hAdef
  have hA1 : 1 ≤ A := by
    have : (1 : ℝ) ≤ 5 ^ (d + 2) := one_le_pow₀ (by norm_num)
    rw [hAdef]
    linarith
  have hA0 : 0 < A := by linarith
  have hK0 : 0 < K := by linarith
  have hL0 : 0 < L := by linarith
  have hz0' : z.2 ≤ 0 := hz0.le
  have hint2 : Integrable (fun x => g x ^ 2) := hg.integrable_sq
  set E := stoppingE L f g z with hEdef
  have hgmean : ∀ ρ : ℝ, ((volume (truncatedCylinder z ρ))⁻¹ *
      ∫⁻ x in truncatedCylinder z ρ, ‖g x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ E ρ :=
    fun ρ => le_self_add
  -- some radius in `(0, ρ₂)` has `λ < E`, by the Lebesgue point
  have hl2 : l ^ 2 < |g z ^ 2| := by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (g z)]
    exact pow_lt_pow_left₀ hlz hl.le (by norm_num)
  have hsq : Tendsto (fun ρ : ℝ => ρ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_pow 2).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have hsmall : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ^ 2 < -z.2 :=
    hsq.eventually (gt_mem_nhds (by linarith))
  have hρ₂ev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < ρ₂ := nhdsWithin_le_nhds (Iio_mem_nhds hρ₂)
  have hDC : ∀ ρ : ℝ, ρ ^ 2 < -z.2 → truncatedCylinder z ρ = centeredCylinder z ρ := by
    intro ρ hρ
    refine inter_eq_left.2 fun y hy => ?_
    show y.2 ≤ 0
    linarith [hy.2.2]
  obtain ⟨ρ₀, ⟨⟨hρ₀L, hρ₀s⟩, hρ₀2⟩, hρ₀0⟩ :=
    ((((hLeb (l ^ 2) hl2).and hsmall).and hρ₂ev).and self_mem_nhdsWithin).exists
  have hρ₀pos : 0 < ρ₀ := hρ₀0
  have hE0 : ENNReal.ofReal l < E ρ₀ := by
    refine lt_of_lt_of_le ?_ (hgmean ρ₀)
    rw [ofReal_lt_meanPow_iff two_pos hl.le (volume_truncatedCylinder_ne_zero hz0' hρ₀pos)
      (volume_truncatedCylinder_ne_top z hρ₀pos), Real.rpow_two, hDC _ hρ₀s]
    have h := ofReal_mul_volume_lt_of_lt_setAverage (volume_centeredCylinder_ne_top z hρ₀pos)
      hint2.abs.integrableOn (fun x => abs_nonneg _) (sq_nonneg l) hρ₀L
    simpa only [enorm_rpow_two_eq] using h
  -- (C.8): the stopping radius `r_z = sup {r ∈ (0, ρ₂] : λ ≤ E(z, r)}`
  set S : Set ℝ := {r | 0 < r ∧ r ≤ ρ₂ ∧ ENNReal.ofReal l ≤ E r} with hSdef
  have hρ₀S : ρ₀ ∈ S := ⟨hρ₀pos, hρ₀2.le, hE0.le⟩
  have hSne : S.Nonempty := ⟨ρ₀, hρ₀S⟩
  have hSbdd : BddAbove S := ⟨ρ₂, fun r hr => hr.2.1⟩
  set rz := sSup S with hrzdef
  have hrz0 : 0 < rz := lt_of_lt_of_le hρ₀pos (le_csSup hSbdd hρ₀S)
  have hrzρ : rz ≤ ρ₂ := csSup_le hSne fun r hr => hr.2.1
  -- `λ ≤ E(z, r_z)`, by the left continuity of `E`
  have hErz : ENNReal.ofReal l ≤ E rz := by
    by_contra hcon
    rw [not_le] at hcon
    have hev := (tendsto_stoppingE_left hL0 f g hz0' hrz0).eventually (Iio_mem_nhds hcon)
    obtain ⟨a, har, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
    obtain ⟨s, hsS, has⟩ := exists_lt_of_lt_csSup hSne har
    rcases (le_csSup hSbdd hsS).lt_or_eq with hlt | heq
    · exact absurd hsS.2.2 (not_le.2 (hsub ⟨has, hlt⟩))
    · rw [heq] at hsS
      exact absurd hsS.2.2 (not_le.2 hcon)
  -- `E(z, r) < λ` for `r ∈ (r_z, ρ₂]`
  have hEabove : ∀ r, rz < r → r ≤ ρ₂ → E r < ENNReal.ofReal l := by
    intro r hr hr2
    by_contra hcon
    rw [not_lt] at hcon
    exact absurd (le_csSup hSbdd ⟨hrz0.trans hr, hr2, hcon⟩) (not_le.2 hr)
  have hLr0 : 0 < L * rz := mul_pos hL0 hrz0
  have h5L0 : 0 < 5 * (L * rz) := by positivity
  have h5Lρ : 5 * (L * rz) ≤ ρ₁ := by
    rw [← hρ]
    nlinarith
  refine ⟨rz, hrz0, h5Lρ, ?_⟩
  -- the bound on `D_{5Lr_z}`
  have hvol5 : volume (truncatedCylinder z (5 * (L * rz))) ≤
      ENNReal.ofReal A * volume (truncatedCylinder z (L * rz)) := by
    calc volume (truncatedCylinder z (5 * (L * rz)))
        ≤ ENNReal.ofReal ((5 * (L * rz)) ^ (d + 2)) * cylinderUnitVolume d :=
          volume_truncatedCylinder_le z h5L0
      _ = ENNReal.ofReal A * (ENNReal.ofReal ((L * rz) ^ (d + 2)) *
            volume (PDE.euclideanBall (0 : Vec d) 1)) := by
          rw [mul_pow, cylinderUnitVolume, hAdef,
            ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 5 ^ (d + 2)),
            ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 5 ^ (d + 2)), ENNReal.ofReal_ofNat]
          ring
      _ ≤ ENNReal.ofReal A * volume (truncatedCylinder z (L * rz)) :=
          mul_le_mul' le_rfl (volume_truncatedCylinder_ge hz0' hLr0)
  have hA : ∫⁻ x in truncatedCylinder z (5 * (L * rz)), ‖g x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (l ^ 2 * A) * volume (truncatedCylinder z (L * rz)) := by
    rcases le_or_gt (5 * (L * rz)) ρ₂ with h5 | h5
    · -- `E(z, 5Lr_z) < λ`
      have hE5 := hEabove _ (by nlinarith) h5
      have hm := (hgmean (5 * (L * rz))).trans hE5.le
      have hle : ∫⁻ x in truncatedCylinder z (5 * (L * rz)), ‖g x‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (l ^ 2) * volume (truncatedCylinder z (5 * (L * rz))) := by
        by_contra hcon
        rw [not_le, ← Real.rpow_two, ← ofReal_lt_meanPow_iff two_pos hl.le
          (volume_truncatedCylinder_ne_zero hz0' h5L0)
          (volume_truncatedCylinder_ne_top z h5L0)] at hcon
        exact absurd hm (not_le.2 hcon)
      calc _ ≤ ENNReal.ofReal (l ^ 2) * volume (truncatedCylinder z (5 * (L * rz))) := hle
        _ ≤ ENNReal.ofReal (l ^ 2) * (ENNReal.ofReal A * volume (truncatedCylinder z (L * rz))) :=
            mul_le_mul' le_rfl hvol5
        _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg l)]
    · -- `5Lr_z > ρ₂`: the level `λ` is above `λ₀`
      have hvB : ENNReal.ofReal ((ρ₂ / 5) ^ (d + 2)) * volume (PDE.euclideanBall (0 : Vec d) 1) ≤
          volume (truncatedCylinder z (L * rz)) :=
        le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
          (pow_le_pow_left₀ (by positivity) (by linarith) _)) le_rfl)
          (volume_truncatedCylinder_ge hz0' hLr0)
      calc ∫⁻ x in truncatedCylinder z (5 * (L * rz)), ‖g x‖ₑ ^ (2 : ℝ)
          ≤ ∫⁻ x in truncatedCylinder z ρ₁, ‖g x‖ₑ ^ (2 : ℝ) :=
            lintegral_mono_set (truncatedCylinder_mono z h5L0.le h5Lρ)
        _ ≤ ENNReal.ofReal (l ^ 2 * (ρ₂ / 5) ^ (d + 2)) *
            volume (PDE.euclideanBall (0 : Vec d) 1) := htop
        _ ≤ ENNReal.ofReal (l ^ 2) * volume (truncatedCylinder z (L * rz)) := by
            rw [ENNReal.ofReal_mul (sq_nonneg l), mul_assoc]
            exact mul_le_mul' le_rfl hvB
        _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal
            (le_mul_of_one_le_right (sq_nonneg l) hA1)) le_rfl
  -- the absorbed term
  have hW0 : volume (truncatedCylinder z (L * rz)) ≠ 0 :=
    volume_truncatedCylinder_ne_zero hz0' hLr0
  have hWt : volume (truncatedCylinder z (L * rz)) ≠ ⊤ := volume_truncatedCylinder_ne_top z hLr0
  have hθ : ENNReal.ofReal (1 / (8 * A)) *
      ((volume (truncatedCylinder z (L * rz)))⁻¹ *
        ∫⁻ x in truncatedCylinder z (L * rz), ‖g x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
      ENNReal.ofReal (l / 8) := by
    have hsub : ∫⁻ x in truncatedCylinder z (L * rz), ‖g x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal ((l * A) ^ 2) * volume (truncatedCylinder z (L * rz)) := by
      refine (lintegral_mono_set (truncatedCylinder_mono z hLr0.le (by linarith))).trans
        (hA.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl))
      have hsq' : (l * A) ^ 2 = l ^ 2 * A * A := by ring
      rw [hsq']
      exact le_mul_of_one_le_right (by positivity) hA1
    have hm := meanPow_two_le_of_lintegral_le hW0 hWt (by positivity) hsub
    calc _ ≤ ENNReal.ofReal (1 / (8 * A)) * ENNReal.ofReal (l * A) := mul_le_mul' le_rfl hm
      _ = ENNReal.ofReal (l / 8) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have h1 : 1 / (8 * A) * (l * A) = l / 8 * (A / A) := by ring
        rw [h1, div_self hA0.ne', mul_one]
  -- the reverse Hölder inequality at the stopping radius
  have hsubR : truncatedCylinder z (L * rz) ⊆ parabolicCylinder d R :=
    (truncatedCylinder_mono z hLr0.le (by linarith)).trans hzR
  have hRH' := hRH z rz hrz0 hz0' hsubR
  rw [← ENNReal.ofReal_ofNat 2, spaceTimeMeanLpNorm_eq two_pos hgm,
    spaceTimeMeanLpNorm_eq two_pos hgm, spaceTimeMeanLpNorm_eq two_pos hfm,
    spaceTimeMeanLpNorm_eq (by linarith : (0 : ℝ) < q) hgm] at hRH'
  set c : ℝ := l / (4 * K) with hcdef
  have hc0 : 0 < c := by positivity
  have hc4K : c * (4 * K) = l := div_mul_cancel₀ l (by positivity)
  have hcases : ENNReal.ofReal c < ((volume (truncatedCylinder z (L * rz)))⁻¹ *
        ∫⁻ x in truncatedCylinder z (L * rz), ‖g x‖ₑ ^ q) ^ (1 / q) ∨
      ENNReal.ofReal c < ((volume (truncatedCylinder z (L * rz)))⁻¹ *
        ∫⁻ x in truncatedCylinder z (L * rz), ‖f x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    by_contra hcon
    simp only [not_or, not_lt] at hcon
    have h1 : ENNReal.ofReal l ≤ ENNReal.ofReal (l / 8) +
        ENNReal.ofReal K * (ENNReal.ofReal c + ENNReal.ofReal c) + ENNReal.ofReal c := by
      refine hErz.trans ?_
      show _ + _ ≤ _
      exact add_le_add (hRH'.trans (add_le_add hθ
        (mul_le_mul' le_rfl (add_le_add hcon.1 hcon.2)))) hcon.2
    have h2 : ENNReal.ofReal (l / 8) + ENNReal.ofReal K * (ENNReal.ofReal c + ENNReal.ofReal c) +
        ENNReal.ofReal c = ENNReal.ofReal (l / 8 + K * (c + c) + c) := by
      rw [← ENNReal.ofReal_add hc0.le hc0.le, ← ENNReal.ofReal_mul hK0.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) hc0.le]
    have h3 : l / 8 + K * (c + c) + c < l := by
      have hKc : K * (c + c) = l / 2 := by linear_combination hc4K / 2
      have hc4 : c ≤ l / 4 := by nlinarith
      linarith
    rw [h2] at h1
    exact absurd ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1) (not_le.2 h3)
  have hset : ∀ h : Vec d × ℝ → ℝ, {x | c < 4 * |h x|} = {x | l < 16 * K * |h x|} := by
    intro h
    ext x
    simp only [mem_ofPred_eq, hcdef, div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * K)]
    constructor <;> intro hx <;> linarith
  have hV : volume (truncatedCylinder z (L * rz)) ≤
      ENNReal.ofReal (2 * c ^ (-q)) *
          (∫⁻ x in truncatedCylinder z (L * rz) ∩ {x | l < 16 * K * |g x|}, ‖g x‖ₑ ^ q) +
        ENNReal.ofReal (2 * c ^ (-(2 : ℝ))) *
          ∫⁻ x in truncatedCylinder z (L * rz) ∩ {x | l < 16 * K * |f x|},
            ‖f x‖ₑ ^ (2 : ℝ) := by
    rcases hcases with h | h
    · have := volume_le_of_lt_meanPow hq1 hc0 hW0 hWt hgm h
      rw [hset] at this
      exact le_add_right this
    · have := volume_le_of_lt_meanPow (by norm_num : (1 : ℝ) ≤ 2) hc0 hW0 hWt hfm h
      rw [hset] at this
      exact le_add_left this
  -- the coefficients
  have hcoef_g : l ^ 2 * A * (2 * c ^ (-q)) ≤ A * 2 * (4 * K) ^ 2 * l ^ (2 - q) := by
    have h1 : c ^ (-q) = (4 * K) ^ q * l ^ (-q) := by
      rw [hcdef, Real.div_rpow hl.le (by positivity), Real.rpow_neg hl.le,
        Real.rpow_neg (by positivity), div_inv_eq_mul, mul_comm]
    have h2 : l ^ 2 * l ^ (-q) = l ^ (2 - q) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hl]; norm_num [sub_eq_add_neg]
    have h3 : (4 * K) ^ q ≤ (4 * K) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hq2.le
    rw [Real.rpow_two] at h3
    have hlq : 0 ≤ l ^ (2 - q) := Real.rpow_nonneg hl.le _
    calc l ^ 2 * A * (2 * c ^ (-q)) = A * 2 * (4 * K) ^ q * (l ^ 2 * l ^ (-q)) := by
          rw [h1]; ring
      _ = A * 2 * (4 * K) ^ q * l ^ (2 - q) := by rw [h2]
      _ ≤ A * 2 * (4 * K) ^ 2 * l ^ (2 - q) := by gcongr
  have hcoef_f : l ^ 2 * A * (2 * c ^ (-(2 : ℝ))) = A * 2 * (4 * K) ^ 2 := by
    have hc2 : c ^ (-(2 : ℝ)) = (4 * K) ^ 2 / l ^ 2 := by
      rw [Real.rpow_neg hc0.le, Real.rpow_two, hcdef, div_pow, inv_div]
    rw [hc2]
    calc l ^ 2 * A * (2 * ((4 * K) ^ 2 / l ^ 2))
        = A * 2 * ((4 * K) ^ 2 / l ^ 2 * l ^ 2) := by ring
      _ = A * 2 * (4 * K) ^ 2 := by rw [div_mul_cancel₀ _ (pow_ne_zero 2 hl.ne')]
  calc ∫⁻ x in truncatedCylinder z (5 * (L * rz)), ‖g x‖ₑ ^ (2 : ℝ)
      ≤ ENNReal.ofReal (l ^ 2 * A) * volume (truncatedCylinder z (L * rz)) := hA
    _ ≤ ENNReal.ofReal (l ^ 2 * A) *
          (ENNReal.ofReal (2 * c ^ (-q)) *
              (∫⁻ x in truncatedCylinder z (L * rz) ∩ {x | l < 16 * K * |g x|}, ‖g x‖ₑ ^ q) +
            ENNReal.ofReal (2 * c ^ (-(2 : ℝ))) *
              ∫⁻ x in truncatedCylinder z (L * rz) ∩ {x | l < 16 * K * |f x|},
                ‖f x‖ₑ ^ (2 : ℝ)) := mul_le_mul_right hV _
    _ = ENNReal.ofReal (l ^ 2 * A * (2 * c ^ (-q))) *
              (∫⁻ x in truncatedCylinder z (L * rz) ∩ {x | l < 16 * K * |g x|}, ‖g x‖ₑ ^ q) +
            ENNReal.ofReal (l ^ 2 * A * (2 * c ^ (-(2 : ℝ)))) *
              ∫⁻ x in truncatedCylinder z (L * rz) ∩ {x | l < 16 * K * |f x|},
                ‖f x‖ₑ ^ (2 : ℝ) := by
        have hA0' : 0 ≤ l ^ 2 * A := by positivity
        rw [ENNReal.ofReal_mul hA0', ENNReal.ofReal_mul hA0']
        ring
    _ ≤ _ := by
        rw [hcoef_f]
        gcongr

/-! ## The level set estimate on `Q_{σR}` -/

/-- **The local level set estimate.** Let `1 ≤ q < 2`, `K, L ≥ 1`, and assume the reverse Hölder
inequality on the truncated cylinders inside `Q_R` with `θ₀ = 1 / (8 · 5^{d+2} · 2)`. For
`0 ≤ σ < τ ≤ 1` and a level `λ > 0` with `∫_{Q_R} g² ≤ λ² ((τ - σ) R / (25 L))^{d+2} |B_1|`
(that is, `λ ≥ λ₀`),
`∫_{Q_{σR} ∩ {|g| > λ}} g² ≤ c₁ λ^{2-q} ∫_{Q_{τR} ∩ {16K|g| > λ}} |g|^q
  + c₁ ∫_{Q_{τR} ∩ {16K|f| > λ}} f²`, with `c₁ = 5^{d+2} · 8 (4K)²`. -/
theorem localParabolicLevelSet_estimate {q K L : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2) (hK : 1 ≤ K)
    (hL : 1 ≤ L) {R σ τ l : ℝ} (hR : 0 < R) (hσ : 0 ≤ σ)
    (hστ : σ < τ) (hτ : τ ≤ 1) (hl : 0 < l) {f g : Vec d × ℝ → ℝ} (hfm : Measurable f)
    (hgm : Measurable g) (hg : MemLp g 2 volume)
    (hRH : IsTruncatedReverseHolder R (1 / (8 * ((5 : ℝ) ^ (d + 2) * 2))) q K L f g)
    (hlev : ∫⁻ x in parabolicCylinder d R, ‖g x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (l ^ 2 * ((τ - σ) * R / (25 * L)) ^ (d + 2)) *
        volume (PDE.euclideanBall (0 : Vec d) 1)) :
    ∫⁻ x in parabolicCylinder d (σ * R) ∩ {x | l < |g x|}, ‖g x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((5 : ℝ) ^ (d + 2) * 2 * 2 * (4 * K) ^ 2 * l ^ (2 - q)) *
          (∫⁻ x in parabolicCylinder d (τ * R) ∩ {x | l < 16 * K * |g x|}, ‖g x‖ₑ ^ q) +
        ENNReal.ofReal ((5 : ℝ) ^ (d + 2) * 2 * 2 * (4 * K) ^ 2) *
          ∫⁻ x in parabolicCylinder d (τ * R) ∩ {x | l < 16 * K * |f x|}, ‖f x‖ₑ ^ (2 : ℝ) := by
  set c₁ : ℝ := (5 : ℝ) ^ (d + 2) * 2 * 2 * (4 * K) ^ 2 with hc₁
  set ρ₁ : ℝ := (τ - σ) * R with hρ₁def
  have hρ₁ : 0 < ρ₁ := mul_pos (by linarith) hR
  have hρ₁' : ρ₁ = τ * R - σ * R := by rw [hρ₁def]; ring
  have hL0 : 0 < L := by linarith
  have hint2 : Integrable (fun x => g x ^ 2) := hg.integrable_sq
  -- the cylinders around points of `Q_{σR}` stay in `Q_{τR} ⊆ Q_R`
  have hDsub : ∀ z ∈ parabolicCylinder d (σ * R), ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ ρ₁ →
      truncatedCylinder z ρ ⊆ parabolicCylinder d (τ * R) := by
    intro z hz ρ hρ0 hρ
    exact (truncatedCylinder_subset_parabolicCylinder hz (by positivity) hρ0).trans
      (parabolicCylinder_mono (by positivity) (by linarith))
  have hQτR : parabolicCylinder d (τ * R) ⊆ parabolicCylinder d R :=
    parabolicCylinder_mono (mul_nonneg (by linarith) hR.le) (mul_le_of_le_one_left hR.le hτ)
  -- the level: `∫_{D_{ρ₁}(z)} g² ≤ λ² (ρ₂/5)^{d+2} |B_1|`, `ρ₂ = ρ₁/(5L)`
  set ρ₂ : ℝ := ρ₁ / (5 * L) with hρ₂def
  have hρ₂ : 0 < ρ₂ := by positivity
  have hρ5 : 5 * L * ρ₂ = ρ₁ := by
    rw [hρ₂def]
    field_simp
  have hρ₂5 : ρ₁ / (25 * L) = ρ₂ / 5 := by
    rw [hρ₂def, div_div]
    congr 1
    ring
  have htop : ∀ z ∈ parabolicCylinder d (σ * R),
      ∫⁻ x in truncatedCylinder z ρ₁, ‖g x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (l ^ 2 * (ρ₂ / 5) ^ (d + 2)) * volume (PDE.euclideanBall (0 : Vec d) 1) :=
    fun z hz => (lintegral_mono_set ((hDsub z hz ρ₁ hρ₁.le le_rfl).trans hQτR)).trans
      (hlev.trans_eq (by rw [hρ₂5]))
  -- the good points: Lebesgue points of `g²` with `t ≠ 0`
  have hLebAll := ae_eventually_lt_cylinderAverage_abs hint2
  have hnull : volume ((univ : Set (Vec d)) ×ˢ ({0} : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hae0 : ∀ᵐ x : Vec d × ℝ, x.2 ≠ 0 :=
    ae_iff.2 (measure_mono_null (fun x (hx : ¬ x.2 ≠ 0) =>
      (show x ∈ (univ : Set (Vec d)) ×ˢ ({0} : Set ℝ) from ⟨mem_univ _, not_not.1 hx⟩)) hnull)
  set T : Set (Vec d × ℝ) := {z | z ∈ parabolicCylinder d (σ * R) ∧ z.2 ≠ 0 ∧ l < |g z| ∧
    ∀ m : ℝ, m < |g z ^ 2| → ∀ᶠ ρ in 𝓝[>] 0, m < ⨍ y in centeredCylinder z ρ, |g y ^ 2|}
    with hT
  have hTneg : ∀ z ∈ T, z.2 < 0 := fun z hz =>
    lt_of_le_of_ne (mem_parabolicCylinder_snd_nonpos hz.1) hz.2.1
  choose! rr hrr0 hrrR hrrA using fun z (hz : z ∈ T) =>
    truncatedCylinder_stopping hq1 hq2 hK hL hl hρ₂ hρ5 hfm hgm hg hRH (hTneg z hz)
      ((hDsub z hz.1 ρ₁ hρ₁.le le_rfl).trans hQτR) (htop z hz.1) hz.2.2.1 hz.2.2.2
  have hLrr0 : ∀ z ∈ T, 0 < L * rr z := fun z hz => mul_pos hL0 (hrr0 z hz)
  have hLrrρ : ∀ z ∈ T, L * rr z ≤ ρ₁ := fun z hz => by
    have := hrrR z hz
    have := hLrr0 z hz
    linarith
  -- the Vitali covering, with the full cylinders
  obtain ⟨u, huT, hudisj, hucov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun z => centeredCylinder z (L * rr z)) T (fun z => L * rr z) 2 (by norm_num)
    (fun z hz => (hLrr0 z hz).le) ρ₁ hLrrρ
    (fun z hz => ⟨z, mem_centeredCylinder_self z (hLrr0 z hz)⟩)
  have hucount : u.Countable :=
    hudisj.countable_of_isOpen (fun z _ => isOpen_centeredCylinder z _)
      (fun z hz => ⟨z, mem_centeredCylinder_self z (hLrr0 z (huT hz))⟩)
  have hcover : T ⊆ ⋃ b ∈ u, truncatedCylinder b (5 * (L * rr b)) := by
    intro a ha
    obtain ⟨b, hbu, hinter, hab⟩ := hucov a ha
    exact mem_biUnion hbu ⟨centeredCylinder_subset_of_inter hab hinter
      (mem_centeredCylinder_self a (hLrr0 a ha)), show a.2 ≤ 0 from (hTneg a ha).le⟩
  have hae : parabolicCylinder d (σ * R) ∩ {x | l < |g x|} ≤ᵐ[volume]
      ⋃ b ∈ u, truncatedCylinder b (5 * (L * rr b)) := by
    filter_upwards [hLebAll, hae0] with x hx hx0 hxS
    exact hcover ⟨hxS.1, hx0, hxS.2, hx⟩
  have := hucount.to_subtype
  set Sg : Set (Vec d × ℝ) := {x | l < 16 * K * |g x|}
  set Sf : Set (Vec d × ℝ) := {x | l < 16 * K * |f x|}
  have hSg : MeasurableSet Sg := measurableSet_lt measurable_const (measurable_const.mul hgm.abs)
  have hSf : MeasurableSet Sf := measurableSet_lt measurable_const (measurable_const.mul hfm.abs)
  have hdisj : ∀ S : Set (Vec d × ℝ),
      u.PairwiseDisjoint fun b => truncatedCylinder b (L * rr b) ∩ S :=
    fun S => hudisj.mono fun b => inter_subset_left.trans inter_subset_left
  have hsum : ∀ (S : Set (Vec d × ℝ)), MeasurableSet S → ∀ (w : Vec d × ℝ → ℝ≥0∞),
      ∑' b : u, ∫⁻ x in truncatedCylinder b (L * rr b) ∩ S, w x ≤
        ∫⁻ x in parabolicCylinder d (τ * R) ∩ S, w x := by
    intro S hS w
    rw [← lintegral_biUnion hucount
      (fun b _ => (measurableSet_truncatedCylinder b _).inter hS) (hdisj S)]
    exact lintegral_mono_set (iUnion₂_subset fun b hb => inter_subset_inter_left _
      (hDsub b (huT hb).1 _ (hLrr0 b (huT hb)).le (hLrrρ b (huT hb))))
  calc ∫⁻ x in parabolicCylinder d (σ * R) ∩ {x | l < |g x|}, ‖g x‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ x in ⋃ b ∈ u, truncatedCylinder b (5 * (L * rr b)), ‖g x‖ₑ ^ (2 : ℝ) :=
        lintegral_mono_set' hae
    _ ≤ ∑' b : u, ∫⁻ x in truncatedCylinder b (5 * (L * rr b)), ‖g x‖ₑ ^ (2 : ℝ) := by
        rw [biUnion_eq_iUnion]
        exact lintegral_iUnion_le _ _
    _ ≤ ∑' b : u, (ENNReal.ofReal (c₁ * l ^ (2 - q)) *
            (∫⁻ x in truncatedCylinder b (L * rr b) ∩ Sg, ‖g x‖ₑ ^ q) +
          ENNReal.ofReal c₁ * ∫⁻ x in truncatedCylinder b (L * rr b) ∩ Sf, ‖f x‖ₑ ^ (2 : ℝ)) :=
        ENNReal.tsum_le_tsum fun b => hrrA b (huT b.2)
    _ = ENNReal.ofReal (c₁ * l ^ (2 - q)) *
            (∑' b : u, ∫⁻ x in truncatedCylinder b (L * rr b) ∩ Sg, ‖g x‖ₑ ^ q) +
          ENNReal.ofReal c₁ *
            ∑' b : u, ∫⁻ x in truncatedCylinder b (L * rr b) ∩ Sf, ‖f x‖ₑ ^ (2 : ℝ) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ _ := by
        gcongr
        · exact hsum Sg hSg _
        · exact hsum Sf hSf _

end QSH.LocalGehring
