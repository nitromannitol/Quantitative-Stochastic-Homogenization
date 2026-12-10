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
* the stopping radius is the first one, in the dyadic sequence `ρ₁ 2^{-k}` below the top radius
  `ρ₁ = (τ - σ) R`, at which the average of `g²` exceeds `λ²`. The levels `λ` are above the
  threshold `λ₀` at which no radius `ρ₁ 2^{-j}`, `j ≤ N`, is admissible (Lemma C.4's `λ₀`).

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

/-! ## The stopping radius at one point -/

/-- **The stopping radius.** Let `2^N ≥ 5L`, `A = 2^{N(d+2)} · 2` and `θ₀ = 1/(2A)`. At a point
`z` with `t < 0` which is a Lebesgue point of `g²` with `|g(z)| > λ`, and such that the averages of
`g²` over `D_{ρ₁ 2^{-j}}(z)`, `j ≤ N`, are at most `λ²`, let `r = ρ₁ 2^{-k}` be the first dyadic
radius with average above `λ²`. Then `5Lr ≤ 2^N r ≤ ρ₁`, the average over `D_{2^N r}` is at most
`λ²`, and the reverse Hölder inequality at `r` (whose absorbed term is at most `λ/2`) gives
`∫_{D_{5Lr}} g² ≤ c₁ λ^{2-q} ∫_{D_{Lr} ∩ {16K|g| > λ}} |g|^q + c₁ ∫_{D_{Lr} ∩ {16K|f| > λ}} f²`. -/
theorem truncatedCylinder_stopping {q K L R l ρ₁ : ℝ} {N : ℕ} (hq1 : 1 ≤ q) (hq2 : q < 2)
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hN : 5 * L ≤ 2 ^ N) (hl : 0 < l) (hρ₁ : 0 < ρ₁)
    {f g : Vec d × ℝ → ℝ} (hfm : Measurable f) (hgm : Measurable g) (hg : MemLp g 2 volume)
    (hRH : IsTruncatedReverseHolder R (1 / (2 * ((2 : ℝ) ^ (N * (d + 2)) * 2))) q K L f g)
    {z : Vec d × ℝ} (hz0 : z.2 < 0) (hzR : truncatedCylinder z ρ₁ ⊆ parabolicCylinder d R)
    (htop : ∀ j ≤ N, ∫⁻ x in truncatedCylinder z (ρ₁ * (1 / 2) ^ j), ‖g x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (l ^ 2) * volume (truncatedCylinder z (ρ₁ * (1 / 2) ^ j)))
    (hlz : l < |g z|)
    (hLeb : ∀ m : ℝ, m < |g z ^ 2| →
      ∀ᶠ ρ in 𝓝[>] 0, m < ⨍ y in centeredCylinder z ρ, |g y ^ 2|) :
    ∃ r : ℝ, 0 < r ∧ 5 * (L * r) ≤ ρ₁ ∧
      ∫⁻ x in truncatedCylinder z (5 * (L * r)), ‖g x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (N * (d + 2)) * 2 * 2 * (4 * K) ^ 2 * l ^ (2 - q)) *
            (∫⁻ x in truncatedCylinder z (L * r) ∩ {x | l < 16 * K * |g x|}, ‖g x‖ₑ ^ q) +
          ENNReal.ofReal ((2 : ℝ) ^ (N * (d + 2)) * 2 * 2 * (4 * K) ^ 2) *
            ∫⁻ x in truncatedCylinder z (L * r) ∩ {x | l < 16 * K * |f x|},
              ‖f x‖ₑ ^ (2 : ℝ) := by
  classical
  set A : ℝ := (2 : ℝ) ^ (N * (d + 2)) * 2 with hAdef
  have hA1 : 1 ≤ A := by
    have : (1 : ℝ) ≤ 2 ^ (N * (d + 2)) := one_le_pow₀ (by norm_num)
    rw [hAdef]
    linarith
  have hA0 : 0 < A := by linarith
  have hK0 : 0 < K := by linarith
  have hL0 : 0 < L := by linarith
  have hz0' : z.2 ≤ 0 := hz0.le
  have hint2 : Integrable (fun x => g x ^ 2) := hg.integrable_sq
  set P : ℕ → Prop := fun k => ENNReal.ofReal (l ^ 2) *
    volume (truncatedCylinder z (ρ₁ * (1 / 2) ^ k)) <
      ∫⁻ x in truncatedCylinder z (ρ₁ * (1 / 2) ^ k), ‖g x‖ₑ ^ (2 : ℝ) with hP
  -- some dyadic radius is above the level, by the Lebesgue point
  have hl2 : l ^ 2 < |g z ^ 2| := by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (g z)]
    exact pow_lt_pow_left₀ hlz hl.le (by norm_num)
  have hsq : Tendsto (fun ρ : ℝ => ρ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_pow 2).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have hsmall : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ^ 2 < -z.2 :=
    hsq.eventually (gt_mem_nhds (by linarith))
  have hev := ((hLeb (l ^ 2) hl2).and hsmall).and self_mem_nhdsWithin
  have hT : Tendsto (fun n : ℕ => ρ₁ * (1 / 2 : ℝ) ^ n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul ρ₁
      rwa [mul_zero] at this
    · exact mul_pos hρ₁ (pow_pos (by norm_num) n)
  have hDC : ∀ ρ : ℝ, ρ ^ 2 < -z.2 → truncatedCylinder z ρ = centeredCylinder z ρ := by
    intro ρ hρ
    refine inter_eq_left.2 fun y hy => ?_
    show y.2 ≤ 0
    linarith [hy.2.2]
  have hex : ∃ k, P k := by
    obtain ⟨n, hn⟩ := (hT.eventually hev).exists
    refine ⟨n, ?_⟩
    have hpos : 0 < ρ₁ * (1 / 2 : ℝ) ^ n := hn.2
    change _ < _
    rw [hDC _ hn.1.2]
    have h := ofReal_mul_volume_lt_of_lt_setAverage (volume_centeredCylinder_ne_top z hpos)
      hint2.abs.integrableOn (fun x => abs_nonneg _) (sq_nonneg l) hn.1.1
    simpa only [enorm_rpow_two_eq] using h
  -- the first such radius
  set k := Nat.find hex with hkdef
  have hk : P k := Nat.find_spec hex
  have hNk : N < k := by
    by_contra hcon
    exact absurd (htop k (not_lt.1 hcon)) (not_le.2 hk)
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0, pow_zero] at hN
      linarith
    · exact h0
  set j := k - N with hjdef
  have hkj : k = j + N := by omega
  have hjk : j < k := by omega
  have hj : ¬ P j := Nat.find_min hex hjk
  set r : ℝ := ρ₁ * (1 / 2) ^ k with hrdef
  set r' : ℝ := ρ₁ * (1 / 2) ^ j with hr'def
  have hr0 : 0 < r := mul_pos hρ₁ (pow_pos (by norm_num) k)
  have hr' : r' = 2 ^ N * r := by
    rw [hr'def, hrdef, hkj, pow_add]
    have h2 : (1 / 2 : ℝ) ^ N * 2 ^ N = 1 := by
      rw [← mul_pow]
      norm_num
    calc ρ₁ * (1 / 2 : ℝ) ^ j = ρ₁ * (1 / 2) ^ j * ((1 / 2) ^ N * 2 ^ N) := by rw [h2, mul_one]
      _ = 2 ^ N * (ρ₁ * ((1 / 2) ^ j * (1 / 2) ^ N)) := by ring
  have hr'0 : 0 < r' := by rw [hr']; positivity
  have hr'ρ : r' ≤ ρ₁ :=
    mul_le_of_le_one_right hρ₁.le (pow_le_one₀ (by norm_num) (by norm_num))
  have h5L : 5 * (L * r) ≤ r' := by
    rw [hr', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hN hr0.le
  have hLr0 : 0 < L * r := mul_pos hL0 hr0
  have hLr' : L * r ≤ r' := by linarith
  refine ⟨r, hr0, h5L.trans hr'ρ, ?_⟩
  -- the volume of `D_{r'}` against `D_{Lr}`
  have hvolr' : volume (truncatedCylinder z r') ≤
      ENNReal.ofReal A * volume (truncatedCylinder z (L * r)) := by
    calc volume (truncatedCylinder z r')
        ≤ ENNReal.ofReal (r' ^ (d + 2)) * cylinderUnitVolume d := volume_truncatedCylinder_le z hr'0
      _ = ENNReal.ofReal A * (ENNReal.ofReal (r ^ (d + 2)) *
            volume (PDE.euclideanBall (0 : Vec d) 1)) := by
          rw [hr', mul_pow, ← pow_mul, cylinderUnitVolume, hAdef, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
          ring
      _ ≤ ENNReal.ofReal A * (ENNReal.ofReal ((L * r) ^ (d + 2)) *
            volume (PDE.euclideanBall (0 : Vec d) 1)) :=
          mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal
            (pow_le_pow_left₀ hr0.le (le_mul_of_one_le_left hr0.le hL) _)) _) _
      _ ≤ ENNReal.ofReal A * volume (truncatedCylinder z (L * r)) :=
          mul_le_mul_right (volume_truncatedCylinder_ge hz0' hLr0) _
  have hP'j : ∫⁻ x in truncatedCylinder z r', ‖g x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (l ^ 2) * volume (truncatedCylinder z r') := not_lt.1 hj
  have hbig : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ r' → ∫⁻ x in truncatedCylinder z ρ, ‖g x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (l ^ 2 * A) * volume (truncatedCylinder z (L * r)) := by
    intro ρ hρ0 hρ
    calc ∫⁻ x in truncatedCylinder z ρ, ‖g x‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ x in truncatedCylinder z r', ‖g x‖ₑ ^ (2 : ℝ) :=
          lintegral_mono_set (truncatedCylinder_mono z hρ0 hρ)
      _ ≤ ENNReal.ofReal (l ^ 2) * volume (truncatedCylinder z r') := hP'j
      _ ≤ ENNReal.ofReal (l ^ 2) * (ENNReal.ofReal A * volume (truncatedCylinder z (L * r))) :=
          mul_le_mul_right hvolr' _
      _ = ENNReal.ofReal (l ^ 2 * A) * volume (truncatedCylinder z (L * r)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg l)]
  have hA : ∫⁻ x in truncatedCylinder z (5 * (L * r)), ‖g x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (l ^ 2 * A) * volume (truncatedCylinder z (L * r)) :=
    hbig _ (by positivity) h5L
  -- the absorbed term
  have hW0 : volume (truncatedCylinder z (L * r)) ≠ 0 := volume_truncatedCylinder_ne_zero hz0' hLr0
  have hWt : volume (truncatedCylinder z (L * r)) ≠ ⊤ := volume_truncatedCylinder_ne_top z hLr0
  have hθ : ENNReal.ofReal (1 / (2 * A)) *
      ((volume (truncatedCylinder z (L * r)))⁻¹ *
        ∫⁻ x in truncatedCylinder z (L * r), ‖g x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
      ENNReal.ofReal (l / 2) := by
    have hsub : ∫⁻ x in truncatedCylinder z (L * r), ‖g x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal ((l * A) ^ 2) * volume (truncatedCylinder z (L * r)) := by
      refine (hbig (L * r) hLr0.le hLr').trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      have hsq' : (l * A) ^ 2 = l ^ 2 * A * A := by ring
      rw [hsq']
      exact le_mul_of_one_le_right (by positivity) hA1
    have hm := meanPow_two_le_of_lintegral_le hW0 hWt (by positivity) hsub
    calc _ ≤ ENNReal.ofReal (1 / (2 * A)) * ENNReal.ofReal (l * A) := mul_le_mul_right hm _
      _ = ENNReal.ofReal (l / 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have h1 : 1 / (2 * A) * (l * A) = l / 2 * (A / A) := by ring
        rw [h1, div_self hA0.ne', mul_one]
  -- the reverse Hölder inequality at the stopping radius
  have hlam : ENNReal.ofReal l < spaceTimeMeanLpNorm (truncatedCylinder z r) 2 g := by
    rw [← ENNReal.ofReal_ofNat 2, spaceTimeMeanLpNorm_eq two_pos hgm,
      ofReal_lt_meanPow_iff two_pos hl.le (volume_truncatedCylinder_ne_zero hz0' hr0)
        (volume_truncatedCylinder_ne_top z hr0), Real.rpow_two]
    exact hk
  have hsubR : truncatedCylinder z (L * r) ⊆ parabolicCylinder d R :=
    (truncatedCylinder_mono z hLr0.le (hLr'.trans hr'ρ)).trans hzR
  have hRH' := hRH z r hr0 hz0' hsubR
  rw [← ENNReal.ofReal_ofNat 2, spaceTimeMeanLpNorm_eq two_pos hgm,
    spaceTimeMeanLpNorm_eq two_pos hgm, spaceTimeMeanLpNorm_eq two_pos hfm,
    spaceTimeMeanLpNorm_eq (by linarith : (0 : ℝ) < q) hgm] at hRH'
  rw [← ENNReal.ofReal_ofNat 2, spaceTimeMeanLpNorm_eq two_pos hgm] at hlam
  set c : ℝ := l / (4 * K) with hcdef
  have hc0 : 0 < c := by positivity
  have hcases : ENNReal.ofReal c < ((volume (truncatedCylinder z (L * r)))⁻¹ *
        ∫⁻ x in truncatedCylinder z (L * r), ‖g x‖ₑ ^ q) ^ (1 / q) ∨
      ENNReal.ofReal c < ((volume (truncatedCylinder z (L * r)))⁻¹ *
        ∫⁻ x in truncatedCylinder z (L * r), ‖f x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    by_contra hcon
    simp only [not_or, not_lt] at hcon
    have h1 := hlam.trans_le hRH'
    have h2 : ENNReal.ofReal (l / 2) + ENNReal.ofReal K * (ENNReal.ofReal c + ENNReal.ofReal c) =
        ENNReal.ofReal l := by
      rw [← ENNReal.ofReal_add hc0.le hc0.le, ← ENNReal.ofReal_mul hK0.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity), hcdef]
      congr 1
      field_simp
      ring
    exact absurd (h1.trans_le ((add_le_add hθ (mul_le_mul_right
      (add_le_add hcon.1 hcon.2) _)).trans h2.le)) (lt_irrefl _)
  have hset : ∀ h : Vec d × ℝ → ℝ, {x | c < 4 * |h x|} = {x | l < 16 * K * |h x|} := by
    intro h
    ext x
    simp only [mem_ofPred_eq, hcdef, div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * K)]
    constructor <;> intro hx <;> linarith
  have hV : volume (truncatedCylinder z (L * r)) ≤
      ENNReal.ofReal (2 * c ^ (-q)) *
          (∫⁻ x in truncatedCylinder z (L * r) ∩ {x | l < 16 * K * |g x|}, ‖g x‖ₑ ^ q) +
        ENNReal.ofReal (2 * c ^ (-(2 : ℝ))) *
          ∫⁻ x in truncatedCylinder z (L * r) ∩ {x | l < 16 * K * |f x|}, ‖f x‖ₑ ^ (2 : ℝ) := by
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
  calc ∫⁻ x in truncatedCylinder z (5 * (L * r)), ‖g x‖ₑ ^ (2 : ℝ)
      ≤ ENNReal.ofReal (l ^ 2 * A) * volume (truncatedCylinder z (L * r)) := hA
    _ ≤ ENNReal.ofReal (l ^ 2 * A) *
          (ENNReal.ofReal (2 * c ^ (-q)) *
              (∫⁻ x in truncatedCylinder z (L * r) ∩ {x | l < 16 * K * |g x|}, ‖g x‖ₑ ^ q) +
            ENNReal.ofReal (2 * c ^ (-(2 : ℝ))) *
              ∫⁻ x in truncatedCylinder z (L * r) ∩ {x | l < 16 * K * |f x|},
                ‖f x‖ₑ ^ (2 : ℝ)) := mul_le_mul_right hV _
    _ = ENNReal.ofReal (l ^ 2 * A * (2 * c ^ (-q))) *
              (∫⁻ x in truncatedCylinder z (L * r) ∩ {x | l < 16 * K * |g x|}, ‖g x‖ₑ ^ q) +
            ENNReal.ofReal (l ^ 2 * A * (2 * c ^ (-(2 : ℝ)))) *
              ∫⁻ x in truncatedCylinder z (L * r) ∩ {x | l < 16 * K * |f x|},
                ‖f x‖ₑ ^ (2 : ℝ) := by
        have hA0' : 0 ≤ l ^ 2 * A := by positivity
        rw [ENNReal.ofReal_mul hA0', ENNReal.ofReal_mul hA0']
        ring
    _ ≤ _ := by
        rw [hcoef_f]
        gcongr

/-! ## The level set estimate on `Q_{σR}` -/

/-- **The local level set estimate.** Let `1 ≤ q < 2`, `K, L ≥ 1`, `2^N ≥ 5L`, and assume the
reverse Hölder inequality on the truncated cylinders inside `Q_R` with
`θ₀ = 1 / (2 · 2^{N(d+2)} · 2)`. For `0 ≤ σ < τ ≤ 1` and a level `λ > 0` with
`∫_{Q_R} g² ≤ λ² ((τ - σ) R 2^{-N})^{d+2} |B_1|` (that is, `λ ≥ λ₀`),
`∫_{Q_{σR} ∩ {|g| > λ}} g² ≤ c₁ λ^{2-q} ∫_{Q_{τR} ∩ {16K|g| > λ}} |g|^q
  + c₁ ∫_{Q_{τR} ∩ {16K|f| > λ}} f²`, with `c₁ = 2^{N(d+2)} · 8 (4K)²`. -/
theorem localParabolicLevelSet_estimate {q K L : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2) (hK : 1 ≤ K)
    (hL : 1 ≤ L) {N : ℕ} (hN : 5 * L ≤ 2 ^ N) {R σ τ l : ℝ} (hR : 0 < R) (hσ : 0 ≤ σ)
    (hστ : σ < τ) (hτ : τ ≤ 1) (hl : 0 < l) {f g : Vec d × ℝ → ℝ} (hfm : Measurable f)
    (hgm : Measurable g) (hg : MemLp g 2 volume)
    (hRH : IsTruncatedReverseHolder R (1 / (2 * ((2 : ℝ) ^ (N * (d + 2)) * 2))) q K L f g)
    (hlev : ∫⁻ x in parabolicCylinder d R, ‖g x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (l ^ 2 * ((τ - σ) * R * (1 / 2) ^ N) ^ (d + 2)) *
        volume (PDE.euclideanBall (0 : Vec d) 1)) :
    ∫⁻ x in parabolicCylinder d (σ * R) ∩ {x | l < |g x|}, ‖g x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (N * (d + 2)) * 2 * 2 * (4 * K) ^ 2 * l ^ (2 - q)) *
          (∫⁻ x in parabolicCylinder d (τ * R) ∩ {x | l < 16 * K * |g x|}, ‖g x‖ₑ ^ q) +
        ENNReal.ofReal ((2 : ℝ) ^ (N * (d + 2)) * 2 * 2 * (4 * K) ^ 2) *
          ∫⁻ x in parabolicCylinder d (τ * R) ∩ {x | l < 16 * K * |f x|}, ‖f x‖ₑ ^ (2 : ℝ) := by
  set c₁ : ℝ := (2 : ℝ) ^ (N * (d + 2)) * 2 * 2 * (4 * K) ^ 2 with hc₁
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
  -- no radius `ρ₁ 2^{-j}`, `j ≤ N`, is above the level
  have htop : ∀ z ∈ parabolicCylinder d (σ * R), ∀ j ≤ N,
      ∫⁻ x in truncatedCylinder z (ρ₁ * (1 / 2) ^ j), ‖g x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (l ^ 2) * volume (truncatedCylinder z (ρ₁ * (1 / 2) ^ j)) := by
    intro z hz j hj
    have hz0 : z.2 ≤ 0 := mem_parabolicCylinder_snd_nonpos hz
    have hb0 : 0 < ρ₁ * (1 / 2 : ℝ) ^ j := mul_pos hρ₁ (pow_pos (by norm_num) j)
    have hb1 : ρ₁ * (1 / 2 : ℝ) ^ j ≤ ρ₁ :=
      mul_le_of_le_one_right hρ₁.le (pow_le_one₀ (by norm_num) (by norm_num))
    have hab : ρ₁ * (1 / 2 : ℝ) ^ N ≤ ρ₁ * (1 / 2) ^ j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj) hρ₁.le
    have hN0 : 0 ≤ ρ₁ * (1 / 2 : ℝ) ^ N := (mul_pos hρ₁ (pow_pos (by norm_num) N)).le
    calc ∫⁻ x in truncatedCylinder z (ρ₁ * (1 / 2) ^ j), ‖g x‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ x in parabolicCylinder d R, ‖g x‖ₑ ^ (2 : ℝ) :=
          lintegral_mono_set ((hDsub z hz _ hb0.le hb1).trans hQτR)
      _ ≤ ENNReal.ofReal (l ^ 2 * (ρ₁ * (1 / 2) ^ N) ^ (d + 2)) *
            volume (PDE.euclideanBall (0 : Vec d) 1) := hlev
      _ ≤ ENNReal.ofReal (l ^ 2) * (ENNReal.ofReal ((ρ₁ * (1 / 2) ^ j) ^ (d + 2)) *
            volume (PDE.euclideanBall (0 : Vec d) 1)) := by
          rw [ENNReal.ofReal_mul (sq_nonneg l), mul_assoc]
          exact mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal
            (pow_le_pow_left₀ hN0 hab _)) _) _
      _ ≤ ENNReal.ofReal (l ^ 2) * volume (truncatedCylinder z (ρ₁ * (1 / 2) ^ j)) :=
          mul_le_mul_right (volume_truncatedCylinder_ge hz0 hb0) _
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
    truncatedCylinder_stopping hq1 hq2 hK hL hN hl hρ₁ hfm hgm hg hRH (hTneg z hz)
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
