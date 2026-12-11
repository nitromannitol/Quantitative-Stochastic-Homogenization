import QuantitativeStochasticHomogenization.Ch07.Sec01.GoodLambda
import QuantitativeStochasticHomogenization.Ch07.Sec02.Statements

/-!
# The good-λ inequality (7.35) in the proof of Lemma 7.8

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 7.2, proof of Lemma 7.8, the good-λ inequality (7.35): the global version on a domain `U`
of the inequality (7.10) of the proof of Lemma 7.2 (`cz_goodLambda`). As there, `G` stands for
`ε⁻¹ g`, `η` for `εA + δ`, and `E` is the `ℓ²` combination
`E(z, ρ) = (‖f‖²_{L̲²(B_ρ(z) ∩ U)} + ‖G‖²_{L̲²(B_ρ(z) ∩ U)})^{1/2}` of erratum E-b. The hypotheses
are (7.31) and (7.32) in the form the proof of Lemma 7.2 uses, for every `z ∈ U` and every
`ρ ∈ (0, D]`: `‖h‖_{L̲^q(B_ρ(z) ∩ U)} ≤ A (1 + ε) E(z, 2ρ)` and
`‖f - h‖_{L̲²(B_ρ(z) ∩ U)} ≤ η E(z, 2ρ)` for some `h`, where `D` bounds the Euclidean diameter of
`U`. With `λ₀ = 8^d C_U⁴ (‖f‖_{L̲²(U)} + ‖G‖_{L̲²(U)})` (the bound of (7.34)), every `λ > λ₀`,
`M ≥ 1` and `ε ≤ 1` give
`∫_{U ∩ {|f| > Mλ}} f² ≤ 2 C_U³ (2 (M/2)^{2-q} (2A)^q + 6 η²)
  (∫_{U ∩ {|f| > λ/2}} f² + ∫_{U ∩ {|G| > λ/2}} G²)` (`cz_goodLambda_domain`).

The proof is the book's ("proceeding as in the proof of Lemma 7.2, by introducing pointwise exit
radii ..., using (7.30) to control volume factors close to the boundary, and finally applying
Vitali's covering theorem"), with this `E`:

* at almost every `z ∈ U`, the balls `B_ρ(z)` are contained in the open set `U` for small `ρ`,
  so Lebesgue differentiation gives `E(z, ρ)² → f(z)² + G(z)²` as `ρ → 0`;
* `ρ ↦ E(z, ρ)²` is continuous on `(0, ∞)` (`continuousAt_scalarRms_ball_inter`); the ball
  `B_{2D}(z)` contains `U`, and (7.30) applied six times gives
  `E(z, ρ) ≤ C_U³ (‖f‖_{L̲²(U)} + ‖G‖_{L̲²(U)}) ≤ λ₀` for `ρ ∈ [2D/64, 2D)`. The book's `λ₀` (7.34)
  is `sup_x (64^d C_U^8)^{1/2} E(x, R)`, `R = diam U`, which is at most
  `8^d C_U⁴ (‖f‖_{L̲²(U)} + ‖G‖_{L̲²(U)})`. So at a point `z` with `|f(z)| > Mλ` the exit radius
  `r_z` has `E(z, r_z) = λ` and `E(z, ρ) ≤ λ` for `ρ ∈ (r_z, 2D)`, as in Lemma 7.2
  (`exists_cz_stopping_radius_domain`);
* the stopping bound (7.12) (`volume_mul_sq_le_levelSets`, erratum E-b) holds on `B_{r_z}(z) ∩ U`,
  the hypotheses at `5r_z` and `E(z, 10r_z) ≤ λ` give (7.13) `‖h‖ ≤ A (1 + ε) λ ≤ 2Aλ` and (7.14)
  `‖f - h‖ ≤ ηλ` on `B_{5r_z}(z) ∩ U`, hence the level set estimate (7.15)
  (`setLIntegral_levelSet_le_of_approx`, for any set of finite positive measure) there, and
  (7.30) applied three times compares `|B_{5r_z}(z) ∩ U|` with `|B_{r_z}(z) ∩ U|`;
* the Vitali covering lemma (Lemma C.5) sums these bounds over a countable disjoint subfamily; the
  balls `B_r(z) ∩ U` of the subfamily are disjoint subsets of `U`.

The hypotheses are needed only at radii `ρ ≤ D`, which Lemma 7.8's hypotheses (at `r < 8 diam U`)
contain.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- A ball centred at a point of an open set meets it in a set of positive measure. -/
theorem volume_ball_inter_ne_zero {U : Set (Vec d)} (hU : IsOpen U) {z : Vec d} (hz : z ∈ U)
    {r : ℝ} (hr : 0 < r) : volume (ball z r ∩ U) ≠ 0 :=
  ((isOpen_ball_vitali z r).inter hU).measure_ne_zero volume ⟨z, mem_ball_self_of_pos z hr, hz⟩

theorem volume_ball_inter_ne_top (U : Set (Vec d)) (z : Vec d) (r : ℝ) :
    volume (ball z r ∩ U) ≠ ⊤ :=
  ne_top_of_le_ne_top (volume_ball_ne_top' z r) (measure_mono inter_subset_left)

/-- If the Euclidean diameter of `U` is at most `D < ρ`, every ball of radius `ρ` centred in `U`
contains `U`. -/
theorem ball_inter_eq_of_diam_le {U : Set (Vec d)} {D ρ : ℝ}
    (hdiam : ∀ x ∈ U, ∀ y ∈ U, euclideanNorm (x - y) ≤ D) (hDρ : D < ρ) {z : Vec d}
    (hz : z ∈ U) : ball z ρ ∩ U = U :=
  inter_eq_right.mpr fun y hy => lt_of_le_of_lt (hdiam y hy z hz) hDρ

/-- The doubling condition (7.30) iterated: `|B_{2^k r}(x) ∩ U| ≤ C_U^k |B_r(x) ∩ U|`. -/
theorem IsRelativelyDoubling.volume_ball_pow_mul_inter_le {U : Set (Vec d)} {CU : ℝ}
    (h : IsRelativelyDoubling U CU) (hCU : 0 ≤ CU) {x : Vec d} (hx : x ∈ U) {r : ℝ}
    (hr : 0 < r) (k : ℕ) :
    volume (ball x (2 ^ k * r) ∩ U) ≤ ENNReal.ofReal (CU ^ k) * volume (ball x r ∩ U) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : (2 : ℝ) ^ (k + 1) * r = 2 * (2 ^ k * r) := by ring
    rw [e]
    calc volume (ball x (2 * (2 ^ k * r)) ∩ U)
        ≤ ENNReal.ofReal CU * volume (ball x (2 ^ k * r) ∩ U) := h x hx _ (by positivity)
      _ ≤ ENNReal.ofReal CU * (ENNReal.ofReal (CU ^ k) * volume (ball x r ∩ U)) := by gcongr
      _ = ENNReal.ofReal (CU ^ (k + 1)) * volume (ball x r ∩ U) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hCU, pow_succ, mul_comm CU]

/-- `‖h‖_{L̲²(B)} ≤ c ‖h‖_{L̲²(B')}` for `B ⊆ B'` with `|B'| ≤ c² |B|`. -/
theorem eLpMeanNormOn_two_le_of_volume_le {B B' : Set (Vec d)} (hsub : B ⊆ B')
    (hB0 : volume B ≠ 0) (hB't : volume B' ≠ ⊤) {c : ℝ} (hc : 0 ≤ c)
    (hvol : volume B' ≤ ENNReal.ofReal (c ^ 2) * volume B) {h : Vec d → ℝ} (hh : Measurable h) :
    PDE.eLpMeanNormOn B 2 h ≤ ENNReal.ofReal c * PDE.eLpMeanNormOn B' 2 h := by
  have hBt : volume B ≠ ⊤ := ne_top_of_le_ne_top hB't (measure_mono hsub)
  have hB'0 : volume B' ≠ 0 := fun h0 => hB0 (measure_mono_null hsub h0)
  have e1 := eLpMeanNormOn_rpow_eq (U := B) two_pos hh.aestronglyMeasurable.restrict
  have e2 := eLpMeanNormOn_rpow_eq (U := B') two_pos hh.aestronglyMeasurable.restrict
  rw [ENNReal.ofReal_ofNat] at e1 e2
  rw [← ENNReal.rpow_le_rpow_iff (z := 2) two_pos, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
    ENNReal.ofReal_rpow_of_nonneg hc zero_le_two, Real.rpow_two, e1, e2]
  have hratio : (volume B)⁻¹ * volume B' ≤ ENNReal.ofReal (c ^ 2) := by
    calc (volume B)⁻¹ * volume B' ≤ (volume B)⁻¹ * (ENNReal.ofReal (c ^ 2) * volume B) := by
          gcongr
      _ = ENNReal.ofReal (c ^ 2) := by
          rw [mul_comm (ENNReal.ofReal _), ← mul_assoc, ENNReal.inv_mul_cancel hB0 hBt, one_mul]
  calc (volume B)⁻¹ * ∫⁻ x in B, ‖h x‖ₑ ^ (2 : ℝ)
      ≤ (volume B)⁻¹ * ∫⁻ x in B', ‖h x‖ₑ ^ (2 : ℝ) := by gcongr
    _ = (volume B)⁻¹ * volume B' * ((volume B')⁻¹ * ∫⁻ x in B', ‖h x‖ₑ ^ (2 : ℝ)) := by
        rw [mul_assoc, ← mul_assoc (volume B'), ENNReal.mul_inv_cancel hB'0 hB't, one_mul]
    _ ≤ _ := by gcongr

/-- `r ↦ ‖w‖_{L̲²(B_r(z) ∩ U)}` is continuous on `(0, ∞)` for `z` in an open set `U` and
`w ∈ L²(U)`: `∫_{B_r(z) ∩ U} w²` and `|B_r(z) ∩ U|` are continuous in `r` (the spheres are null
sets), and `|B_r(z) ∩ U| > 0`. -/
theorem continuousAt_scalarRms_ball_inter {U : Set (Vec d)} (hU : IsOpen U) {z : Vec d}
    (hz : z ∈ U) {w : Vec d → ℝ} (hw : MemLp w 2 (volume.restrict U)) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ContinuousAt (fun r => scalarRms volume (ball z r ∩ U) w) r₀ := by
  have hlt : r₀ < r₀ + 1 := by linarith
  have hI : ContinuousAt (fun r => ∫ y in ball z r, U.indicator (fun y => w y ^ 2) y) r₀ :=
    continuousAt_setIntegral_ball_of_integrableOn
      ((show IntegrableOn (fun y => w y ^ 2) U volume from hw.integrable_sq).integrable_indicator
        hU.measurableSet).integrableOn hr₀ hlt
  have hV : ContinuousAt (fun r => ∫ y in ball z r, U.indicator (fun _ => (1 : ℝ)) y) r₀ :=
    continuousAt_setIntegral_ball_of_integrableOn
      ((integrableOn_const (volume_ball_ne_top' z (r₀ + 1))).indicator hU.measurableSet) hr₀ hlt
  have hV0 : (∫ y in ball z r₀, U.indicator (fun _ => (1 : ℝ)) y) ≠ 0 := by
    rw [setIntegral_indicator hU.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
    exact (ENNReal.toReal_pos (volume_ball_inter_ne_zero hU hz hr₀)
      (volume_ball_inter_ne_top U z r₀)).ne'
  refine ((hV.inv₀ hV0).mul hI).sqrt.congr (Eventually.of_forall fun r => ?_)
  simp only [Pi.mul_apply, Pi.inv_apply, scalarRms, setAverage_eq,
    setIntegral_indicator hU.measurableSet, setIntegral_const, smul_eq_mul, mul_one]

/-- **The exit radius on `U`, (7.11) as in Lemma 7.2.** Let `ρ₁ = 2D`, so that `B_{ρ₁}(z) ⊇ U`
for `z ∈ U`, and let `λ > λ₀ = 8^d C_U⁴ (‖f‖_{L̲²(U)} + ‖G‖_{L̲²(U)})` (the bound of (7.34)). At a
point `z ∈ U` with `|f(z)| > λ` where
`E(z, r)² = ‖f‖²_{L̲²(B_r(z) ∩ U)} + ‖G‖²_{L̲²(B_r(z) ∩ U)} → f(z)² + G(z)²` as `r → 0` (the `ℓ²`
combination of erratum E-b), there is `r_z ∈ (0, ρ₁/64)` with `E(z, r_z) = λ` and `E(z, r) ≤ λ`
for `r ∈ (r_z, ρ₁)`: `r ↦ E(z, r)²` is continuous, and (7.30) applied six times gives
`E(z, r) ≤ ‖f‖_{L̲²(B_r(z) ∩ U)} + ‖G‖_{L̲²(B_r(z) ∩ U)}
  ≤ C_U³ (‖f‖_{L̲²(U)} + ‖G‖_{L̲²(U)}) ≤ λ₀ < λ` for `r ∈ [ρ₁/64, ρ₁)`. -/
theorem exists_cz_stopping_radius_domain {U : Set (Vec d)} (hU : IsOpen U) {D CU : ℝ}
    (hD : 0 < D) (hdiam : ∀ x ∈ U, ∀ y ∈ U, euclideanNorm (x - y) ≤ D) (hCU : 1 ≤ CU)
    (hdoub : IsRelativelyDoubling U CU) {f G : Vec d → ℝ} (hfm : Measurable f)
    (hGm : Measurable G) (hf2 : MemLp f 2 (volume.restrict U))
    (hG2 : MemLp G 2 (volume.restrict U)) {l : ℝ} (hl : 0 < l)
    (hl₀ : ENNReal.ofReal (8 ^ d * CU ^ 4) *
        (PDE.eLpMeanNormOn U 2 f + PDE.eLpMeanNormOn U 2 G) < ENNReal.ofReal l)
    {z : Vec d} (hz : z ∈ U) (hzl : l < |f z|)
    (hlim : Tendsto (fun r => PDE.eLpMeanNormOn (ball z r ∩ U) 2 f ^ 2 +
        PDE.eLpMeanNormOn (ball z r ∩ U) 2 G ^ 2)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (f z ^ 2 + G z ^ 2)))) :
    ∃ r : ℝ, 0 < r ∧ r < 2 * D / 64 ∧
      PDE.eLpMeanNormOn (ball z r ∩ U) 2 f ^ 2 + PDE.eLpMeanNormOn (ball z r ∩ U) 2 G ^ 2 =
        ENNReal.ofReal (l ^ 2) ∧
      ∀ ρ, r < ρ → ρ < 2 * D →
        PDE.eLpMeanNormOn (ball z ρ ∩ U) 2 f ^ 2 + PDE.eLpMeanNormOn (ball z ρ ∩ U) 2 G ^ 2 ≤
          ENNReal.ofReal (l ^ 2) := by
  set ρ₁ := 2 * D with hρ₁
  have hρ₁0 : 0 < ρ₁ := by positivity
  have hCU0 : 0 ≤ CU := by linarith
  have hmemf : ∀ r, MemLp f 2 (volume.restrict (ball z r ∩ U)) := fun r =>
    hf2.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
  have hmemG : ∀ r, MemLp G 2 (volume.restrict (ball z r ∩ U)) := fun r =>
    hG2.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
  set e : ℝ → ℝ := fun r =>
    scalarRms volume (ball z r ∩ U) f ^ 2 + scalarRms volume (ball z r ∩ U) G ^ 2 with he
  have hEe : ∀ r, 0 < r →
      PDE.eLpMeanNormOn (ball z r ∩ U) 2 f ^ 2 + PDE.eLpMeanNormOn (ball z r ∩ U) 2 G ^ 2 =
        ENNReal.ofReal (e r) := by
    intro r hr
    rw [eLpMeanNormOn_two_eq_ofReal_scalarRms (volume_ball_inter_ne_zero hU hz hr) (hmemf r),
      eLpMeanNormOn_two_eq_ofReal_scalarRms (volume_ball_inter_ne_zero hU hz hr) (hmemG r),
      ← ofReal_sq_add_sq (by unfold scalarRms; positivity) (by unfold scalarRms; positivity)]
  have hcont : ∀ r ∈ Ioo 0 ρ₁, ContinuousAt e r := fun r hr =>
    ((continuousAt_scalarRms_ball_inter hU hz hf2 hr.1).pow 2).add
      ((continuousAt_scalarRms_ball_inter hU hz hG2 hr.1).pow 2)
  -- `E(z, r) ≤ C_U³ (‖f‖_{L̲²(U)} + ‖G‖_{L̲²(U)}) ≤ λ₀ < λ` for `r ∈ [ρ₁/64, ρ₁)`
  have hup : ∀ r ∈ Ico (ρ₁ / 64) ρ₁, e r < l ^ 2 := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr.1
    have hU64 : ball z (2 ^ 6 * r) ∩ U = U :=
      ball_inter_eq_of_diam_le hdiam (by
        have := hr.1
        rw [hρ₁, div_le_iff₀ (by norm_num)] at this
        norm_num
        linarith) hz
    have hvol : volume U ≤ ENNReal.ofReal ((CU ^ 3) ^ 2) * volume (ball z r ∩ U) := by
      have h6 := hdoub.volume_ball_pow_mul_inter_le hCU0 hz hr0 6
      have e : (CU ^ 3) ^ 2 = CU ^ 6 := by ring
      rw [e]
      rw [hU64] at h6
      exact h6
    have hUt : volume U ≠ ⊤ := by
      rw [← hU64]
      exact volume_ball_inter_ne_top U z _
    have hN : ∀ h : Vec d → ℝ, Measurable h →
        PDE.eLpMeanNormOn (ball z r ∩ U) 2 h ≤ ENNReal.ofReal (CU ^ 3) * PDE.eLpMeanNormOn U 2 h :=
      fun h hm => eLpMeanNormOn_two_le_of_volume_le inter_subset_right
        (volume_ball_inter_ne_zero hU hz hr0) hUt (by positivity) hvol hm
    have hc : CU ^ 3 ≤ 8 ^ d * CU ^ 4 := by
      have h1 : CU ^ 3 ≤ CU ^ 4 := pow_le_pow_right₀ hCU (by norm_num)
      have h2 : (1 : ℝ) ≤ 8 ^ d := one_le_pow₀ (by norm_num)
      nlinarith [pow_nonneg hCU0 4]
    have hE : PDE.eLpMeanNormOn (ball z r ∩ U) 2 f + PDE.eLpMeanNormOn (ball z r ∩ U) 2 G ≤
        ENNReal.ofReal (8 ^ d * CU ^ 4) *
          (PDE.eLpMeanNormOn U 2 f + PDE.eLpMeanNormOn U 2 G) := by
      rw [mul_add]
      gcongr
      · exact (hN f hfm).trans (by gcongr)
      · exact (hN G hGm).trans (by gcongr)
    have h3 := (sq_add_sq_le_add_sq_ennreal _ _).trans_lt
      ((ENNReal.pow_lt_pow_left_iff two_ne_zero).mpr (hE.trans_lt hl₀))
    rw [hEe r hr0, ← ENNReal.ofReal_pow hl.le] at h3
    exact (ENNReal.ofReal_lt_ofReal_iff (pow_pos hl 2)).mp h3
  -- `E(z, r) > λ` for small `r`
  have hlow : ∃ r ∈ Ioo 0 (ρ₁ / 64), l ^ 2 < e r := by
    have hgt : ENNReal.ofReal (l ^ 2) < ENNReal.ofReal (f z ^ 2 + G z ^ 2) := by
      refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr ?_
      have h2 : l ^ 2 < f z ^ 2 := by
        rw [← sq_abs (f z)]
        exact pow_lt_pow_left₀ hzl hl.le two_ne_zero
      nlinarith [sq_nonneg (G z)]
    have hev := hlim.eventually (lt_mem_nhds hgt)
    obtain ⟨r, hrl, hr0, hr64⟩ := (hev.and (eventually_mem_nhdsWithin.and
      (nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < ρ₁ / 64 by positivity))))).exists
    have hr0' : (0 : ℝ) < r := hr0
    have hr64' : r < ρ₁ / 64 := hr64
    refine ⟨r, ⟨hr0', hr64'⟩, ?_⟩
    rw [hEe r hr0'] at hrl
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hrl
  obtain ⟨rx, ⟨hrx0, hrx64⟩, hex, hexle⟩ := exists_exit_radius hρ₁0 hcont hup hlow
  refine ⟨rx, hrx0, hrx64, ?_, fun ρ hρ hρ₁' => ?_⟩
  · rw [hEe rx hrx0, hex]
  · rw [hEe ρ (hrx0.trans hρ)]
    exact ENNReal.ofReal_le_ofReal (hexle ρ ⟨hρ, hρ₁'⟩)

/-- **The good-λ inequality (7.35)** on a domain `U` satisfying (7.30), with `G = ε⁻¹ g`,
`η = εA + δ`, the `ℓ²` combination `E` of erratum E-b and the hypotheses
`‖h‖_{L̲^q(B_ρ(z) ∩ U)} ≤ A (1 + ε) E(z, 2ρ)`, `‖f - h‖_{L̲²(B_ρ(z) ∩ U)} ≤ η E(z, 2ρ)`: for
`ε ≤ 1`, `M ≥ 1` and `λ > λ₀ = 8^d C_U⁴ (‖f‖_{L̲²(U)} + ‖G‖_{L̲²(U)})` (7.34),
`∫_{U ∩ {|f| > Mλ}} f² ≤ 2 C_U³ (2 (M/2)^{2-q} (2A)^q + 6 η²)
  (∫_{U ∩ {|f| > λ/2}} f² + ∫_{U ∩ {|G| > λ/2}} G²)`.
As in the proof of Lemma 7.2: the exit radius `r_x` (`exists_cz_stopping_radius_domain`), (7.12)
on `B_{r_x}(x) ∩ U`, the hypotheses at `5r_x` with `E(x, 10r_x) ≤ λ` (which give (7.13)
`‖h‖ ≤ A (1 + ε) λ ≤ 2Aλ` and (7.14) `‖f - h‖ ≤ ηλ`), (7.15) on `B_{5r_x}(x) ∩ U` with
`|B_{5r_x}(x) ∩ U| ≤ C_U³ |B_{r_x}(x) ∩ U|` by (7.30), and Vitali. -/
theorem cz_goodLambda_domain {U : Set (Vec d)} (hU : IsOpen U) {D CU q A ε η M l : ℝ}
    (hD : 0 < D) (hdiam : ∀ x ∈ U, ∀ y ∈ U, euclideanNorm (x - y) ≤ D) (hCU : 1 ≤ CU)
    (hdoub : IsRelativelyDoubling U CU) (hq : 2 < q) (hA : 0 ≤ A) (hε : ε ≤ 1) (hη : 0 ≤ η)
    (hM : 1 ≤ M) (hl : 0 < l) {f G : Vec d → ℝ} (hfm : Measurable f) (hGm : Measurable G)
    (hf2 : MemLp f 2 (volume.restrict U)) (hG2 : MemLp G 2 (volume.restrict U))
    (happrox : ∀ z ∈ U, ∀ ρ : ℝ, 0 < ρ → ρ ≤ D →
      ∃ h : Vec d → ℝ, Measurable h ∧
        PDE.eLpMeanNormOn (ball z ρ ∩ U) (ENNReal.ofReal q) h ≤ ENNReal.ofReal (A * (1 + ε)) *
          (PDE.eLpMeanNormOn (ball z (2 * ρ) ∩ U) 2 f ^ 2 +
            PDE.eLpMeanNormOn (ball z (2 * ρ) ∩ U) 2 G ^ 2) ^ (1 / 2 : ℝ) ∧
        PDE.eLpMeanNormOn (ball z ρ ∩ U) 2 (f - h) ≤ ENNReal.ofReal η *
          (PDE.eLpMeanNormOn (ball z (2 * ρ) ∩ U) 2 f ^ 2 +
            PDE.eLpMeanNormOn (ball z (2 * ρ) ∩ U) 2 G ^ 2) ^ (1 / 2 : ℝ))
    (hl₀ : ENNReal.ofReal (8 ^ d * CU ^ 4) *
        (PDE.eLpMeanNormOn U 2 f + PDE.eLpMeanNormOn U 2 G) < ENNReal.ofReal l) :
    ∫⁻ x in U ∩ {x | M * l < |f x|}, ‖f x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (2 * CU ^ 3 * (2 * (M / 2) ^ (2 - q) * (2 * A) ^ q + 6 * η ^ 2)) *
        ((∫⁻ x in U ∩ {x | l / 2 < |f x|}, ‖f x‖ₑ ^ (2 : ℝ)) +
          ∫⁻ x in U ∩ {x | l / 2 < |G x|}, ‖G x‖ₑ ^ (2 : ℝ)) := by
  classical
  have hρ₁0 : 0 < 2 * D := by positivity
  have hCU0 : 0 ≤ CU := by linarith
  set c₀ : ℝ := 2 * (M / 2) ^ (2 - q) * (2 * A) ^ q + 6 * η ^ 2 with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  -- the points of `{|f| > Mλ} ∩ G`
  set Z : Set (Vec d) := {z | z ∈ U ∧ M * l < |f z| ∧
      Tendsto (fun r => PDE.eLpMeanNormOn (ball z r ∩ U) 2 f ^ 2 +
        PDE.eLpMeanNormOn (ball z r ∩ U) 2 G ^ 2)
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal (f z ^ 2 + G z ^ 2)))} with hZ
  set S := {x | M * l < |f x|} with hS
  -- `|U \ G| = 0`: small balls centred in `U` lie in `U` (Lebesgue differentiation)
  have hnull : volume ((U ∩ S) \ Z) = 0 := by
    have haf := ae_tendsto_scalarRms_ball hU hf2
    have haG := ae_tendsto_scalarRms_ball hU hG2
    refine measure_mono_null ?_ (ae_iff.mp (haf.and haG))
    rintro x ⟨⟨hxU, hxl⟩, hxZ⟩ hP
    apply hxZ
    refine ⟨hxU, hxl, ?_⟩
    have h1 := ENNReal.tendsto_ofReal (((hP.1 hxU).pow 2).add ((hP.2 hxU).pow 2))
    rw [sq_abs, sq_abs] at h1
    refine h1.congr' ?_
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hxU
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds hε)] with r (hr : 0 < r) (hrε : r < ε)
    have hsub : ball x r ⊆ U := fun y hy => hεU (by
      have hy' : euclideanNorm (y - x) < r := hy
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt (norm_le_euclideanNorm _) (hy'.trans hrε))
    rw [inter_eq_left.mpr hsub,
      eLpMeanNormOn_two_eq_ofReal_scalarRms (volume_ball_ne_zero' x hr)
        (hf2.mono_measure (Measure.restrict_mono hsub le_rfl)),
      eLpMeanNormOn_two_eq_ofReal_scalarRms (volume_ball_ne_zero' x hr)
        (hG2.mono_measure (Measure.restrict_mono hsub le_rfl)),
      ofReal_sq_add_sq (by unfold scalarRms; positivity) (by unfold scalarRms; positivity)]
  -- the exit radii and the estimate (7.15) on each ball
  have hstop : ∀ z : Z, ∃ r : ℝ, 0 < r ∧ r ≤ 2 * D ∧
      ∫⁻ x in ball z.1 (5 * r) ∩ U ∩ S, ‖f x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (2 * CU ^ 3 * c₀) *
          ((∫⁻ x in ball z.1 r ∩ U ∩ {x | l / 2 < |f x|}, ‖f x‖ₑ ^ (2 : ℝ)) +
            ∫⁻ x in ball z.1 r ∩ U ∩ {x | l / 2 < |G x|}, ‖G x‖ₑ ^ (2 : ℝ)) := by
    intro z
    have hzl : l < |f z.1| := lt_of_le_of_lt (le_mul_of_one_le_left hl.le hM) z.2.2.1
    obtain ⟨r, hr, hr64, heq, hup⟩ := exists_cz_stopping_radius_domain hU hD hdiam hCU hdoub
      hfm hGm hf2 hG2 hl hl₀ z.2.1 hzl z.2.2.2
    refine ⟨r, hr, by linarith, ?_⟩
    have h5 : 0 < 5 * r := by positivity
    obtain ⟨h, hhm, hhq, hfh⟩ := happrox z.1 z.2.1 (5 * r) h5 (by linarith)
    have e10 : 2 * (5 * r) = 10 * r := by ring
    rw [e10] at hhq hfh
    -- `E(x, 10 r_x) ≤ λ` by (7.11), hence (7.13) and (7.14)
    have hE10 := rpow_half_le_ofReal_of_le_sq hl.le (hup (10 * r) (by linarith) (by linarith))
    have hhq' : PDE.eLpMeanNormOn (ball z.1 (5 * r) ∩ U) (ENNReal.ofReal q) h ≤
        ENNReal.ofReal (2 * A * l) :=
      calc _ ≤ ENNReal.ofReal (A * (1 + ε)) * ENNReal.ofReal l := hhq.trans (by gcongr)
        _ ≤ ENNReal.ofReal (2 * A) * ENNReal.ofReal l :=
            mul_le_mul_left (ENNReal.ofReal_le_ofReal
              (by nlinarith [mul_nonneg hA (sub_nonneg.2 hε)])) _
        _ = ENNReal.ofReal (2 * A * l) := (ENNReal.ofReal_mul (by positivity)).symm
    have hfh' : PDE.eLpMeanNormOn (ball z.1 (5 * r) ∩ U) 2 (f - h) ≤ ENNReal.ofReal (η * l) :=
      calc _ ≤ ENNReal.ofReal η * ENNReal.ofReal l := hfh.trans (by gcongr)
        _ = ENNReal.ofReal (η * l) := (ENNReal.ofReal_mul hη).symm
    have hball := setLIntegral_levelSet_le_of_approx
      ((measurableSet_ball _ _).inter hU.measurableSet)
      (volume_ball_inter_ne_zero hU z.2.1 h5) (volume_ball_inter_ne_top U z.1 _) hfm hhm (M := M)
      hq (by positivity) (by positivity) (by linarith) hl hhq' hfh'
    have hvol := volume_mul_sq_le_levelSets (volume_ball_inter_ne_top U z.1 r) hfm hGm hl heq.ge
    have hdb : volume (ball z.1 (5 * r) ∩ U) ≤
        ENNReal.ofReal (CU ^ 3) * volume (ball z.1 r ∩ U) := by
      have h3 := hdoub.volume_ball_pow_mul_inter_le hCU0 z.2.1 hr 3
      rw [show (2 : ℝ) ^ 3 * r = 8 * r by norm_num] at h3
      refine le_trans (measure_mono (inter_subset_inter_left _ ?_)) h3
      exact ball_subset_ball_of_norm (by
        rw [sub_self, show euclideanNorm (0 : Vec d) = 0 by
          simp [euclideanNorm, euclideanSq, dot]]
        linarith)
    calc ∫⁻ x in ball z.1 (5 * r) ∩ U ∩ S, ‖f x‖ₑ ^ (2 : ℝ)
        ≤ ENNReal.ofReal (c₀ * l ^ 2) * volume (ball z.1 (5 * r) ∩ U) := hball
      _ ≤ ENNReal.ofReal (c₀ * l ^ 2) *
            (ENNReal.ofReal (CU ^ 3) * volume (ball z.1 r ∩ U)) := by gcongr
      _ = ENNReal.ofReal (c₀ * CU ^ 3) *
            (ENNReal.ofReal (l ^ 2) * volume (ball z.1 r ∩ U)) := by
          rw [ENNReal.ofReal_mul hc₀0, ENNReal.ofReal_mul hc₀0]
          ring
      _ ≤ ENNReal.ofReal (c₀ * CU ^ 3) * (ENNReal.ofReal 2 *
            ((∫⁻ x in ball z.1 r ∩ U ∩ {x | l / 2 < |f x|}, ‖f x‖ₑ ^ (2 : ℝ)) +
              ∫⁻ x in ball z.1 r ∩ U ∩ {x | l / 2 < |G x|}, ‖G x‖ₑ ^ (2 : ℝ))) := by
          gcongr
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          ring
  -- Vitali (Lemma C.5) on `{B_{r_x}(x)}`
  choose r hr using hstop
  obtain ⟨J, hJc, hJd, hJcov⟩ := lemma_C_5 (fun z : Z => z.1) r (2 * D) fun z => (hr z).2.1
  have : Countable J := hJc.to_subtype
  have hZcov : Z ⊆ ⋃ β : J, ball β.1.1 (5 * r β.1) ∩ U ∩ S := by
    intro z hz
    have h1 : z ∈ ⋃ α : Z, ball α.1 (r α) :=
      Set.mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self z (hr ⟨z, hz⟩).1⟩
    have h2 := hJcov h1
    rw [Set.biUnion_eq_iUnion] at h2
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.mp h2
    exact Set.mem_iUnion.mpr ⟨β, ⟨hβ, hz.1⟩, hz.2.1⟩
  set Sf := {x | l / 2 < |f x|} with hSf
  set SG := {x | l / 2 < |G x|} with hSG
  have hSfm : MeasurableSet Sf := measurableSet_lt measurable_const hfm.abs
  have hSGm : MeasurableSet SG := measurableSet_lt measurable_const hGm.abs
  have hdisj : ∀ T : Set (Vec d), Pairwise (Function.onFun Disjoint
      fun β : J => ball β.1.1 (r β.1) ∩ U ∩ T) := by
    intro T β γ hβγ
    have h := hJd β.2 γ.2 (fun h => hβγ (Subtype.ext h))
    exact h.mono (inter_subset_left.trans inter_subset_left)
      (inter_subset_left.trans inter_subset_left)
  have hsum : ∀ (T : Set (Vec d)), MeasurableSet T → ∀ k : Vec d → ℝ,
      ∑' β : J, ∫⁻ x in ball β.1.1 (r β.1) ∩ U ∩ T, ‖k x‖ₑ ^ (2 : ℝ) ≤
        ∫⁻ x in U ∩ T, ‖k x‖ₑ ^ (2 : ℝ) := by
    intro T hT k
    rw [← lintegral_iUnion
      (fun β => ((measurableSet_ball _ _).inter hU.measurableSet).inter hT) (hdisj T)]
    refine lintegral_mono_set fun x hx => ?_
    obtain ⟨β, ⟨_, hxU⟩, hxT⟩ := Set.mem_iUnion.mp hx
    exact ⟨hxU, hxT⟩
  calc ∫⁻ x in U ∩ S, ‖f x‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ x in Z ∪ ((U ∩ S) \ Z), ‖f x‖ₑ ^ (2 : ℝ) :=
        lintegral_mono_set fun x hx => by
          by_cases hxZ : x ∈ Z
          · exact Or.inl hxZ
          · exact Or.inr ⟨hx, hxZ⟩
    _ ≤ (∫⁻ x in Z, ‖f x‖ₑ ^ (2 : ℝ)) + ∫⁻ x in (U ∩ S) \ Z, ‖f x‖ₑ ^ (2 : ℝ) :=
        lintegral_union_le _ _ _
    _ = ∫⁻ x in Z, ‖f x‖ₑ ^ (2 : ℝ) := by
        rw [setLIntegral_measure_zero _ _ hnull, add_zero]
    _ ≤ ∫⁻ x in ⋃ β : J, ball β.1.1 (5 * r β.1) ∩ U ∩ S, ‖f x‖ₑ ^ (2 : ℝ) :=
        lintegral_mono_set hZcov
    _ ≤ ∑' β : J, ∫⁻ x in ball β.1.1 (5 * r β.1) ∩ U ∩ S, ‖f x‖ₑ ^ (2 : ℝ) :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' β : J, ENNReal.ofReal (2 * CU ^ 3 * c₀) *
          ((∫⁻ x in ball β.1.1 (r β.1) ∩ U ∩ Sf, ‖f x‖ₑ ^ (2 : ℝ)) +
            ∫⁻ x in ball β.1.1 (r β.1) ∩ U ∩ SG, ‖G x‖ₑ ^ (2 : ℝ)) :=
        ENNReal.tsum_le_tsum fun β => (hr β.1).2.2
    _ = ENNReal.ofReal (2 * CU ^ 3 * c₀) *
          ((∑' β : J, ∫⁻ x in ball β.1.1 (r β.1) ∩ U ∩ Sf, ‖f x‖ₑ ^ (2 : ℝ)) +
            ∑' β : J, ∫⁻ x in ball β.1.1 (r β.1) ∩ U ∩ SG, ‖G x‖ₑ ^ (2 : ℝ)) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
    _ ≤ _ := by
        gcongr
        · exact hsum Sf hSfm f
        · exact hsum SG hSGm G

end QSH
