import QuantitativeStochasticHomogenization.Ch07.Sec01.CoarsenedMaximal
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp
import QuantitativeStochasticHomogenization.Ch07.Sec02.RelativeDoubling

/-!
# Section 7.2: the coarsened maximal function against the variable mollification on a domain

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 7, Section 7.2, the last step of the proof of Theorem 7.7 ("completely analogous to
Theorem 7.1"), in the global form on `U` (`theorem_7_7_global_statement`): the term
`‖M_ρ(1_U |F|²)‖_{L̲^{p/2}(U)}` is bounded by `C ‖ζ_ρ ∗ 1_U |F|²‖_{L̲^{p/2}(U)}`.

This is the argument of `Ch07/Sec01/MaximalMollified.lean` (the proof of (7.4) from Lemma 7.6 on
`B_1`), with `B_1` replaced by a set `S` of finite positive volume carrying the lower volume bound
`|B_s(y) ∩ S| ≥ c min(s, 1)^d` for `y ∈ S`, `s > 0`. Let `ρ > 0` be 2-Lipschitz and `f ≥ 0`
integrable and supported in `S`, and write `h = ζ_ρ ∗ f`.

* `exists_coarsenedMaximalFunction_le_add_of_volume_ball_inter_ge`: the pointwise bound
  `M_ρ f(x) ≤ C₁ M(1_S h)(x) + C₂ ∫_S h` for every `x`. For `r > ρ(x)` and `y ∈ B_r(x)` with
  `f(y) ≠ 0` (so `y ∈ S`), the kernel `ζ_{ρ(z)}(z - y)` is at least `c ρ(y)^{-d}` on
  `B_{ρ(y)/4}(y) ⊆ B_{2r}(x)`, and the lower volume bound at `y` gives
  `∫_{S ∩ B_{2r}(x)} ζ_{ρ(z)}(z - y) dz ≥ c (4 max(1, r))^{-d}`, using `ρ(y) < 3r`. Tonelli then
  gives `⨍_{B_r(x)} f ≤ C ⨍_{B_{2r}(x)} 1_S h` for `r < 1` and `⨍_{B_r(x)} f ≤ C ∫_S h` for `r ≥ 1`.
* `exists_normalizedLqNorm_coarsenedMaximalFunction_le_of_volume_ball_inter_ge`: the strong
  estimate `‖M_ρ f‖_{L̲^q(S)} ≤ C ‖ζ_ρ ∗ f‖_{L̲^q(S)}` for `q ∈ (1, ∞)`, from Lemma D.4 applied to
  `1_S h` and Hölder's inequality on `S` for the constant term. No bound on `ρ` is needed.
* `exists_normalizedLqNorm_coarsenedMaximalFunction_le_of_isLipschitzDomain`: the same on a
  bounded Lipschitz domain `U`, where the lower volume bound holds at every point of the closure
  (`exists_ofReal_mul_min_pow_le_volume_ball_inter_of_isLipschitzDomain`, with `R₀ = 1`). With
  `f = 1_U |F|²` and `q = p/2` this is the form that `theorem_7_7_global_statement` needs.

The helpers of the first sections are those of `Ch07/Sec01/MaximalMollified.lean`, where they are
private.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Elementary geometry of balls and of the Euclidean norm -/

private theorem euclideanNorm_zero_eq_md : euclideanNorm (0 : Vec d) = 0 := by
  simpa using euclideanNorm_smul_abs (0 : ℝ) (0 : Vec d)

private theorem euclideanNorm_triangle_md (x y z : Vec d) :
    euclideanNorm (x - z) ≤ euclideanNorm (x - y) + euclideanNorm (y - z) := by
  simpa only [sub_add_sub_cancel] using euclideanNorm_add_le (x - y) (y - z)

private theorem isOpen_ball_aux_md (x : Vec d) (r : ℝ) : IsOpen (ball x r) :=
  isOpen_lt (mollifier_continuous_euclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const

private theorem measurableSet_ball_aux_md (x : Vec d) (r : ℝ) : MeasurableSet (ball x r) :=
  (isOpen_ball_aux_md x r).measurableSet

private theorem volume_unit_ball_ne_top_md : volume (ball (0 : Vec d) 1) ≠ ⊤ := by
  rw [ball_eq_euclideanBall (0 : Vec d) one_pos]
  exact PDE.volume_euclideanBall_ne_top 0 zero_le_one

private theorem volume_unit_ball_toReal_pos_md : 0 < (volume (ball (0 : Vec d) 1)).toReal := by
  rw [ball_eq_euclideanBall (0 : Vec d) one_pos]
  exact PDE.volume_euclideanBall_toReal_pos 0 one_pos

private theorem volume_ball_eq_ofReal_mul_md (x : Vec d) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) = ENNReal.ofReal (r ^ d * (volume (ball (0 : Vec d) 1)).toReal) := by
  rw [volume_ball_eq_ofReal_pow_mul x hr, ENNReal.ofReal_mul (pow_nonneg hr.le d),
    ENNReal.ofReal_toReal volume_unit_ball_ne_top_md]

/-! ## The 2-Lipschitz scale and the kernel `ζ_{ρ(z)}(z - y)` -/

/-- A function that is 2-Lipschitz for the Euclidean norm is continuous. -/
private theorem continuous_of_two_lipschitz_md {ρ : Vec d → ℝ}
    (hρL : ∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) : Continuous ρ := by
  rw [continuous_iff_continuousAt]
  intro x
  have hc : Continuous fun y : Vec d => 2 * euclideanNorm (y - x) :=
    continuous_const.mul (mollifier_continuous_euclideanNorm.comp
      (continuous_id.sub continuous_const))
  have h1 : Tendsto (fun y : Vec d => 2 * euclideanNorm (y - x)) (𝓝 x) (𝓝 0) := by
    simpa [euclideanNorm_zero_eq_md] using hc.tendsto x
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun y => dist_nonneg) (fun y => by
    rw [Real.dist_eq]
    exact hρL y x) h1)

private theorem measurable_scaledMollifier_uncurry_md :
    Measurable (fun p : ℝ × Vec d => scaledMollifier p.1 p.2) := by
  have hs : Measurable (standardMollifier : Vec d → ℝ) :=
    contDiff_standardMollifier.continuous.measurable
  have hsm : Measurable (fun p : ℝ × Vec d => p.1⁻¹ • p.2) :=
    continuous_smul.measurable.comp (measurable_fst.inv.prodMk measurable_snd)
  show Measurable fun p : ℝ × Vec d => (p.1 ^ d)⁻¹ * standardMollifier (p.1⁻¹ • p.2)
  exact (measurable_fst.pow_const d).inv.mul (hs.comp hsm)

private theorem measurable_kernel_md {ρ : Vec d → ℝ} (hρ : Measurable ρ) :
    Measurable (fun p : Vec d × Vec d => scaledMollifier (ρ p.1) (p.1 - p.2)) :=
  measurable_scaledMollifier_uncurry_md.comp
    ((hρ.comp measurable_fst).prodMk (measurable_fst.sub measurable_snd))

/-- `ζ_ε ≥ c ε^{-d}` on `B_{ε/2}`. -/
private theorem exists_scaledMollifier_ge_md :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ x : Vec d, euclideanNorm x < ε / 2 →
      c * (ε ^ d)⁻¹ ≤ scaledMollifier ε x := by
  set I : ℝ := ∫ y : Vec d, standardMollifierProfile y with hIdef
  have hI : 0 < I := integral_standardMollifierProfile_pos
  refine ⟨I⁻¹ * Real.exp (-(4 / 3)), mul_pos (inv_pos.2 hI) (Real.exp_pos _), fun ε hε x hx => ?_⟩
  have hu : euclideanNorm (ε⁻¹ • x) < 1 / 2 := by
    rw [euclideanNorm_smul_abs, abs_of_pos (inv_pos.2 hε), inv_mul_eq_div, div_lt_iff₀ hε]
    linarith
  have hsq : euclideanSq (ε⁻¹ • x) < 1 / 4 := by
    have hu' : Real.sqrt (euclideanSq (ε⁻¹ • x)) < 1 / 2 := hu
    have := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 2)).1 hu'
    linarith
  have hprof : Real.exp (-(4 / 3)) ≤ standardMollifierProfile (ε⁻¹ • x) := by
    unfold standardMollifierProfile expNegInvGlue
    have hpos : ¬ (1 - euclideanSq (ε⁻¹ • x) ≤ 0) := by linarith
    simp only [hpos, ↓reduceIte]
    apply Real.exp_le_exp.2
    have : (1 - euclideanSq (ε⁻¹ • x))⁻¹ ≤ 4 / 3 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      norm_num
      linarith
    linarith
  have hε' : 0 ≤ (ε ^ d)⁻¹ := inv_nonneg.2 (pow_nonneg hε.le d)
  calc I⁻¹ * Real.exp (-(4 / 3)) * (ε ^ d)⁻¹ = (ε ^ d)⁻¹ * (I⁻¹ * Real.exp (-(4 / 3))) := by ring
    _ ≤ (ε ^ d)⁻¹ * (I⁻¹ * standardMollifierProfile (ε⁻¹ • x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprof (inv_nonneg.2 hI.le)) hε'
    _ = scaledMollifier ε x := by unfold scaledMollifier standardMollifier; rfl

/-- The lower bound `ζ_{ρ(z)}(z - y) ≥ c (3/2)^{-d} ρ(y)^{-d}` for `|z - y| < ρ(y)/4`, `ρ` 2-Lipschitz. -/
private theorem scaledMollifier_ge_of_near_md {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ x : Vec d, euclideanNorm x < ε / 2 →
      c * (ε ^ d)⁻¹ ≤ scaledMollifier ε x)
    {ρ : Vec d → ℝ} (hρ0 : ∀ x, 0 < ρ x) (hρL : ∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y))
    {y z : Vec d} (hz : euclideanNorm (z - y) < ρ y / 4) :
    c * ((3 / 2 : ℝ) ^ d)⁻¹ * (ρ y ^ d)⁻¹ ≤ scaledMollifier (ρ z) (z - y) := by
  have h2 := abs_le.1 (hρL z y)
  have hy := hρ0 y
  have hzpos : 0 < ρ z := by linarith [h2.1]
  refine le_trans ?_ (hc (ρ z) hzpos (z - y) (by linarith [h2.1]))
  have hpow : ρ z ^ d ≤ (3 / 2 * ρ y) ^ d := pow_le_pow_left₀ hzpos.le (by linarith [h2.2]) d
  calc c * ((3 / 2 : ℝ) ^ d)⁻¹ * (ρ y ^ d)⁻¹ = c * ((3 / 2 * ρ y) ^ d)⁻¹ := by
        rw [mul_pow, mul_inv, mul_assoc]
    _ ≤ c * (ρ z ^ d)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hzpos d) hpow) hc0.le

/-! ## The mollification as a lower integral, Tonelli -/

/-- `ζ_ρ ∗ f` as a lower integral with values in `[0, ∞]`; it is `ENNReal.ofReal` of
`variableMollifierConv ρ f` for integrable `f ≥ 0` (`ofReal_variableMollifierConv_eq_md`). -/
private def mollifierTilde_md (ρ f : Vec d → ℝ) (z : Vec d) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (scaledMollifier (ρ z) (z - y)) * ENNReal.ofReal (f y)

private theorem integrable_kernel_mul_md {ε : ℝ} (hε : 0 < ε) (z : Vec d) {f : Vec d → ℝ}
    (hf : Integrable f) : Integrable (fun y => scaledMollifier ε (z - y) * f y) := by
  have hC : ∀ y : Vec d, ‖scaledMollifier ε (z - y)‖ ≤
      (∫ y : Vec d, standardMollifierProfile y)⁻¹ * (ε ^ d)⁻¹ := fun y => by
    rw [Real.norm_of_nonneg (scaledMollifier_nonneg hε _)]
    exact scaledMollifier_le hε _
  exact hf.bdd_mul (contDiff_scaledMollifier.continuous.comp
    (continuous_const.sub continuous_id)).aestronglyMeasurable (Eventually.of_forall hC)

private theorem ofReal_variableMollifierConv_eq_md {ρ f : Vec d → ℝ} (hρ0 : ∀ x, 0 < ρ x)
    (hf0 : ∀ y, 0 ≤ f y) (hf : Integrable f) (z : Vec d) :
    ENNReal.ofReal (variableMollifierConv ρ f z) = mollifierTilde_md ρ f z := by
  unfold variableMollifierConv mollifierConv mollifierTilde_md
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_kernel_mul_md (hρ0 z) z hf)
    (Eventually.of_forall fun y => mul_nonneg (scaledMollifier_nonneg (hρ0 z) _) (hf0 y))]
  exact lintegral_congr fun y => ENNReal.ofReal_mul (scaledMollifier_nonneg (hρ0 z) _)

private theorem variableMollifierConv_nonneg_md {ρ f : Vec d → ℝ} (hρ0 : ∀ x, 0 < ρ x)
    (hf0 : ∀ y, 0 ≤ f y) (z : Vec d) : 0 ≤ variableMollifierConv ρ f z :=
  integral_nonneg fun y => mul_nonneg (scaledMollifier_nonneg (hρ0 z) _) (hf0 y)

private theorem aemeasurable_mollifierTilde_md {ρ f : Vec d → ℝ} (hρ : Measurable ρ)
    (hf : AEMeasurable f) : AEMeasurable (mollifierTilde_md ρ f) := by
  have h1 : Measurable fun p : Vec d × Vec d =>
      ENNReal.ofReal (scaledMollifier (ρ p.1) (p.1 - p.2)) := (measurable_kernel_md hρ).ennreal_ofReal
  have h2 : AEMeasurable (fun p : Vec d × Vec d => ENNReal.ofReal (f p.2))
      ((volume : Measure (Vec d)).prod volume) :=
    hf.ennreal_ofReal.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  exact (h1.aemeasurable.mul h2).lintegral_prod_right'

/-- **Tonelli**: `∫_A ζ_ρ ∗ f = ∫ f(y) (∫_A ζ_{ρ(z)}(z - y) dz) dy`. -/
private theorem lintegral_mollifierTilde_eq_md {ρ f : Vec d → ℝ} (hρ : Measurable ρ)
    (hf : AEMeasurable f) (A : Set (Vec d)) :
    ∫⁻ z in A, mollifierTilde_md ρ f z =
      ∫⁻ y, ENNReal.ofReal (f y) *
        ∫⁻ z in A, ENNReal.ofReal (scaledMollifier (ρ z) (z - y)) := by
  unfold mollifierTilde_md
  have h1 : Measurable fun p : Vec d × Vec d =>
      ENNReal.ofReal (scaledMollifier (ρ p.1) (p.1 - p.2)) := (measurable_kernel_md hρ).ennreal_ofReal
  have h2 : AEMeasurable (fun p : Vec d × Vec d => ENNReal.ofReal (f p.2))
      ((volume.restrict A).prod (volume : Measure (Vec d))) :=
    hf.ennreal_ofReal.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  rw [lintegral_lintegral_swap (μ := volume.restrict A) (ν := volume) (h1.aemeasurable.mul h2)]
  refine lintegral_congr fun y => ?_
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]

/-- **The integral of the kernel over a ball**: for `ρ(x) < r` and `y ∈ B_r(x)`, the kernel
`ζ_{ρ(z)}(z - y)` integrated over `S ∩ B_{2r}(x)` is at least `c (3/2)^{-d} ρ(y)^{-d}` times the
volume of `S ∩ B_{ρ(y)/4}(y)`. -/
private theorem kernel_integral_ge_md {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ x : Vec d, euclideanNorm x < ε / 2 →
      c * (ε ^ d)⁻¹ ≤ scaledMollifier ε x)
    {ρ : Vec d → ℝ} (hρ0 : ∀ x, 0 < ρ x) (hρL : ∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y))
    {S : Set (Vec d)} (hS : MeasurableSet S) {x y : Vec d} {r : ℝ} (hr : ρ x < r)
    (hy : y ∈ ball x r) :
    ENNReal.ofReal (c * ((3 / 2 : ℝ) ^ d)⁻¹ * (ρ y ^ d)⁻¹) * volume (S ∩ ball y (ρ y / 4)) ≤
      ∫⁻ z in S ∩ ball x (2 * r), ENNReal.ofReal (scaledMollifier (ρ z) (z - y)) := by
  have hy' : euclideanNorm (y - x) < r := hy
  have hxr : 0 < r := (hρ0 x).trans hr
  have hρy : ρ y < 3 * r := by
    have := (abs_le.1 (hρL y x)).2
    linarith
  have hsub : S ∩ ball y (ρ y / 4) ⊆ S ∩ ball x (2 * r) := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    have hz' : euclideanNorm (z - y) < ρ y / 4 := hz.2
    show euclideanNorm (z - x) < 2 * r
    have := euclideanNorm_triangle_md z y x
    linarith
  calc ENNReal.ofReal (c * ((3 / 2 : ℝ) ^ d)⁻¹ * (ρ y ^ d)⁻¹) * volume (S ∩ ball y (ρ y / 4))
      = ∫⁻ z in S ∩ ball y (ρ y / 4), ENNReal.ofReal (c * ((3 / 2 : ℝ) ^ d)⁻¹ * (ρ y ^ d)⁻¹) :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ z in S ∩ ball y (ρ y / 4), ENNReal.ofReal (scaledMollifier (ρ z) (z - y)) :=
        setLIntegral_mono' (hS.inter (measurableSet_ball_aux_md _ _)) fun z hz =>
          ENNReal.ofReal_le_ofReal (scaledMollifier_ge_of_near_md hc0 hc hρ0 hρL hz.2)
    _ ≤ _ := lintegral_mono_set hsub

/-- **The transfer inequality**: if the kernel integral over `S ∩ B_{2r}(x)` is at least `κ` at every
`y ∈ B_r(x)` with `f(y) ≠ 0`, then `κ ∫_{B_r(x)} f ≤ ∫_{S ∩ B_{2r}(x)} ζ_ρ ∗ f`. -/
private theorem mul_lintegral_ball_le_md {ρ f : Vec d → ℝ} (hρ : Measurable ρ)
    (hf0 : ∀ y, 0 ≤ f y) (hf : AEMeasurable f) (S : Set (Vec d)) (x : Vec d) (r : ℝ) (κ : ℝ≥0∞)
    (hκ : ∀ y ∈ ball x r, f y ≠ 0 →
      κ ≤ ∫⁻ z in S ∩ ball x (2 * r), ENNReal.ofReal (scaledMollifier (ρ z) (z - y))) :
    κ * ∫⁻ y in ball x r, ‖f y‖ₑ ≤ ∫⁻ z in S ∩ ball x (2 * r), mollifierTilde_md ρ f z := by
  rw [lintegral_mollifierTilde_eq_md hρ hf]
  simp_rw [Real.enorm_eq_ofReal (hf0 _)]
  calc κ * ∫⁻ y in ball x r, ENNReal.ofReal (f y)
      = ∫⁻ y in ball x r, κ * ENNReal.ofReal (f y) :=
        (lintegral_const_mul'' _ hf.ennreal_ofReal.restrict).symm
    _ ≤ ∫⁻ y in ball x r, ENNReal.ofReal (f y) *
          ∫⁻ z in S ∩ ball x (2 * r), ENNReal.ofReal (scaledMollifier (ρ z) (z - y)) := by
        refine setLIntegral_mono' (measurableSet_ball_aux_md x r) fun y hy => ?_
        by_cases h0 : f y = 0
        · simp [h0]
        · rw [mul_comm]
          exact mul_le_mul' le_rfl (hκ y hy h0)
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- **Volume comparison of averages over `B_r` and `B_{2r}`**. -/
private theorem average_ball_le_of_mul_le_md (F G : Vec d → ℝ≥0∞) (x : Vec d) {r κ : ℝ} (hr : 0 < r)
    (hκ : 0 < κ)
    (h : ENNReal.ofReal κ * ∫⁻ y in ball x r, F y ≤ ∫⁻ z in ball x (2 * r), G z) :
    (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, F y ≤
      ENNReal.ofReal (2 ^ d / κ) * ((volume (ball x (2 * r)))⁻¹ * ∫⁻ z in ball x (2 * r), G z) := by
  have h2r : 0 < 2 * r := by positivity
  have h0 : volume (ball x r) ≠ 0 := by
    rw [volume_ball_eq_ofReal_mul_md x hr]
    exact (ENNReal.ofReal_pos.2 (mul_pos (pow_pos hr d) volume_unit_ball_toReal_pos_md)).ne'
  have htop : volume (ball x r) ≠ ⊤ := by
    rw [volume_ball_eq_ofReal_mul_md x hr]; exact ENNReal.ofReal_ne_top
  have h0' : volume (ball x (2 * r)) ≠ 0 := by
    rw [volume_ball_eq_ofReal_mul_md x h2r]
    exact (ENNReal.ofReal_pos.2 (mul_pos (pow_pos h2r d) volume_unit_ball_toReal_pos_md)).ne'
  have htop' : volume (ball x (2 * r)) ≠ ⊤ := by
    rw [volume_ball_eq_ofReal_mul_md x h2r]; exact ENNReal.ofReal_ne_top
  have hX : volume (ball x (2 * r)) = ENNReal.ofReal (2 ^ d) * volume (ball x r) := by
    rw [volume_ball_eq_ofReal_mul_md x h2r, volume_ball_eq_ofReal_mul_md x hr, ← ENNReal.ofReal_mul
      (pow_nonneg zero_le_two d), mul_pow, mul_assoc]
  have hratio : (volume (ball x r))⁻¹ * volume (ball x (2 * r)) = ENNReal.ofReal (2 ^ d) := by
    rw [hX, mul_comm (ENNReal.ofReal _), ← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul]
  have hκ0 : ENNReal.ofReal κ ≠ 0 := (ENNReal.ofReal_pos.2 hκ).ne'
  have hF : ∫⁻ y in ball x r, F y ≤ ENNReal.ofReal κ⁻¹ * ∫⁻ z in ball x (2 * r), G z := by
    calc ∫⁻ y in ball x r, F y
        = ENNReal.ofReal κ⁻¹ * (ENNReal.ofReal κ * ∫⁻ y in ball x r, F y) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hκ.le), inv_mul_cancel₀ hκ.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ _ := mul_le_mul' le_rfl h
  calc (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, F y
      ≤ (volume (ball x r))⁻¹ * (ENNReal.ofReal κ⁻¹ * ∫⁻ z in ball x (2 * r), G z) :=
        mul_le_mul' le_rfl hF
    _ = ENNReal.ofReal κ⁻¹ * ((volume (ball x r))⁻¹ * volume (ball x (2 * r))) *
          ((volume (ball x (2 * r)))⁻¹ * ∫⁻ z in ball x (2 * r), G z) := by
        rw [show ENNReal.ofReal κ⁻¹ * ((volume (ball x r))⁻¹ * volume (ball x (2 * r))) *
            ((volume (ball x (2 * r)))⁻¹ * ∫⁻ z in ball x (2 * r), G z) =
          ENNReal.ofReal κ⁻¹ * (volume (ball x r))⁻¹ *
            ((volume (ball x (2 * r)) * (volume (ball x (2 * r)))⁻¹) *
              ∫⁻ z in ball x (2 * r), G z) by ring,
          ENNReal.mul_inv_cancel h0' htop', one_mul]
        ring
    _ = _ := by
        rw [hratio, ← ENNReal.ofReal_mul (inv_nonneg.2 hκ.le), div_eq_mul_inv, mul_comm (2 ^ d : ℝ)]

/-- A scale `r > ρ(x)` and a point `y ∈ B_r(x)` give `ρ(y) < 3 r` for `ρ` 2-Lipschitz. -/
private theorem scale_lt_three_mul_md {ρ : Vec d → ℝ}
    (hρL : ∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) {x y : Vec d} {r : ℝ} (hr : ρ x < r)
    (hy : y ∈ ball x r) : ρ y < 3 * r := by
  have hy' : euclideanNorm (y - x) < r := hy
  have := (abs_le.1 (hρL y x)).2
  linarith

/-- The large-scale version of `average_ball_le_of_mul_le_md`. -/
private theorem average_ball_le_of_mul_le_large_md (F : Vec d → ℝ≥0∞) (x : Vec d) {r κ : ℝ}
    (hr : 0 < r) (hκ : 0 < κ) {T : ℝ≥0∞}
    (h : ENNReal.ofReal κ * ∫⁻ y in ball x r, F y ≤ T) :
    (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, F y ≤
      ENNReal.ofReal ((r ^ d * (volume (ball (0 : Vec d) 1)).toReal)⁻¹ * κ⁻¹) * T := by
  have hF : ∫⁻ y in ball x r, F y ≤ ENNReal.ofReal κ⁻¹ * T := by
    calc ∫⁻ y in ball x r, F y
        = ENNReal.ofReal κ⁻¹ * (ENNReal.ofReal κ * ∫⁻ y in ball x r, F y) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hκ.le), inv_mul_cancel₀ hκ.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ _ := mul_le_mul' le_rfl h
  have hpos : 0 < r ^ d * (volume (ball (0 : Vec d) 1)).toReal :=
    mul_pos (pow_pos hr d) volume_unit_ball_toReal_pos_md
  rw [volume_ball_eq_ofReal_mul_md x hr, ← ENNReal.ofReal_inv_of_pos hpos]
  calc ENNReal.ofReal (r ^ d * (volume (ball (0 : Vec d) 1)).toReal)⁻¹ * ∫⁻ y in ball x r, F y
      ≤ ENNReal.ofReal (r ^ d * (volume (ball (0 : Vec d) 1)).toReal)⁻¹ *
          (ENNReal.ofReal κ⁻¹ * T) := mul_le_mul' le_rfl hF
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hpos.le)]

private theorem rpow_lintegral_const_mul_md {α : Type*} [MeasurableSpace α] (μ : Measure α) {q : ℝ}
    (hq : 0 < q) {a : ℝ≥0∞} (ha : a ≠ ⊤) (F : α → ℝ≥0∞) :
    (∫⁻ x, (a * F x) ^ q ∂μ) ^ (1 / q) = a * (∫⁻ x, F x ^ q ∂μ) ^ (1 / q) := by
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ha),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne',
    ENNReal.rpow_one]

/-! ## The pointwise bound on a set with a lower volume bound -/

/-- **The pointwise bound on `S`**: if `S` is measurable and `|B_s(y) ∩ S| ≥ c min(s, 1)^d` for every
`y ∈ S` and `s > 0`, then for `ρ > 0` 2-Lipschitz and `f ≥ 0` integrable and supported in `S`,
`M_ρ f(x) ≤ C₁ M(1_S ζ_ρ ∗ f)(x) + C₂ ∫_S ζ_ρ ∗ f` at every `x`. The first term is the
contribution of the scales `r < 1`, the second that of the scales `r ≥ 1`; `C₁` and `C₂`
depend only on `d` and `c`. -/
theorem exists_coarsenedMaximalFunction_le_add_of_volume_ball_inter_ge {S : Set (Vec d)}
    (hS : MeasurableSet S) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ y ∈ S, ∀ s : ℝ, 0 < s → ENNReal.ofReal (c * min s 1 ^ d) ≤ volume (ball y s ∩ S)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (ρ f : Vec d → ℝ), (∀ x, 0 < ρ x) →
      (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) → (∀ y, 0 ≤ f y) →
      (∀ y, y ∉ S → f y = 0) → Integrable f →
      ∀ x : Vec d, coarsenedMaximalFunction ρ f x ≤
        ENNReal.ofReal C₁ * maximalFunction (S.indicator (variableMollifierConv ρ f)) x +
          ENNReal.ofReal C₂ * ∫⁻ z in S, ENNReal.ofReal (variableMollifierConv ρ f z) := by
  obtain ⟨c₀, hc₀, hcm⟩ := exists_scaledMollifier_ge_md (d := d)
  have hω0 : 0 < (volume (ball (0 : Vec d) 1)).toReal := volume_unit_ball_toReal_pos_md
  obtain ⟨c₁, hc₁def⟩ : ∃ c₁ : ℝ, c₁ = c₀ * ((3 / 2 : ℝ) ^ d)⁻¹ := ⟨_, rfl⟩
  have hc₁ : 0 < c₁ := by rw [hc₁def]; positivity
  obtain ⟨κ₁, hκ₁def⟩ : ∃ κ : ℝ, κ = c₁ * c * ((4 * 1 : ℝ) ^ d)⁻¹ := ⟨_, rfl⟩
  have hκ₁ : 0 < κ₁ := by rw [hκ₁def]; positivity
  refine ⟨2 ^ d / κ₁, 4 ^ d / (c₁ * c * (volume (ball (0 : Vec d) 1)).toReal), by positivity,
    by positivity, fun ρ f hρ0 hρL hf0 hfs hf x => ?_⟩
  have hρm : Measurable ρ := (continuous_of_two_lipschitz_md hρL).measurable
  have hnorm : ∀ z, ‖variableMollifierConv ρ f z‖ₑ = mollifierTilde_md ρ f z := fun z => by
    rw [Real.enorm_eq_ofReal (variableMollifierConv_nonneg_md hρ0 hf0 z),
      ofReal_variableMollifierConv_eq_md hρ0 hf0 hf z]
  have hgnorm : ∀ z, ‖S.indicator (variableMollifierConv ρ f) z‖ₑ =
      S.indicator (mollifierTilde_md ρ f) z := fun z => by
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, hnorm]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, enorm_zero]
  refine iSup₂_le fun r hr => ?_
  have hr0 : 0 < r := hr.1
  -- the transfer inequality with `M = max 1 r`
  have hkey : ENNReal.ofReal (c₁ * c * ((4 * max 1 r : ℝ) ^ d)⁻¹) * ∫⁻ y in ball x r, ‖f y‖ₑ ≤
      ∫⁻ z in S ∩ ball x (2 * r), mollifierTilde_md ρ f z := by
    refine mul_lintegral_ball_le_md hρm hf0 hf.aemeasurable _ x r _ fun y hy hfy => ?_
    have hyS : y ∈ S := by
      by_contra hn
      exact hfy (hfs y hn)
    have hy0 := hρ0 y
    have hs : 0 < ρ y / 4 := by positivity
    refine le_trans ?_ (kernel_integral_ge_md hc₀ hcm hρ0 hρL hS hr.2 hy)
    rw [Set.inter_comm S (ball y (ρ y / 4))]
    refine le_trans ?_ (mul_le_mul' le_rfl (hlow y hyS _ hs))
    rw [← hc₁def, ← ENNReal.ofReal_mul (show 0 ≤ c₁ * (ρ y ^ d)⁻¹ by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := scale_lt_three_mul_md hρL hr.2 hy
    have hM1 : 1 ≤ max 1 r := le_max_left 1 r
    have hMr : r ≤ max 1 r := le_max_right 1 r
    have hM0 : 0 < max 1 r := lt_of_lt_of_le one_pos hM1
    have hratio : ρ y ≤ min (ρ y / 4) 1 * (4 * max 1 r) := by
      rcases le_total (ρ y / 4) 1 with h4 | h4
      · rw [min_eq_left h4]
        nlinarith [mul_nonneg hy0.le (sub_nonneg.2 hM1)]
      · rw [min_eq_right h4]
        linarith
    have hq : 1 / (4 * max 1 r) ≤ min (ρ y / 4) 1 / ρ y := by
      rw [div_le_div_iff₀ (by positivity) hy0]
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) hq d
    have e1 : ((4 * max 1 r) ^ d)⁻¹ = (1 / (4 * max 1 r)) ^ d := by rw [one_div, inv_pow]
    have e2 : (ρ y ^ d)⁻¹ * min (ρ y / 4) 1 ^ d = (min (ρ y / 4) 1 / ρ y) ^ d := by
      rw [div_pow (min (ρ y / 4) 1) (ρ y) d]
      exact (div_eq_inv_mul _ _).symm
    have h5 : ((4 * max 1 r) ^ d)⁻¹ ≤ (ρ y ^ d)⁻¹ * min (ρ y / 4) 1 ^ d := by
      rw [e1, e2]; exact hpow
    calc c₁ * c * ((4 * max 1 r) ^ d)⁻¹
        ≤ c₁ * c * ((ρ y ^ d)⁻¹ * min (ρ y / 4) 1 ^ d) :=
          mul_le_mul_of_nonneg_left h5 (mul_pos hc₁ hc).le
      _ = c₁ * (ρ y ^ d)⁻¹ * (c * min (ρ y / 4) 1 ^ d) := by ring
  rcases lt_or_ge r 1 with hr1 | hr1
  · -- the scales `r < 1`
    have hM : max 1 r = 1 := max_eq_left hr1.le
    rw [hM, ← hκ₁def] at hkey
    have hkey' : ENNReal.ofReal κ₁ * ∫⁻ y in ball x r, ‖f y‖ₑ ≤
        ∫⁻ z in ball x (2 * r), ‖S.indicator (variableMollifierConv ρ f) z‖ₑ := by
      simp_rw [hgnorm]
      rw [setLIntegral_indicator hS]
      exact hkey
    refine le_trans (average_ball_le_of_mul_le_md _ _ x hr0 hκ₁ hkey') ?_
    exact le_trans (mul_le_mul' le_rfl (le_iSup₂_of_le (2 * r) (by positivity) le_rfl)) le_self_add
  · -- the scales `r ≥ 1`
    have hM : max 1 r = r := max_eq_right hr1
    rw [hM] at hkey
    have hκr : 0 < c₁ * c * ((4 * r) ^ d)⁻¹ := by positivity
    have hT : ENNReal.ofReal (c₁ * c * ((4 * r) ^ d)⁻¹) * ∫⁻ y in ball x r, ‖f y‖ₑ ≤
        ∫⁻ z in S, ENNReal.ofReal (variableMollifierConv ρ f z) := by
      refine hkey.trans ((lintegral_mono_set Set.inter_subset_left).trans_eq ?_)
      exact lintegral_congr fun z => (ofReal_variableMollifierConv_eq_md hρ0 hf0 hf z).symm
    refine le_trans (average_ball_le_of_mul_le_large_md _ x hr0 hκr hT) ?_
    have hid : ((r ^ d * (volume (ball (0 : Vec d) 1)).toReal)⁻¹ *
        (c₁ * c * ((4 * r) ^ d)⁻¹)⁻¹) =
        4 ^ d / (c₁ * c * (volume (ball (0 : Vec d) 1)).toReal) := by
      have h1 : r ^ d ≠ 0 := (pow_pos hr0 d).ne'
      have h2 : (volume (ball (0 : Vec d) 1)).toReal ≠ 0 := hω0.ne'
      have h3 : c₁ ≠ 0 := hc₁.ne'
      have h4 : c ≠ 0 := hc.ne'
      rw [mul_pow]
      field_simp
    rw [hid]
    exact le_add_self

/-! ## The strong estimate on a set with a lower volume bound -/

/-- **The strong-type estimate on `S`**: if `S` is measurable, of finite positive volume, and
`|B_s(y) ∩ S| ≥ c min(s, 1)^d` for every `y ∈ S` and `s > 0`, then for `q ∈ (1, ∞)` there is
`C(d, q, c, |S|)` with `‖M_ρ f‖_{L̲^q(S)} ≤ C ‖ζ_ρ ∗ f‖_{L̲^q(S)}` for every `ρ > 0` 2-Lipschitz and
every `f ≥ 0` integrable and supported in `S` (normalized norms of `normalizedLqNorm`). -/
theorem exists_normalizedLqNorm_coarsenedMaximalFunction_le_of_volume_ball_inter_ge
    {S : Set (Vec d)} (hS : MeasurableSet S) (hS0 : volume S ≠ 0) (hStop : volume S ≠ ⊤) {c : ℝ}
    (hc : 0 < c)
    (hlow : ∀ y ∈ S, ∀ s : ℝ, 0 < s → ENNReal.ofReal (c * min s 1 ^ d) ≤ volume (ball y s ∩ S))
    {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ f : Vec d → ℝ), (∀ x, 0 < ρ x) →
      (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) → (∀ y, 0 ≤ f y) →
      (∀ y, y ∉ S → f y = 0) → Integrable f →
      normalizedLqNorm S q (coarsenedMaximalFunction ρ f) ≤
        ENNReal.ofReal C * normalizedLqNorm S q
          (fun x => ENNReal.ofReal (variableMollifierConv ρ f x)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hpt⟩ :=
    exists_coarsenedMaximalFunction_le_add_of_volume_ball_inter_ge hS hc hlow
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hω0 : 0 < (volume S).toReal := ENNReal.toReal_pos hS0 hStop
  have hCq0 : 0 ≤ 2 * ((5 : ℝ) ^ d * q / (q - 1)) ^ (1 / q) :=
    mul_nonneg zero_le_two (Real.rpow_nonneg (div_nonneg (by positivity)
      (sub_nonneg.2 hq.le)) _)
  have hCpos : 0 < C₁ * (2 * ((5 : ℝ) ^ d * q / (q - 1)) ^ (1 / q)) + C₂ * (volume S).toReal :=
    add_pos_of_nonneg_of_pos (mul_nonneg hC₁.le hCq0) (mul_pos hC₂ hω0)
  refine ⟨_, hCpos, fun ρ f hρ0 hρL hf0 hfs hf => ?_⟩
  have hρm : Measurable ρ := (continuous_of_two_lipschitz_md hρL).measurable
  have hvolB : volume S = ENNReal.ofReal (volume S).toReal := by
    rw [ENNReal.ofReal_toReal hStop]
  -- measurability of `ζ_ρ ∗ f`
  have hH : AEMeasurable (fun x => ENNReal.ofReal (variableMollifierConv ρ f x)) := by
    have : (fun x => ENNReal.ofReal (variableMollifierConv ρ f x)) = mollifierTilde_md ρ f :=
      funext (ofReal_variableMollifierConv_eq_md hρ0 hf0 hf)
    rw [this]
    exact aemeasurable_mollifierTilde_md hρm hf.aemeasurable
  have hh : AEMeasurable (variableMollifierConv ρ f) :=
    hH.ennreal_toReal.congr (ae_of_all _ fun x =>
      ENNReal.toReal_ofReal (variableMollifierConv_nonneg_md hρ0 hf0 x))
  have hgae : AEMeasurable (S.indicator (variableMollifierConv ρ f)) := hh.indicator hS
  -- the normalized norm as a `Lq` norm
  have hnormeq : ∀ F : Vec d → ℝ≥0∞, normalizedLqNorm S q F =
      ((volume S)⁻¹) ^ (1 / q) * (∫⁻ x in S, F x ^ q) ^ (1 / q) := fun F => by
    unfold normalizedLqNorm
    exact ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
  rw [hnormeq, hnormeq]
  suffices hmain : (∫⁻ x in S, coarsenedMaximalFunction ρ f x ^ q) ^ (1 / q) ≤
      ENNReal.ofReal (C₁ * (2 * ((5 : ℝ) ^ d * q / (q - 1)) ^ (1 / q)) +
        C₂ * (volume S).toReal) *
        (∫⁻ x in S, ENNReal.ofReal (variableMollifierConv ρ f x) ^ q) ^ (1 / q) by
    calc _ ≤ ((volume S)⁻¹) ^ (1 / q) * (ENNReal.ofReal
          (C₁ * (2 * ((5 : ℝ) ^ d * q / (q - 1)) ^ (1 / q)) + C₂ * (volume S).toReal) *
        (∫⁻ x in S, ENNReal.ofReal (variableMollifierConv ρ f x) ^ q) ^ (1 / q)) :=
          mul_le_mul' le_rfl hmain
      _ = _ := by ring
  by_cases hfin : ∫⁻ x in S, ENNReal.ofReal (variableMollifierConv ρ f x) ^ q = ⊤
  · rw [hfin, ENNReal.top_rpow_of_pos (by positivity), ENNReal.mul_top
      (ENNReal.ofReal_pos.2 hCpos).ne']
    exact le_top
  have hLH : (∫⁻ x in S, ENNReal.ofReal (variableMollifierConv ρ f x) ^ q) ^ (1 / q) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin
  -- `1_S ζ_ρ ∗ f` in `L^q`
  have hgq : ∀ x, ‖S.indicator (variableMollifierConv ρ f) x‖ₑ ^ q =
      S.indicator (fun x => ENNReal.ofReal (variableMollifierConv ρ f x) ^ q) x := by
    intro x
    by_cases hx : x ∈ S
    · simp only [Set.indicator_of_mem hx,
        Real.enorm_eq_ofReal (variableMollifierConv_nonneg_md hρ0 hf0 x)]
    · simp [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hq0]
  have hlg : eLpNorm (S.indicator (variableMollifierConv ρ f)) (ENNReal.ofReal q) volume =
      (∫⁻ x in S, ENNReal.ofReal (variableMollifierConv ρ f x) ^ q) ^ (1 / q) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top
      hgae.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
    simp_rw [hgq]
    rw [lintegral_indicator hS]
  have hgmem : MemLp (S.indicator (variableMollifierConv ρ f)) (ENNReal.ofReal q) volume := by
    rw [memLp_iff, hlg]; exact hLH
  have hD4 := eLpNorm_maximalFunction_le hq hgmem
  have hMg : (∫⁻ x in S, maximalFunction (S.indicator (variableMollifierConv ρ f)) x ^ q) ^
        (1 / q) ≤
      ENNReal.ofReal (2 * ((5 : ℝ) ^ d * q / (q - 1)) ^ (1 / q)) *
        (∫⁻ x in S, ENNReal.ofReal (variableMollifierConv ρ f x) ^ q) ^ (1 / q) := by
    rw [← hlg]
    refine le_trans ?_ hD4
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top
      (measurable_maximalFunction _).aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
    simp_rw [enorm_eq_self]
    exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)
  -- Hölder for the large scales
  have hconj : (Real.conjExponent q).HolderConjugate q :=
    (Real.HolderConjugate.conjExponent hq).symm
  have hHold : ∫⁻ x in S, ENNReal.ofReal (variableMollifierConv ρ f x) ≤
      (volume S) ^ (1 / Real.conjExponent q) *
        (∫⁻ x in S, ENNReal.ofReal (variableMollifierConv ρ f x) ^ q) ^ (1 / q) := by
    have := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) hconj
      (f := fun _ => (1 : ℝ≥0∞)) (g := fun x => ENNReal.ofReal (variableMollifierConv ρ f x))
      aemeasurable_const hH.restrict
    simpa only [Pi.mul_apply, one_mul, ENNReal.one_rpow, setLIntegral_const,
      Measure.restrict_apply_univ] using this
  have hexp : 1 / Real.conjExponent q + 1 / q = 1 := by
    simpa [one_div] using hconj.inv_add_inv_eq_one
  have hvol : (volume S) ^ (1 / Real.conjExponent q) * (volume S) ^ (1 / q) = volume S := by
    rw [← ENNReal.rpow_add _ _ hS0 hStop, hexp, ENNReal.rpow_one]
  -- the pointwise bound
  set I : ℝ≥0∞ := ∫⁻ z in S, ENNReal.ofReal (variableMollifierConv ρ f z) with hI
  set Mg : Vec d → ℝ≥0∞ := maximalFunction (S.indicator (variableMollifierConv ρ f)) with hMgdef
  set LH : ℝ≥0∞ := (∫⁻ x in S, ENNReal.ofReal (variableMollifierConv ρ f x) ^ q) ^ (1 / q)
    with hLHdef
  have hadd := ENNReal.lintegral_Lp_add_le (μ := volume.restrict S)
    (f := fun x => ENNReal.ofReal C₁ * Mg x) (g := fun _ => ENNReal.ofReal C₂ * I)
    ((measurable_maximalFunction _).const_mul _).aemeasurable aemeasurable_const hq.le
  have hconst : (∫⁻ x in S, (ENNReal.ofReal C₂ * I) ^ q) ^ (1 / q) =
      ENNReal.ofReal C₂ * I * (volume S) ^ (1 / q) := by
    rw [setLIntegral_const, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  calc (∫⁻ x in S, coarsenedMaximalFunction ρ f x ^ q) ^ (1 / q)
      ≤ (∫⁻ x in S, (ENNReal.ofReal C₁ * Mg x + ENNReal.ofReal C₂ * I) ^ q) ^ (1 / q) :=
        ENNReal.rpow_le_rpow (lintegral_mono fun x =>
          ENNReal.rpow_le_rpow (hpt ρ f hρ0 hρL hf0 hfs hf x) hq0.le) (by positivity)
    _ ≤ (∫⁻ x in S, (ENNReal.ofReal C₁ * Mg x) ^ q) ^ (1 / q) +
          (∫⁻ x in S, (ENNReal.ofReal C₂ * I) ^ q) ^ (1 / q) := hadd
    _ = ENNReal.ofReal C₁ * (∫⁻ x in S, Mg x ^ q) ^ (1 / q) +
          ENNReal.ofReal C₂ * I * (volume S) ^ (1 / q) := by
        rw [rpow_lintegral_const_mul_md _ hq0 ENNReal.ofReal_ne_top, hconst]
    _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal (2 * ((5 : ℝ) ^ d * q / (q - 1)) ^ (1 / q)) * LH) +
          ENNReal.ofReal C₂ * (volume S * LH) := by
        refine add_le_add (mul_le_mul' le_rfl hMg) ?_
        calc ENNReal.ofReal C₂ * I * (volume S) ^ (1 / q)
            ≤ ENNReal.ofReal C₂ * ((volume S) ^ (1 / Real.conjExponent q) * LH) *
                (volume S) ^ (1 / q) :=
              mul_le_mul' (mul_le_mul' le_rfl hHold) le_rfl
          _ = ENNReal.ofReal C₂ * (volume S * LH) := by
              have e : ENNReal.ofReal C₂ * ((volume S) ^ (1 / Real.conjExponent q) * LH) *
                    (volume S) ^ (1 / q) =
                  ENNReal.ofReal C₂ * (((volume S) ^ (1 / Real.conjExponent q) *
                    (volume S) ^ (1 / q)) * LH) := by ring
              rw [e, hvol]
    _ = _ := by
        conv_lhs => rw [hvolB]
        rw [ENNReal.ofReal_add (mul_nonneg hC₁.le hCq0) (mul_pos hC₂ hω0).le,
          ENNReal.ofReal_mul hC₁.le, ENNReal.ofReal_mul hC₂.le]
        ring

/-! ## Bounded Lipschitz domains -/

/-- **The strong-type estimate on a bounded Lipschitz domain**: for `q ∈ (1, ∞)` there is
`C(d, q, U)` with `‖M_ρ f‖_{L̲^q(U)} ≤ C ‖ζ_ρ ∗ f‖_{L̲^q(U)}` for every `ρ > 0` 2-Lipschitz and every
`f ≥ 0` integrable and supported in `U`. The lower volume bound
`|B_s(y) ∩ U| ≥ c min(s, 1)^d` holds at every `y ∈ U`
(`exists_ofReal_mul_min_pow_le_volume_ball_inter_of_isLipschitzDomain`). With `f = 1_U |F|²` and
`q = p/2`, `p > 2`, this bounds the term `‖M_ρ(1_U |F|²)‖_{L̲^{p/2}(U)}` of the global form of
Theorem 7.7 by `‖ζ_ρ ∗ 1_U |F|²‖_{L̲^{p/2}(U)}`.

Stated for an open set `U` with Lipschitz boundary (`IsCkAlphaOpenSet 0 1 U`, not necessarily
connected); the form for Lipschitz domains is
`exists_normalizedLqNorm_coarsenedMaximalFunction_le_of_isLipschitzDomain`. -/
theorem exists_normalizedLqNorm_coarsenedMaximalFunction_le_of_isLipschitzOpenSet
    {U : Set (Vec d)} (hU : IsCkAlphaOpenSet 0 1 U) (hne : U.Nonempty)
    (hUb : Bornology.IsBounded U) {q : ℝ}
    (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ f : Vec d → ℝ), (∀ x, 0 < ρ x) →
      (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) → (∀ y, 0 ≤ f y) →
      (∀ y, y ∉ U → f y = 0) → Integrable f →
      normalizedLqNorm U q (coarsenedMaximalFunction ρ f) ≤
        ENNReal.ofReal C * normalizedLqNorm U q
          (fun x => ENNReal.ofReal (variableMollifierConv ρ f x)) := by
  obtain ⟨c, hc, hlow⟩ :=
    exists_ofReal_mul_min_pow_le_volume_ball_inter_of_isLipschitzOpenSet hU hUb one_pos
  have hlow' : ∀ y ∈ U, ∀ s : ℝ, 0 < s →
      ENNReal.ofReal (c * min s 1 ^ d) ≤ volume (ball y s ∩ U) :=
    fun y hy s hs => hlow y (subset_closure hy) s hs
  obtain ⟨x₀, hx₀⟩ := hne
  have hS0 : volume U ≠ 0 := by
    refine (lt_of_lt_of_le ?_ ((hlow' x₀ hx₀ 1 one_pos).trans
      (measure_mono Set.inter_subset_right))).ne'
    rw [min_self, one_pow, mul_one]
    exact ENNReal.ofReal_pos.2 hc
  exact exists_normalizedLqNorm_coarsenedMaximalFunction_le_of_volume_ball_inter_ge
    hU.1.measurableSet hS0 hUb.measure_lt_top.ne hc hlow' hq

/-- `exists_normalizedLqNorm_coarsenedMaximalFunction_le_of_isLipschitzOpenSet` for a Lipschitz
domain (Definition B.1). -/
theorem exists_normalizedLqNorm_coarsenedMaximalFunction_le_of_isLipschitzDomain
    {U : Set (Vec d)} (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {q : ℝ}
    (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ f : Vec d → ℝ), (∀ x, 0 < ρ x) →
      (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) → (∀ y, 0 ≤ f y) →
      (∀ y, y ∉ U → f y = 0) → Integrable f →
      normalizedLqNorm U q (coarsenedMaximalFunction ρ f) ≤
        ENNReal.ofReal C * normalizedLqNorm U q
          (fun x => ENNReal.ofReal (variableMollifierConv ρ f x)) :=
  exists_normalizedLqNorm_coarsenedMaximalFunction_le_of_isLipschitzOpenSet
      (IsCkAlphaDomain.isCkAlphaOpenSet hU) hU.2.1.nonempty hUb hq

end QSH
