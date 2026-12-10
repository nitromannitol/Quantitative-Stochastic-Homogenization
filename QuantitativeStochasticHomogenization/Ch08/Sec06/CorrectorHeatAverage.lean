import QuantitativeStochasticHomogenization.Ch08.Sec06.HomogenizedHeatKernel
import QuantitativeStochasticHomogenization.Ch08.Sec05.HeatKernelLayerCake

/-!
# Section 8.6, Lemma 8.24: the oscillation of the correctors against a Gaussian

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Lemma 8.24, the bound (8.84) (AKM.txt 20925-20957). Step 1 of the printed proof
(AKM.txt 20925-20933) reads: "By Lemma 3.17 and Proposition 6.2, we have, for every
`r ⩾ √t ⩾ X_σ(y)`, `∑ ‖S̃_{e_k,ij}(t, ·, y)‖_{L̲²(B_r(y))} + ∑ ‖φ̃_{e_k}(t, ·, y)‖_{L̲²(B_r(y))} ⩽ C r^{1-δ(d-σ)}`",
and the last step (AKM.txt 20956-20957) combines it with (8.61) of Lemma 8.19.

For a function `g` whose oscillation on the balls `B_R(y)`, `R ≥ X`, is at most `K R^{1-θ}` (the
form of the hypotheses `CorrectorL2Above` and `FluxCorrectorL2Above`), this file proves:

* `setAverage_sq_sub_ballAverage_le`: the oscillation around the average on a smaller ball,
  `⨍_{B_R} (g - (g)_{B_ρ})² ≤ 2 (1 + (R/ρ)^d) ‖g - (g)_{B_R}‖²_{L̲²(B_R)}` for `ρ ≤ R`, from
  `|(g)_{B_R} - (g)_{B_ρ}|² ≤ (R/ρ)^d ‖g - (g)_{B_R}‖²_{L̲²(B_R)}`. This is the step 1 bound for
  `S̃` (whose average is taken on `B_√t(y)`) on every `B_r(y)`, `r ≥ √t`. Filled gap: the print
  gives no detail; the comparison of the two averages is done in one step (no dyadic sum), which
  costs the polynomial factor `(R/ρ)^{d/2}`, harmless against the Gaussian.
* `exists_lintegral_heatKernel_mul_sq_sub_ballAverage_le`: with (8.61) (`heatKernel_layerCake`),
  `∫ Φ(ρ²/β, y - x) |g(x) - (g)_{B_ρ(y)}|² dx ≤ C (K ρ^{1-θ})²` for `ρ ≥ X`, with `C(β, d)`. This
  is the combination of the last step of the printed proof, for one function `g`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Balls -/

private theorem continuous_euclideanNorm_cha : Continuous (euclideanNorm : Vec d → ℝ) := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

private theorem ball_subset_ball_cha (z : Vec d) {R R' : ℝ} (h : R ≤ R') :
    ball z R ⊆ ball z R' :=
  fun _ hw => lt_of_lt_of_le hw h

private theorem volume_unit_ball_pos_cha : 0 < (volume (ball (0 : Vec d) 1)).toReal := by
  rw [ball_eq_euclideanBall (0 : Vec d) one_pos]
  exact ENNReal.toReal_pos (PDE.volume_euclideanBall_pos 0 one_pos).ne'
    (PDE.volume_euclideanBall_ne_top 0 zero_le_one)

private theorem volume_ball_ne_top_cha (z : Vec d) {R : ℝ} (hR : 0 < R) :
    volume (ball z R) ≠ ⊤ := by
  rw [volume_ball_eq_ofReal_pow_mul z hR]
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  rw [ball_eq_euclideanBall (0 : Vec d) one_pos]
  exact PDE.volume_euclideanBall_ne_top 0 zero_le_one

private theorem measureReal_ball_cha (z : Vec d) {R : ℝ} (hR : 0 < R) :
    volume.real (ball z R) = R ^ d * (volume (ball (0 : Vec d) 1)).toReal := by
  rw [measureReal_def, volume_ball_eq_ofReal_pow_mul z hR, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hR.le d)]

/-- A function in `L²` of every ball `B_R(y)`, `R ≥ X`, is almost everywhere measurable. -/
private theorem aemeasurable_of_memLp_balls_cha {g : Vec d → ℝ} {y : Vec d} {X : ℝ}
    (hg : ∀ R : ℝ, X ≤ R → MemLp g 2 (volume.restrict (ball y R))) : AEMeasurable g volume := by
  have hU : (⋃ n : ℕ, ball y (|X| + n)) = univ := by
    ext z
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (euclideanNorm (z - y))
    exact ⟨n, show euclideanNorm (z - y) < |X| + n by linarith [abs_nonneg X]⟩
  have h : AEMeasurable g (volume.restrict (⋃ n : ℕ, ball y (|X| + n))) :=
    aemeasurable_iUnion_iff.2 fun n =>
      (hg _ (by linarith [le_abs_self X, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])).aestronglyMeasurable.aemeasurable
  rwa [hU, Measure.restrict_univ] at h

/-! ## Averages on two balls -/

/-- `μ(s) c² ≤ ∫_s h²` when `∫_s h = μ(s) c`: the integral of `(h - c)²` is nonnegative. -/
private theorem measureReal_mul_sq_le_cha {s : Set (Vec d)} (hs : volume s ≠ ⊤)
    {h : Vec d → ℝ} (h1 : Integrable h (volume.restrict s))
    (h2 : Integrable (fun x => h x ^ 2) (volume.restrict s)) {c : ℝ}
    (hc : ∫ x in s, h x = volume.real s * c) :
    volume.real s * c ^ 2 ≤ ∫ x in s, h x ^ 2 := by
  have : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.mpr hs
  have h0 : 0 ≤ ∫ x in s, (h x - c) ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hi : Integrable (fun x => h x ^ 2 - 2 * c * h x) (volume.restrict s) :=
    h2.sub (h1.const_mul _)
  have e : ∫ x in s, (h x - c) ^ 2 =
      (∫ x in s, h x ^ 2) - 2 * c * (∫ x in s, h x) + volume.real s * c ^ 2 := by
    calc ∫ x in s, (h x - c) ^ 2 = ∫ x in s, ((h x ^ 2 - 2 * c * h x) + c ^ 2) :=
          integral_congr_ae (Eventually.of_forall fun x => by ring)
      _ = (∫ x in s, (h x ^ 2 - 2 * c * h x)) + ∫ x in s, c ^ 2 :=
          integral_add hi (integrable_const _)
      _ = _ := by
          rw [integral_sub h2 (h1.const_mul _), integral_const_mul, setIntegral_const,
            smul_eq_mul]
  rw [e, hc] at h0
  nlinarith [h0]

/-- **Oscillation around the average on a smaller ball.** For `0 < ρ ≤ R`, `g ∈ L²(B_R(y))` and
`⨍_{B_R} (g - (g)_{B_R})² ≤ A`: `⨍_{B_R} (g - (g)_{B_ρ})² ≤ 2 (1 + (R/ρ)^d) A`. Filled gap (step 1
of the proof of (8.84), AKM.txt 20925-20933): `|B_ρ| ((g)_{B_ρ} - (g)_{B_R})² ≤
∫_{B_ρ} (g - (g)_{B_R})² ≤ |B_R| A`, and `(a + b)² ≤ 2a² + 2b²`. -/
theorem setAverage_sq_sub_ballAverage_le {g : Vec d → ℝ} {y : Vec d} {ρ R : ℝ} (hρ : 0 < ρ)
    (hρR : ρ ≤ R) (hg : MemLp g 2 (volume.restrict (ball y R))) {A : ℝ}
    (hA : ⨍ z in ball y R, (g z - ⨍ w in ball y R, g w) ^ 2 ≤ A) :
    ⨍ z in ball y R, (g z - ⨍ w in ball y ρ, g w) ^ 2 ≤ 2 * (1 + (R / ρ) ^ d) * A := by
  have hR : 0 < R := hρ.trans_le hρR
  have hVR : volume.real (ball y R) = R ^ d * (volume (ball (0 : Vec d) 1)).toReal :=
    measureReal_ball_cha y hR
  have hVρ : volume.real (ball y ρ) = ρ ^ d * (volume (ball (0 : Vec d) 1)).toReal :=
    measureReal_ball_cha y hρ
  have hω' : 0 < (volume (ball (0 : Vec d) 1)).toReal := volume_unit_ball_pos_cha
  generalize (volume (ball (0 : Vec d) 1)).toReal = ω' at hVR hVρ hω'
  have hVR0 : 0 < R ^ d * ω' := by positivity
  have hVρ0 : 0 < ρ ^ d * ω' := by positivity
  have hsub := ball_subset_ball_cha y hρR
  have hfinR : volume (ball y R) ≠ ⊤ := volume_ball_ne_top_cha y hR
  have hfinρ : volume (ball y ρ) ≠ ⊤ := volume_ball_ne_top_cha y hρ
  have : IsFiniteMeasure (volume.restrict (ball y R)) := isFiniteMeasure_restrict.mpr hfinR
  have : IsFiniteMeasure (volume.restrict (ball y ρ)) := isFiniteMeasure_restrict.mpr hfinρ
  have hgρ : MemLp g 2 (volume.restrict (ball y ρ)) :=
    hg.mono_measure (Measure.restrict_mono hsub le_rfl)
  obtain ⟨mR, hmR⟩ : ∃ m : ℝ, m = ⨍ w in ball y R, g w := ⟨_, rfl⟩
  obtain ⟨mρ, hmρ⟩ : ∃ m : ℝ, m = ⨍ w in ball y ρ, g w := ⟨_, rfl⟩
  rw [← hmR] at hA
  rw [← hmρ]
  have hIρ : ∫ w in ball y ρ, g w = ρ ^ d * ω' * mρ := by
    rw [hmρ, setAverage_eq, smul_eq_mul, hVρ, ← mul_assoc, mul_inv_cancel₀ hVρ0.ne', one_mul]
  have hiR2 : Integrable (fun x => (g x - mR) ^ 2) (volume.restrict (ball y R)) :=
    (hg.sub (memLp_const mR)).integrable_sq
  have hiρ2 : Integrable (fun x => (g x - mR) ^ 2) (volume.restrict (ball y ρ)) :=
    (hgρ.sub (memLp_const mR)).integrable_sq
  have hiρ1 : Integrable (fun x => g x - mR) (volume.restrict (ball y ρ)) :=
    (hgρ.integrable one_le_two).sub (integrable_const _)
  -- `|B_ρ| (mρ - mR)² ≤ ∫_{B_ρ} (g - mR)²`
  have ha := measureReal_mul_sq_le_cha hfinρ hiρ1 hiρ2 (c := mρ - mR) (by
    rw [integral_sub (hgρ.integrable one_le_two) (integrable_const _), setIntegral_const,
      smul_eq_mul, hIρ, hVρ]
    ring)
  have hmono : ∫ x in ball y ρ, (g x - mR) ^ 2 ≤ ∫ x in ball y R, (g x - mR) ^ 2 :=
    setIntegral_mono_set hiR2 (Eventually.of_forall fun x => sq_nonneg _)
      (Eventually.of_forall fun z hz => hsub hz)
  have hIA : ∫ x in ball y R, (g x - mR) ^ 2 ≤ R ^ d * ω' * A := by
    have e : ∫ x in ball y R, (g x - mR) ^ 2 = R ^ d * ω' * ⨍ x in ball y R, (g x - mR) ^ 2 := by
      rw [setAverage_eq, smul_eq_mul, hVR, ← mul_assoc, mul_inv_cancel₀ hVR0.ne', one_mul]
    rw [e]
    exact mul_le_mul_of_nonneg_left hA hVR0.le
  rw [hVρ] at ha
  have hb2 : (mρ - mR) ^ 2 ≤ (R / ρ) ^ d * A := by
    have h1 : ρ ^ d * ω' * (mρ - mR) ^ 2 ≤ R ^ d * ω' * A := ha.trans (hmono.trans hIA)
    have h2 : ω' * ((mρ - mR) ^ 2 * ρ ^ d) ≤ ω' * (R ^ d * A) := by nlinarith [h1]
    have h3 := le_of_mul_le_mul_left h2 hω'
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hρ d)]
    exact h3
  -- `(g - mρ)² ≤ 2 (g - mR)² + 2 (mρ - mR)²`
  have hpt : ∀ x, (g x - mρ) ^ 2 ≤ 2 * (g x - mR) ^ 2 + 2 * (mρ - mR) ^ 2 := fun x => by
    nlinarith [sq_nonneg (g x - mR + (mρ - mR))]
  have hiR3 : Integrable (fun x => (g x - mρ) ^ 2) (volume.restrict (ball y R)) :=
    (hg.sub (memLp_const mρ)).integrable_sq
  have hiR4 : Integrable (fun x => 2 * (g x - mR) ^ 2 + 2 * (mρ - mR) ^ 2)
      (volume.restrict (ball y R)) :=
    (hiR2.const_mul 2).add (integrable_const _)
  have hint : ∫ x in ball y R, (g x - mρ) ^ 2 ≤
      2 * (R ^ d * ω' * A) + 2 * (mρ - mR) ^ 2 * (R ^ d * ω') := by
    calc ∫ x in ball y R, (g x - mρ) ^ 2
        ≤ ∫ x in ball y R, (2 * (g x - mR) ^ 2 + 2 * (mρ - mR) ^ 2) :=
          setIntegral_mono hiR3 hiR4 hpt
      _ = 2 * (∫ x in ball y R, (g x - mR) ^ 2) + 2 * (mρ - mR) ^ 2 * (R ^ d * ω') := by
          rw [integral_add (hiR2.const_mul 2) (integrable_const _), integral_const_mul,
            setIntegral_const, smul_eq_mul, hVR]
          ring
      _ ≤ _ := by nlinarith [hIA]
  have e : ⨍ z in ball y R, (g z - mρ) ^ 2 = (R ^ d * ω')⁻¹ * ∫ z in ball y R, (g z - mρ) ^ 2 := by
    rw [setAverage_eq, smul_eq_mul, hVR]
  rw [e, inv_mul_le_iff₀ hVR0]
  refine hint.trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hb2 hVR0.le]

/-! ## Against the Gaussian, by (8.61) -/

/-- **The oscillation against a Gaussian** (the last step of the proof of (8.84), AKM.txt
20956-20957, for one function). For `d ≥ 1` and `β > 0` there is `C(β, d)` such that, if `g` is in
`L²(B_R(y))` with `‖g - (g)_{B_R(y)}‖_{L̲²(B_R(y))} ≤ K R^{1-θ}` for every `R ≥ X` (`θ ∈ (0, 1]`,
`K ≥ 0`, `X > 0`), then for `ρ ≥ X`,
`∫ Φ(ρ²/β, y - x) |g(x) - (g)_{B_ρ(y)}|² dx ≤ C (K ρ^{1-θ})²`.
By (8.61) the left side is at most `C' ∫_1^∞ r^{d+1} e^{-βr²/4} ⨍_{B_{rρ}(y)} |g - (g)_{B_ρ}|² dr`,
and `⨍_{B_{rρ}} |g - (g)_{B_ρ}|² ≤ 4 r^{d+2} (K ρ^{1-θ})²` for `r ≥ 1`
(`setAverage_sq_sub_ballAverage_le`). -/
theorem exists_lintegral_heatKernel_mul_sq_sub_ballAverage_le (hd : 1 ≤ d) {β : ℝ}
    (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Vec d → ℝ) (y : Vec d) (X θ K ρ : ℝ), 0 < θ → θ ≤ 1 → 0 ≤ K →
      0 < X → X ≤ ρ →
      (∀ R : ℝ, X ≤ R → MemLp g 2 (volume.restrict (ball y R)) ∧
        scalarRms volume (ball y R) (fun z => g z - ⨍ w in ball y R, g w) ≤ K * R ^ (1 - θ)) →
      ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (ρ ^ 2 / β) (y - w)) *
          ENNReal.ofReal ((g w - ⨍ z in ball y ρ, g z) ^ 2) ≤
        ENNReal.ofReal (C * (K * ρ ^ (1 - θ)) ^ 2) := by
  obtain ⟨C₀, C', -, hC', hLC⟩ := heatKernel_layerCake d β hd hβ
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = ∫ r in Ioi (0 : ℝ),
      r ^ (((2 * d + 3 : ℕ)) : ℝ) * Real.exp (-(β / 4) * r ^ 2) := ⟨_, rfl⟩
  have hs : (-1 : ℝ) < ((2 * d + 3 : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ ((2 * d + 3 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hJint : IntegrableOn (fun r : ℝ => r ^ (((2 * d + 3 : ℕ)) : ℝ) *
      Real.exp (-(β / 4) * r ^ 2)) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_sq (by positivity) hs
  have hJ0 : 0 ≤ J := by
    rw [hJ]
    exact setIntegral_nonneg measurableSet_Ioi fun r hr =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le
  refine ⟨C' * 4 * (J + 1), mul_pos (mul_pos hC' four_pos) (by linarith),
    fun g y X θ K ρ hθ0 hθ1 hK hX hXρ hg => ?_⟩
  have hρ : 0 < ρ := hX.trans_le hXρ
  have ht : 0 < ρ ^ 2 := by positivity
  have hsq : Real.sqrt (ρ ^ 2) = ρ := Real.sqrt_sq hρ.le
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ⨍ z in ball y ρ, g z := ⟨_, rfl⟩
  rw [← hc]
  have hgm := aemeasurable_of_memLp_balls_cha (fun R hR => (hg R hR).1)
  have hgg' : ∀ᵐ w ∂volume, g w = hgm.mk g w := hgm.ae_eq_mk
  have hfm : Measurable fun w => ENNReal.ofReal ((hgm.mk g w - c) ^ 2) :=
    ENNReal.measurable_ofReal.comp ((hgm.measurable_mk.sub measurable_const).pow_const 2)
  obtain ⟨-, hle⟩ := hLC (ρ ^ 2) ht _ hfm y
  rw [hsq] at hle
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (K * ρ ^ (1 - θ)) ^ 2 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; exact sq_nonneg _
  rw [← hA]
  -- the bound on each ball `B_{rρ}(y)`, `r > 1`
  have hper : ∀ r ∈ Ioi (1 : ℝ), (volume (ball y (r * ρ)))⁻¹ *
      ∫⁻ w in ball y (r * ρ), ENNReal.ofReal ((hgm.mk g w - c) ^ 2) ≤
        ENNReal.ofReal (4 * r ^ (d + 2) * A) := by
    intro r hr
    have hr1 : 1 < r := hr
    have hr0 : 0 < r := by linarith
    have hR : 0 < r * ρ := mul_pos hr0 hρ
    have hρR : ρ ≤ r * ρ := by nlinarith
    have hXR : X ≤ r * ρ := hXρ.trans hρR
    obtain ⟨hgR, hrms⟩ := hg (r * ρ) hXR
    have hfinR := volume_ball_ne_top_cha y hR
    have : IsFiniteMeasure (volume.restrict (ball y (r * ρ))) :=
      isFiniteMeasure_restrict.mpr hfinR
    have hint : Integrable (fun w => (g w - c) ^ 2) (volume.restrict (ball y (r * ρ))) :=
      (hgR.sub (memLp_const c)).integrable_sq
    have e1 : ∫⁻ w in ball y (r * ρ), ENNReal.ofReal ((hgm.mk g w - c) ^ 2) =
        ENNReal.ofReal (∫ w in ball y (r * ρ), (g w - c) ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun w => sq_nonneg _)]
      exact lintegral_congr_ae (ae_restrict_of_ae (hgg'.mono fun w hw => by simp only [hw]))
    have hV0 : 0 < volume.real (ball y (r * ρ)) := by
      rw [measureReal_ball_cha y hR]
      have := volume_unit_ball_pos_cha (d := d)
      positivity
    have e2 : (volume (ball y (r * ρ)))⁻¹ =
        ENNReal.ofReal (volume.real (ball y (r * ρ)))⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos hV0, measureReal_def, ENNReal.ofReal_toReal hfinR]
    rw [e1, e2, ← ENNReal.ofReal_mul (inv_nonneg.2 hV0.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have eavg : (volume.real (ball y (r * ρ)))⁻¹ * ∫ w in ball y (r * ρ), (g w - c) ^ 2 =
        ⨍ w in ball y (r * ρ), (g w - c) ^ 2 := by
      rw [setAverage_eq, smul_eq_mul]
    rw [eavg]
    have h0 : 0 ≤ ⨍ z in ball y (r * ρ), (g z - ⨍ w in ball y (r * ρ), g w) ^ 2 := by
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun _ => sq_nonneg _)
    have hrms' : Real.sqrt (⨍ z in ball y (r * ρ), (g z - ⨍ w in ball y (r * ρ), g w) ^ 2) ≤
        K * (r * ρ) ^ (1 - θ) := hrms
    have hAR : ⨍ z in ball y (r * ρ), (g z - ⨍ w in ball y (r * ρ), g w) ^ 2 ≤
        (K * (r * ρ) ^ (1 - θ)) ^ 2 := by
      nlinarith [mul_self_le_mul_self (Real.sqrt_nonneg _) hrms', Real.mul_self_sqrt h0]
    have hcmp := setAverage_sq_sub_ballAverage_le hρ hρR hgR hAR
    rw [← hc, mul_div_cancel_right₀ r hρ.ne'] at hcmp
    have hpow : (r * ρ) ^ (1 - θ) ≤ r * ρ ^ (1 - θ) := by
      rw [Real.mul_rpow hr0.le hρ.le]
      exact mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le hr1.le (by linarith : 1 - θ ≤ 1)).trans_eq
          (Real.rpow_one r)) (Real.rpow_nonneg hρ.le _)
    have hrd : 1 ≤ r ^ d := one_le_pow₀ hr1.le
    have hK1 : 0 ≤ K * (r * ρ) ^ (1 - θ) := mul_nonneg hK (Real.rpow_nonneg hR.le _)
    have hK2 : K * (r * ρ) ^ (1 - θ) ≤ r * (K * ρ ^ (1 - θ)) := by
      nlinarith [mul_le_mul_of_nonneg_left hpow hK]
    have hK3 : (K * (r * ρ) ^ (1 - θ)) ^ 2 ≤ r ^ 2 * A := by
      rw [hA]
      nlinarith [mul_self_le_mul_self hK1 hK2]
    have hX0 : 0 ≤ (K * (r * ρ) ^ (1 - θ)) ^ 2 := sq_nonneg _
    calc ⨍ w in ball y (r * ρ), (g w - c) ^ 2
        ≤ 2 * (1 + r ^ d) * (K * (r * ρ) ^ (1 - θ)) ^ 2 := hcmp
      _ ≤ 4 * r ^ (d + 2) * A := by
        rw [pow_add]
        nlinarith [mul_le_mul_of_nonneg_left hK3 (by positivity : (0 : ℝ) ≤ 4 * r ^ d),
          mul_le_mul_of_nonneg_right hrd hX0]
  -- the integral in `r`
  have hrint : ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)) *
      ENNReal.ofReal (4 * r ^ (d + 2) * A) ≤ ENNReal.ofReal (4 * A) * ENNReal.ofReal J := by
    have e3 : ∀ r ∈ Ioi (1 : ℝ),
        ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)) *
          ENNReal.ofReal (4 * r ^ (d + 2) * A) =
        ENNReal.ofReal (4 * A) *
          ENNReal.ofReal (r ^ (((2 * d + 3 : ℕ)) : ℝ) * Real.exp (-(β / 4) * r ^ 2)) := by
      intro r hr
      have hr0 : 0 < r := lt_trans one_pos hr
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        Real.rpow_natCast]
      congr 1
      have hexp : Real.exp (-(β * r ^ 2) / 4) = Real.exp (-(β / 4) * r ^ 2) := by
        congr 1
        ring
      rw [hexp]
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioi e3,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    calc ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (((2 * d + 3 : ℕ)) : ℝ) *
          Real.exp (-(β / 4) * r ^ 2))
        ≤ ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (((2 * d + 3 : ℕ)) : ℝ) *
          Real.exp (-(β / 4) * r ^ 2)) := lintegral_mono_set (Ioi_subset_Ioi zero_le_one)
      _ = ENNReal.ofReal J := by
          rw [hJ, ofReal_integral_eq_lintegral_ofReal hJint]
          exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr =>
            mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le)
  calc ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (ρ ^ 2 / β) (y - w)) *
        ENNReal.ofReal ((g w - c) ^ 2)
      = ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (ρ ^ 2 / β) (y - w)) *
        ENNReal.ofReal ((hgm.mk g w - c) ^ 2) :=
        lintegral_congr_ae (hgg'.mono fun w hw => by simp only [hw])
    _ ≤ _ := hle
    _ ≤ ENNReal.ofReal C' * ∫⁻ r in Ioi (1 : ℝ),
          ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)) *
            ENNReal.ofReal (4 * r ^ (d + 2) * A) :=
        mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioi fun r hr =>
          mul_le_mul_of_nonneg_left (hper r hr) zero_le) zero_le
    _ ≤ ENNReal.ofReal C' * (ENNReal.ofReal (4 * A) * ENNReal.ofReal J) :=
        mul_le_mul_of_nonneg_left hrint zero_le
    _ = ENNReal.ofReal (C' * (4 * A * J)) := by
        rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hC'.le]
    _ ≤ ENNReal.ofReal (C' * 4 * (J + 1) * A) := by
        have h1 : 0 ≤ C' * A := mul_nonneg hC'.le hA0
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [h1]

end QSH
