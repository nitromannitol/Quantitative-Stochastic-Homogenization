import QuantitativeStochasticHomogenization.Ch08.Sec06.HomogenizedHeatKernel
import QuantitativeStochasticHomogenization.Ch08.Sec05.HeatKernelLayerCake
import QuantitativeStochasticHomogenization.Ch08.Sec06.Lemma824HeatAverage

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

With `L2OscillationAbove g y X θ K` (the hypothesis above, for one function), the heat averages of
step 1 (`φ̃_{e_k}` is centred at the heat average `(φ_{e_k} ∗ Φ(t, ·))(y)`, not at a ball mean):

* `exists_integral_heatKernel_mul_sq_sub_ballAverage_le`: the real-integral form of the bound
  above, with the integrability;
* `integrable_mul_of_integrable_mul_sq`, `sq_integral_mul_le_integral_mul_sq`: Jensen's
  inequality `(∫ w u)² ≤ ∫ w u²` for a probability density `w`;
* `hasHeatAverage_of_l2OscillationAbove`: the heat averages exist at every time;
* `exists_heatAverage_sub_ballAverage_sq_le`: `((g ∗ Φ(t, ·))(y) - (g)_{B_√t(y)})² ≤
  C (K √t^{1-θ})²` for `t ≥ X²` (Filled gap: the print takes the bound on `φ̃_{e_k}` from Lemma 3.17
  directly; with `∫ Φ = 1` the difference is `∫ Φ(t, x - y)(g(x) - (g)_{B_√t}) dx`, and Jensen and
  the bound above with `β = 1` give it);
* `exists_heatAverageTimeDeriv_sq_le`: the time derivative `D = ∫ g ∂ₜΦ(t, · - y)` of the heat
  average satisfies `t² D² ≤ C (K √t^{1-θ})²` for `t ≥ X²` (the printed bound on `∂ₜφ̃_{e_k}`,
  AKM.txt 20934-20936, at the time `t`; Filled gap: `∫ ∂ₜΦ = 0`, the domination
  `|∂ₜΦ(t, z)| ≤ 2^d (24 + d) t⁻¹ Φ(2t, z)` (`abs_heatKernelTimeDeriv_le`), Jensen, and the bound
  above with `β = 1/2`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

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

/-! ## The oscillation hypothesis for one function -/

/-- **(3.85) or (6.8) for one function** `g` at `y` above the scale `X`: `g ∈ L²(B_R(y))` and
`‖g - (g)_{B_R(y)}‖_{L̲²(B_R(y))} ≤ K R^{1-θ}` for `R ≥ X`. -/
def L2OscillationAbove (g : Vec d → ℝ) (y : Vec d) (X θ K : ℝ) : Prop :=
  ∀ R : ℝ, X ≤ R → MemLp g 2 (volume.restrict (ball y R)) ∧
    scalarRms volume (ball y R) (fun z => g z - ⨍ w in ball y R, g w) ≤ K * R ^ (1 - θ)

theorem CorrectorL2Above.l2OscillationAbove {φ : Vec d → Vec d → ℝ} {y : Vec d} {X θ K : ℝ}
    (h : CorrectorL2Above φ y X θ K) (k : Fin d) :
    L2OscillationAbove (φ (unitVector k)) y X θ K :=
  fun R hR => h R hR k

theorem FluxCorrectorL2Above.l2OscillationAbove {S : Vec d → Vec d → Mat d} {y : Vec d}
    {X θ K : ℝ} (h : FluxCorrectorL2Above S y X θ K) (k i j : Fin d) :
    L2OscillationAbove (fun z => S (unitVector k) z i j) y X θ K :=
  fun R hR => h R hR k i j

/-- A function with `L2OscillationAbove g y X θ K` is a.e. strongly measurable on `ℝ^d`. -/
theorem L2OscillationAbove.aestronglyMeasurable {g : Vec d → ℝ} {y : Vec d} {X θ K : ℝ}
    (hg : L2OscillationAbove g y X θ K) : AEStronglyMeasurable g volume :=
  (aemeasurable_of_memLp_balls_cha fun R hR => (hg R hR).1).aestronglyMeasurable

/-- The constant `K` of `L2OscillationAbove g y X θ K` is nonnegative when `X > 0`. -/
theorem L2OscillationAbove.nonneg {g : Vec d → ℝ} {y : Vec d} {X θ K : ℝ}
    (hg : L2OscillationAbove g y X θ K) (hX : 0 < X) : 0 ≤ K :=
  (mul_nonneg_iff_of_pos_right (Real.rpow_pos_of_pos hX _)).mp
    ((Real.sqrt_nonneg _).trans (hg X le_rfl).2)

/-- **The real-integral form of `exists_lintegral_heatKernel_mul_sq_sub_ballAverage_le`**:
`x ↦ Φ(ρ²/β, x - y)(g(x) - (g)_{B_ρ(y)})²` is integrable and its integral is at most
`C (K ρ^{1-θ})²`, for `ρ ≥ X`. -/
theorem exists_integral_heatKernel_mul_sq_sub_ballAverage_le (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Vec d → ℝ) (y : Vec d) (X θ K ρ : ℝ), 0 < θ → θ ≤ 1 → 0 ≤ K →
      0 < X → X ≤ ρ → L2OscillationAbove g y X θ K →
      Integrable (fun w => euclideanHeatKernel (ρ ^ 2 / β) (w - y) *
        (g w - ⨍ z in ball y ρ, g z) ^ 2) ∧
      ∫ w, euclideanHeatKernel (ρ ^ 2 / β) (w - y) * (g w - ⨍ z in ball y ρ, g z) ^ 2 ≤
        C * (K * ρ ^ (1 - θ)) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_heatKernel_mul_sq_sub_ballAverage_le hd hβ
  refine ⟨C, hC, fun g y X θ K ρ hθ0 hθ1 hK hX hXρ hg => ?_⟩
  have hρ : 0 < ρ := hX.trans_le hXρ
  have ht : 0 < ρ ^ 2 / β := by positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ⨍ z in ball y ρ, g z := ⟨_, rfl⟩
  rw [← hc]
  have hle := h g y X θ K ρ hθ0 hθ1 hK hX hXρ hg
  rw [← hc] at hle
  have hgm : AEStronglyMeasurable g volume :=
    (aemeasurable_of_memLp_balls_cha fun R hR => (hg R hR).1).aestronglyMeasurable
  have hnn : ∀ w, 0 ≤ euclideanHeatKernel (ρ ^ 2 / β) (w - y) * (g w - c) ^ 2 := fun w =>
    mul_nonneg (euclideanHeatKernel_pos' ht _).le (sq_nonneg _)
  have hlin : ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (ρ ^ 2 / β) (w - y) * (g w - c) ^ 2) ≤
      ENNReal.ofReal (C * (K * ρ ^ (1 - θ)) ^ 2) := by
    refine le_trans (le_of_eq (lintegral_congr fun w => ?_)) hle
    rw [← neg_sub w y, euclideanHeatKernel_neg,
      ENNReal.ofReal_mul (euclideanHeatKernel_pos' ht _).le]
  have hmeas : AEStronglyMeasurable
      (fun w => euclideanHeatKernel (ρ ^ 2 / β) (w - y) * (g w - c) ^ 2) volume :=
    ((continuous_euclideanHeatKernel_space _).comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
      ((hgm.sub aestronglyMeasurable_const).pow 2)
  have hint : Integrable (fun w => euclideanHeatKernel (ρ ^ 2 / β) (w - y) * (g w - c) ^ 2) :=
    ⟨hmeas, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)).2
      (lt_of_le_of_lt hlin ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (sq_nonneg _)),
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)]
  exact hlin

/-! ## Jensen's inequality for a probability density -/

/-- `w u` is integrable when `w ≥ 0` and `w u²` are: `w |u| ≤ w + w u²`. -/
theorem integrable_mul_of_integrable_mul_sq {w u : Vec d → ℝ} (hw0 : ∀ x, 0 ≤ w x)
    (hw : Integrable w) (hwu2 : Integrable fun x => w x * u x ^ 2)
    (hu : AEStronglyMeasurable u volume) : Integrable fun x => w x * u x := by
  refine Integrable.mono' (hw.add hwu2) (hw.aestronglyMeasurable.mul hu)
    (Eventually.of_forall fun x => ?_)
  have h1 : 0 ≤ w x * ((|u x| - 1 / 2) ^ 2 + 3 / 4) := mul_nonneg (hw0 x) (by positivity)
  have h2 : u x ^ 2 = |u x| ^ 2 := (sq_abs _).symm
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 x), Pi.add_apply, h2]
  nlinarith [h1]

/-- **Jensen's inequality** `(∫ w u)² ≤ ∫ w u²` for `w ≥ 0` with `∫ w = 1`. -/
theorem sq_integral_mul_le_integral_mul_sq {w u : Vec d → ℝ} (hw0 : ∀ x, 0 ≤ w x)
    (hw : Integrable w) (hw1 : ∫ x, w x = 1) (hwu2 : Integrable fun x => w x * u x ^ 2)
    (hu : AEStronglyMeasurable u volume) :
    (∫ x, w x * u x) ^ 2 ≤ ∫ x, w x * u x ^ 2 := by
  have hwu := integrable_mul_of_integrable_mul_sq hw0 hw hwu2 hu
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ∫ x, w x * u x := ⟨_, rfl⟩
  rw [← hm]
  have h0 : 0 ≤ ∫ x, w x * (u x - m) ^ 2 :=
    integral_nonneg fun x => mul_nonneg (hw0 x) (sq_nonneg _)
  have hfun : (fun x => w x * (u x - m) ^ 2) =
      fun x => (w x * u x ^ 2 - 2 * m * (w x * u x)) + m ^ 2 * w x := by
    funext x
    ring
  have i1 : Integrable fun x => w x * u x ^ 2 - 2 * m * (w x * u x) := hwu2.sub (hwu.const_mul _)
  have i2 : Integrable fun x => m ^ 2 * w x := hw.const_mul _
  rw [hfun, integral_add i1 i2, integral_sub hwu2 (hwu.const_mul _), integral_const_mul,
    integral_const_mul, hw1, ← hm] at h0
  nlinarith [h0]

/-! ## The heat averages -/

private theorem integrable_euclideanHeatKernel_sub_cha {t : ℝ} (ht : 0 < t) (y : Vec d) :
    Integrable fun x => euclideanHeatKernel t (x - y) :=
  (integrable_euclideanHeatKernel ht).comp_sub_right y

/-- `∫ Φ(t, x - y) dx = 1`. -/
theorem integral_euclideanHeatKernel_sub_right {t : ℝ} (ht : 0 < t) (y : Vec d) :
    ∫ x, euclideanHeatKernel t (x - y) = 1 := by
  rw [integral_sub_right_eq_self (fun x => euclideanHeatKernel t x) y]
  exact integral_euclideanHeatKernel ht

/-- **The heat averages exist at every time** for `g` with `L2OscillationAbove g y X θ K`. -/
theorem hasHeatAverage_of_l2OscillationAbove (hd : 1 ≤ d) {g : Vec d → ℝ} {y : Vec d}
    {X θ K : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hK : 0 ≤ K) (hX : 0 < X)
    (hg : L2OscillationAbove g y X θ K) {s : ℝ} (hs : 0 < s) : HasHeatAverage g s y := by
  set ρ := max X (Real.sqrt s) with hρdef
  have hXρ : X ≤ ρ := le_max_left _ _
  have hρ : 0 < ρ := hX.trans_le hXρ
  have hβ : 0 < ρ ^ 2 / s := by positivity
  obtain ⟨C, -, h⟩ := exists_integral_heatKernel_mul_sq_sub_ballAverage_le hd hβ
  obtain ⟨hint, -⟩ := h g y X θ K ρ hθ0 hθ1 hK hX hXρ hg
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hs0 : s ≠ 0 := hs.ne'
  rw [show ρ ^ 2 / (ρ ^ 2 / s) = s by field_simp] at hint
  set c := ⨍ z in ball y ρ, g z
  have hgm : AEStronglyMeasurable g volume :=
    (aemeasurable_of_memLp_balls_cha fun R hR => (hg R hR).1).aestronglyMeasurable
  have h1 := integrable_mul_of_integrable_mul_sq (w := fun x => euclideanHeatKernel s (x - y))
    (u := fun x => g x - c) (fun x => (euclideanHeatKernel_pos' hs _).le)
    (integrable_euclideanHeatKernel_sub_cha hs y) hint (hgm.sub aestronglyMeasurable_const)
  have h2 : Integrable fun x => euclideanHeatKernel s (x - y) * (g x - c) +
      c * euclideanHeatKernel s (x - y) :=
    h1.add ((integrable_euclideanHeatKernel_sub_cha hs y).const_mul c)
  unfold HasHeatAverage
  exact h2.congr (Eventually.of_forall fun x => by beta_reduce; ring)

private theorem le_sqrt_of_sq_le_cha {X t : ℝ} (h : X ^ 2 ≤ t) : X ≤ Real.sqrt t :=
  (le_abs_self X).trans (Real.abs_le_sqrt h)

/-- **The heat average and the ball mean** (step 1 of the proof of (8.84) for `φ̃_{e_k}`,
AKM.txt 20925-20933; Filled gap): for `t ≥ X²`,
`((g ∗ Φ(t, ·))(y) - (g)_{B_√t(y)})² ≤ C (K √t^{1-θ})²`, with `C(d)`. -/
theorem exists_heatAverage_sub_ballAverage_sq_le (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Vec d → ℝ) (y : Vec d) (X θ K t : ℝ), 0 < θ → θ ≤ 1 → 0 ≤ K →
      0 < X → X ^ 2 ≤ t → L2OscillationAbove g y X θ K →
      (heatKernelConvolution t g y - ⨍ z in ball y (Real.sqrt t), g z) ^ 2 ≤
        C * (K * Real.sqrt t ^ (1 - θ)) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_integral_heatKernel_mul_sq_sub_ballAverage_le hd one_pos
  refine ⟨C, hC, fun g y X θ K t hθ0 hθ1 hK hX hXt hg => ?_⟩
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hXt
  obtain ⟨hint, hle⟩ := h g y X θ K (Real.sqrt t) hθ0 hθ1 hK hX (le_sqrt_of_sq_le_cha hXt) hg
  rw [show Real.sqrt t ^ 2 / 1 = t by rw [div_one, Real.sq_sqrt ht.le]] at hint hle
  set c := ⨍ z in ball y (Real.sqrt t), g z
  have hgm : AEStronglyMeasurable g volume :=
    (aemeasurable_of_memLp_balls_cha fun R hR => (hg R hR).1).aestronglyMeasurable
  have hΦ := integrable_euclideanHeatKernel_sub_cha ht y
  have hΦ0 : ∀ x, 0 ≤ euclideanHeatKernel t (x - y) := fun x => (euclideanHeatKernel_pos' ht _).le
  have h1 := integrable_mul_of_integrable_mul_sq (w := fun x => euclideanHeatKernel t (x - y))
    (u := fun x => g x - c) hΦ0 hΦ hint (hgm.sub aestronglyMeasurable_const)
  have hJ := sq_integral_mul_le_integral_mul_sq (w := fun x => euclideanHeatKernel t (x - y))
    (u := fun x => g x - c) hΦ0 hΦ (integral_euclideanHeatKernel_sub_right ht y)
    hint (hgm.sub aestronglyMeasurable_const)
  have h2 : Integrable fun x => euclideanHeatKernel t (x - y) * (g x - c) +
      c * euclideanHeatKernel t (x - y) := h1.add (hΦ.const_mul c)
  have hgΦ : Integrable fun x => g x * euclideanHeatKernel t (x - y) :=
    h2.congr (Eventually.of_forall fun x => by beta_reduce; ring)
  have e : heatKernelConvolution t g y - c =
      ∫ x, euclideanHeatKernel t (x - y) * (g x - c) := by
    have hfun : (fun x => euclideanHeatKernel t (x - y) * (g x - c)) =
        fun x => g x * euclideanHeatKernel t (x - y) - c * euclideanHeatKernel t (x - y) := by
      funext x
      ring
    rw [hfun, integral_sub hgΦ (hΦ.const_mul c), integral_const_mul,
      integral_euclideanHeatKernel_sub_right ht y, mul_one]
    simp only [heatKernelConvolution, ht.ne', ↓reduceIte]
  rw [e]
  exact hJ.trans hle

/-- `∫ ∂ₜΦ(t, x - y) dx = 0`: the heat average of the constant `1` is `1` at every time. -/
theorem integral_heatKernelTimeDeriv_eq_zero {t : ℝ} (ht : 0 < t) (y : Vec d) :
    heatAverageTimeDeriv (fun _ => (1 : ℝ)) t y = 0 := by
  have h1 : ∀ s : ℝ, 0 < s → HasHeatAverage (fun _ : Vec d => (1 : ℝ)) s y := fun s hs => by
    unfold HasHeatAverage
    simpa only [one_mul] using integrable_euclideanHeatKernel_sub_cha hs y
  have hD := hasDerivAt_heatKernelConvolution_of_hasHeatAverage h1 ht
  have hev : (fun s => heatKernelConvolution s (fun _ : Vec d => (1 : ℝ)) y) =ᶠ[𝓝 t]
      fun _ => (1 : ℝ) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    simp only [heatKernelConvolution, hs.ne', ↓reduceIte, one_mul]
    exact integral_euclideanHeatKernel_sub_right hs y
  exact hD.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev)

/-- **The time derivative of the heat average** (the printed bound on `∂ₜφ̃_{e_k}`, AKM.txt
20934-20936, at the time `t`; Filled gap): for `t ≥ X²`,
`t² (∫ g ∂ₜΦ(t, · - y))² ≤ C (K √t^{1-θ})²`, with `C(d)`. -/
theorem exists_heatAverageTimeDeriv_sq_le (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Vec d → ℝ) (y : Vec d) (X θ K t : ℝ), 0 < θ → θ ≤ 1 → 0 ≤ K →
      0 < X → X ^ 2 ≤ t → L2OscillationAbove g y X θ K →
      t ^ 2 * heatAverageTimeDeriv g t y ^ 2 ≤ C * (K * Real.sqrt t ^ (1 - θ)) ^ 2 := by
  obtain ⟨C₁, hC₁, h⟩ := exists_integral_heatKernel_mul_sq_sub_ballAverage_le hd
    (by norm_num : (0 : ℝ) < 1 / 2)
  set B : ℝ := 2 ^ d * (24 + d) with hB
  have hB0 : 0 < B := by rw [hB]; positivity
  refine ⟨B ^ 2 * C₁, mul_pos (pow_pos hB0 2) hC₁, fun g y X θ K t hθ0 hθ1 hK hX hXt hg => ?_⟩
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hXt
  obtain ⟨hint, hle⟩ := h g y X θ K (Real.sqrt t) hθ0 hθ1 hK hX (le_sqrt_of_sq_le_cha hXt) hg
  rw [show Real.sqrt t ^ 2 / (1 / 2) = 2 * t by rw [Real.sq_sqrt ht.le]; ring] at hint hle
  set c := ⨍ z in ball y (Real.sqrt t), g z
  have hgm : AEStronglyMeasurable g volume :=
    (aemeasurable_of_memLp_balls_cha fun R hR => (hg R hR).1).aestronglyMeasurable
  have ht2 : 0 < 2 * t := by positivity
  have hΦ := integrable_euclideanHeatKernel_sub_cha ht2 y
  have hΦ0 : ∀ x, 0 ≤ euclideanHeatKernel (2 * t) (x - y) := fun x =>
    (euclideanHeatKernel_pos' ht2 _).le
  -- `u = |g - c|`
  have hint' : Integrable fun x => euclideanHeatKernel (2 * t) (x - y) * |g x - c| ^ 2 :=
    hint.congr (Eventually.of_forall fun x => by simp only [sq_abs])
  have hu : AEStronglyMeasurable (fun x => |g x - c|) volume :=
    (hgm.sub aestronglyMeasurable_const).norm
  have h1 := integrable_mul_of_integrable_mul_sq (w := fun x => euclideanHeatKernel (2 * t) (x - y))
    (u := fun x => |g x - c|) hΦ0 hΦ hint' hu
  have hJ := sq_integral_mul_le_integral_mul_sq (w := fun x => euclideanHeatKernel (2 * t) (x - y))
    (u := fun x => |g x - c|) hΦ0 hΦ (integral_euclideanHeatKernel_sub_right ht2 y) hint' hu
  simp only [sq_abs] at hJ
  -- the derivative against `g - c`
  have hTm : AEStronglyMeasurable (fun x => heatKernelTimeDeriv t (x - y)) volume :=
    ((continuous_heatKernelTimeDeriv_space t).comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hdom : ∀ x, ‖(g x - c) * heatKernelTimeDeriv t (x - y)‖ ≤
      B / t * (euclideanHeatKernel (2 * t) (x - y) * |g x - c|) := fun x => by
    have hτ := abs_heatKernelTimeDeriv_le ht (by linarith : t / 2 < t)
      (by linarith : t < 3 * t / 2) (x - y)
    rw [Real.norm_eq_abs, abs_mul, hB]
    calc |g x - c| * |heatKernelTimeDeriv t (x - y)|
        ≤ |g x - c| * (2 ^ d * ((24 + d) / t) * euclideanHeatKernel (2 * t) (x - y)) :=
          mul_le_mul_of_nonneg_left hτ (abs_nonneg _)
      _ = _ := by ring
  have hgT : Integrable fun x => (g x - c) * heatKernelTimeDeriv t (x - y) :=
    Integrable.mono' (h1.const_mul (B / t)) ((hgm.sub aestronglyMeasurable_const).mul hTm)
      (Eventually.of_forall hdom)
  have hT1 : Integrable fun x => heatKernelTimeDeriv t (x - y) := by
    refine Integrable.mono' (hΦ.const_mul (B / t)) hTm (Eventually.of_forall fun x => ?_)
    have hτ := abs_heatKernelTimeDeriv_le ht (by linarith : t / 2 < t)
      (by linarith : t < 3 * t / 2) (x - y)
    rw [Real.norm_eq_abs, hB]
    calc |heatKernelTimeDeriv t (x - y)|
        ≤ 2 ^ d * ((24 + d) / t) * euclideanHeatKernel (2 * t) (x - y) := hτ
      _ = _ := by ring
  have h0 := integral_heatKernelTimeDeriv_eq_zero ht y
  unfold heatAverageTimeDeriv at h0 ⊢
  simp only [one_mul] at h0
  have e : ∫ x, g x * heatKernelTimeDeriv t (x - y) =
      ∫ x, (g x - c) * heatKernelTimeDeriv t (x - y) := by
    have hfun : (fun x => g x * heatKernelTimeDeriv t (x - y)) =
        fun x => (g x - c) * heatKernelTimeDeriv t (x - y) +
          c * heatKernelTimeDeriv t (x - y) := by
      funext x
      ring
    rw [hfun, integral_add hgT (hT1.const_mul c), integral_const_mul, h0, mul_zero, add_zero]
  rw [e]
  have hD : |∫ x, (g x - c) * heatKernelTimeDeriv t (x - y)| ≤
      B / t * ∫ x, euclideanHeatKernel (2 * t) (x - y) * |g x - c| := by
    have h := norm_integral_le_of_norm_le (h1.const_mul (B / t)) (Eventually.of_forall hdom)
    rw [Real.norm_eq_abs, integral_const_mul] at h
    exact h
  set D := ∫ x, (g x - c) * heatKernelTimeDeriv t (x - y)
  set M := ∫ x, euclideanHeatKernel (2 * t) (x - y) * |g x - c|
  have hM0 : 0 ≤ M := integral_nonneg fun x => mul_nonneg (hΦ0 x) (abs_nonneg _)
  have htD : t * |D| ≤ B * M := by
    have h := mul_le_mul_of_nonneg_left hD ht.le
    have ht0 : t ≠ 0 := ht.ne'
    have e2 : t * (B / t * M) = B * M := by field_simp
    rwa [e2] at h
  have hsq : (t * |D|) ^ 2 ≤ (B * M) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg ht.le (abs_nonneg _)) htD 2
  calc t ^ 2 * D ^ 2 = (t * |D|) ^ 2 := by rw [mul_pow, sq_abs]
    _ ≤ (B * M) ^ 2 := hsq
    _ = B ^ 2 * M ^ 2 := by ring
    _ ≤ B ^ 2 * (C₁ * (K * Real.sqrt t ^ (1 - θ)) ^ 2) :=
        mul_le_mul_of_nonneg_left (hJ.trans hle) (by positivity)
    _ = _ := by ring

end QSH
