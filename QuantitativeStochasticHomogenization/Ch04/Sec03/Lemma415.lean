import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Chain
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Measurable
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Os
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma414
import QuantitativeStochasticHomogenization.Ch04.Sec03.CommutatorJointMeasurable
import QuantitativeStochasticHomogenization.Ch04.Sec01.Definition45
import QuantitativeStochasticHomogenization.Ch05.Sec03.CoarsenedCoefficientEstimatesLiouville
import QuantitativeStochasticHomogenization.AppA.AlmostSureOsBound
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma316Liouville

/-!
# Lemma 4.15: the assembly

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.3, Lemma 4.15 and its proof: Step 1 (the case split on `{𝒴_{sα}(z) ≥ T}`) and the
conclusion of Step 5. With `T = √(R² - r²)` and `X = smoothingDefect a z R r ∈ [0, 1]`:

* on `{𝒴_{sα}(z) ≥ T}`, `X ≤ 1{𝒴_{sα}(z) ≥ T} ≤ O_{s/2}(C T^{-2α}) ≤ O_{s/2}(C r^{-2α})` by (4.24);
* on `{𝒴_{sα}(z) < T}`, Steps 1–3 (`smoothingDefect_le_weightedAverage`) give
  `X ≤ c ∑ₙ θ^{(n+1)/2} ⨍_{B_{tₙ}(z)} (1 + (𝒴_{sα}(x)/r)^d) H_r(x)² dx`, and Steps 4–5
  (`lemma_4_15_osBound_of_le_min`) bound `min(1, c ∑ₙ …)` by `O_{s/2}(C r^{-2α})`.

The error of (4.27) at `Φ_{z,R}` is `C R^{-μ}` above the minimal scale, at most `1/(4Λ)` for
`R ≥ R₀`; for `R < R₀` the bound `X ≤ 1 ≤ R₀^{2α} r^{-2α}` is deterministic.

* `lemma_4_15_of_aemeasurable`: Lemma 4.15 (the statement of `lemma_4_15`), with the
  almost sure measurability of `X` as a hypothesis.
* `lemma_4_15`: Lemma 4.15, the measurability of `X` coming from `aemeasurable_smoothingDefect`.
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- **Lemma 4.15** for `α < d/s` (Proposition 4.11 extension), given the measurability: only
`sα < d` is used. -/
theorem lemma_4_15_of_aemeasurable_ext (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s α CF : ℝ} (hs0 : 0 < s)
    (hs2 : s < 2)
    (hα0 : 0 < α) (hαs : α < (d : ℝ) / s) (hCF : 0 < CF)
    (hmeas : ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ (z : Vec d) (R r : ℝ),
      1 ≤ r → r ≤ R / Real.sqrt 2 →
      AEMeasurable (fun a => smoothingDefect a z R r) P) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ (z : Vec d) (R r : ℝ), 1 ≤ r → r ≤ R / Real.sqrt 2 →
          AEOsBound P (fun a => smoothingDefect a z R r) (s / 2) (C * r ^ (-2 * α)) := by
  have hd0 : 0 < d := by omega
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  have hsα : 0 < s * α := mul_pos hs0 hα0
  have hsαd : s * α < d := (lt_div_iff₀' hs0).mp hαs
  -- the constants, chosen before the law
  obtain ⟨δ, μ, CY, hδ0, -, hμ0, hCY, hYex⟩ := exists_isMinimalScale hd hΛ hsα hsαd
  obtain ⟨θ, hθ0, hθ1, c, hc0, hchain⟩ := smoothingDefect_le_weightedAverage hd hΛ hCY.le hδ0
  obtain ⟨C₁, -, h414⟩ := lemma_4_14_ext hd hΛ hs0 hα0 hαs hCF
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Real.sqrt θ := ⟨_, rfl⟩
  have hq0 : 0 < q := hq ▸ Real.sqrt_pos.2 hθ0
  have hq1 : q < 1 := by
    rw [hq, Real.sqrt_lt' one_pos, one_pow]
    exact hθ1
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = (1 - q)⁻¹ := ⟨_, rfl⟩
  have hW0 : 0 < W := hWdef ▸ inv_pos.2 (by linarith)
  have hws : Summable fun n : ℕ => q ^ (n + 1) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hq0.le hq1)
  have hW : ∑' n : ℕ, q ^ (n + 1) ≤ W := by
    simp_rw [pow_succ]
    rw [tsum_mul_right, tsum_geometric_of_lt_one hq0.le hq1, ← hWdef]
    exact mul_le_of_le_one_right hW0.le hq1.le
  obtain ⟨Cbig, hCbig⟩ : ∃ C : ℝ,
      C = 2 * 2 ^ (s / 2)⁻¹ * (CY ^ (2 * α) + max 1 c * lemma415MinConstant d s α W C₁ CY) :=
    ⟨_, rfl⟩
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, R₀ = max 1 ((4 * Λ * CY) ^ μ⁻¹) := ⟨_, rfl⟩
  have hR₀1 : 1 ≤ R₀ := hR₀ ▸ le_max_left _ _
  have hL : 0 < Real.log 2 ^ (s / 2)⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  obtain ⟨Csmall, hCsmall⟩ : ∃ C : ℝ, C = R₀ ^ (2 * α) / Real.log 2 ^ (s / 2)⁻¹ := ⟨_, rfl⟩
  have hCsmall0 : 0 < Csmall :=
    hCsmall ▸ div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hR₀1) _) hL
  refine ⟨max Csmall Cbig, lt_max_of_lt_left hCsmall0, fun P hP J hJ hF z R r hr1 hrR => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  have hΛ0 : 0 ≤ Λ := by linarith
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hr2R : r * Real.sqrt 2 ≤ R := (le_div_iff₀ (Real.sqrt_pos.2 two_pos)).1 hrR
  have hs1 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  have hRr : r < R := by nlinarith
  have hR0 : 0 < R := hr0.trans hRr
  have hr2R' : 2 * r ^ 2 ≤ R ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hr2R 2
    rw [mul_pow, Real.sq_sqrt zero_le_two] at h
    linarith
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = Real.sqrt (R ^ 2 - r ^ 2) := ⟨_, rfl⟩
  have hrT : r ≤ T := by
    rw [hT, Real.le_sqrt' hr0]
    linarith
  have hTR : T ≤ R := by
    rw [hT, Real.sqrt_le_left (by linarith)]
    nlinarith
  have hrpow : 0 < r ^ (-(2 * α)) := Real.rpow_pos_of_pos hr0 _
  have hX1 : ∀ a : CoefficientField d Λ, smoothingDefect a z R r ≤ 1 := fun a =>
    smoothingDefect_le_one a z hr0 hRr
  have hXm := hmeas P hP z R r hr1 hrR
  rw [neg_mul]
  by_cases hRR : R < R₀
  · -- `R < R₀`: `X ≤ 1 ≤ R₀^{2α} r^{-2α}`
    have h1 : OsBound P (hXm.mk _) (s / 2) (1 / Real.log 2 ^ (s / 2)⁻¹) :=
      osBound_of_le_const hXm.measurable_mk (by positivity) one_pos (by
        filter_upwards [hXm.ae_eq_mk] with a ha
        rw [← ha]
        exact hX1 a)
    refine (h1.aeOsBound_of_ae_eq hXm.ae_eq_mk).mono_scale ?_
    have hone : 1 ≤ R₀ ^ (2 * α) * r ^ (-(2 * α)) := by
      rw [Real.rpow_neg hr0.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hr0 _)]
      exact Real.rpow_le_rpow hr0.le (hRr.le.trans hRR.le) (by positivity)
    calc 1 / Real.log 2 ^ (s / 2)⁻¹ ≤ R₀ ^ (2 * α) * r ^ (-(2 * α)) / Real.log 2 ^ (s / 2)⁻¹ :=
          div_le_div_of_nonneg_right hone hL.le
      _ = Csmall * r ^ (-(2 * α)) := by rw [hCsmall]; ring
      _ ≤ max Csmall Cbig * r ^ (-(2 * α)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hrpow.le
  -- `R ≥ R₀`: the error of (4.27) at `Φ_{z,R}` is at most `1/(4Λ)`
  replace hRR := not_lt.1 hRR
  have hε : CY * R ^ (-μ) ≤ 1 / (4 * Λ) := by
    have h4 : 4 * Λ * CY ≤ R ^ μ := by
      calc 4 * Λ * CY = ((4 * Λ * CY) ^ μ⁻¹) ^ μ := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hμ0.ne', Real.rpow_one]
        _ ≤ R ^ μ := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans (hR₀ ▸ hRR))
            hμ0.le
    rw [Real.rpow_neg hR0.le, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hR0 _) (by positivity)]
    nlinarith
  obtain ⟨S, Y, hY⟩ := hYex P hP
  have hA := hY.homogenized
  have hsym : (homogenizedMatrix P).transpose = homogenizedMatrix P :=
    homogenizedMatrix_transpose hP hΛ0
  have hbd : HomogenizedMatrixBounds (homogenizedMatrix P) Λ := fun ξ =>
    ⟨euclideanSq_le_dot_homogenizedMatrix hP hΛ0 ξ, (homogenizedMatrix_dot_bounds hP hΛ0 ξ).2⟩
  obtain ⟨h45, -⟩ := h414 P hP J hJ hF
  -- the jointly measurable version `H` of `H_r`, with (4.45)
  obtain ⟨H, hHm, hHb, hHae, hHos⟩ := exists_measurable_commutatorSup_version_osBound S
    (ae_gradientsOfA1AreCorrected_of_liouville firstOrderLiouville_printed hd hΛ hP S)
    (hasGaussianCorrectorEnergy_of_lawHypotheses hd hΛ hP S) hΛ.le hsym hbd hr0
    (fun x => (h45 x r hr1).2)
  have hH0 : ∀ a x, 0 ≤ H a x := fun a x => (hHb a x).1
  have hY0 : ∀ a x, 0 ≤ Y a x := fun a x => zero_le_one.trans (hY.one_le a x)
  -- the scales `tₙ = θ^{-(n+1)} T` and the weights `wₙ = θ^{(n+1)/2}`
  obtain ⟨t, htdef⟩ : ∃ t : ℕ → ℝ, t = fun n => θ⁻¹ ^ (n + 1) * T := ⟨_, rfl⟩
  have ht : ∀ n, 0 < t n := fun n => by
    rw [htdef]
    exact mul_pos (pow_pos (inv_pos.2 hθ0) _) (hr0.trans_le hrT)
  have hw0 : ∀ n : ℕ, 0 ≤ q ^ (n + 1) := fun n => pow_nonneg hq0.le _
  -- Step 5: the averages are almost surely finite and the series converges
  obtain ⟨pe, hpe⟩ : ∃ pe : ℝ, pe = s * α / (d + 2 * α) := ⟨_, rfl⟩
  have hpe0 : 0 < pe := hpe ▸ by positivity
  have hpe1 : pe < 1 := by
    rw [hpe, div_lt_one (by positivity)]
    linarith
  have hpes : pe ≤ s / 2 := by
    rw [hpe, div_le_iff₀ (by positivity)]
    nlinarith
  have hGos : ∀ x, OsBound P (fun a => (1 + (Y a x / r) ^ d) * H a x ^ 2) pe
      (2 * 2 ^ pe⁻¹ * ((2 * Real.exp 1 - 1) ^ pe⁻¹ * (C₁ ^ 2 * r ^ (-(2 * α))) +
        C₁ ^ 2 * CY ^ d * r ^ (-(d + 2 * α)))) := fun x => by
    obtain ⟨he, hA2, hB2⟩ := lemma_4_15_eq_4_56 hd0 hs0 hα0 hH0 hHos hY0 hY.osBound hr0 x
    rw [← hpe] at hB2
    have h := osBound_add_le_sum (hA2.mono_exponent hpe0 hpes) hB2
    have e : (fun a => (1 + (Y a x / r) ^ d) * H a x ^ 2) =
        fun a => H a x ^ 2 + (Y a x / r) ^ d * H a x ^ 2 := funext he
    rw [e]
    exact h
  obtain ⟨hint, hsumm, -⟩ := osBound_weighted_setAverage_of_lt_one
    (G := fun x a => (1 + (Y a x / r) ^ d) * H a x ^ 2) hpe1
    (measurable_lemma_4_15_field hHm hY.measurable)
    (fun x a => mul_nonneg (add_nonneg zero_le_one (pow_nonneg (div_nonneg (hY0 a x) hr0.le) d))
      (sq_nonneg _)) hGos z ht hw0 hws hW0 hW
  have hint' : ∀ᵐ a ∂P, ∀ n, IntegrableOn (fun x => (1 + (Y a x / r) ^ d) * H a x ^ 2)
      (ball z (t n)) := by
    filter_upwards [hint] with a ha n
    have h := ha n
    rw [lemma415BallMeasure, integrable_smul_measure] at h
    · exact h
    · rw [Measure.restrict_apply_univ, ENNReal.inv_ne_zero]
      exact volume_ball_ne_top_of_pos z (ht n)
    · rw [Measure.restrict_apply_univ, ENNReal.inv_ne_top]
      exact (volume_ball_pos_of_pos z (ht n)).ne'
  -- `Z = min(1, c ∑ₙ wₙ ⨍_{B_{tₙ}(z)} (1 + (𝒴/r)^d) H_r²) ≤ O_{s/2}(C r^{-2α})`
  have hSm := measurable_lemma_4_15_weightedAverage (r := r) hHm hY.measurable z t
    (fun n => q ^ (n + 1))
  have hS0 : ∀ a, 0 ≤ ∑' n : ℕ, q ^ (n + 1) *
      ⨍ x in ball z (t n), (1 + (Y a x / r) ^ d) * H a x ^ 2 := fun a =>
    tsum_nonneg fun n => mul_nonneg (hw0 n) (by
      rw [setAverage_eq_integral_lemma415BallMeasure]
      exact integral_nonneg fun x =>
        mul_nonneg (add_nonneg zero_le_one (pow_nonneg (div_nonneg (hY0 a x) hr0.le) d))
          (sq_nonneg _))
  have hZ := lemma_4_15_osBound_of_le_min hd0 hs0 hs2 hα0 hHm hH0 hHos hY.measurable hY0
    hY.osBound hr0 z ht hw0 hws hW0 hW (c := c)
    (Z := fun a => min 1 (c * ∑' n : ℕ, q ^ (n + 1) *
      ⨍ x in ball z (t n), (1 + (Y a x / r) ^ d) * H a x ^ 2))
    (measurable_const.min (measurable_const.mul hSm)) (fun a => min_le_left _ _)
    (fun a => min_le_right _ _)
  -- `1{𝒴_{sα}(z) ≥ T} ≤ O_{s/2}(C^{2α} r^{-2α})`, by (4.24)
  have hInd := (hY.osBound z).indicator_le_of (fun a => hY0 a z) (hr0.trans_le hrT)
    (show 0 < 2 * α by positivity)
  have e1 : s * α / (2 * α) = s / 2 := by
    rw [div_eq_div_iff (by positivity) two_ne_zero]
    ring
  rw [e1] at hInd
  have hInd' := hInd.mono_scale (show (CY / T) ^ (2 * α) ≤ CY ^ (2 * α) * r ^ (-(2 * α)) by
    rw [Real.rpow_neg hr0.le, ← div_eq_mul_inv, ← Real.div_rpow hCY.le hr0.le]
    exact Real.rpow_le_rpow (div_nonneg hCY.le (hr0.trans_le hrT).le)
      (div_le_div_of_nonneg_left hCY.le hr0 hrT) (by positivity))
  have hsum := osBound_add_le_sum hInd' hZ
  refine ((hsum.aeOsBound_of_ae_eq (EventuallyEq.refl _ _)).of_le_ae hXm ?_).mono_scale ?_
  · -- Step 1: the case split on `{𝒴_{sα}(z) ≥ T}`
    filter_upwards [ae_j1Structure hd hΛ hP S, ae_j1Mask_heatKernel hd hΛ hP S, hY.prop43 z,
      hY.thm38_i, hHae, hint', hsumm] with a hSa hΨ h43 h38 hHa hIa hsa
    by_cases hYz : T ≤ Y a z
    · rw [indicator_of_mem (show a ∈ {a | T ≤ Y a z} from hYz)]
      have := le_min zero_le_one (mul_nonneg hc0.le (hS0 a))
      linarith [hX1 a]
    · replace hYz := not_le.1 hYz
      rw [indicator_of_notMem (show a ∉ {a | T ≤ Y a z} from not_le.2 hYz), zero_add]
      refine le_min (hX1 a) ?_
      subst hT htdef hq
      exact hchain P S a Y H z R r (CY * R ^ (-μ)) hSa (hΨ z R hR0) (by rw [hA]; exact hbd)
        (by rw [hA]; exact hsym) hε (h43 R (hYz.le.trans hTR)) (by rw [hA]; exact h38)
        (hY.one_le a) hr1 hrR hYz (by rw [hA]; exact hHa) hIa hsa
  · -- the constant
    calc 2 * 2 ^ (s / 2)⁻¹ * (CY ^ (2 * α) * r ^ (-(2 * α)) +
          max 1 c * (lemma415MinConstant d s α W C₁ CY * r ^ (-(2 * α))))
        = Cbig * r ^ (-(2 * α)) := by rw [hCbig]; ring
      _ ≤ max Csmall Cbig * r ^ (-(2 * α)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hrpow.le

/-- **Lemma 4.15**: under `Fluc(s, α)`, for every centre `z`, every `R` and `r ∈ [1, R/√2]`,
`sup_{w ∈ A₁(Φ_{z,R})} inf_ξ ‖∇w ∗ Φ_r − ξ‖²_{L²(Φ_{z,√(R²−r²)})} ≤ O_{s/2}(C r^{-2α})` (4.47; the book prints
`z = 0`). -/
theorem lemma_4_15_of_aemeasurable (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s α CF : ℝ} (hs0 : 0 < s) (hs2 : s < 2)
    (hα0 : 0 < α) (hα : α ≤ (d : ℝ) / 2) (hCF : 0 < CF)
    (hmeas : ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ (z : Vec d) (R r : ℝ), 1 ≤ r → r ≤ R / Real.sqrt 2 →
      AEMeasurable (fun a => smoothingDefect a z R r) P) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ (z : Vec d) (R r : ℝ), 1 ≤ r → r ≤ R / Real.sqrt 2 →
          AEOsBound P (fun a => smoothingDefect a z R r) (s / 2) (C * r ^ (-2 * α)) :=
  lemma_4_15_of_aemeasurable_ext hd hΛ hs0 hs2 hα0 (lt_div_of_le_half_l411 (by omega) hs0 hs2 hα)
      hCF hmeas

/-- **Lemma 4.15** for `α < d/s` (Proposition 4.11 extension). -/
theorem lemma_4_15_ext (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s α CF : ℝ} (hs0 : 0 < s) (hs2 : s < 2)
    (hα0 : 0 < α) (hαs : α < (d : ℝ) / s) (hCF : 0 < CF) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ (z : Vec d) (R r : ℝ), 1 ≤ r → r ≤ R / Real.sqrt 2 →
          AEOsBound P (fun a => smoothingDefect a z R r) (s / 2) (C * r ^ (-2 * α)) := by
  obtain ⟨δ₁, μ₁, C₁, -, -, -, -, hex⟩ := exists_isMinimalScale hd hΛ one_pos
    (by exact_mod_cast (show 1 < d by omega))
  refine lemma_4_15_of_aemeasurable_ext hd hΛ hs0 hs2 hα0 hαs hCF fun P hP z R r hr hrR => ?_
  obtain ⟨S, -⟩ := hex P hP
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  have h2 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrR' : r < R := by
    have h := (le_div_iff₀ (Real.sqrt_pos.2 two_pos)).1 hrR
    nlinarith
  exact aemeasurable_smoothingDefect S
    (ae_gradientsOfA1AreCorrected_of_liouville firstOrderLiouville_printed hd hΛ hP S)
    (hasGaussianCorrectorEnergy_of_lawHypotheses hd hΛ hP S) z hr0 hrR'

/-- **Lemma 4.15**: under `Fluc(s, α)`, for every centre `z`, every `R` and `r ∈ [1, R/√2]`,
`sup_{w ∈ A₁(Φ_{z,R})} inf_ξ ‖∇w ∗ Φ_r − ξ‖²_{L²(Φ_{z,√(R²−r²)})} ≤ O_{s/2}(C r^{-2α})` (4.47; the book prints
`z = 0`). -/
theorem lemma_4_15 (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s α CF : ℝ} (hs0 : 0 < s) (hs2 : s < 2)
    (hα0 : 0 < α) (hα : α ≤ (d : ℝ) / 2) (hCF : 0 < CF) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ (z : Vec d) (R r : ℝ), 1 ≤ r → r ≤ R / Real.sqrt 2 →
          AEOsBound P (fun a => smoothingDefect a z R r) (s / 2) (C * r ^ (-2 * α)) :=
  lemma_4_15_ext hd hΛ hs0 hs2 hα0 (lt_div_of_le_half_l411 (by omega) hs0 hs2 hα) hCF

end QSH

end
