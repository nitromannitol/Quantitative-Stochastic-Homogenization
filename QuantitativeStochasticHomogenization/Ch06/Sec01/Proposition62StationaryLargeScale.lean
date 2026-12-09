import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41LargeScale
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41OscillationSteps

/-!
# The large-scale limit of heat averages of a random potential (proof of (4.5), Step 2)

Armstrong–Kuusi–Mourrat, proof of Theorem 4.1, Step 2, (4.133) and (4.136) and the dyadic
argument after it (book lines 11254-11290), for a jointly measurable random potential `F` with
jointly measurable gradient `G` satisfying the heat calculus almost surely. This is the argument
that Proposition 6.2 applies "in exactly the same way" to the flux correctors for (6.14).

* (4.136): if `|∫ Φ_{z,r} G| ≤ O_s(C r^{-α})` at every centre and every `r ≥ 1`, then
  `|F ∗ Φ_{2R}(x) - F ∗ Φ_R(x)| ≤ O_s(C' R^{1-α})` (`heatDyadic_doubling`), from (4.133), the
  semigroup property and Lemma A.4.
* For `α > 1` the dyadic differences are summable (Lemma A.4 for series); the limit
  `(F)_∞ = lim_n (F ∗ Φ_{2^n})(0)` (`heatDyadicLimit`) exists almost surely, is the limit at every
  centre by (4.133), and `|(F)_∞ - F ∗ Φ_{2^m}(x)| ≤ O_s(C'' 2^{m(1-α)})`
  (`heatDyadic_largeScaleLimit`).

The proofs are those of `heatAverage_doubling_of_grad_decay`, `Corrector.dyadic_tail` and
`theorem_4_1_largeScaleLimit`, written for a general random potential.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `(F)_∞(a) := lim_n (F(a) ∗ Φ_{2^n})(0)`, as `limUnder`. -/
def heatDyadicLimit (F : Ω → Vec d → ℝ) (a : Ω) : ℝ :=
  limUnder atTop fun n : ℕ => ∫ y, heatKernel 0 ((2 : ℝ) ^ n) y * F a y

theorem measurable_heatDyadicLimit {F : Ω → Vec d → ℝ}
    (hF : Measurable fun p : Ω × Vec d => F p.1 p.2) : Measurable (heatDyadicLimit F) :=
  (StronglyMeasurable.limUnder (l := atTop)
    (f := fun (n : ℕ) (a : Ω) => ∫ y, heatKernel 0 ((2 : ℝ) ^ n) y * F a y)
    fun _ => (measurable_integral_heatKernel_mul (F := F) hF measurable_const
      measurable_const).stronglyMeasurable).measurable

private theorem summable_const_mul_two_pow_rpow {κ : ℝ} (hκ : κ < 0) (c : ℝ) :
    Summable fun n : ℕ => c * ((2 : ℝ) ^ n) ^ κ := by
  simp only [two_pow_rpow]
  exact (summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hκ)).mul_left c

/-- **(4.136)** for a random potential: from `|∫ Φ_{z,r} G| ≤ O_s(C r^{-α})` at every centre and
`r ≥ 1`, with `s ≥ 1`, the semigroup step (4.133) and Lemma A.4 over `Φ_{x,√3R}` give
`|F ∗ Φ_{2R}(x) - F ∗ Φ_R(x)| ≤ O_s((4·2^{d/2} + 1) C R^{1-α})`. -/
theorem heatDyadic_doubling [IsProbabilityMeasure P] {F : Ω → Vec d → ℝ}
    {G : Ω → Vec d → Vec d} (hF : Measurable fun p : Ω × Vec d => F p.1 p.2)
    (hG : Measurable fun p : Ω × Vec d => G p.1 p.2)
    (hH : ∀ᵐ a ∂P, HeatCalculusData (F a) (G a)) {s C α : ℝ} (hs : 1 ≤ s)
    (hdec : ∀ (z : Vec d) (r : ℝ), 1 ≤ r →
      OsBound P (fun a => euclideanNorm (∫ y, heatKernel z r y • G a y)) s (C * r ^ (-α)))
    (x : Vec d) {R : ℝ} (hR : 1 ≤ R) :
    AEOsBound P (fun a => |(∫ y, heatKernel x (2 * R) y * F a y) -
      ∫ y, heatKernel x R y * F a y|) s ((4 * (2 : ℝ) ^ ((d : ℝ) / 2) + 1) * C * R ^ (1 - α)) := by
  have hR0 : 0 < R := by linarith
  set M : ℝ := 4 * (2 : ℝ) ^ ((d : ℝ) / 2) + 1 with hM
  set c : ℝ := C * R ^ (-α) with hcdef
  have hc : 0 < c := (hdec 0 R hR).scale_pos
  have hGz : ∀ z, OsBound P (fun a => euclideanNorm (∫ y, heatKernel z R y • G a y)) s c :=
    fun z => hdec z R hR
  set ρ : ℝ := Real.sqrt 3 * R with hρdef
  have hρ : 0 < ρ := by positivity
  have hρR : ρ ≤ 2 * R := by
    have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have h0 := Real.sqrt_nonneg 3
    have : Real.sqrt 3 ≤ 2 := by nlinarith
    rw [hρdef]
    nlinarith
  set seg : Vec d → Ω → ℝ := fun w a => ∫ t in (0 : ℝ)..1,
    euclideanNorm (∫ z, heatKernel (t • w + (1 - t) • x) R z • G a z) with hseg
  have hseg0 : ∀ w a, 0 ≤ seg w a := fun w a =>
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => euclideanNorm_nonneg _
  -- Lemma A.4 over the Gaussian `Φ_{x,√3R}`.
  set X : Vec d → Ω → ℝ := fun w a =>
    heatKernel x ρ w * (euclideanNorm (w - x) + 1) * seg w a with hXdef
  set θ : Vec d → ℝ := fun w => heatKernel x ρ w * (euclideanNorm (w - x) + 1) * c with hθdef
  have hwm : Measurable fun w : Vec d => heatKernel x ρ w * (euclideanNorm (w - x) + 1) :=
    (measurable_heatKernel x ρ).mul
      ((measurable_euclideanNorm.comp (measurable_id.sub measurable_const)).add measurable_const)
  have hXm : Measurable (Function.uncurry X) :=
    measurable_weighted_segmentIntegral_family hG R x hwm
  have hw0 : ∀ w, 0 < heatKernel x ρ w * (euclideanNorm (w - x) + 1) := fun w =>
    mul_pos (heatKernel_pos x hρ w) (by linarith [euclideanNorm_nonneg (w - x)])
  have hX0 : ∀ w a, 0 ≤ X w a := fun w a => mul_nonneg (hw0 w).le (hseg0 w a)
  obtain ⟨hmom, hmomle⟩ := integrable_heatKernel_mul_euclideanNorm_sub (d := d) x hρ
  have hKi := integrable_heatKernel x hρ
  have hθeq : θ = fun w => heatKernel x ρ w * euclideanNorm (w - x) * c + heatKernel x ρ w * c :=
    funext fun w => by simp only [hθdef]; ring
  have hθi : Integrable θ := by
    rw [hθeq]
    exact (hmom.mul_const c).add (hKi.mul_const c)
  have hθint : ∫ w, θ w = (∫ w, heatKernel x ρ w * euclideanNorm (w - x)) * c + c := by
    rw [hθeq, integral_add (hmom.mul_const c) (hKi.mul_const c), integral_mul_const,
      integral_mul_const, integral_heatKernel x hρ, one_mul]
  have hmom0 : 0 ≤ ∫ w, heatKernel x ρ w * euclideanNorm (w - x) :=
    integral_nonneg fun w => mul_nonneg (heatKernel_nonneg _ _ _) (euclideanNorm_nonneg _)
  have hθpos : 0 < ∫ w, θ w := by
    rw [hθint]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hmom0 hc.le) hc
  have hXos : ∀ w, OsBound P (X w) s (θ w) := fun w =>
    (osBound_segmentIntegral_family hG hs hGz x w).const_mul (hw0 w)
  obtain ⟨hint, hO⟩ := osBound_integral hs hXm hX0 (hwm.mul_const c) hθi hθpos hXos
  -- The scale.
  have hθle : ∫ w, θ w ≤ M * C * R ^ (1 - α) := by
    rw [hθint]
    have hpow : R ^ (1 - α) = R * R ^ (-α) := by
      rw [show 1 - α = 1 + -α by ring, Real.rpow_add hR0, Real.rpow_one]
    have hm2 : ∫ w, heatKernel x ρ w * euclideanNorm (w - x) ≤
        4 * (2 : ℝ) ^ ((d : ℝ) / 2) * R := by
      have h2d : (0 : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hρR h2d]
    rw [hpow]
    have hc' : M * C * (R * R ^ (-α)) = M * R * c := by
      rw [hcdef]
      ring
    rw [hc', hM]
    nlinarith [mul_le_mul_of_nonneg_right hm2 hc.le, mul_le_mul_of_nonneg_right hR hc.le]
  have hO' := hO.mono_scale hθle
  have hav : ∀ r : ℝ, Measurable fun a => ∫ y, heatKernel x r y * F a y := fun r =>
    measurable_integral_heatKernel_mul (F := F) hF measurable_const measurable_const
  have hmeas : AEMeasurable (fun a => |(∫ y, heatKernel x (2 * R) y * F a y) -
      ∫ y, heatKernel x R y * F a y|) P :=
    (continuous_abs.measurable.comp ((hav (2 * R)).sub (hav R))).aemeasurable
  refine (hO'.aeOsBound_of_ae_eq (EventuallyEq.refl _ _)).of_le_ae hmeas ?_
  filter_upwards [hH, hint] with a H hia
  have hsm : Measurable fun w => seg w a := measurable_segmentIntegral_family_left hG R x a
  have hi : Integrable (fun w => heatKernel x ρ w * (euclideanNorm (w - x) * seg w a)) := by
    refine hia.mono' (((measurable_heatKernel x ρ).mul
      ((measurable_euclideanNorm.comp (measurable_id.sub measurable_const)).mul
        hsm)).aestronglyMeasurable) (Eventually.of_forall fun w => ?_)
    have hk := heatKernel_nonneg x ρ w
    have hn := euclideanNorm_nonneg (w - x)
    have hg := hseg0 w a
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk (mul_nonneg hn hg))]
    simp only [hXdef]
    nlinarith [mul_nonneg hk hg]
  refine (H.abs_heatAverage_two_mul_sub_le hR0 x hi).trans
    (integral_mono_of_nonneg (Eventually.of_forall fun w => ?_) hia
      (Eventually.of_forall fun w => ?_))
  · exact mul_nonneg (heatKernel_nonneg _ _ _)
      (mul_nonneg (euclideanNorm_nonneg _) (hseg0 w a))
  · have hk := heatKernel_nonneg x ρ w
    have hn := euclideanNorm_nonneg (w - x)
    have hg := hseg0 w a
    show heatKernel x ρ w * (euclideanNorm (w - x) * seg w a) ≤
      heatKernel x ρ w * (euclideanNorm (w - x) + 1) * seg w a
    nlinarith [mul_nonneg hk hg]

/-- **The dyadic tails** (Lemma A.4 for series): if
`|F ∗ Φ_{2R}(z) - F ∗ Φ_R(z)| ≤ O_s(C R^κ)` for `R ≥ 1` with `κ < 0`, then almost surely the
dyadic differences are summable, and each tail `∑_{k ≥ m}` is at most a random variable
`T ≤ O_s(C_s C 2^{mκ} (1 - 2^κ)⁻¹)`. -/
theorem heatDyadic_tail [IsProbabilityMeasure P] {F : Ω → Vec d → ℝ} {z : Vec d}
    {s C κ : ℝ} (hκ : κ < 0)
    (hB : ∀ R : ℝ, 1 ≤ R → AEOsBound P (fun a => |(∫ y, heatKernel z (2 * R) y * F a y) -
      ∫ y, heatKernel z R y * F a y|) s (C * R ^ κ)) :
    (∀ᵐ a ∂P, Summable fun n : ℕ => |(∫ y, heatKernel z ((2 : ℝ) ^ (n + 1)) y * F a y) -
      ∫ y, heatKernel z ((2 : ℝ) ^ n) y * F a y|) ∧
    ∀ m : ℕ, ∃ T : Ω → ℝ,
      OsBound P T s (averageConstant s * (C * ((2 : ℝ) ^ m) ^ κ * (1 - (2 : ℝ) ^ κ)⁻¹)) ∧
      ∀ᵐ a ∂P, ∑' k : ℕ, |(∫ y, heatKernel z ((2 : ℝ) ^ (m + k + 1)) y * F a y) -
        ∫ y, heatKernel z ((2 : ℝ) ^ (m + k)) y * F a y| ≤ T a := by
  set D : ℕ → Ω → ℝ := fun n a =>
    |(∫ y, heatKernel z ((2 : ℝ) ^ (n + 1)) y * F a y) -
      ∫ y, heatKernel z ((2 : ℝ) ^ n) y * F a y|
  have hD : ∀ n, AEOsBound P (D n) s (C * ((2 : ℝ) ^ n) ^ κ) := by
    intro n
    have h := hB ((2 : ℝ) ^ n) (one_le_pow₀ one_le_two)
    simp only [← pow_succ'] at h
    exact h
  choose Y hYeq hY using fun n => (hD n).exists_osBound
  have hY' : ∀ n, OsBound P (fun a => max (Y n a) 0) s (C * ((2 : ℝ) ^ n) ^ κ) := fun n =>
    (hY n).of_le_ae ((hY n).1.max measurable_const) ((hYeq n).mono fun a ha => by
      rw [← ha, max_eq_left (abs_nonneg _)])
  have hall : ∀ᵐ a ∂P, ∀ n, D n a = max (Y n a) 0 := ae_all_iff.2 fun n =>
    (hYeq n).mono fun a ha => by rw [← ha, max_eq_left (abs_nonneg _)]
  have hq0 : 0 < (2 : ℝ) ^ κ := by positivity
  have hq1 : (2 : ℝ) ^ κ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hκ
  have htail : ∀ m : ℕ, (∀ᵐ a ∂P, Summable fun k => max (Y (m + k) a) 0) ∧
      OsBound P (fun a => ∑' k, max (Y (m + k) a) 0) s
        (averageConstant s * (C * ((2 : ℝ) ^ m) ^ κ * (1 - (2 : ℝ) ^ κ)⁻¹)) := by
    intro m
    have hθ : ∀ k : ℕ, C * ((2 : ℝ) ^ (m + k)) ^ κ =
        C * ((2 : ℝ) ^ m) ^ κ * ((2 : ℝ) ^ κ) ^ k := by
      intro k
      rw [two_pow_rpow, two_pow_rpow, pow_add]
      ring
    obtain ⟨h1, h2⟩ := osBound_tsum_nat (X := fun k a => max (Y (m + k) a) 0)
      (θ := fun k => C * ((2 : ℝ) ^ (m + k)) ^ κ) (fun _ _ => le_max_right _ _)
      (by simpa only [hθ] using ((summable_geometric_of_lt_one hq0.le hq1).mul_left
        (C * ((2 : ℝ) ^ m) ^ κ))) (fun k => hY' (m + k))
    refine ⟨h1, ?_⟩
    have hsum : ∑' k : ℕ, C * ((2 : ℝ) ^ (m + k)) ^ κ =
        C * ((2 : ℝ) ^ m) ^ κ * (1 - (2 : ℝ) ^ κ)⁻¹ := by
      simp only [hθ]
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1]
    rw [hsum] at h2
    exact h2
  refine ⟨?_, fun m => ⟨_, (htail m).2, ?_⟩⟩
  · filter_upwards [hall, (htail 0).1] with a ha hs0
    simp only [zero_add] at hs0
    refine hs0.congr fun n => ?_
    exact (ha n).symm
  · filter_upwards [hall] with a ha
    refine le_of_eq (tsum_congr fun k => ?_)
    exact ha (m + k)

/-- **The large-scale limit** (proof of (4.5), Step 2, for a random potential): if
`|∫ Φ_{z,r} G| ≤ O_s(C r^{-α})` at every centre and every `r ≥ 1`, with `s ≥ 1` and `α > 1`,
then at every centre `x`, almost surely `(F ∗ Φ_{2^n})(x) → (F)_∞`, and
`|(F)_∞ - (F ∗ Φ_{2^m})(x)| ≤ O_s(C' 2^{m(1-α)})` for every `m`, with
`C' = C_s (4·2^{d/2} + 1) C (1 - 2^{1-α})⁻¹`. -/
theorem heatDyadic_largeScaleLimit [IsProbabilityMeasure P] {F : Ω → Vec d → ℝ}
    {G : Ω → Vec d → Vec d} (hF : Measurable fun p : Ω × Vec d => F p.1 p.2)
    (hG : Measurable fun p : Ω × Vec d => G p.1 p.2)
    (hH : ∀ᵐ a ∂P, HeatCalculusData (F a) (G a)) {s C α : ℝ} (hs : 1 ≤ s) (hα : 1 < α)
    (hdec : ∀ (z : Vec d) (r : ℝ), 1 ≤ r →
      OsBound P (fun a => euclideanNorm (∫ y, heatKernel z r y • G a y)) s (C * r ^ (-α)))
    (x : Vec d) :
    (∀ᵐ a ∂P, Tendsto (fun n : ℕ => ∫ y, heatKernel x ((2 : ℝ) ^ n) y * F a y) atTop
      (𝓝 (heatDyadicLimit F a))) ∧
    ∀ m : ℕ, AEOsBound P (fun a => |heatDyadicLimit F a -
      ∫ y, heatKernel x ((2 : ℝ) ^ m) y * F a y|) s
      (averageConstant s * ((4 * (2 : ℝ) ^ ((d : ℝ) / 2) + 1) * C * ((2 : ℝ) ^ m) ^ (1 - α) *
        (1 - (2 : ℝ) ^ (1 - α))⁻¹)) := by
  have hκ : 1 - α < 0 := by linarith
  have hκ' : -α < 0 := by linarith
  have h2n : ∀ n : ℕ, (0 : ℝ) < (2 : ℝ) ^ n := fun n => by positivity
  have hB : ∀ z : Vec d, ∀ R : ℝ, 1 ≤ R → AEOsBound P (fun a =>
      |(∫ y, heatKernel z (2 * R) y * F a y) - ∫ y, heatKernel z R y * F a y|) s
      ((4 * (2 : ℝ) ^ ((d : ℝ) / 2) + 1) * C * R ^ (1 - α)) := fun z R hR =>
    heatDyadic_doubling hF hG hH hs hdec z hR
  obtain ⟨hsumx, htailx⟩ := heatDyadic_tail hκ (hB x)
  obtain ⟨hsum0, -⟩ := heatDyadic_tail hκ (hB 0)
  -- The centres `x` and `0`: `|x| Zₙ` with `Zₙ` summable.
  set seg : ℕ → Ω → ℝ := fun n a => ∫ t in (0 : ℝ)..1,
    euclideanNorm (∫ z, heatKernel (t • x + (1 - t) • (0 : Vec d)) ((2 : ℝ) ^ n) z • G a z)
    with hseg
  have hZ : ∀ n : ℕ, OsBound P (seg n) s (C * ((2 : ℝ) ^ n) ^ (-α)) := fun n =>
    osBound_segmentIntegral_family hG hs (fun z => hdec z _ (one_le_pow₀ one_le_two)) 0 x
  obtain ⟨hZsum, -⟩ := osBound_tsum_nat (X := seg)
    (θ := fun n => C * ((2 : ℝ) ^ n) ^ (-α))
    (fun n a => intervalIntegral.integral_nonneg zero_le_one fun _ _ => euclideanNorm_nonneg _)
    (summable_const_mul_two_pow_rpow hκ' C) hZ
  -- The limit at the centre `0`.
  have hlim0 : ∀ᵐ a ∂P, Tendsto (fun n : ℕ => ∫ y, heatKernel 0 ((2 : ℝ) ^ n) y *
      F a y) atTop (𝓝 (heatDyadicLimit F a)) := by
    filter_upwards [hsum0] with a ha
    obtain ⟨ℓ, hℓ⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable
      (f := fun n : ℕ => ∫ y, heatKernel 0 ((2 : ℝ) ^ n) y * F a y) _
      (fun n => ((Real.dist_eq _ _).trans (abs_sub_comm _ _)).le) ha)
    rwa [heatDyadicLimit, hℓ.limUnder_eq]
  have hlimx : ∀ᵐ a ∂P, Tendsto (fun n : ℕ => ∫ y, heatKernel x ((2 : ℝ) ^ n) y *
      F a y) atTop (𝓝 (heatDyadicLimit F a)) := by
    filter_upwards [hlim0, hZsum, hH] with a h0 hz H
    have hsq : Tendsto (fun n : ℕ => (∫ y, heatKernel x ((2 : ℝ) ^ n) y * F a y) -
        ∫ y, heatKernel 0 ((2 : ℝ) ^ n) y * F a y) atTop (𝓝 0) := by
      have hlim : Tendsto (fun n : ℕ => euclideanNorm (x - 0) * seg n a) atTop (𝓝 0) := by
        have h := hz.tendsto_atTop_zero.const_mul (euclideanNorm (x - 0))
        rwa [mul_zero] at h
      refine squeeze_zero_norm (fun n => ?_) hlim
      rw [Real.norm_eq_abs]
      exact H.abs_heatAverage_sub_le (h2n n) 0 x
    have h2 := h0.add hsq
    rw [add_zero] at h2
    exact h2.congr fun n => by ring
  refine ⟨hlimx, fun m => ?_⟩
  obtain ⟨T, hT, hTle⟩ := htailx m
  have hav : ∀ r : ℝ, Measurable fun a => ∫ y, heatKernel x r y * F a y := fun r =>
    measurable_integral_heatKernel_mul (F := F) hF measurable_const measurable_const
  have hmeas : AEMeasurable (fun a => |heatDyadicLimit F a -
      ∫ y, heatKernel x ((2 : ℝ) ^ m) y * F a y|) P :=
    (continuous_abs.measurable.comp ((measurable_heatDyadicLimit hF).sub
      (hav _))).aemeasurable
  refine ((hT.aeOsBound_of_ae_eq (EventuallyEq.refl _ _)).of_le_ae hmeas ?_).mono_scale
    (le_of_eq (by ring))
  filter_upwards [hsumx, hlimx, hTle] with a hs' hl hle
  rw [abs_sub_comm, ← Real.dist_eq]
  exact (dist_le_tsum_of_dist_le_of_tendsto
    (f := fun n : ℕ => ∫ y, heatKernel x ((2 : ℝ) ^ n) y * F a y) _
    (fun n => ((Real.dist_eq _ _).trans (abs_sub_comm _ _)).le) hs' hl m).trans hle

end QSH
