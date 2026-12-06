import QuantitativeStochasticHomogenization.Ch04.Sec03.TrialGapCore
import QuantitativeStochasticHomogenization.AppB.TheoremB9
import QuantitativeStochasticHomogenization.Ch04.Sec04.HarmonicPairSpace

/-!
# Lemma 4.15, Steps 4 and 5: the bound (4.56) and the averages over balls and scales

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.3, the proof of Lemma 4.15, Steps 4 and 5. The random fields are abstract here: a
jointly measurable field `H` (the commutator `H_r`) with `0 ≤ H` and `H(x) ≤ O_s(C₁ r^{-α})` for
every `x` (the conclusion (4.45) of Lemma 4.14), and a jointly measurable field `Y ≥ 0` (the
minimal scales `𝒴_{sα}`) with `Y(x) ≤ O_{sα}(C₂)` for every `x`.

* `lemma_4_15_sq_bound`: `H(x)² ≤ O_{s/2}(C₁² r^{-2α})` (Lemma A.3(i)).
* `lemma_4_15_eq_4_57`: (4.57), `(Y(x)/r)^d ≤ O_{sα/d}(C₂^d r^{-d})`.
* `lemma_4_15_eq_4_56`: (4.56), `(1 + (Y(x)/r)^d) H(x)² = H(x)² + (Y(x)/r)^d H(x)²` with
  `H(x)² ≤ O_{s/2}(C₁² r^{-2α})` and `(Y(x)/r)^d H(x)² ≤ O_{sα/(d+2α)}(C₁² C₂^d r^{-(d+2α)})`
  (Lemma A.3(ii) with `s₁ = sα/d`, `s₂ = s/2`).
* `lemma_4_15_weightedAverage_decomposition`: Step 5, Lemma A.4 applied twice (to the normalized
  Lebesgue measure of each ball `B_{tₙ}(z)` and to the counting measure on the scales `n`): for
  nonnegative weights `wₙ` with `∑ wₙ ≤ W`, the random variable
  `∑ₙ wₙ ⨍_{B_{tₙ}(z)} (1 + (Y(x)/r)^d) H(x)² dx` is almost surely the sum of an
  `O_{s/2}(C W r^{-2α})` and an `O_{sα/(d+2α)}(C W r^{-(d+2α)})` random variable.
* `lemma_4_15_min_osBound`: for every measurable `X ≤ 1`, `min(X, ∑ₙ …) ≤ O_{s/2}(C r^{-2α})`, by
  `min(1, A + B) ≤ A + min(1, B)` and Lemma A.3(i) (`O_{sα/(d+2α)}(θ) ∧ 1 ≤ O_{s/2}(θ^{2α/(d+2α)})`).
* `lemma_4_15_osBound_of_le_min`: the form used in the assembly: a measurable `Z` with `Z ≤ 1` and
  `Z ≤ c ∑ₙ …` satisfies `Z ≤ O_{s/2}(C r^{-2α})`.

The constant of Lemma A.4 for exponents `u < 1` is `lemma415AverageConstant u`.
-/

open MeasureTheory

noncomputable section

namespace QSH

/-- The constant `(1 + (1 - u)/(u log 2))^{1/u}` of Lemma A.4 for an exponent `u ∈ (0, 1)`
(`osBound_integral_of_lt_one`). -/
def lemma415AverageConstant (u : ℝ) : ℝ := (1 + (1 - u) / (u * Real.log 2)) ^ u⁻¹

/-- The normalized Lebesgue measure of `B_t(z)`; integrals against it are the averages
`⨍_{B_t(z)}`. -/
def lemma415BallMeasure {d : ℕ} (z : Vec d) (t : ℝ) : Measure (Vec d) :=
  ((volume.restrict (ball z t)) Set.univ)⁻¹ • volume.restrict (ball z t)

section Generic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}

theorem setAverage_eq_integral_lemma415BallMeasure (z : Vec d) (t : ℝ) (f : Vec d → ℝ) :
    ⨍ x in ball z t, f x = ∫ x, f x ∂lemma415BallMeasure z t := rfl

instance (z : Vec d) (t : ℝ) : SFinite (lemma415BallMeasure z t) := by
  unfold lemma415BallMeasure
  infer_instance

theorem isProbabilityMeasure_lemma415BallMeasure (z : Vec d) {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (lemma415BallMeasure z t) := by
  constructor
  rw [lemma415BallMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel (volume_ball_pos_of_pos z ht).ne' (volume_ball_ne_top_of_pos z ht)

/-- Integrals of a jointly measurable family against an s-finite measure are measurable. -/
theorem measurable_integral_of_measurable_uncurry {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [SFinite μ] {G : E → Ω → ℝ} (hG : Measurable (Function.uncurry G)) :
    Measurable fun a => ∫ x, G x a ∂μ :=
  ((hG.comp measurable_swap).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

/-- Integrals against the counting measure on `ℕ` are sums (both sides vanish when the sequence
is not summable). -/
theorem integral_count_nat_eq_tsum (f : ℕ → ℝ) : ∫ n, f n ∂Measure.count = ∑' n, f n := by
  by_cases hf : Integrable f Measure.count
  · rw [integral_countable hf]
    congr 1 with n
    simp [measureReal_def]
  · rw [integral_undef hf, tsum_eq_zero_of_not_summable]
    intro hs
    exact hf (integrable_count_iff.2 (by simpa only [Real.norm_eq_abs] using hs.abs))

/-- **Lemma A.4 on a ball**, `u < 1`: for a jointly measurable nonnegative family with
`G(x) ≤ O_u(θ)` for every `x`, almost surely `G` is integrable on `B_t(z)` and
`⨍_{B_t(z)} G ≤ O_u(C_u θ)`. -/
theorem osBound_setAverage_of_lt_one [IsProbabilityMeasure P] {G : Vec d → Ω → ℝ} {u θ : ℝ}
    (hu1 : u < 1) (hGm : Measurable (Function.uncurry G)) (hG0 : ∀ x a, 0 ≤ G x a)
    (hG : ∀ x, OsBound P (G x) u θ) (z : Vec d) {t : ℝ} (ht : 0 < t) :
    (∀ᵐ a ∂P, Integrable (fun x => G x a) (lemma415BallMeasure z t)) ∧
      OsBound P (fun a => ⨍ x in ball z t, G x a) u (lemma415AverageConstant u * θ) := by
  have := isProbabilityMeasure_lemma415BallMeasure z ht
  have hθ : 0 < θ := (hG 0).scale_pos
  have h := osBound_integral_of_lt_one (μ := lemma415BallMeasure z t) (θ := fun _ => θ) hu1 hGm
    hG0 measurable_const (integrable_const θ) (by simpa using hθ) hG
  simp only [integral_const, probReal_univ, one_smul] at h
  exact h

/-- **Step 5, one field**: Lemma A.4 on each ball `B_{tₙ}(z)` and then on the scales with the
weights `wₙ ≥ 0`, `∑ wₙ ≤ W`. -/
theorem osBound_weighted_setAverage_of_lt_one [IsProbabilityMeasure P] {G : Vec d → Ω → ℝ}
    {u θ : ℝ} (hu1 : u < 1) (hGm : Measurable (Function.uncurry G)) (hG0 : ∀ x a, 0 ≤ G x a)
    (hG : ∀ x, OsBound P (G x) u θ) (z : Vec d) {t : ℕ → ℝ} (ht : ∀ n, 0 < t n) {w : ℕ → ℝ}
    (hw0 : ∀ n, 0 ≤ w n) (hws : Summable w) {W : ℝ} (hW0 : 0 < W) (hW : ∑' n, w n ≤ W) :
    (∀ᵐ a ∂P, ∀ n, Integrable (fun x => G x a) (lemma415BallMeasure z (t n))) ∧
      (∀ᵐ a ∂P, Summable fun n => w n * ⨍ x in ball z (t n), G x a) ∧
      OsBound P (fun a => ∑' n, w n * ⨍ x in ball z (t n), G x a) u
        (lemma415AverageConstant u ^ 2 * (2 * W) * θ) := by
  have hθ : 0 < θ := (hG 0).scale_pos
  have hball := fun n => osBound_setAverage_of_lt_one hu1 hGm hG0 hG z (ht n)
  set c : ℝ := lemma415AverageConstant u with hc
  have hcθ : 0 < c * θ := (hball 0).2.scale_pos
  have hc0 : 0 < c := pos_of_mul_pos_left hcθ hθ.le
  set V : ℕ → Ω → ℝ := fun n a => ⨍ x in ball z (t n), G x a with hV
  have hV0 : ∀ n a, 0 ≤ V n a := fun n a => by
    simp only [hV, setAverage_eq_integral_lemma415BallMeasure]
    exact integral_nonneg fun x => hG0 x a
  have hVm : ∀ n, Measurable (V n) := fun n => (hball n).2.1
  -- the positive weights `wₙ + δₙ` with `∑ δₙ = W`
  set δ : ℕ → ℝ := fun n => W / 2 * (1 / 2) ^ n with hδ
  have hδ0 : ∀ n, 0 < δ n := fun n => by positivity
  have hδs : Summable δ := summable_geometric_two.mul_left _
  have hδsum : ∑' n, δ n = W := by
    rw [hδ, tsum_mul_left, tsum_geometric_two]
    ring
  set Θ : ℕ → ℝ := fun n => (w n + δ n) * (c * θ) with hΘ
  have hΘs : Summable Θ := (hws.add hδs).mul_right _
  have hΘ0 : ∀ n, 0 < Θ n := fun n => mul_pos (by linarith [hw0 n, hδ0 n]) hcθ
  have hΘsum : ∑' n, Θ n = (∑' n, w n + W) * (c * θ) := by
    rw [hΘ, tsum_mul_right, hws.tsum_add hδs, hδsum]
  set X : ℕ → Ω → ℝ := fun n a => w n * V n a with hX
  have hXm : Measurable (Function.uncurry X) :=
    measurable_from_prod_countable_right fun n => (hVm n).const_mul (w n)
  have hX0 : ∀ n a, 0 ≤ X n a := fun n a => mul_nonneg (hw0 n) (hV0 n a)
  have hXos : ∀ n, OsBound P (X n) u (Θ n) := fun n => by
    have h1 := (hball n).2.const_mul (show 0 < w n + δ n by linarith [hw0 n, hδ0 n])
    refine h1.of_le ((hVm n).const_mul (w n)) fun a => ?_
    have := hV0 n a
    show w n * V n a ≤ (w n + δ n) * V n a
    nlinarith [hδ0 n]
  have hΘi : Integrable Θ Measure.count :=
    integrable_count_iff.2 (by simpa only [Real.norm_eq_abs, abs_of_pos (hΘ0 _)] using hΘs)
  have hΘpos : 0 < ∫ n, Θ n ∂Measure.count := by
    rw [integral_count_nat_eq_tsum]
    exact hΘs.tsum_pos (fun n => (hΘ0 n).le) 0 (hΘ0 0)
  obtain ⟨hsum, hos⟩ := osBound_integral_of_lt_one (μ := Measure.count) hu1 hXm hX0
    (measurable_of_countable _) hΘi hΘpos hXos
  refine ⟨ae_all_iff.2 fun n => (hball n).1, ?_, ?_⟩
  · filter_upwards [hsum] with a ha
    have := integrable_count_iff.1 ha
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hX0 _ a)] using this
  · simp only [integral_count_nat_eq_tsum] at hos
    refine hos.mono_scale ?_
    rw [hΘsum]
    have h2 : ∑' n, w n + W ≤ 2 * W := by linarith
    have : c * ((∑' n, w n + W) * (c * θ)) ≤ c * ((2 * W) * (c * θ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hcθ.le) hc0.le
    calc c * ((∑' n, w n + W) * (c * θ)) ≤ c * ((2 * W) * (c * θ)) := this
      _ = c ^ 2 * (2 * W) * θ := by ring

end Generic

section Steps

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
variable {H Y : Ω → Vec d → ℝ} {s α r C₁ C₂ : ℝ}

/-- **Lemma 4.15, Step 4**, `H_r(x)² = O_{s/2}(C r^{-2α})` (Lemma A.3(i) from (4.45)). -/
theorem lemma_4_15_sq_bound (hH0 : ∀ a x, 0 ≤ H a x)
    (hHos : ∀ x, OsBound P (fun a => H a x) s (C₁ * r ^ (-α))) (hr : 0 < r) (x : Vec d) :
    OsBound P (fun a => H a x ^ 2) (s / 2) (C₁ ^ 2 * r ^ (-(2 * α))) := by
  have h := (hHos x).sq fun a => hH0 a x
  have e : (C₁ * r ^ (-α)) ^ 2 = C₁ ^ 2 * r ^ (-(2 * α)) := by
    rw [mul_pow, ← Real.rpow_natCast (r ^ (-α)) 2, ← Real.rpow_mul hr.le]
    congr 2
    push_cast
    ring
  rwa [e] at h

/-- **(4.57)**: `(𝒴_{sα}(x)/r)^d = O_{sα/d}(C r^{-d})`. -/
theorem lemma_4_15_eq_4_57 (hd : 0 < d) (hY0 : ∀ a x, 0 ≤ Y a x)
    (hYos : ∀ x, OsBound P (fun a => Y a x) (s * α) C₂) (hr : 0 < r) (x : Vec d) :
    OsBound P (fun a => (Y a x / r) ^ d) (s * α / d) (C₂ ^ d * r ^ (-(d : ℝ))) := by
  have h := (hYos x).div_pow (fun a => hY0 a x) hr hd
  have e : (C₂ / r) ^ d = C₂ ^ d * r ^ (-(d : ℝ)) := by
    rw [div_pow, Real.rpow_neg hr.le, Real.rpow_natCast, div_eq_mul_inv]
  rwa [e] at h

/-- **(4.56)**, Lemma 4.15, Step 4: `(1 + (𝒴_{sα}(x)/r)^d) H_r(x)²` is the sum of
`H_r(x)² ≤ O_{s/2}(C₁² r^{-2α})` and
`(𝒴_{sα}(x)/r)^d H_r(x)² ≤ O_{sα/(d+2α)}(C₁² C₂^d r^{-(d+2α)})` (Lemma A.3(ii) with
`s₁ = sα/d`, `s₂ = s/2`). -/
theorem lemma_4_15_eq_4_56 (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) (hH0 : ∀ a x, 0 ≤ H a x)
    (hHos : ∀ x, OsBound P (fun a => H a x) s (C₁ * r ^ (-α))) (hY0 : ∀ a x, 0 ≤ Y a x)
    (hYos : ∀ x, OsBound P (fun a => Y a x) (s * α) C₂) (hr : 0 < r) (x : Vec d) :
    (∀ a, (1 + (Y a x / r) ^ d) * H a x ^ 2 = H a x ^ 2 + (Y a x / r) ^ d * H a x ^ 2) ∧
      OsBound P (fun a => H a x ^ 2) (s / 2) (C₁ ^ 2 * r ^ (-(2 * α))) ∧
      OsBound P (fun a => (Y a x / r) ^ d * H a x ^ 2) (s * α / (d + 2 * α))
        (C₁ ^ 2 * C₂ ^ d * r ^ (-(d + 2 * α))) := by
  have hsq := lemma_4_15_sq_bound hH0 hHos hr x
  have h57 := lemma_4_15_eq_4_57 hd hY0 hYos hr x
  have h := h57.mul hsq (fun a => pow_nonneg (div_nonneg (hY0 a x) hr.le) d)
    (fun a => sq_nonneg (H a x))
  have hdr : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have e1 : s * α / d * (s / 2) / (s * α / d + s / 2) = s * α / (d + 2 * α) := by
    field_simp
    ring
  have e2 : C₂ ^ d * r ^ (-(d : ℝ)) * (C₁ ^ 2 * r ^ (-(2 * α))) =
      C₁ ^ 2 * C₂ ^ d * r ^ (-(d + 2 * α)) := by
    rw [neg_add, Real.rpow_add hr]
    ring
  rw [e1, e2] at h
  exact ⟨fun a => by ring, hsq, h⟩

/-- The field of (4.56) is jointly measurable. -/
theorem measurable_lemma_4_15_field (hHm : Measurable (Function.uncurry H))
    (hYm : Measurable (Function.uncurry Y)) :
    Measurable (Function.uncurry fun (x : Vec d) (a : Ω) => (1 + (Y a x / r) ^ d) * H a x ^ 2) := by
  have hH' : Measurable fun p : Vec d × Ω => H p.2 p.1 := hHm.comp measurable_swap
  have hY' : Measurable fun p : Vec d × Ω => Y p.2 p.1 := hYm.comp measurable_swap
  exact (measurable_const.add ((hY'.div_const r).pow_const d)).mul (hH'.pow_const 2)

/-- The random variable of Step 5, `∑ₙ wₙ ⨍_{B_{tₙ}(z)} (1 + (𝒴_{sα}(x)/r)^d) H_r(x)² dx`, is
measurable. -/
theorem measurable_lemma_4_15_weightedAverage (hHm : Measurable (Function.uncurry H))
    (hYm : Measurable (Function.uncurry Y)) (z : Vec d) (t w : ℕ → ℝ) :
    Measurable fun a => ∑' n, w n *
      ⨍ x in ball z (t n), (1 + (Y a x / r) ^ d) * H a x ^ 2 := by
  have hF := measurable_lemma_4_15_field (r := r) hHm hYm
  have hV : ∀ n, Measurable fun a =>
      ⨍ x in ball z (t n), (1 + (Y a x / r) ^ d) * H a x ^ 2 := fun n => by
    simp only [setAverage_eq_integral_lemma415BallMeasure]
    exact measurable_integral_of_measurable_uncurry hF
  have hX : Measurable (Function.uncurry fun (n : ℕ) (a : Ω) =>
      w n * ⨍ x in ball z (t n), (1 + (Y a x / r) ^ d) * H a x ^ 2) :=
    measurable_from_prod_countable_right fun n => (hV n).const_mul (w n)
  have := measurable_integral_of_measurable_uncurry (μ := Measure.count) hX
  simpa only [integral_count_nat_eq_tsum] using this

/-- **Lemma 4.15, Step 5** (Lemma A.4 over the balls and the scales): for nonnegative weights
`wₙ` with `∑ wₙ ≤ W` and radii `tₙ > 0`, almost surely
`∑ₙ wₙ ⨍_{B_{tₙ}(z)} (1 + (𝒴_{sα}(x)/r)^d) H_r(x)² dx = A + B` with
`0 ≤ A ≤ O_{s/2}(C_{s/2}² 2W C₁² r^{-2α})` and
`0 ≤ B ≤ O_{sα/(d+2α)}(C_{sα/(d+2α)}² 2W C₁² C₂^d r^{-(d+2α)})`. -/
theorem lemma_4_15_weightedAverage_decomposition [IsProbabilityMeasure P] (hd : 0 < d)
    (hs : 0 < s) (hs2 : s < 2) (hα : 0 < α) (hHm : Measurable (Function.uncurry H))
    (hH0 : ∀ a x, 0 ≤ H a x) (hHos : ∀ x, OsBound P (fun a => H a x) s (C₁ * r ^ (-α)))
    (hYm : Measurable (Function.uncurry Y)) (hY0 : ∀ a x, 0 ≤ Y a x)
    (hYos : ∀ x, OsBound P (fun a => Y a x) (s * α) C₂) (hr : 0 < r) (z : Vec d)
    {t : ℕ → ℝ} (ht : ∀ n, 0 < t n) {w : ℕ → ℝ} (hw0 : ∀ n, 0 ≤ w n) (hws : Summable w)
    {W : ℝ} (hW0 : 0 < W) (hW : ∑' n, w n ≤ W) :
    ∃ A B : Ω → ℝ, (∀ a, 0 ≤ A a) ∧ (∀ a, 0 ≤ B a) ∧
      OsBound P A (s / 2) (lemma415AverageConstant (s / 2) ^ 2 * (2 * W) * C₁ ^ 2 *
        r ^ (-(2 * α))) ∧
      OsBound P B (s * α / (d + 2 * α))
        (lemma415AverageConstant (s * α / (d + 2 * α)) ^ 2 * (2 * W) * (C₁ ^ 2 * C₂ ^ d) *
          r ^ (-(d + 2 * α))) ∧
      ∀ᵐ a ∂P, ∑' n, w n * ⨍ x in ball z (t n), (1 + (Y a x / r) ^ d) * H a x ^ 2 =
        A a + B a := by
  have hdr : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hq1 : s * α / (d + 2 * α) < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have hH' : Measurable fun p : Vec d × Ω => H p.2 p.1 := hHm.comp measurable_swap
  have hY' : Measurable fun p : Vec d × Ω => Y p.2 p.1 := hYm.comp measurable_swap
  set GA : Vec d → Ω → ℝ := fun x a => H a x ^ 2 with hGA
  set GB : Vec d → Ω → ℝ := fun x a => (Y a x / r) ^ d * H a x ^ 2 with hGB
  have hGAm : Measurable (Function.uncurry GA) := hH'.pow_const 2
  have hGBm : Measurable (Function.uncurry GB) := ((hY'.div_const r).pow_const d).mul (hH'.pow_const 2)
  have hGA0 : ∀ x a, 0 ≤ GA x a := fun x a => sq_nonneg _
  have hGB0 : ∀ x a, 0 ≤ GB x a := fun x a =>
    mul_nonneg (pow_nonneg (div_nonneg (hY0 a x) hr.le) d) (sq_nonneg _)
  have h56 := fun x => lemma_4_15_eq_4_56 hd hs hα hH0 hHos hY0 hYos hr x
  obtain ⟨hAint, hAsum, hA⟩ := osBound_weighted_setAverage_of_lt_one (G := GA)
    (by linarith) hGAm hGA0 (fun x => (h56 x).2.1) z ht hw0 hws hW0 hW
  obtain ⟨hBint, hBsum, hB⟩ := osBound_weighted_setAverage_of_lt_one (G := GB)
    hq1 hGBm hGB0 (fun x => (h56 x).2.2) z ht hw0 hws hW0 hW
  refine ⟨fun a => ∑' n, w n * ⨍ x in ball z (t n), GA x a,
    fun a => ∑' n, w n * ⨍ x in ball z (t n), GB x a, fun a => tsum_nonneg fun n => mul_nonneg (hw0 n) ?_,
    fun a => tsum_nonneg fun n => mul_nonneg (hw0 n) ?_, ?_, ?_, ?_⟩
  · rw [setAverage_eq_integral_lemma415BallMeasure]
    exact integral_nonneg fun x => hGA0 x a
  · rw [setAverage_eq_integral_lemma415BallMeasure]
    exact integral_nonneg fun x => hGB0 x a
  · refine hA.mono_scale (le_of_eq ?_)
    ring
  · refine hB.mono_scale (le_of_eq ?_)
    ring
  · filter_upwards [hAint, hBint, hAsum, hBsum] with a hAi hBi hAs hBs
    rw [← hAs.tsum_add hBs]
    congr 1 with n
    rw [← mul_add]
    congr 1
    simp only [setAverage_eq_integral_lemma415BallMeasure]
    rw [← integral_add (hAi n) (hBi n)]
    congr 1 with x
    simp only [hGA, hGB]
    ring

/-- The constant of `lemma_4_15_min_osBound`. -/
def lemma415MinConstant (d : ℕ) (s α W C₁ C₂ : ℝ) : ℝ :=
  2 * 2 ^ (s / 2)⁻¹ * (lemma415AverageConstant (s / 2) ^ 2 * (2 * W) * C₁ ^ 2 +
    (lemma415AverageConstant (s * α / (d + 2 * α)) ^ 2 * (2 * W) * (C₁ ^ 2 * C₂ ^ d)) ^
      (2 * α / (d + 2 * α)))

/-- **Lemma 4.15, Step 5, with a variable in `[0, 1]`**: for every measurable `X ≤ 1`,
`min(X, ∑ₙ wₙ ⨍_{B_{tₙ}(z)} (1 + (𝒴_{sα}(x)/r)^d) H_r(x)² dx) ≤ O_{s/2}(C r^{-2α})`. The proof
is `min(1, A + B) ≤ A + min(1, B)` and `O_{sα/(d+2α)}(C r^{-(d+2α)}) ∧ 1 ≤ O_{s/2}(C r^{-2α})`
(Lemma A.3(i)). -/
theorem lemma_4_15_min_osBound [IsProbabilityMeasure P] (hd : 0 < d) (hs : 0 < s) (hs2 : s < 2)
    (hα : 0 < α) (hHm : Measurable (Function.uncurry H)) (hH0 : ∀ a x, 0 ≤ H a x)
    (hHos : ∀ x, OsBound P (fun a => H a x) s (C₁ * r ^ (-α)))
    (hYm : Measurable (Function.uncurry Y)) (hY0 : ∀ a x, 0 ≤ Y a x)
    (hYos : ∀ x, OsBound P (fun a => Y a x) (s * α) C₂) (hr : 0 < r) (z : Vec d)
    {t : ℕ → ℝ} (ht : ∀ n, 0 < t n) {w : ℕ → ℝ} (hw0 : ∀ n, 0 ≤ w n) (hws : Summable w)
    {W : ℝ} (hW0 : 0 < W) (hW : ∑' n, w n ≤ W) {X : Ω → ℝ} (hXm : Measurable X)
    (hX1 : ∀ a, X a ≤ 1) :
    OsBound P (fun a => min (X a)
        (∑' n, w n * ⨍ x in ball z (t n), (1 + (Y a x / r) ^ d) * H a x ^ 2)) (s / 2)
      (lemma415MinConstant d s α W C₁ C₂ * r ^ (-(2 * α))) := by
  have hdr : (0 : ℝ) < d := Nat.cast_pos.2 hd
  obtain ⟨A, B, hA0, hB0, hA, hB, hS⟩ := lemma_4_15_weightedAverage_decomposition hd hs hs2 hα
    hHm hH0 hHos hYm hY0 hYos hr z ht hw0 hws hW0 hW
  set q : ℝ := s * α / (d + 2 * α) with hq
  have hqs : q < s / 2 := by
    rw [hq, div_lt_iff₀ (by positivity)]
    nlinarith
  set KA : ℝ := lemma415AverageConstant (s / 2) ^ 2 * (2 * W) * C₁ ^ 2 with hKA
  set KB : ℝ := lemma415AverageConstant q ^ 2 * (2 * W) * (C₁ ^ 2 * C₂ ^ d) with hKB
  have hC₂ : 0 < C₂ := (hYos 0).scale_pos
  have hKB0 : 0 ≤ KB := by positivity
  -- `min(1, B) ≤ O_{s/2}((KB r^{-(d+2α)})^{q/(s/2)})`
  have hBm : Measurable fun a => min 1 (B a) := measurable_const.min hB.1
  have hB1 : OsBound P (fun a => min 1 (B a)) q (KB * r ^ (-(d + 2 * α))) :=
    hB.of_le hBm fun a => min_le_right _ _
  have hB2 := hB1.of_mem_Icc (fun a => le_min zero_le_one (hB0 a)) (fun a => min_le_left _ _) hqs
  have e : (KB * r ^ (-(d + 2 * α))) ^ (q / (s / 2)) =
      KB ^ (2 * α / (d + 2 * α)) * r ^ (-(2 * α)) := by
    have eq : q / (s / 2) = 2 * α / (d + 2 * α) := by
      rw [hq]
      field_simp
    rw [eq, Real.mul_rpow hKB0 (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
    congr 2
    field_simp
  rw [e] at hB2
  have hsum := osBound_add_le_sum hA hB2
  have hSm := measurable_lemma_4_15_weightedAverage (r := r) hHm hYm z t w
  refine (hsum.of_le_ae (hXm.min hSm) ?_).mono_scale (le_of_eq ?_)
  · filter_upwards [hS] with a ha
    rw [ha]
    have h1 := hA0 a
    have h2 := hB0 a
    rcases le_total 1 (B a) with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (hX1 a) |>.trans (by linarith)
    · rw [min_eq_right h]
      exact min_le_right _ _
  · rw [lemma415MinConstant, ← hq, ← hKA, ← hKB]
    ring

/-- **Lemma 4.15, Step 5, in the form of the assembly**: a measurable `Z` with `Z ≤ 1` and
`Z ≤ c ∑ₙ wₙ ⨍_{B_{tₙ}(z)} (1 + (𝒴_{sα}(x)/r)^d) H_r(x)² dx` satisfies
`Z ≤ O_{s/2}(max(1, c) C r^{-2α})`; for instance `Z = X 1{𝒴 < T}` with `X ∈ [0, 1]`. -/
theorem lemma_4_15_osBound_of_le_min [IsProbabilityMeasure P] (hd : 0 < d) (hs : 0 < s)
    (hs2 : s < 2) (hα : 0 < α) (hHm : Measurable (Function.uncurry H)) (hH0 : ∀ a x, 0 ≤ H a x)
    (hHos : ∀ x, OsBound P (fun a => H a x) s (C₁ * r ^ (-α)))
    (hYm : Measurable (Function.uncurry Y)) (hY0 : ∀ a x, 0 ≤ Y a x)
    (hYos : ∀ x, OsBound P (fun a => Y a x) (s * α) C₂) (hr : 0 < r) (z : Vec d)
    {t : ℕ → ℝ} (ht : ∀ n, 0 < t n) {w : ℕ → ℝ} (hw0 : ∀ n, 0 ≤ w n) (hws : Summable w)
    {W : ℝ} (hW0 : 0 < W) (hW : ∑' n, w n ≤ W) {c : ℝ} {Z : Ω → ℝ}
    (hZm : Measurable Z) (hZ1 : ∀ a, Z a ≤ 1)
    (hZ : ∀ a, Z a ≤ c * ∑' n, w n * ⨍ x in ball z (t n), (1 + (Y a x / r) ^ d) * H a x ^ 2) :
    OsBound P Z (s / 2) (max 1 c * (lemma415MinConstant d s α W C₁ C₂ * r ^ (-(2 * α)))) := by
  have h := (lemma_4_15_min_osBound hd hs hs2 hα hHm hH0 hHos hYm hY0 hYos hr z ht hw0 hws hW0
    hW (X := fun _ => 1) measurable_const fun _ => le_rfl).const_mul
    (lt_of_lt_of_le zero_lt_one (le_max_left 1 c))
  refine h.of_le hZm fun a => ?_
  set S : ℝ := ∑' n, w n * ⨍ x in ball z (t n), (1 + (Y a x / r) ^ d) * H a x ^ 2 with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg fun n => mul_nonneg (hw0 n) (by
    rw [setAverage_eq_integral_lemma415BallMeasure]
    exact integral_nonneg fun x =>
      mul_nonneg (add_nonneg zero_le_one (pow_nonneg (div_nonneg (hY0 a x) hr.le) d))
        (sq_nonneg _))
  show Z a ≤ max 1 c * min 1 S
  rcases le_total 1 S with h1 | h1
  · rw [min_eq_left h1, mul_one]
    exact (hZ1 a).trans (le_max_left _ _)
  · rw [min_eq_right h1]
    exact (hZ a).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hS0)

end Steps

end QSH

end
