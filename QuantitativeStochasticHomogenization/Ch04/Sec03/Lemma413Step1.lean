import QuantitativeStochasticHomogenization.Ch04.Sec01.BaseExponent
import QuantitativeStochasticHomogenization.Ch04.Sec02.Theorem46Uniform
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma413Statement
import QuantitativeStochasticHomogenization.Ch04.Sec01.Lemma44

/-!
# Lemma 4.13, Step 1: the expectation of `J₁` above the deterministic scale `r₀`

Armstrong–Kuusi–Mourrat, Section 4.1, (4.28), used in Step 1 of the proof of Lemma 4.13: by
Proposition 4.3 there is `r₀(d, Λ)` above which the quadratic function
`(p, q) ↦ E[J₁(Φ_{x,r}, p, q)]` is close to `½ p·āp + ½ q·ā⁻¹q - p·q`. Proposition 4.3
(`proposition43`) gives this pathwise above a
random scale `X = O_τ(C)`. The expectation splits into the good event `{X ≤ r}` and its
complement, where `0 ≤ J₁ ≤ Λ|p|² + |q|²` (`J1Heat_nonneg_le`).

* `abs_integral_sub_le_of_good`: `|E[Y] - h| ≤ ε + M P(Gᶜ)` when `|Y - h| ≤ ε` on `G` and
  `|Y - h| ≤ M` almost surely. This is the splitting used for (4.28) and (4.36).
* `abs_integral_J_sub_homogenizedJ1_le`: for a jointly measurable version `J` of `J₁`,
  `|E[J(·, z, r, p, q)] - (½ p·Ap + ½ q·A⁻¹q - p·q)| ≤ ε + (|Λ||p|² + |q|² + K) P(r < X)` when
  Proposition 4.3 gives the error `ε` above the random scale `X`;
* `abs_integral_J_sub_homogenizedJ1_le_rpow`: with the random scale `X = O_τ(C')` of
  Proposition 4.3 and Markov's inequality, `|E[J] - (½ p·Ap + ½ q·A⁻¹q - p·q)| ≤
  (7C r^{-μ} + B r^{-1})(|p|² + |q|²)` for every `r > 0`;
* `exists_scale_expected_J_ge`: **(4.28)**, there is a deterministic `r₀` such that for `r ≥ r₀`,
  `E[J₁(Φ_{z,r}, p, 0)] ≥ ¼ p·āp` and `E[J₁(Φ_{z,r}, 0, q)] ≥ ¼ q·ā⁻¹q`.
-/

open MeasureTheory

noncomputable section

namespace QSH

/-- **Splitting an expectation on a good event**: if `|Y - h| ≤ ε` almost surely on `G` and
`|Y - h| ≤ M` almost surely, then `|E[Y] - h| ≤ ε + M P(Gᶜ)`. -/
theorem abs_integral_sub_le_of_good {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {G : Set Ω} {h ε M : ℝ} (hY : Integrable Y P)
    (hG : MeasurableSet G) (hε : 0 ≤ ε) (hgood : ∀ᵐ ω ∂P, ω ∈ G → |Y ω - h| ≤ ε)
    (hbad : ∀ᵐ ω ∂P, |Y ω - h| ≤ M) :
    |∫ ω, Y ω ∂P - h| ≤ ε + M * P.real Gᶜ := by
  have hYh : Integrable (fun ω => Y ω - h) P := hY.sub (integrable_const h)
  have e : ∫ ω, Y ω ∂P - h = ∫ ω, (Y ω - h) ∂P := by
    rw [integral_sub hY (integrable_const h)]
    simp
  set g : Ω → ℝ := fun ω => G.indicator (fun _ => ε) ω + Gᶜ.indicator (fun _ => M) ω
  have hgi : Integrable g P :=
    ((integrable_const ε).indicator hG).add ((integrable_const M).indicator hG.compl)
  have hle : ∀ᵐ ω ∂P, |Y ω - h| ≤ g ω := by
    filter_upwards [hgood, hbad] with ω hω hb
    by_cases hm : ω ∈ G
    · simp [g, hm, hω hm]
    · simp [g, hm, hb]
  have hint : ∫ ω, g ω ∂P = ε * P.real G + M * P.real Gᶜ := by
    simp only [g]
    rw [integral_add ((integrable_const ε).indicator hG)
      ((integrable_const M).indicator hG.compl), integral_indicator_const _ hG,
      integral_indicator_const _ hG.compl, smul_eq_mul, smul_eq_mul]
    ring
  have hPG : P.real G ≤ 1 := measureReal_le_one
  rw [e]
  calc |∫ ω, (Y ω - h) ∂P| ≤ ∫ ω, |Y ω - h| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, g ω ∂P := integral_mono_ae hYh.abs hgi hle
    _ = ε * P.real G + M * P.real Gᶜ := hint
    _ ≤ ε + M * P.real Gᶜ := by nlinarith

open BaseExponent in
/-- `|½ p·Ap + ½ q·A⁻¹q - p·q| ≤ (Λ + 1)(|p|² + |q|²)` for `1 ≤ A ≤ Λ`. -/
theorem abs_homogenizedJ1_le_mul {d : ℕ} {Λ : ℝ} {A : Mat d} (hA : HomogenizedMatrixBounds A Λ)
    (hΛ : 0 ≤ Λ) (p q : Vec d) :
    |homogenizedJ1 A p q| ≤ (Λ + 1) * (euclideanSq p + euclideanSq q) := by
  have h1 := hA p
  have h2 := dot_inv_mulVec_nonneg_le (fun ξ => (hA ξ).1) q
  have h3 := abs_dot_le p q
  have hp := euclideanNorm_nonneg p
  have hq := euclideanNorm_nonneg q
  have hp2 := euclideanNorm_sq p
  have hq2 := euclideanNorm_sq q
  have hsp := euclideanSq_nonneg p
  have hsq := euclideanSq_nonneg q
  have h4 : euclideanNorm p * euclideanNorm q ≤ (euclideanSq p + euclideanSq q) / 2 := by
    nlinarith [sq_nonneg (euclideanNorm p - euclideanNorm q)]
  rw [homogenizedJ1, abs_le]
  constructor
  · nlinarith [abs_le.1 h3]
  · nlinarith [abs_le.1 h3]

/-- **The expectation of `J₁` near the homogenized energy** (the source of (4.28) and (4.36)):
if almost surely `|J₁(Φ_{z,r}, p, q) - (½ p·Ap + ½ q·A⁻¹q - p·q)| ≤ ε` once `X ≤ r`
(Proposition 4.3, `proposition43`), then the expectation is within
`ε + (|Λ||p|² + |q|² + K) P(r < X)` of the homogenized energy, `K` bounding the latter. On the
complement of the good event, `0 ≤ J₁ ≤ Λ|p|² + |q|²` (`J1Heat_nonneg_le`). -/
theorem abs_integral_J_sub_homogenizedJ1_le {d : ℕ} {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
    [IsProbabilityMeasure P] {J : CoefficientField d Λ → Vec d → ℝ → Vec d → Vec d → ℝ}
    (hJ : IsBoundedJointVersion P J) {A : Mat d} {X : CoefficientField d Λ → ℝ}
    (hXm : Measurable X) {z : Vec d} {r ε K : ℝ} {p q : Vec d} (hr : 0 < r) (hε : 0 ≤ ε)
    (hK : |homogenizedJ1 A p q| ≤ K)
    (hgood : ∀ᵐ a ∂P, X a ≤ r → |J1Heat a z r p q - homogenizedJ1 A p q| ≤ ε) :
    |∫ a, J a z r p q ∂P - homogenizedJ1 A p q| ≤
      ε + (|Λ| * euclideanSq p + euclideanSq q + K) * P.real {a | r < X a} := by
  have hg : Measurable fun a : CoefficientField d Λ =>
      ((a, (z, r, p, q)) : CoefficientField d Λ × HeatObservationIndex d) :=
    measurable_id.prodMk measurable_const
  have hm : Measurable fun a => J a z r p q := hJ.1.comp hg
  have hb : ∀ᵐ a ∂P, |J a z r p q| ≤ |Λ| * euclideanSq p + euclideanSq q := by
    filter_upwards [hJ.2.2] with a hJa
    rw [hJa z r p q]
    obtain ⟨h0, h1⟩ := J1Heat_nonneg_le a z hr p q
    rw [abs_of_nonneg h0]
    nlinarith [le_abs_self Λ, BaseExponent.euclideanSq_nonneg p]
  have hY : Integrable (fun a => J a z r p q) P :=
    Integrable.of_bound hm.aestronglyMeasurable (|Λ| * euclideanSq p + euclideanSq q)
      (by filter_upwards [hb] with a ha; rwa [Real.norm_eq_abs])
  have hc : {a : CoefficientField d Λ | X a ≤ r}ᶜ = {a | r < X a} := by
    ext a
    simp
  rw [← hc]
  refine abs_integral_sub_le_of_good hY (measurableSet_le hXm measurable_const) hε ?_ ?_
  · filter_upwards [hgood, hJ.2.2] with a ha hJa hmem
    rw [hJa]
    exact ha hmem
  · filter_upwards [hb] with a ha
    calc |J a z r p q - homogenizedJ1 A p q| ≤ |J a z r p q| + |homogenizedJ1 A p q| :=
          abs_sub _ _
      _ ≤ |Λ| * euclideanSq p + euclideanSq q + K := add_le_add ha hK

/-- **The expectation of `J₁` near the homogenized energy, with a rate**: given the random scale
`X = O_τ(C')` of Proposition 4.3 above which `|J₁ - (½ p·Ap + ½ q·A⁻¹q - p·q)| ≤
7 C r^{-μ}(|p|² + |q|²)`, Markov's inequality `P(r ≤ X) ≤ m_τ C' / r`
(`measureReal_le_of_osBound`) bounds the bad event, and for every `r > 0`
`|E[J] - (½ p·Ap + ½ q·A⁻¹q - p·q)| ≤ (7C r^{-μ} + (|Λ| + Λ + 2) m_τ C' r^{-1})(|p|² + |q|²)`. -/
theorem abs_integral_J_sub_homogenizedJ1_le_rpow {d : ℕ} {Λ : ℝ}
    {P : Measure (CoefficientField d Λ)} [IsProbabilityMeasure P]
    {J : CoefficientField d Λ → Vec d → ℝ → Vec d → Vec d → ℝ} (hJ : IsBoundedJointVersion P J)
    {A : Mat d} (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 ≤ Λ)
    {X : CoefficientField d Λ → Vec d → ℝ}
    (hXm : Measurable (Function.uncurry X)) (hX0 : ∀ a z, 0 ≤ X a z) {τ C' C μ : ℝ}
    (hX : ∀ z, OsBound P (fun a => X a z) τ C') (hC : 0 ≤ C)
    (hgood : ∀ z, ∀ᵐ a ∂P, ∀ r : ℝ, X a z ≤ r → ∀ p q : Vec d,
      |J1Heat a z r p q - homogenizedJ1 A p q| ≤
        7 * (C * r ^ (-μ)) * (euclideanNorm p ^ 2 + euclideanNorm q ^ 2))
    (z : Vec d) {r : ℝ} (hr : 0 < r) (p q : Vec d) :
    |∫ a, J a z r p q ∂P - homogenizedJ1 A p q| ≤
      (7 * C * r ^ (-μ) + (|Λ| + Λ + 2) * momentConstant τ * C' * r⁻¹) *
        (euclideanSq p + euclideanSq q) := by
  have hXz : Measurable fun a => X a z := hXm.comp (measurable_id.prodMk measurable_const)
  have hC' : 0 < C' := (hX z).scale_pos
  have hsp := BaseExponent.euclideanSq_nonneg p
  have hsq := BaseExponent.euclideanSq_nonneg q
  have hPr : P.real {a | r < X a z} ≤ momentConstant τ * C' * r⁻¹ :=
    (measureReal_mono fun a (ha : r < X a z) => (le_of_lt ha : r ≤ X a z)).trans
      (measureReal_le_of_osBound (hX z) (fun a => hX0 a z) hr)
  have hP0 : 0 ≤ P.real {a | r < X a z} := measureReal_nonneg
  have hε0 : 0 ≤ 7 * (C * r ^ (-μ)) * (euclideanSq p + euclideanSq q) := by
    have := Real.rpow_nonneg hr.le (-μ)
    positivity
  have hmain := abs_integral_J_sub_homogenizedJ1_le hJ hXz (z := z) (p := p) (q := q) hr hε0
    (abs_homogenizedJ1_le_mul hA hΛ p q) (by
      filter_upwards [hgood z] with a ha hle
      have := ha r hle p q
      rwa [BaseExponent.euclideanNorm_sq, BaseExponent.euclideanNorm_sq] at this)
  have hbr : |Λ| * euclideanSq p + euclideanSq q + (Λ + 1) * (euclideanSq p + euclideanSq q) ≤
      (|Λ| + Λ + 2) * (euclideanSq p + euclideanSq q) := by
    nlinarith [abs_nonneg Λ]
  have hbr0 : 0 ≤ |Λ| * euclideanSq p + euclideanSq q + (Λ + 1) * (euclideanSq p + euclideanSq q) :=
    by positivity
  calc _ ≤ _ := hmain
    _ ≤ 7 * (C * r ^ (-μ)) * (euclideanSq p + euclideanSq q) +
        (|Λ| + Λ + 2) * (euclideanSq p + euclideanSq q) * (momentConstant τ * C' * r⁻¹) := by
      gcongr
    _ = _ := by ring

/-- The deterministic scale of (4.28): `7C r^{-μ} + B r^{-1} ≤ 1/(4Λ)` for
`r ≥ max 1 (max ((56CΛ)^{1/μ}) (8BΛ))`. -/
private theorem rate_le_of_scale {C B Λ μ r : ℝ} (hC : 0 ≤ C) (hΛ : 0 < Λ) (hμ : 0 < μ)
    (hr : max 1 (max ((56 * C * Λ) ^ μ⁻¹) (8 * B * Λ)) ≤ r) :
    7 * C * r ^ (-μ) + B * r⁻¹ ≤ 1 / (4 * Λ) := by
  have hr0 : 0 < r := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hr)
  have hrμ : 0 < r ^ μ := Real.rpow_pos_of_pos hr0 μ
  have h1 : 56 * C * Λ ≤ r ^ μ := by
    have h := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
    have := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h hμ.le
    rwa [Real.rpow_inv_rpow (by positivity) hμ.ne'] at this
  have h2 : 8 * B * Λ ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
  have e1 : 7 * C * r ^ (-μ) ≤ 1 / (8 * Λ) := by
    rw [Real.rpow_neg hr0.le, ← div_eq_mul_inv, div_le_div_iff₀ hrμ (by positivity)]
    linarith
  have e2 : B * r⁻¹ ≤ 1 / (8 * Λ) := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hr0 (by positivity)]
    linarith
  calc _ ≤ 1 / (8 * Λ) + 1 / (8 * Λ) := add_le_add e1 e2
    _ = 1 / (4 * Λ) := by field_simp; ring

/-- **(4.28)**: under the hypotheses of `abs_integral_J_sub_homogenizedJ1_le_rpow` (Proposition 4.3
with its random scale), there is a deterministic `r₀ ≥ 1` such that, for every `z` and `r ≥ r₀`,
`E[J₁(Φ_{z,r}, p, 0)] ≥ ¼ p·āp` and `E[J₁(Φ_{z,r}, 0, q)] ≥ ¼ q·ā⁻¹q`. -/
theorem exists_scale_expected_J_ge {d : ℕ} {Λ : ℝ}
    {P : Measure (CoefficientField d Λ)} [IsProbabilityMeasure P]
    {J : CoefficientField d Λ → Vec d → ℝ → Vec d → Vec d → ℝ} (hJ : IsBoundedJointVersion P J)
    {A : Mat d} (hA : HomogenizedMatrixBounds A Λ) (hsym : A.transpose = A) (hΛ : 1 ≤ Λ)
    {X : CoefficientField d Λ → Vec d → ℝ}
    (hXm : Measurable (Function.uncurry X)) (hX0 : ∀ a z, 0 ≤ X a z) {τ C' C μ : ℝ}
    (hX : ∀ z, OsBound P (fun a => X a z) τ C') (hC : 0 ≤ C) (hC' : 0 ≤ C') (hμ : 0 < μ)
    (hgood : ∀ z, ∀ᵐ a ∂P, ∀ r : ℝ, X a z ≤ r → ∀ p q : Vec d,
      |J1Heat a z r p q - homogenizedJ1 A p q| ≤
        7 * (C * r ^ (-μ)) * (euclideanNorm p ^ 2 + euclideanNorm q ^ 2)) :
    ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ z : Vec d, ∀ r : ℝ, r₀ ≤ r → ∀ p q : Vec d,
      (1 / 4) * dot p (A.mulVec p) ≤ ∫ a, J a z r p 0 ∂P ∧
        (1 / 4) * dot q (A⁻¹.mulVec q) ≤ ∫ a, J a z r 0 q ∂P := by
  have hΛ0 : 0 < Λ := by linarith
  set B := (|Λ| + Λ + 2) * momentConstant τ * C' with hBdef
  have hB : 0 ≤ B := by have := momentConstant_pos τ; positivity
  refine ⟨max 1 (max ((56 * C * Λ) ^ μ⁻¹) (8 * B * Λ)), le_max_left _ _, fun z r hr p q => ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hr)
  have hE := rate_le_of_scale hC hΛ0 hμ hr
  set E := 7 * C * r ^ (-μ) + B * r⁻¹ with hEdef
  have hE0 : 0 ≤ E := by have := Real.rpow_nonneg hr0.le (-μ); positivity
  have hdot0 : ∀ v : Vec d, dot v 0 = 0 := fun v => by simp [dot]
  have hdot0' : ∀ v : Vec d, dot 0 v = 0 := fun v => by simp [dot]
  have hsq0 : euclideanSq (0 : Vec d) = 0 := by simp [euclideanSq, dot]
  have hu := fun p q =>
    abs_integral_J_sub_homogenizedJ1_le_rpow hJ hA hΛ0.le hXm hX0 hX hC hgood z hr0 p q
  constructor
  · have h := hu p 0
    rw [← hBdef, ← hEdef] at h
    have hh : homogenizedJ1 A p 0 = (1 / 2) * dot p (A.mulVec p) := by
      simp only [homogenizedJ1, Matrix.mulVec_zero, hdot0]
      ring
    rw [hh, hsq0, add_zero] at h
    have hs := (hA p).1
    have hsp := BaseExponent.euclideanSq_nonneg p
    have h1 : E * euclideanSq p ≤ (1 / 4) * dot p (A.mulVec p) := by
      calc E * euclideanSq p ≤ 1 / (4 * Λ) * euclideanSq p := mul_le_mul_of_nonneg_right hE hsp
        _ ≤ 1 / 4 * euclideanSq p := by
          refine mul_le_mul_of_nonneg_right ?_ hsp
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        _ ≤ 1 / 4 * dot p (A.mulVec p) := by gcongr
    linarith [(abs_le.1 h).1]
  · have h := hu 0 q
    rw [← hBdef, ← hEdef] at h
    have hh : homogenizedJ1 A 0 q = (1 / 2) * dot q (A⁻¹.mulVec q) := by
      simp only [homogenizedJ1, Matrix.mulVec_zero, hdot0, hdot0']
      ring
    rw [hh, hsq0, zero_add] at h
    have hs := euclideanSq_le_mul_dot_inv_mulVec hA hsym hΛ0.le q
    have hsq := BaseExponent.euclideanSq_nonneg q
    have h1 : E * euclideanSq q ≤ (1 / 4) * dot q (A⁻¹.mulVec q) := by
      calc E * euclideanSq q ≤ 1 / (4 * Λ) * euclideanSq q := mul_le_mul_of_nonneg_right hE hsq
        _ ≤ 1 / (4 * Λ) * (Λ * dot q (A⁻¹.mulVec q)) := by gcongr
        _ = (1 / 4) * dot q (A⁻¹.mulVec q) := by field_simp
    linarith [(abs_le.1 h).1]

end QSH
