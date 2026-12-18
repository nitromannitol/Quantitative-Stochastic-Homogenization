import QuantitativeStochasticHomogenization.AppA.OsNotation

/-!
# Interpolation of `O_s` bounds: a coarse bound and a fine bound on a likely event

Departure from the printed proof (erratum E-4.27-S6): this file is a fill of the gap erratum E-4.27-S6 to
Proposition 4.27, Step 6, item 7 of the replacement (the quadratic error). It is not a step of
the printed proof.

Appendix A conventions (`OsBound`, (A.1)). The lemma `osBound_of_split_l262` says: if
`X ≤ Y₁` with `Y₁ ≤ O_{s₁}(K θ)`, and `X ≤ Y₂` on an event `E` with `Y₂ ≤ O_σ(K θ²)` and
`P(Eᶜ) ≤ m exp(-(K₃⁻¹ θ⁻¹)^ς)`, then `X ≤ O_{s'}(C θ^{1+δ})` for `θ ≤ 1`, with `C` depending
only on the exponents, `K`, `K₃` and `m`. The proof splits the levels at `t = θ^{-κ}`: below,
the fine bound and the bad event; above, the coarse bound.

In Step 6, `θ = T^{-1/2}`, `X = |𝕏 − 𝕏̂|`, `Y₁ = |𝕏| + |𝕏̂|`,
`Y₂ = C|𝕏|(|𝔾 − I| + |P_qq − ā⁻¹|)`, `σ = s₁/2`, and `ς = min(s₁, 2σ_𝒴)` with `σ_𝒴` the exponent
of the minimal scale. The
condition `κ s' < ς` is condition N2 of the erratum: `κ s' < s₁` is `κ ≤ s₁/(2s')` in the
variable `T^{-1}` of the gap file (with `κ` here twice the `κ` there), and `κ s' < 2σ_𝒴` is the
minimal-scale condition. For `s₁ = 1.9`, `s' = 1.5`: `δ = 1/4`, `κ = 6/5`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The tail of an `O_s` bound, by Markov's inequality: if `Y ≤ O_s(θ)` and `c ≥ 0`, then
`P(Y ≥ c) ≤ 2 exp(-(θ⁻¹ c)^s)`. -/
theorem OsBound.measure_le_le_l262 {Y : Ω → ℝ} {s θ c : ℝ} (h : OsBound P Y s θ) (hc : 0 ≤ c) :
    P {ω | c ≤ Y ω} ≤ ENNReal.ofReal (2 * Real.exp (-((θ⁻¹ * c) ^ s))) := by
  obtain ⟨hY, hs, hθ, hint⟩ := h
  set f : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp ((θ⁻¹ * max (Y ω) 0) ^ s)) with hf
  set ε : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((θ⁻¹ * c) ^ s)) with hε
  have hε0 : ε ≠ 0 := by
    rw [hε]; exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hsub : {ω | c ≤ Y ω} ⊆ {ω | ε ≤ f ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hε, hf]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    apply Real.rpow_le_rpow (by positivity) _ hs.le
    exact mul_le_mul_of_nonneg_left (le_trans hω (le_max_left _ _)) (inv_nonneg.mpr hθ.le)
  have hfm : AEMeasurable f P := by
    refine (ENNReal.measurable_ofReal.comp ?_).aemeasurable
    refine Real.measurable_exp.comp ?_
    exact ((hY.max measurable_const).const_mul _).pow_const _
  have hmark := mul_meas_ge_le_lintegral₀ hfm ε
  have h1 : P {ω | ε ≤ f ω} ≤ 2 / ε := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hε0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hmark.trans hint
  refine (measure_mono hsub).trans (h1.trans (le_of_eq ?_))
  rw [hε, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), Real.exp_neg,
    div_eq_mul_inv]

/-- `3 exp(-4x) ≤ exp(-x)` for `x ≥ 1`. -/
theorem three_mul_exp_neg_four_le_l262 {x : ℝ} (hx : 1 ≤ x) :
    3 * Real.exp (-(4 * x)) ≤ Real.exp (-x) := by
  have he : Real.exp (-x) = Real.exp (3 * x) * Real.exp (-(4 * x)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he]
  have h3 : 0 < Real.exp (-(4 * x)) := Real.exp_pos _
  have h4 : 3 ≤ Real.exp (3 * x) := by
    have := Real.add_one_le_exp (3 * x)
    linarith
  exact mul_le_mul_of_nonneg_right h4 h3.le

/-- If `4^{1/s} t c ≤ B`, then `4 t^s c^s ≤ B^s`. -/
theorem four_mul_rpow_le_l262 {B t c s : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hB : 4 ^ s⁻¹ * t * c ≤ B) : 4 * t ^ s * c ^ s ≤ B ^ s := by
  have h := Real.rpow_le_rpow (by positivity) hB hs.le
  rwa [Real.mul_rpow (by positivity) hc, Real.mul_rpow (by positivity) ht,
    ← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hs.ne', Real.rpow_one] at h

/-- The coarse levels: if `θ^{-κ} ≤ t`, `θ ≤ 1` and `δ s₁ ≤ κ (s₁ − s')`, then
`t^{s'} ≤ t^{s₁} (θ^δ)^{s₁}`. -/
theorem rpow_le_mul_rpow_coarse_l262 {t θ s' s₁ δ κ : ℝ} (ht : 0 < t) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) (hs : s' ≤ s₁) (hδκ : δ * s₁ ≤ κ * (s₁ - s')) (hθt : θ ^ (-κ) ≤ t) :
    t ^ s' ≤ t ^ s₁ * (θ ^ δ) ^ s₁ := by
  have h1 : (θ ^ (-κ)) ^ (s₁ - s') ≤ t ^ (s₁ - s') :=
    Real.rpow_le_rpow (by positivity) hθt (by linarith)
  rw [← Real.rpow_mul hθ0.le] at h1
  have h2 : 1 ≤ θ ^ (-κ * (s₁ - s')) * (θ ^ δ) ^ s₁ := by
    rw [← Real.rpow_mul hθ0.le, ← Real.rpow_add hθ0]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hθ0 hθ1 (by linarith)
  have h3 : t ^ s₁ = t ^ s' * t ^ (s₁ - s') := by
    rw [← Real.rpow_add ht]; congr 1; ring
  have hts : 0 < t ^ s' := by positivity
  have hpos : 0 ≤ (θ ^ δ) ^ s₁ := by positivity
  calc t ^ s' = t ^ s' * 1 := (mul_one _).symm
    _ ≤ t ^ s' * (θ ^ (-κ * (s₁ - s')) * (θ ^ δ) ^ s₁) :=
        mul_le_mul_of_nonneg_left h2 hts.le
    _ ≤ t ^ s' * (t ^ (s₁ - s') * (θ ^ δ) ^ s₁) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hpos) hts.le
    _ = t ^ s₁ * (θ ^ δ) ^ s₁ := by rw [h3]; ring

/-- The fine levels: if `1 ≤ t ≤ θ^{-κ}`, `θ ≤ 1` and `κ (s' − σ) ≤ (1 − δ) σ`, then
`t^{s'} ≤ t^σ (θ^δ θ⁻¹)^σ`. -/
theorem rpow_le_mul_rpow_fine_l262 {t θ s' σ δ κ : ℝ} (ht : 1 ≤ t) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) (htθ : t ≤ θ ^ (-κ)) (hσκ : κ * (s' - σ) ≤ (1 - δ) * σ)
    (hσ : 0 < σ) (hδ : δ ≤ 1) :
    t ^ s' ≤ t ^ σ * (θ ^ δ * θ⁻¹) ^ σ := by
  have e1 : (θ ^ δ * θ⁻¹) ^ σ = θ ^ ((δ - 1) * σ) := by
    rw [← div_eq_mul_inv, ← Real.rpow_sub_one hθ0.ne', ← Real.rpow_mul hθ0.le]
  rw [e1]
  have ht0 : 0 < t := by linarith
  have htσ : 0 < t ^ σ := by positivity
  rcases le_or_gt s' σ with h | h
  · have h1 : t ^ s' ≤ t ^ σ := Real.rpow_le_rpow_of_exponent_le ht h
    have h2 : 1 ≤ θ ^ ((δ - 1) * σ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hθ0 hθ1
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hσ.le)
    calc t ^ s' ≤ t ^ σ * 1 := by rw [mul_one]; exact h1
      _ ≤ t ^ σ * θ ^ ((δ - 1) * σ) := mul_le_mul_of_nonneg_left h2 htσ.le
  · have h1 : t ^ (s' - σ) ≤ (θ ^ (-κ)) ^ (s' - σ) :=
      Real.rpow_le_rpow ht0.le htθ (by linarith)
    rw [← Real.rpow_mul hθ0.le] at h1
    have h2 : θ ^ (-κ * (s' - σ)) ≤ θ ^ ((δ - 1) * σ) :=
      Real.rpow_le_rpow_of_exponent_ge hθ0 hθ1 (by linarith)
    have h3 : t ^ s' = t ^ σ * t ^ (s' - σ) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) htσ.le

/-- The levels of the bad event: if `t ≤ θ^{-κ}`, `κ s' < ς` and
`θ ≤ Q^{-1/(ς − κ s')}` with `Q = (4 + log m) K₃^ς`, then `4 t^{s'} + log m ≤ (K₃⁻¹ θ⁻¹)^ς`. -/
theorem exponent_le_bad_l262 {t θ s' κ ς K₃ m Q : ℝ} (ht : 0 < t) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) (hs' : 0 < s') (hκ : 0 ≤ κ) (hςκ : κ * s' < ς) (hK₃ : 0 < K₃)
    (hm : 0 ≤ Real.log m) (hQ : Q = (4 + Real.log m) * K₃ ^ ς) (htθ : t ≤ θ ^ (-κ))
    (hθQ : θ ≤ Q ^ (-(ς - κ * s')⁻¹)) :
    4 * t ^ s' + Real.log m ≤ (K₃⁻¹ * θ⁻¹) ^ ς := by
  have ha0 : 0 < ς - κ * s' := by linarith
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  have h1 : t ^ s' ≤ θ ^ (-κ * s') := by
    rw [Real.rpow_mul hθ0.le]
    exact Real.rpow_le_rpow ht.le htθ hs'.le
  have h2 : Q ≤ θ ^ (-(ς - κ * s')) := by
    have h := Real.rpow_le_rpow_of_nonpos hθ0 hθQ (by linarith : -(ς - κ * s') ≤ 0)
    rwa [← Real.rpow_mul hQ0.le, neg_mul_neg, inv_mul_cancel₀ ha0.ne', Real.rpow_one] at h
  have hκs : 0 ≤ κ * s' := mul_nonneg hκ hs'.le
  have h3 : 1 ≤ θ ^ (-κ * s') :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hθ0 hθ1 (by linarith)
  have h4 : θ ^ (-ς) = θ ^ (-(ς - κ * s')) * θ ^ (-κ * s') := by
    rw [← Real.rpow_add hθ0]; congr 1; ring
  have h5 : (K₃⁻¹ * θ⁻¹) ^ ς = (K₃ ^ ς)⁻¹ * θ ^ (-ς) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hK₃.le,
      Real.inv_rpow hθ0.le, Real.rpow_neg hθ0.le]
  have hK : 0 < K₃ ^ ς := by positivity
  have hKK : K₃ ^ ς * (K₃ ^ ς)⁻¹ = 1 := mul_inv_cancel₀ hK.ne'
  rw [h5, h4]
  have h6 : (4 + Real.log m) * θ ^ (-κ * s') ≤
      (K₃ ^ ς)⁻¹ * (θ ^ (-(ς - κ * s')) * θ ^ (-κ * s')) := by
    have h7 : (4 + Real.log m) * K₃ ^ ς * θ ^ (-κ * s') ≤
        θ ^ (-(ς - κ * s')) * θ ^ (-κ * s') := by
      rw [← hQ]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
    calc (4 + Real.log m) * θ ^ (-κ * s')
        = (K₃ ^ ς)⁻¹ * ((4 + Real.log m) * K₃ ^ ς * θ ^ (-κ * s')) := by
          linear_combination (-(4 + Real.log m) * θ ^ (-κ * s')) * hKK
      _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)
  have h8 : Real.log m ≤ Real.log m * θ ^ (-κ * s') := le_mul_of_one_le_right hm h3
  linarith

/-- The threshold `θ₀ = min(1, ((4 + log m) K₃^ς)^{-1/(ς − κ s')})` below which the bad event
is controlled at the fine levels. -/
def splitScale_l262 (ς s' κ K₃ m : ℝ) : ℝ :=
  min 1 (((4 + Real.log m) * K₃ ^ ς) ^ (-(ς - κ * s')⁻¹))

/-- The constant `C = max(4^{1/σ} K, 4^{1/s₁} K θ₀^{-δ})` of `osBound_of_split_l262`. -/
def splitConstant_l262 (s₁ σ ς s' δ κ K K₃ m : ℝ) : ℝ :=
  max (4 ^ σ⁻¹ * K) (4 ^ s₁⁻¹ * K * splitScale_l262 ς s' κ K₃ m ^ (-δ))

/-- Departure from the printed proof (erratum E-4.27-S6): **interpolation of a coarse and a fine `O_s` bound**,
the fill of item 7 of the erratum to Proposition 4.27, Step 6.

If `X ≤ Y₁` with `Y₁ ≤ O_{s₁}(K θ)`, and `X ≤ Y₂` on `E` with `Y₂ ≤ O_σ(K θ²)` and
`P(Eᶜ) ≤ m exp(-(K₃⁻¹ θ⁻¹)^ς)`, then for `0 < θ ≤ 1`, `X ≤ O_{s'}(8^{1/s'} C θ^{1+δ})`, where
`C = splitConstant_l262 …` does not depend on `θ`. The exponents satisfy
`δ s₁ ≤ κ (s₁ − s')` (coarse levels), `κ (s' − σ) ≤ (1 − δ) σ` (fine levels) and `κ s' < ς`
(the bad event: condition N2 of the erratum). -/
theorem osBound_of_split_l262 [IsProbabilityMeasure P] {X Y₁ Y₂ : Ω → ℝ} {E : Set Ω}
    {s₁ σ ς s' δ κ K K₃ m θ : ℝ}
    (hs' : 0 < s') (hs₁ : s' < s₁) (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hκ0 : 0 < κ)
    (hδκ : δ * s₁ ≤ κ * (s₁ - s')) (hσκ : κ * (s' - σ) ≤ (1 - δ) * σ) (hςκ : κ * s' < ς)
    (hK : 0 < K) (hK₃ : 0 < K₃) (hm : 1 ≤ m) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hX : Measurable X)
    (h1 : OsBound P Y₁ s₁ (K * θ)) (hX1 : ∀ᵐ ω ∂P, X ω ≤ Y₁ ω)
    (h2 : OsBound P Y₂ σ (K * θ ^ 2)) (hX2 : ∀ᵐ ω ∂P, ω ∈ E → X ω ≤ Y₂ ω)
    (hE : P Eᶜ ≤ ENNReal.ofReal (m * Real.exp (-((K₃⁻¹ * θ⁻¹) ^ ς)))) :
    OsBound P X s' ((8 : ℝ) ^ s'⁻¹ *
      (splitConstant_l262 s₁ σ ς s' δ κ K K₃ m * θ ^ (1 + δ))) := by
  have hm0 : 0 < m := by linarith
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg hm
  have hs₁0 : 0 < s₁ := by linarith
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀, θ₀ = splitScale_l262 ς s' κ K₃ m := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = splitConstant_l262 s₁ σ ς s' δ κ K K₃ m := ⟨_, rfl⟩
  have hθ₀1 : θ₀ ≤ 1 := by rw [hθ₀]; exact min_le_left _ _
  have hθ₀Q : θ₀ ≤ ((4 + Real.log m) * K₃ ^ ς) ^ (-(ς - κ * s')⁻¹) := by
    rw [hθ₀]; exact min_le_right _ _
  have hθ₀pos : 0 < θ₀ := by
    rw [hθ₀]; exact lt_min one_pos (by positivity)
  have hC1 : 4 ^ σ⁻¹ * K ≤ C := by rw [hC]; exact le_max_left _ _
  have hC2 : 4 ^ s₁⁻¹ * K * θ₀ ^ (-δ) ≤ C := by rw [hC, hθ₀]; exact le_max_right _ _
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) hC1
  rw [← hC]
  refine osBound_of_tail hX hs' le_rfl (by positivity) ?_
  intro t ht
  have ht0 : 0 < t := by linarith
  have hx1 : 1 ≤ t ^ s' := Real.one_le_rpow ht hs'.le
  obtain ⟨B, hB⟩ : ∃ B, B = K⁻¹ * (C * t * θ ^ δ) := ⟨_, rfl⟩
  have hKK : K * K⁻¹ = 1 := mul_inv_cancel₀ hK.ne'
  have hθθ : θ * θ⁻¹ = 1 := mul_inv_cancel₀ hθ0.ne'
  have hcoarse0 : (K * θ)⁻¹ * (t * (C * θ ^ (1 + δ))) = B := by
    rw [hB, Real.rpow_add hθ0, Real.rpow_one, mul_inv]
    linear_combination (K⁻¹ * C * t * θ ^ δ) * hθθ
  have hfine0 : (K * θ ^ 2)⁻¹ * (t * (C * θ ^ (1 + δ))) = B * θ⁻¹ := by
    rw [hB, Real.rpow_add hθ0, Real.rpow_one, mul_inv]
    linear_combination (K⁻¹ * C * t * θ ^ δ * θ⁻¹) * hθθ
  have hB3 : 4 ^ σ⁻¹ * t * (θ ^ δ * θ⁻¹) ≤ B * θ⁻¹ := by
    have h : 4 ^ σ⁻¹ * t * θ ^ δ ≤ B := by
      calc 4 ^ σ⁻¹ * t * θ ^ δ = K⁻¹ * ((4 ^ σ⁻¹ * K) * t * θ ^ δ) := by
            linear_combination (-(4 ^ σ⁻¹ * t * θ ^ δ)) * hKK
        _ ≤ K⁻¹ * (C * t * θ ^ δ) := by gcongr
        _ = B := hB.symm
    calc 4 ^ σ⁻¹ * t * (θ ^ δ * θ⁻¹) = (4 ^ σ⁻¹ * t * θ ^ δ) * θ⁻¹ := by ring
      _ ≤ B * θ⁻¹ := mul_le_mul_of_nonneg_right h (by positivity)
  have hB2 : 4 ^ s₁⁻¹ * t * (θ ^ δ * θ₀ ^ (-δ)) ≤ B := by
    calc 4 ^ s₁⁻¹ * t * (θ ^ δ * θ₀ ^ (-δ))
        = K⁻¹ * ((4 ^ s₁⁻¹ * K * θ₀ ^ (-δ)) * t * θ ^ δ) := by
          linear_combination (-(4 ^ s₁⁻¹ * t * θ ^ δ * θ₀ ^ (-δ))) * hKK
      _ ≤ K⁻¹ * (C * t * θ ^ δ) := by gcongr
      _ = B := hB.symm
  have hcoarse := four_mul_rpow_le_l262 hs₁0 ht0.le (by positivity) hB2
  have hθ₀δ : 1 ≤ θ₀ ^ (-δ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hθ₀pos hθ₀1 (by linarith)
  have hts : t ^ s' ≤ t ^ s₁ := Real.rpow_le_rpow_of_exponent_le ht hs₁.le
  by_cases hcase : 4 * t ^ s' ≤ B ^ s₁
  · -- the coarse levels
    have hY := h1.measure_le_le_l262 (c := t * (C * θ ^ (1 + δ))) (by positivity)
    rw [hcoarse0] at hY
    have hsub : {ω | t * (C * θ ^ (1 + δ)) ≤ X ω} ≤ᵐ[P]
        {ω | t * (C * θ ^ (1 + δ)) ≤ Y₁ ω} := by
      filter_upwards [hX1] with ω hω hl
      exact le_trans (show t * (C * θ ^ (1 + δ)) ≤ X ω from hl) hω
    refine (measure_mono_ae hsub).trans (hY.trans (ENNReal.ofReal_le_ofReal ?_))
    have e1 := Real.exp_le_exp.mpr (neg_le_neg hcase)
    have e2 := three_mul_exp_neg_four_le_l262 hx1
    have e3 := Real.exp_pos (-(4 * t ^ s'))
    linarith
  · -- the fine levels and the bad event
    have hlt : B ^ s₁ < 4 * t ^ s' := not_le.mp hcase
    have hθlt : θ < θ₀ := by
      by_contra hc
      have hc' : θ₀ ≤ θ := not_lt.mp hc
      have hc1 : 1 ≤ θ ^ δ * θ₀ ^ (-δ) := by
        have e1 : θ₀ ^ δ ≤ θ ^ δ := Real.rpow_le_rpow hθ₀pos.le hc' hδ0.le
        have e2 : θ₀ ^ δ * θ₀ ^ (-δ) = 1 := by
          rw [← Real.rpow_add hθ₀pos, add_neg_cancel, Real.rpow_zero]
        calc (1 : ℝ) = θ₀ ^ δ * θ₀ ^ (-δ) := e2.symm
          _ ≤ θ ^ δ * θ₀ ^ (-δ) := mul_le_mul_of_nonneg_right e1 (by positivity)
      have e3 : 1 ≤ (θ ^ δ * θ₀ ^ (-δ)) ^ s₁ := Real.one_le_rpow hc1 hs₁0.le
      have e4 : t ^ s₁ ≤ t ^ s₁ * (θ ^ δ * θ₀ ^ (-δ)) ^ s₁ :=
        le_mul_of_one_le_right (by positivity) e3
      linarith
    have htθ : t ≤ θ ^ (-κ) := by
      by_contra hc
      have hc' : θ ^ (-κ) ≤ t := (not_le.mp hc).le
      have e1 := rpow_le_mul_rpow_coarse_l262 ht0 hθ0 hθ1 hs₁.le hδκ hc'
      have e2 : (θ ^ δ) ^ s₁ ≤ (θ ^ δ * θ₀ ^ (-δ)) ^ s₁ :=
        Real.rpow_le_rpow (by positivity) (le_mul_of_one_le_right (by positivity) hθ₀δ)
          hs₁0.le
      have e3 : t ^ s₁ * (θ ^ δ) ^ s₁ ≤ t ^ s₁ * (θ ^ δ * θ₀ ^ (-δ)) ^ s₁ :=
        mul_le_mul_of_nonneg_left e2 (by positivity)
      linarith
    have hfine := four_mul_rpow_le_l262 hσ ht0.le (by positivity) hB3
    have hfine' := rpow_le_mul_rpow_fine_l262 ht hθ0 hθ1 htθ hσκ hσ hδ1.le
    have hY := h2.measure_le_le_l262 (c := t * (C * θ ^ (1 + δ))) (by positivity)
    rw [hfine0] at hY
    have hbad := exponent_le_bad_l262 ht0 hθ0 hθ1 hs' hκ0.le hςκ hK₃ hlogm rfl htθ
      (hθlt.le.trans hθ₀Q)
    have hsub : {ω | t * (C * θ ^ (1 + δ)) ≤ X ω} ≤ᵐ[P]
        (Eᶜ ∪ {ω | t * (C * θ ^ (1 + δ)) ≤ Y₂ ω} : Set Ω) := by
      filter_upwards [hX2] with ω hω hl
      by_cases hE' : ω ∈ E
      · exact Or.inr (show t * (C * θ ^ (1 + δ)) ≤ Y₂ ω from
          le_trans (show t * (C * θ ^ (1 + δ)) ≤ X ω from hl) (hω hE'))
      · exact Or.inl hE'
    refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add hE hY).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hmm : m * m⁻¹ = 1 := mul_inv_cancel₀ hm0.ne'
    have e1 : m * Real.exp (-((K₃⁻¹ * θ⁻¹) ^ ς)) ≤ Real.exp (-(4 * t ^ s')) := by
      have e0 : Real.exp (-(4 * t ^ s' + Real.log m)) = Real.exp (-(4 * t ^ s')) * m⁻¹ := by
        rw [neg_add, Real.exp_add, Real.exp_neg (Real.log m), Real.exp_log hm0]
      calc m * Real.exp (-((K₃⁻¹ * θ⁻¹) ^ ς))
          ≤ m * Real.exp (-(4 * t ^ s' + Real.log m)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hbad)) hm0.le
        _ = Real.exp (-(4 * t ^ s')) := by
            rw [e0]; linear_combination Real.exp (-(4 * t ^ s')) * hmm
    have e2 : Real.exp (-((B * θ⁻¹) ^ σ)) ≤ Real.exp (-(4 * t ^ s')) := by
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      linarith
    have e3 := three_mul_exp_neg_four_le_l262 hx1
    linarith

end QSH
