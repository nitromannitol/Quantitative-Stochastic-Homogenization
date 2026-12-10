import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820GradientLarge

/-!
# Theorem 8.20: the random layer for the scale of (8.71) for all radii, first part

AKM Theorem 8.20, (8.71) (lines 21266-21432 of the text), Step 3 for all radii by the covering
(A'') (erratum 8.20-large, `Theorem820GradientLarge`). This file holds the Step 3 estimates of
`Theorem820GradientLarge` with the constant before the law: the same proofs, with the quantifiers
reordered so that the constant depends only on the numbers (`d, Λ`, the Gaussian exponents and the
constants of Lemmas 8.1, 8.2, of the `C^{1,1}` estimate, of the corrector bounds, of (8.52) and of
(8.70)). Filled gap: the print writes `C(α, σ, d, Λ)` without saying where the constant is chosen;
the frozen statement chooses it before the law. The bounds of `P̄_{ā}` come from the law-free
lemmas applied to `ā`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `c ≤ t^a` for `t ≥ c^{1/a}`, `c, a > 0`. -/
private theorem le_rpow_of_threshold_re {c a t : ℝ} (hc : 0 < c) (ha : 0 < a)
    (ht : c ^ a⁻¹ ≤ t) : c ≤ t ^ a := by
  calc c = (c ^ a⁻¹) ^ a := (Real.rpow_inv_rpow hc.le ha.ne').symm
    _ ≤ t ^ a := Real.rpow_le_rpow (Real.rpow_nonneg hc.le _) ht ha.le

/-! ## The Step 3 estimates with the constant before the law -/

/-- **`green_gradient_centre_rate` with the constant before the law** (the same proof; the constant
depends only on the numbers). -/
theorem green_gradient_centre_rate_uniform {Λ : ℝ} {CA CGf : ℝ → ℝ}
    {C₁ C81 C82 α α₁ α₂ ε ε' θ γ γ' K K' δ' σ cB CT Cg CH L κ κ₀ : ℝ}
    (h81 : CentredLemma81 d Λ C81) (h82 : CentredLemma82 d Λ C82) (hC81 : 0 ≤ C81) (hC82 : 0 ≤ C82)
    (hC₁ : 0 ≤ C₁) (hCA : 0 ≤ CA α₁) (hCG0 : 0 ≤ CGf α) (hα : 0 < α) (hα₁ : 0 < α₁)
    (hα₁Λ : α₁ < Λ⁻¹) (hε : 0 < ε) (hεα : α * (1 + ε) ^ 2 ≤ α₁) (hK : 0 ≤ K) (hCT0 : 0 ≤ CT)
    (hCg0 : 0 ≤ Cg) (hcB : 0 ≤ cB) (hκ : 0 ≤ δ' * ((d : ℝ) - σ)) (hL : 0 ≤ L) (hCH0 : 0 ≤ CH)
    (hε' : 0 < ε') (hεα₂ : α * (1 + ε) ^ 2 ≤ α₂ - 4 * ε') (hγ : 0 < γ) (hγ' : 0 ≤ γ') (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hκ₀ : 0 < κ₀) (hκ0 : 0 ≤ κ) (h0 : κ ≤ κ₀) (h1 : κ ≤ θ / 2)
    (h2 : κ ≤ δ' * ((d : ℝ) - σ) - θ / 2) (h3 : κ ≤ γ * (1 - θ) / 2) (h4 : κ ≤ γ' / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Pr : Measure (CoefficientField d Λ)} (S : HomogenizationData Pr)
      {a : CoefficientField d Λ} {Pg : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
      {Y : Vec d → CoefficientField d Λ → ℝ} {DxP DyP : ℝ → Vec d → Vec d → Vec d} {X : Vec d → ℝ},
      (IsParabolicGreenFunction a (Pg a) DxP DyP) →
      (∀ y : Vec d, ∀ τ : ℝ, 0 < τ →
        HasWeakGradient univ (fun w => Pg a τ w y) (fun w => DxP τ w y)) →
      (IsNashAronsonBounded Λ (Pg a) CA) →
      (∀ k : Fin d, Continuous ((S.corrector (unitVector k)).potential a)) →
      (∀ k : Fin d, HasWeakGradient univ ((S.corrector (unitVector k)).potential a)
        ((S.corrector (unitVector k)).grad a)) →
      (∀ x, 1 ≤ X x) →
      (∀ x, CaloricC11At S a (X x) C₁ x) →
      (∀ x, CorrectorL2Above (fun e => (S.corrector e).potential a) x (X x) γ K) →
      (∀ y, CorrectorOscillationAbove (fun e => (S.corrector e).potential a) y (X y) γ' K') →
      (∀ x r, X x ≤ r → (∀ (k i : Fin d),
        MemLp (fun z => (S.corrector (unitVector k)).grad a z i) 2 (volume.restrict (ball x r))) ∧
        ∀ k : Fin d, vectorRms volume (ball x r) ((S.corrector (unitVector k)).grad a) ≤ L) →
      (GreenGradientDecayAbove Λ DxP X CGf) →
      (∀ (t δ r : ℝ) (x y : Vec d), 0 < t → 0 ≤ δ → δ ≤ ε * t → δ ≤ r ^ 2 → 0 < r →
        r ≤ Real.sqrt t / 8 → ∀ z ∈ backwardCylinder x (t + δ) r,
          |homogenizedHeatKernel (homogenizedMatrix Pr) t (x - y) +
              dot (gradient (homogenizedHeatKernel (homogenizedMatrix Pr) t) (x - y)) (z.1 - x) -
              homogenizedHeatKernel (homogenizedMatrix Pr) z.2 (z.1 - y)| ≤
            CT * envelopeConst d α ε * t⁻¹ * gaussianDecay α t (x - y) * r ^ 2) →
      (∀ t : ℝ, 0 < t → ∀ w : Vec d,
        Real.sqrt t * euclideanNorm (gradient (homogenizedHeatKernel (homogenizedMatrix Pr) t) w)
          ≤ Cg * gaussianDecay α₁ t w) →
      (Theorem820PointwiseAbove S Pg Y δ' σ cB α₁ a) →
      (∀ t : ℝ, 0 < t → ∀ w : Vec d,
        t * hessianNorm (homogenizedHeatKernel (homogenizedMatrix Pr) t) w ≤
          CH * gaussianDecay α₂ t w) →
      ∀ (t : ℝ) (x y : Vec d), 1 ≤ t → Y y a ≤ Real.sqrt (t / 2) →
        X y ≤ Real.sqrt t → X x ≤ t ^ ((1 - θ) / 2) / 2 → ∀ r : ℝ, X x ≤ r →
          r ≤ t ^ (1 / 2 - κ₀) →
          MemLp (fun z => DxP t z y - greenTwoScaleExpansionGrad (homogenizedMatrix Pr)
              (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) t z y) 2
            (volume.restrict (ball x r)) ∧
          vectorRms volume (ball x r) (fun z => DxP t z y - greenTwoScaleExpansionGrad
              (homogenizedMatrix Pr) (fun e => (S.corrector e).potential a)
              (fun e => (S.corrector e).grad a) t z y) ≤
            C * t ^ (-κ) * ((Real.sqrt t)⁻¹ *
              (envelopeConst d α ε * gaussianDecay α t (x - y))) := by
  -- the constants
  set K₁ := 32 * C82 * C81 * C₁ * CA α₁ + (1 + Real.sqrt d) * (d : ℝ) ^ 2 * CH * (1 + d * L)
    with hK₁
  set K₂ := (1 + d * L) * (4 * 2 ^ d) * (4 * C₁ * CA α₁ + CT) with hK₂
  set K₃ := (1 + d * L) * (4 * 2 ^ d) * cB with hK₃
  set K₄ := (1 + d * L) * (4 * 2 ^ d) * (d * K * Cg) with hK₄
  set K₅ := d * (2 * |K'| * (1 + correctorHeatAverageConst d)) * CH * (1 + 1 / (4 * ε'))
    with hK₅
  set Cm := K₁ + K₂ + 2 ^ (1 + δ' * ((d : ℝ) - σ)) * K₃ + 2 ^ γ * K₄ + K₅ with hCm
  set Cc := CGf α + (Cg + (1 + Real.sqrt d) * (d : ℝ) ^ 2 * CH) * (1 + d * L) + K₅ with hCc
  set Ra := (4 * 2 ^ d * (d : ℝ) * K + 1) ^ γ⁻¹ with hRa
  set T₀ := max (max (max ((2 : ℝ) ^ (κ₀ * (1 - θ))⁻¹) ((4 : ℝ) ^ (θ / 2)⁻¹))
    ((8 : ℝ) ^ κ₀⁻¹)) (max ((2 * Ra) ^ ((1 - θ) / 2)⁻¹) 1) with hT₀
  have hℓ : 0 ≤ 1 + (d : ℝ) * L := by positivity
  have hC80 : 0 ≤ 2 * |K'| * (1 + correctorHeatAverageConst d) := by
    have := correctorHeatAverageConst_nonneg (d := d); positivity
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
  have hK₃0 : 0 ≤ K₃ := by rw [hK₃]; positivity
  have hK₄0 : 0 ≤ K₄ := by rw [hK₄]; positivity
  have hK₅0 : 0 ≤ K₅ := by rw [hK₅]; positivity
  have hCm0 : 0 ≤ Cm := by
    rw [hCm]
    have := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 + δ' * ((d : ℝ) - σ))
    have := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) γ
    positivity
  have hCc0 : 0 ≤ Cc := by rw [hCc]; positivity
  have hT₀1 : 1 ≤ T₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hT₀κ : 0 ≤ T₀ ^ κ := Real.rpow_nonneg (by linarith) _
  refine ⟨Cm + Cc * T₀ ^ κ, by positivity, fun {Pr} S {a} {Pg} {Y} {DxP DyP} {X} hP hDx hNA hφc hφg
    hX1 hC11 hosc hoscy hDφ hGD hCT hCg h870 hH t x y ht hY hXy hXr0 r hr1 hr2 => ?_⟩
  have ht0 : 0 < t := by linarith
  have hXx := hX1 x
  have hXr : X x ≤ r := hr1
  have hr0 : 0 < r := by linarith
  have hu0 : 0 ≤ (Real.sqrt t)⁻¹ * (envelopeConst d α ε * gaussianDecay α t (x - y)) := by
    have := gaussianDecay_nonneg (α := α) ht0 (x - y)
    have := one_le_envelopeConst (d := d) hα.le hε
    have := Real.sqrt_nonneg t
    positivity
  have htκ : 0 ≤ t ^ (-κ) := Real.rpow_nonneg ht0.le _
  have hrt : r ≤ Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]
    exact hr2.trans (Real.rpow_le_rpow_of_exponent_le ht (by linarith))
  by_cases hbig : T₀ ≤ t
  · -- the conditions of Step 3
    have hTb : (4 : ℝ) ^ (θ / 2)⁻¹ ≤ t :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hbig)
    have hTc : (8 : ℝ) ^ κ₀⁻¹ ≤ t := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hbig)
    have hTd : (2 * Ra) ^ ((1 - θ) / 2)⁻¹ ≤ t :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hbig)
    have hθ' : 0 < 1 - θ := by linarith
    have hb := le_rpow_of_threshold_re (by norm_num) (by positivity) hTb
    have hc := le_rpow_of_threshold_re (by norm_num) hκ₀ hTc
    have hRa0 : 0 < Ra := Real.rpow_pos_of_pos (by positivity) _
    have hd := le_rpow_of_threshold_re (by positivity) (by positivity) hTd
    have hs : Real.sqrt t = t ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow t
    have hpθ : 0 < t ^ ((1 - θ) / 2) := Real.rpow_pos_of_pos ht0 _
    -- `r₀ ≤ √t/8`
    have hr8 : t ^ ((1 - θ) / 2) / 2 ≤ Real.sqrt t / 8 := by
      have e : Real.sqrt t = t ^ ((1 - θ) / 2) * t ^ (θ / 2) := by
        rw [hs, ← Real.rpow_add ht0]; congr 1; ring
      rw [e]
      have := mul_le_mul_of_nonneg_left hb hpθ.le
      linarith
    -- `ρ ≤ √t/8`
    have hρ : t ^ (1 / 2 - κ₀) ≤ Real.sqrt t / 8 := by
      have e : Real.sqrt t = t ^ (1 / 2 - κ₀) * t ^ κ₀ := by
        rw [hs, ← Real.rpow_add ht0]; congr 1; ring
      have h0 : 0 ≤ t ^ (1 / 2 - κ₀) := Real.rpow_nonneg ht0.le _
      rw [e]
      have := mul_le_mul_of_nonneg_left hc h0
      linarith
    -- the absorption
    have habs : 2 * 2 ^ d * (d : ℝ) * K * (t ^ ((1 - θ) / 2) / 2) ^ (-γ) ≤ 1 / 2 := by
      have hr0' : Ra ≤ t ^ ((1 - θ) / 2) / 2 := by linarith
      have h1 : (t ^ ((1 - θ) / 2) / 2) ^ (-γ) ≤ Ra ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos hRa0 hr0' (by linarith)
      have h2 : Ra ^ (-γ) = (4 * 2 ^ d * (d : ℝ) * K + 1)⁻¹ := by
        rw [Real.rpow_neg hRa0.le, hRa, Real.rpow_inv_rpow (by positivity) hγ.ne']
      rw [h2] at h1
      have hM0 : 0 ≤ 2 * 2 ^ d * (d : ℝ) * K := by positivity
      have h3 : 2 * 2 ^ d * (d : ℝ) * K * (4 * 2 ^ d * (d : ℝ) * K + 1)⁻¹ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        linarith
      exact (mul_le_mul_of_nonneg_left h1 hM0).trans h3
    -- Step 3
    set δ := min (ε * t) 1 with hδ
    have hδ0 : 0 < δ := lt_min (by positivity) one_pos
    have hδt : δ ≤ ε * t := min_le_left _ _
    have hδX : δ ≤ X x ^ 2 := (min_le_right _ _).trans (one_le_pow₀ hXx)
    have hYy : Y y a ≤ Real.sqrt (t / 2) := hY
    obtain hsm := green_gradient_small_radius_le (ρ := t ^ (1 / 2 - κ₀)) S h81 h82 hC81 hC82 hC₁
      hP (hDx y) hNA hCA hφc hφg (hC11 x) hα.le hα₁ hα₁Λ hε hεα ht0 (by linarith) hδ0 hδt hδX hK
      (hosc x) hCT0 hCT hCg0 (hCg t ht0 (x - y)) h870 hcB hκ hYy hXr0 hr8 habs hρ hL hCH0 hε'
      hεα₂ (hH t ht0) (hoscy y) hγ' hXy (fun r h1 _ => (hDφ x r h1).1)
      (fun r h1 _ => (hDφ x r h1).2) r hXr hr2
    refine ⟨hsm.1, hsm.2.trans ?_⟩
    have hrate := small_radius_rates_le (t := t) (θ := θ) (γ := γ) (γ' := γ') (δ' := δ')
      (D := (d : ℝ) - σ) (κ := κ) (κ₀ := κ₀) ht hK₁0 hK₂0 hK₃0 hK₄0 hK₅0 h0 h1 h2 h3 h4
    calc _ ≤ Cm * t ^ (-κ) * ((Real.sqrt t)⁻¹ *
          (envelopeConst d α ε * gaussianDecay α t (x - y))) :=
          mul_le_mul_of_nonneg_right hrate hu0
      _ ≤ (Cm + Cc * T₀ ^ κ) * t ^ (-κ) * ((Real.sqrt t)⁻¹ *
          (envelopeConst d α ε * gaussianDecay α t (x - y))) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ htκ) hu0
          have := mul_nonneg hCc0 hT₀κ
          linarith
  · -- the bounded times
    rw [not_le] at hbig
    have hαΛ : α < Λ⁻¹ := by
      have : α ≤ α * (1 + ε) ^ 2 := le_mul_of_one_le_right hα.le (one_le_pow₀ (by linarith))
      linarith
    have hαα₁ : α ≤ α₁ := by
      have : α ≤ α * (1 + ε) ^ 2 := le_mul_of_one_le_right hα.le (one_le_pow₀ (by linarith))
      linarith
    obtain ⟨hGDm, hGDb⟩ := hGD α hα hαΛ t ht0 y x r hXr hrt
    have hcr := green_gradient_crude_le S ht hr0 hrt hL hCH0 hα.le hε hε' hεα₂ (hH t ht0) hφc
      ((hDφ x r hXr).1) ((hDφ x r hXr).2) (hoscy y) hγ' hXy hαα₁ hCg0 (hCg t ht0 (x - y)) hCG0
      hGDm hGDb
    refine ⟨hcr.1, hcr.2.trans ?_⟩
    have hT : 1 ≤ T₀ ^ κ * t ^ (-κ) := by
      rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos ht0 _), one_mul]
      exact Real.rpow_le_rpow ht0.le hbig.le hκ0
    have hcc : Cc ≤ Cc * T₀ ^ κ * t ^ (-κ) := by
      rw [mul_assoc]; exact le_mul_of_one_le_right hCc0 hT
    calc _ ≤ Cc * ((Real.sqrt t)⁻¹ * (envelopeConst d α ε * gaussianDecay α t (x - y))) :=
          le_rfl
      _ ≤ (Cm + Cc * T₀ ^ κ) * t ^ (-κ) * ((Real.sqrt t)⁻¹ *
          (envelopeConst d α ε * gaussianDecay α t (x - y))) := by
          refine mul_le_mul_of_nonneg_right ?_ hu0
          have := mul_nonneg hCm0 htκ
          rw [add_mul]
          linarith

/-- **`green_gradient_envelope_rate` with the constant before the law** (the same proof; the
constant depends only on the numbers). -/
theorem green_gradient_envelope_rate_uniform {Λ : ℝ} {CA CGf : ℝ → ℝ}
    {C₁ C81 C82 α α₀ α₁ η q α₂ ε ε' θ γ γ' K K' δ' σ cB CT Cg CH L κ κ₀ : ℝ}
    (h81 : CentredLemma81 d Λ C81) (h82 : CentredLemma82 d Λ C82) (hC81 : 0 ≤ C81) (hC82 : 0 ≤ C82)
    (hC₁ : 0 ≤ C₁) (hCA : 0 ≤ CA α₁) (hCG0 : 0 ≤ CGf α₀) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hα₁Λ : α₁ < Λ⁻¹) (hε : 0 < ε) (hεα : α₀ * (1 + ε) ^ 2 ≤ α₁) (hK : 0 ≤ K) (hCT0 : 0 ≤ CT)
    (hCg0 : 0 ≤ Cg) (hcB : 0 ≤ cB) (hκ : 0 ≤ δ' * ((d : ℝ) - σ)) (hL : 0 ≤ L) (hCH0 : 0 ≤ CH)
    (hε' : 0 < ε') (hεα₂ : α₀ * (1 + ε) ^ 2 ≤ α₂ - 4 * ε') (hγ : 0 < γ) (hγ' : 0 ≤ γ')
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hκ₀ : 0 < κ₀) (hκ0 : 0 ≤ κ) (h0 : κ ≤ κ₀) (h1 : κ ≤ θ / 2)
    (h2 : κ ≤ δ' * ((d : ℝ) - σ) - θ / 2) (h3 : κ ≤ γ * (1 - θ) / 2) (h4 : κ ≤ γ' / 2) (hd : 1 ≤ d)
    (hq : 1 ≤ q * (1 - θ)) (hκ₀θ : κ₀ ≤ θ / 2) (hα : 0 < α) (hη : 0 < η)
    (hηα : α * (1 + η) ^ 2 ≤ α₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Pr : Measure (CoefficientField d Λ)} (S : HomogenizationData Pr)
      {a : CoefficientField d Λ} {Pg : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
      {Y : Vec d → CoefficientField d Λ → ℝ} {DxP DyP : ℝ → Vec d → Vec d → Vec d} {X : Vec d → ℝ}
      {X₀ : LatticeIndex d → ℝ},
      (IsParabolicGreenFunction a (Pg a) DxP DyP) →
      (∀ y : Vec d, ∀ τ : ℝ, 0 < τ →
        HasWeakGradient univ (fun w => Pg a τ w y) (fun w => DxP τ w y)) →
      (IsNashAronsonBounded Λ (Pg a) CA) →
      (∀ k : Fin d, Continuous ((S.corrector (unitVector k)).potential a)) →
      (∀ k : Fin d, HasWeakGradient univ ((S.corrector (unitVector k)).potential a)
        ((S.corrector (unitVector k)).grad a)) →
      (∀ x, 1 ≤ X x) →
      (∀ x, CaloricC11At S a (X x) C₁ x) →
      (∀ x, CorrectorL2Above (fun e => (S.corrector e).potential a) x (X x) γ K) →
      (∀ y, CorrectorOscillationAbove (fun e => (S.corrector e).potential a) y (X y) γ' K') →
      (∀ x r, X x ≤ r → (∀ (k i : Fin d),
        MemLp (fun z => (S.corrector (unitVector k)).grad a z i) 2 (volume.restrict (ball x r))) ∧
        ∀ k : Fin d, vectorRms volume (ball x r) ((S.corrector (unitVector k)).grad a) ≤ L) →
      (GreenGradientDecayAbove Λ DxP X CGf) →
      (∀ (t δ r : ℝ) (x y : Vec d), 0 < t → 0 ≤ δ → δ ≤ ε * t → δ ≤ r ^ 2 → 0 < r →
        r ≤ Real.sqrt t / 8 → ∀ z ∈ backwardCylinder x (t + δ) r,
          |homogenizedHeatKernel (homogenizedMatrix Pr) t (x - y) +
              dot (gradient (homogenizedHeatKernel (homogenizedMatrix Pr) t) (x - y)) (z.1 - x) -
              homogenizedHeatKernel (homogenizedMatrix Pr) z.2 (z.1 - y)| ≤
            CT * envelopeConst d α₀ ε * t⁻¹ * gaussianDecay α₀ t (x - y) * r ^ 2) →
      (∀ t : ℝ, 0 < t → ∀ w : Vec d,
        Real.sqrt t * euclideanNorm (gradient (homogenizedHeatKernel (homogenizedMatrix Pr) t) w)
          ≤ Cg * gaussianDecay α₁ t w) →
      (Theorem820PointwiseAbove S Pg Y δ' σ cB α₁ a) →
      (∀ t : ℝ, 0 < t → ∀ w : Vec d,
        t * hessianNorm (homogenizedHeatKernel (homogenizedMatrix Pr) t) w ≤
          CH * gaussianDecay α₂ t w) →
      (∀ x, X x = latticeSupScale X₀ x) →
      (∀ z, 1 ≤ X₀ z) →
      (∀ x, BddAbove (range fun z => 2 * d * (8 * d * X₀ z) ^ q -
        euclideanNorm (x - latticeShift z))) →
      ∀ (t : ℝ) (x y : Vec d), 1 ≤ t → Y y a ≤ Real.sqrt (t / 2) →
        theorem820EnvelopeScale q X₀ y ≤ Real.sqrt t → ∀ r : ℝ, theorem820EnvelopeScale q X₀ x ≤ r →
          r ≤ Real.sqrt t / 2 →
          MemLp (fun z => DxP t z y - greenTwoScaleExpansionGrad (homogenizedMatrix Pr)
              (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) t z y) 2
            (volume.restrict (ball x r)) ∧
          vectorRms volume (ball x r) (fun z => DxP t z y - greenTwoScaleExpansionGrad
              (homogenizedMatrix Pr) (fun e => (S.corrector e).potential a)
              (fun e => (S.corrector e).grad a) t z y) ≤
            C * t ^ (-κ) * ((Real.sqrt t)⁻¹ * gaussianDecay α t (x - y)) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hθ' : 0 < 1 - θ := by linarith
  have hq0 : 0 < q := by
    by_contra h
    rw [not_lt] at h
    have : q * (1 - θ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hθ'.le
    linarith
  have hq1 : 1 ≤ q := by
    have : q * (1 - θ) ≤ q := mul_le_of_le_one_right hq0.le (by linarith)
    linarith
  obtain ⟨C₀, hC₀, hU⟩ := green_gradient_centre_rate_uniform (CA := CA) (CGf := CGf) (K' := K')
    h81 h82 hC81 hC82 hC₁ hCA hCG0 hα₀ hα₁ hα₁Λ hε hεα hK hCT0 hCg0 hcB hκ hL hCH0 hε' hεα₂ hγ hγ'
    hθ0 hθ1 hκ₀ hκ0 h0 h1 h2 h3 h4
  set Ke := envelopeConst d α₀ ε with hKe
  set Ks := envelopeConst d α η with hKs
  have hKe0 : 0 ≤ Ke := (zero_le_one.trans (one_le_envelopeConst (d := d) hα₀.le hε))
  have hKs0 : 0 ≤ Ks := (zero_le_one.trans (one_le_envelopeConst (d := d) hα.le hη))
  set A := Real.sqrt ((5 * d) ^ d) with hA
  have hA1 : 1 ≤ A := by
    rw [hA, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (one_le_pow₀ (by linarith))
  refine ⟨A * (C₀ * (Ke * Ks)), by positivity, fun {Pr} S {a} {Pg} {Y} {DxP DyP} {X} {X₀} hP hDx
    hNA hφc hφg hX1 hC11 hosc hoscy hDφ hGD hCT hCg h870 hH hX hX₀ hbE t x y ht hY hEy r hr1 hr2 =>
    ?_⟩
  have hcore := hU S hP hDx hNA hφc hφg hX1 hC11 hosc hoscy hDφ hGD hCT hCg h870 hH
  have hX₀0 : ∀ z, 0 ≤ X₀ z := fun z => zero_le_one.trans (hX₀ z)
  have hXE : ∀ x, X x ≤ theorem820EnvelopeScale q X₀ x := fun x => by
    rw [hX x]; exact latticeSupScale_le_envelopeScale hd hX₀ hq1 (hbE x)
  have ht0 : 0 < t := by linarith
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have hG0 : 0 ≤ gaussianDecay α t (x - y) := gaussianDecay_nonneg ht0 _
  have htκ : 0 ≤ t ^ (-κ) := Real.rpow_nonneg ht0.le _
  set M := C₀ * t ^ (-κ) * ((Real.sqrt t)⁻¹ * (Ke * (Ks * gaussianDecay α t (x - y)))) with hM
  have hM0 : 0 ≤ M := by positivity
  have hXy : X y ≤ Real.sqrt t := (hXE y).trans hEy
  have hEx : theorem820EnvelopeScale q X₀ x ≤ Real.sqrt t / 2 := hr1.trans hr2
  -- the envelope bound at the centres
  have hXc : ∀ c, euclideanNorm (c - x) ≤ d * Real.sqrt t → X c ≤ t ^ ((1 - θ) / 2) / 2 :=
    fun c hc => by
      rw [hX c]
      exact latticeSupScale_le_of_envelopeScale_le hd hX₀0 hθ0 hθ1 hq (hbE x) ht hEx hc
  -- the estimate at a centre, moved to `x`
  have hcen : ∀ c, euclideanNorm (c - x) ≤ d * Real.sqrt t → ∀ r' : ℝ, X c ≤ r' →
      r' ≤ t ^ (1 / 2 - κ₀) →
      MemLp (fun z => DxP t z y - greenTwoScaleExpansionGrad (homogenizedMatrix Pr)
          (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) t z y) 2
        (volume.restrict (ball c r')) ∧
      vectorRms volume (ball c r') (fun z => DxP t z y - greenTwoScaleExpansionGrad
          (homogenizedMatrix Pr) (fun e => (S.corrector e).potential a)
          (fun e => (S.corrector e).grad a) t z y) ≤ M := by
    intro c hc r' hr'1 hr'2
    obtain ⟨hm, hb⟩ := hcore t c y ht hY hXy (hXc c hc) r' hr'1 hr'2
    refine ⟨hm, hb.trans ?_⟩
    have hsh : gaussianDecay α₀ t (c - y) ≤ Ks * gaussianDecay α t (x - y) := by
      have h := gaussian_shift_le (d := d) (τ := t) hα.le hη hηα ht0 (by linarith)
        (by nlinarith [mul_pos hη ht0]) (x := x) (x' := c) (y := y)
        (by rw [add_mul, one_mul]; linarith)
      unfold gaussianDecay
      exact h
    have h1 : 0 ≤ C₀ * t ^ (-κ) * (Real.sqrt t)⁻¹ * Ke := by positivity
    calc C₀ * t ^ (-κ) * ((Real.sqrt t)⁻¹ * (Ke * gaussianDecay α₀ t (c - y)))
        = C₀ * t ^ (-κ) * (Real.sqrt t)⁻¹ * Ke * gaussianDecay α₀ t (c - y) := by ring
      _ ≤ C₀ * t ^ (-κ) * (Real.sqrt t)⁻¹ * Ke * (Ks * gaussianDecay α t (x - y)) :=
          mul_le_mul_of_nonneg_left hsh h1
      _ = M := by rw [hM]; ring
  have hMC : A * M = A * (C₀ * (Ke * Ks)) * t ^ (-κ) * ((Real.sqrt t)⁻¹ *
      gaussianDecay α t (x - y)) := by rw [hM]; ring
  set ρ := t ^ (1 / 2 - κ₀) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos ht0 _
  by_cases hrρ : r ≤ ρ
  · have hxx : euclideanNorm (x - x) ≤ d * Real.sqrt t := by
      rw [sub_self]
      have : euclideanNorm (0 : Vec d) = 0 := by simp [euclideanNorm, euclideanSq, dot]
      rw [this]; positivity
    obtain ⟨hm, hb⟩ := hcen x hxx r ((hXE x).trans hr1) hrρ
    refine ⟨hm, hb.trans ?_⟩
    rw [← hMC]
    exact le_mul_of_one_le_left hM0 hA1
  · rw [not_le] at hrρ
    have hr0 : 0 < r := hρ0.trans hrρ
    have hr0' : r ≤ Real.sqrt t / 2 := hr2
    have hr₀ρ : t ^ ((1 - θ) / 2) / 2 ≤ ρ := by
      have h1 : t ^ ((1 - θ) / 2) ≤ ρ := Real.rpow_le_rpow_of_exponent_le ht (by linarith)
      have h2 : 0 ≤ t ^ ((1 - θ) / 2) := Real.rpow_nonneg ht0.le _
      linarith
    have h := vectorRms_ball_le_of_centres hd hρ0 hrρ.le hM0 (fun c hc => by
      have hc' : euclideanNorm (c - x) ≤ d * Real.sqrt t := by
        have := mul_le_mul_of_nonneg_left hr0' (show (0 : ℝ) ≤ 2 * d by positivity)
        linarith
      exact hcen c hc' ρ ((hXc c hc').trans hr₀ρ) le_rfl)
    refine ⟨h.1, h.2.trans ?_⟩
    rw [hMC]

/-- **`theorem820GradientAbove_of_envelope` with the constant before the law** (Filled gap: the
print's `C(α, σ, d, Λ)`): the constant `c` depends only on the numbers (`d, Λ`, the Gaussian
exponents, the constants of Lemmas 8.1, 8.2, of the `C^{1,1}` estimate, of the corrector bounds,
of (8.52) and of (8.70)), and the bound holds for every law, Green function and realization with
the hypotheses. The bounds of `P̄_{ā}` are the law-free ones
(`exists_homogenizedHeatKernel_taylor_le`, `exists_gradient_homogenizedHeatKernel_le_gaussianDecay`,
`exists_hessianNorm_homogenizedHeatKernel_le_gaussianDecay`) applied to `ā`. -/
theorem theorem820GradientAbove_of_envelope_uniform {Λ : ℝ} {CA CG : ℝ → ℝ}
    {C₁ C81 C82 α α₀ α₁ α₂ η ε ε' θ θc K L δ' δ σ cB : ℝ}
    (h81 : CentredLemma81 d Λ C81) (h82 : CentredLemma82 d Λ C82)
    (hC81 : 0 ≤ C81) (hC82 : 0 ≤ C82) (hC₁ : 0 ≤ C₁) (hΛ : 0 ≤ Λ) (hCA : 0 ≤ CA α₁)
    (hd : 1 ≤ d) (hCG0 : 0 ≤ CG α₀) (hα : 0 < α) (hη : 0 < η) (hηα : α * (1 + η) ^ 2 ≤ α₀)
    (hα₁ : 0 < α₁) (hα₁Λ : α₁ < Λ⁻¹) (hα₂ : 0 < α₂) (hα₂Λ : α₂ < Λ⁻¹) (hε : 0 < ε)
    (hεα : α₀ * (1 + ε) ^ 2 ≤ α₁) (hε' : 0 < ε') (hεα₂ : α₀ * (1 + ε) ^ 2 ≤ α₂ - 4 * ε')
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hcB : 0 ≤ cB)
    (hδ' : 0 < δ') (hσ : 0 < σ) (hσd : σ < d) (hθ : 0 < θ) (hθc : 0 < θc)
    (hδ : δ * ((d : ℝ) - σ) ≤ theorem820StepThreeRate d θ δ' σ θc) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {Pr : Measure (CoefficientField d Λ)} (S : HomogenizationData Pr)
      {a : CoefficientField d Λ} {Pg : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
      {DPg DyPg : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
      {Yl : CoefficientField d Λ → LatticeIndex d → ℝ} {Y₀ : Vec d → CoefficientField d Λ → ℝ}
      {CE : ℝ → ℝ},
      LawHypotheses Pr → IsParabolicGreenFunction a (Pg a) (DPg a) (DyPg a) →
      (∀ y : Vec d, ∀ τ : ℝ, 0 < τ →
        HasWeakGradient univ (fun w => Pg a τ w y) (fun w => DPg a τ w y)) →
      IsNashAronsonBounded Λ (Pg a) CA →
      (∀ k : Fin d, Continuous ((S.corrector (unitVector k)).potential a)) →
      (∀ k : Fin d, HasWeakGradient univ ((S.corrector (unitVector k)).potential a)
        ((S.corrector (unitVector k)).grad a)) →
      (∀ z, 1 ≤ Yl a z) →
      BddAbove (range fun z => 2 * d * Yl a z - euclideanNorm (latticeShift z)) →
      (∀ x, BddAbove (range fun z =>
        2 * d * (8 * d * Yl a z) ^ theorem820EnvelopePower d θ δ' σ -
        euclideanNorm (x - latticeShift z))) →
      Theorem820ScaleAt S DPg DyPg Yl θc K CG CE a →
      (∀ x, CaloricC11At S a (latticeSupScale (Yl a) x) C₁ x) →
      (∀ x r, latticeSupScale (Yl a) x ≤ r → (∀ (k i : Fin d),
        MemLp (fun z => (S.corrector (unitVector k)).grad a z i) 2 (volume.restrict (ball x r))) ∧
        ∀ k : Fin d, vectorRms volume (ball x r) ((S.corrector (unitVector k)).grad a) ≤ L) →
      Theorem820PointwiseAbove S Pg Y₀ δ' σ cB α₁ a →
      Theorem820GradientAbove S DPg
        (fun x a' => max (theorem820EnvelopeScale (theorem820EnvelopePower d θ δ' σ) (Yl a') x)
          (Real.sqrt 2 * Y₀ x a')) δ σ c α a := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD : 0 < (d : ℝ) - σ := by linarith
  set θ₃ := theorem820RadiusExponent d θ δ' σ with hθ₃
  set q := theorem820EnvelopePower d θ δ' σ with hqdef
  set κ := theorem820StepThreeRate d θ δ' σ θc with hκdef
  have hδD : 0 < δ' * ((d : ℝ) - σ) := mul_pos hδ' hD
  have hθ₃θ : θ₃ ≤ θ := (min_le_left _ _).trans (min_le_left _ _)
  have hθ₃δ : θ₃ ≤ δ' * ((d : ℝ) - σ) := (min_le_left _ _).trans (min_le_right _ _)
  have hθ₃d : θ₃ ≤ ((d : ℝ) - σ) / (4 * d) := min_le_right _ _
  have hθ₃0 : 0 < θ₃ := lt_min (lt_min hθ hδD) (div_pos hD (by linarith))
  have hθ₃1 : θ₃ < 1 := by
    have : ((d : ℝ) - σ) / (4 * d) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith
  have hq : 1 ≤ q * (1 - θ₃) := by
    rw [hqdef, theorem820EnvelopePower, ← hθ₃, div_mul_cancel₀ (1 : ℝ) (by linarith)]
  have hq1 : 1 ≤ q := by
    rw [hqdef, theorem820EnvelopePower, ← hθ₃, le_div_iff₀ (by linarith)]
    linarith
  have hκ1 : κ ≤ θ₃ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hκ2 : κ ≤ δ' * ((d : ℝ) - σ) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hκ3 : κ ≤ θc * (1 - θ₃) / 2 := min_le_right _ _
  have hκ0' : 0 < κ := lt_min (lt_min (by linarith) (by linarith))
    (by have := mul_pos hθc (show 0 < 1 - θ₃ by linarith); linarith)
  have h2 : κ ≤ δ' * ((d : ℝ) - σ) - θ₃ / 2 := by linarith
  have h4 : κ ≤ θc / 2 := by
    have : θc * (1 - θ₃) ≤ θc := by nlinarith
    linarith
  have hα₀ : 0 < α₀ := by
    have : 0 < α * (1 + η) ^ 2 := by positivity
    linarith
  obtain ⟨CT, hCT0, hCTf⟩ := exists_homogenizedHeatKernel_taylor_le (d := d) (Λ := Λ)
    ⟨hα₁, hα₁Λ⟩ hα₀.le hε hεα
  obtain ⟨Cg, hCg0, hCgf⟩ := exists_gradient_homogenizedHeatKernel_le_gaussianDecay (d := d)
    (Λ := Λ) ⟨hα₁, hα₁Λ⟩
  obtain ⟨CH, hCH0, hHf⟩ := exists_hessianNorm_homogenizedHeatKernel_le_gaussianDecay (d := d)
    (Λ := Λ) ⟨hα₂, hα₂Λ⟩
  obtain ⟨C, hC, hU⟩ := green_gradient_envelope_rate_uniform (CA := CA) (CGf := CG) (K' := K)
    (α := α) (κ₀ := κ) h81 h82 hC81 hC82 hC₁ hCA hCG0 hα₀ hα₁ hα₁Λ hε hεα hK hCT0 hCg0 hcB hδD.le
    hL hCH0 hε' hεα₂ hθc hθc.le hθ₃0 hθ₃1 hκ0' hκ0'.le le_rfl hκ1 h2 hκ3 h4 hd hq hκ1 hα hη hηα
  refine ⟨C, hC, fun {Pr} S {a} {Pg} {DPg DyPg} {Yl} {Y₀} {CE} hLaw hP hDx hNA hφc hφg hY1 hbdd hbE
    hscale hC11 hDφ h870 => ?_⟩
  obtain ⟨⟨cd, hcd, hcorr⟩, hGD, -⟩ := hscale
  have : IsProbabilityMeasure Pr := hLaw.1
  have hsymm := homogenizedMatrix_transpose hLaw hΛ
  have hA : HomogenizedMatrixBounds (homogenizedMatrix Pr) Λ := by
    rw [← S.homogenized_eq_homogenizedMatrix hLaw hΛ]
    exact S.homogenizedMatrixBounds hΛ
  have hCT := hCTf _ hsymm hA
  have hCg := hCgf _ hsymm hA
  have hH := hHf _ hsymm hA
  have hosc : ∀ x, CorrectorL2Above (fun e => (S.corrector e).potential a) x
      (latticeSupScale (Yl a) x) θc K := fun x r hr k => by
    have h := (hcorr x).2.1 r hr k
    rw [hcd k] at h
    exact h
  have hoscy : ∀ y, CorrectorOscillationAbove (fun e => (S.corrector e).potential a) y
      (latticeSupScale (Yl a) y) θc K := fun y r hr k => by
    have h := (hcorr y).1 r hr k
    rw [hcd k] at h
    exact h
  have hX1 : ∀ x, 1 ≤ latticeSupScale (Yl a) x := one_le_latticeSupScale hd hbdd hY1
  have hmain := hU S hP hDx hNA hφc hφg hX1 hC11 hosc hoscy hDφ hGD hCT hCg h870 hH (fun _ => rfl)
    hY1 hbE
  intro x y t ht hY r hr1 hr2
  have hEy : theorem820EnvelopeScale q (Yl a) y ≤ Real.sqrt t := (le_max_left _ _).trans hY
  have hst1 : 1 ≤ Real.sqrt t :=
    (hX1 y).trans ((latticeSupScale_le_envelopeScale hd hY1 hq1 (hbE y)).trans hEy)
  have ht1 : 1 ≤ t := by
    have h := mul_le_mul hst1 hst1 zero_le_one (by linarith)
    rw [Real.mul_self_sqrt ht.le, one_mul] at h
    exact h
  have hY₀ : Y₀ y a ≤ Real.sqrt (t / 2) := by
    have h := (le_max_right _ _).trans hY
    have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
    rw [Real.sqrt_div' t (by norm_num : (0 : ℝ) ≤ 2), le_div_iff₀ h2]
    linarith
  have hEx : theorem820EnvelopeScale q (Yl a) x ≤ r := (le_max_left _ _).trans hr1
  obtain ⟨hm, hb⟩ := hmain t x y ht1 hY₀ hEy r hEx hr2
  refine ⟨hm, hb.trans ?_⟩
  have hG0 : 0 ≤ gaussianDecay α t (x - y) := gaussianDecay_nonneg ht _
  have e : (Real.sqrt t)⁻¹ = t ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, neg_div, Real.rpow_neg ht.le]
  have hpow : t ^ (-κ) ≤ t ^ (-δ * ((d : ℝ) - σ)) := by
    refine Real.rpow_le_rpow_of_exponent_le ht1 ?_
    have : -δ * ((d : ℝ) - σ) = -(δ * ((d : ℝ) - σ)) := by ring
    rw [this]
    linarith
  rw [e]
  calc C * t ^ (-κ) * (t ^ (-(1 : ℝ) / 2) * gaussianDecay α t (x - y))
      = C * t ^ (-κ) * t ^ (-(1 : ℝ) / 2) * gaussianDecay α t (x - y) := by ring
    _ ≤ C * t ^ (-δ * ((d : ℝ) - σ)) * t ^ (-(1 : ℝ) / 2) * gaussianDecay α t (x - y) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow hC) (Real.rpow_nonneg ht.le _)) hG0

end QSH
