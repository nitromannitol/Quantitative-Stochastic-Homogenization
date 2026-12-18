import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma413Step4
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma413Inputs

/-!
# Lemma 4.13 by the printed Steps 1-4

Armstrong–Kuusi–Mourrat, Section 4.3, Lemma 4.13, (4.34) (pp. 135–138): under `Fluc(s, α)` with
`s ∈ (0, 2)` and `α ∈ (0, d/2]`, for every `x` and `r ≥ 1`,
`sup_{w ∈ A₁(x,r)} |∫ Φ_{x,r} (a - ā) ∇w| = O_s(C r^{-α})`.

The proof assembles Step 1 (`lemma_4_13_step_1_at`: the matrix `a_{x,r}` for `r ≥ r₀`), Step 2
(`lemma_4_13_step_2_at`, (4.37)), Step 3 (`lemma_4_13_step_3`, (4.40)) and Step 4
(`norm_expected_commutator_le_l413`, (4.44), and `lemma_4_13_step_4`, (4.42)): for `r ≥ r₀`,
`|∫ Φ_{x,r} (a - ā) ∇w| ≤ |∫ Φ_{x,r} (a - a_{x,r}) ∇w| + |a_{x,r} - ā|`; for `r ∈ [1, r₀)` the
estimate is the deterministic bound (4.15) (`commutatorSup_le`). The scale `r₀` is written out, so
that the constant is chosen before the law.

* `lemma_4_13_step_1_at`: Step 1 at an explicit `r₀ = max 1 (max ((56CΛ)^{1/μ}) (8BΛ))` (the scale
  of (4.28) in `exists_scale_expected_J_ge`).
* `lemma_4_13_at_law_l413`: for one law and `r ≥ r₀`, the supremum is at most `Z + C r^{-α}` with
  `Z = O_s(C r^{-α})`.
* `lemma_4_13_printed`: (4.34);
* `lemma_4_13`: Lemma 4.13, proved by `lemma_4_13_printed`.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

open BaseExponent

variable {d : ℕ} {Λ : ℝ}

/-- `7C r^{-μ} + B r^{-1} ≤ 1/(4Λ)` for `r ≥ max 1 (max ((56CΛ)^{1/μ}) (8BΛ))`. -/
theorem rate_le_of_scale_l413 {C B μ r : ℝ} (hC : 0 ≤ C) (hΛ : 0 < Λ) (hμ : 0 < μ)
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

variable {P : Measure (CoefficientField d Λ)}
  {J : CoefficientField d Λ → Vec d → ℝ → Vec d → Vec d → ℝ}

/-- **(4.28) at an explicit scale** (the `q`-part of `exists_scale_expected_J_ge`, with its `r₀`
written out): `E[J₁(Φ_{z,r}, 0, q)] ≥ ¼ q·ā⁻¹q` for `r ≥ max 1 (max ((56CΛ)^{1/μ}) (8BΛ))`. -/
theorem expected_J_ge_of_scale_l413 [IsProbabilityMeasure P] (hJ : IsBoundedJointVersion P J)
    {A : Mat d} (hA : HomogenizedMatrixBounds A Λ) (hsym : A.transpose = A) (hΛ : 1 ≤ Λ)
    {X : CoefficientField d Λ → Vec d → ℝ}
    (hXm : Measurable (Function.uncurry X)) (hX0 : ∀ a z, 0 ≤ X a z) {τ C' C μ : ℝ}
    (hX : ∀ z, OsBound P (fun a => X a z) τ C') (hC : 0 ≤ C) (hμ : 0 < μ)
    (hgood : ∀ z, ∀ᵐ a ∂P, ∀ r : ℝ, X a z ≤ r → ∀ p q : Vec d,
      |J1Heat a z r p q - homogenizedJ1 A p q| ≤
        7 * (C * r ^ (-μ)) * (euclideanNorm p ^ 2 + euclideanNorm q ^ 2))
    (z : Vec d) {r : ℝ}
    (hr : max 1 (max ((56 * C * Λ) ^ μ⁻¹) (8 * ((|Λ| + Λ + 2) * momentConstant τ * C') * Λ)) ≤ r)
    (q : Vec d) : (1 / 4) * dot q (A⁻¹.mulVec q) ≤ ∫ a, J a z r 0 q ∂P := by
  have hΛ0 : 0 < Λ := by linarith
  set B := (|Λ| + Λ + 2) * momentConstant τ * C' with hBdef
  have hr0 : 0 < r := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hr)
  have hE := rate_le_of_scale_l413 hC hΛ0 hμ hr
  set E := 7 * C * r ^ (-μ) + B * r⁻¹ with hEdef
  have hdot0 : ∀ v : Vec d, dot v 0 = 0 := fun v => by simp [dot]
  have hdot0' : ∀ v : Vec d, dot 0 v = 0 := fun v => by simp [dot]
  have hsq0 : euclideanSq (0 : Vec d) = 0 := by simp [euclideanSq, dot]
  have h := abs_integral_J_sub_homogenizedJ1_le_rpow hJ hA hΛ0.le hXm hX0 hX hC hgood z hr0 0 q
  rw [← hBdef, ← hEdef] at h
  have hh : homogenizedJ1 A 0 q = (1 / 2) * dot q (A⁻¹.mulVec q) := by
    simp only [homogenizedJ1, Matrix.mulVec_zero, hdot0, hdot0']
    ring
  rw [hh, hsq0, zero_add] at h
  have hs := euclideanSq_le_mul_dot_inv_mulVec hA hsym hΛ0.le q
  have hsq := euclideanSq_nonneg q
  have h1 : E * euclideanSq q ≤ (1 / 4) * dot q (A⁻¹.mulVec q) := by
    calc E * euclideanSq q ≤ 1 / (4 * Λ) * euclideanSq q := mul_le_mul_of_nonneg_right hE hsq
      _ ≤ 1 / (4 * Λ) * (Λ * dot q (A⁻¹.mulVec q)) := by gcongr
      _ = (1 / 4) * dot q (A⁻¹.mulVec q) := by field_simp
  linarith [(abs_le.1 h).1]

/-- **Lemma 4.13, Step 1 at an explicit `r₀`** (p. 135; the same proof as
`lemma_4_13_step_1`, with the scale of (4.28) written out): for
`r ≥ max 1 (max ((56CΛ)^{1/μ}) (8BΛ))` the expected gradient matrix is invertible and (4.36)
`|a_{z,r} - ā| ≤ C r^{-min(μ, 1)}` holds. -/
theorem lemma_4_13_step_1_at [IsProbabilityMeasure P] (hJ : IsBoundedJointVersion P J)
    (hQ : IsQuadraticInLoads P J) {A : Mat d} (hA : HomogenizedMatrixBounds A Λ)
    (hsym : A.transpose = A) (hΛ : 1 ≤ Λ) {X : CoefficientField d Λ → Vec d → ℝ}
    (hXm : Measurable (Function.uncurry X)) (hX0 : ∀ a z, 0 ≤ X a z) {τ C' C μ : ℝ}
    (hX : ∀ z, OsBound P (fun a => X a z) τ C') (hC : 0 ≤ C) (hC' : 0 ≤ C') (hμ : 0 < μ)
    (hgood : ∀ z, ∀ᵐ a ∂P, ∀ r : ℝ, X a z ≤ r → ∀ p q : Vec d,
      |J1Heat a z r p q - homogenizedJ1 A p q| ≤
        7 * (C * r ^ (-μ)) * (euclideanNorm p ^ 2 + euclideanNorm q ^ 2))
    (z : Vec d) {r : ℝ}
    (hr : max 1 (max ((56 * C * Λ) ^ μ⁻¹) (8 * ((|Λ| + Λ + 2) * momentConstant τ * C') * Λ)) ≤ r) :
    IsUnit (expectedGradMatrix P J z r).det ∧
      ∀ v : Vec d, euclideanNorm ((lemma413Matrix P J z r - A).mulVec v) ≤
        24 * d * Λ * (1 + Λ) * (7 * C + (|Λ| + Λ + 2) * momentConstant τ * C') *
          r ^ (-min μ 1) * euclideanNorm v := by
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hΛ0 : 0 < Λ := by linarith
  have hB : 0 ≤ (|Λ| + Λ + 2) * momentConstant τ * C' := by
    have := momentConstant_pos τ
    positivity
  have hE0 : 0 ≤ 7 * C * r ^ (-μ) + (|Λ| + Λ + 2) * momentConstant τ * C' * r⁻¹ := by
    have := Real.rpow_nonneg hr0.le (-μ)
    positivity
  have herr := fun p q =>
    abs_integral_J_sub_homogenizedJ1_le_rpow hJ hA hΛ0.le hXm hX0 hX hC hgood z hr0 p q
  have h428' : ∀ q : Vec d, 1 / 4 * dot q (A⁻¹.mulVec q) ≤ ∫ a, J a z r 0 q ∂P :=
    fun q => expected_J_ge_of_scale_l413 hJ hA hsym hΛ hXm hX0 hX hC hμ hgood z hr q
  have hdet := (isUnit_det_expectedGradMatrix hJ hQ hA hsym hΛ0 z hr0 h428').1
  refine ⟨hdet, fun v => ?_⟩
  refine (lemma413Matrix_sub_le hJ hQ hA hsym hΛ z hr0 hE0 h428' herr v).trans ?_
  have h1 : r ^ (-μ) ≤ r ^ (-min μ 1) :=
    Real.rpow_le_rpow_of_exponent_le hr1 (neg_le_neg (min_le_left _ _))
  have h2 : r⁻¹ ≤ r ^ (-min μ 1) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hr1 (neg_le_neg (min_le_right _ _))
  have hEle : 7 * C * r ^ (-μ) + (|Λ| + Λ + 2) * momentConstant τ * C' * r⁻¹ ≤
      (7 * C + (|Λ| + Λ + 2) * momentConstant τ * C') * r ^ (-min μ 1) := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 7 * C)
    have := mul_le_mul_of_nonneg_left h2 hB
    linarith
  have hK : (0 : ℝ) ≤ 24 * d * Λ * (1 + Λ) := by positivity
  have hv0 := euclideanNorm_nonneg v
  calc 24 * d * Λ * (1 + Λ) * (7 * C * r ^ (-μ) +
        (|Λ| + Λ + 2) * momentConstant τ * C' * r⁻¹) * euclideanNorm v
      ≤ 24 * d * Λ * (1 + Λ) * ((7 * C + (|Λ| + Λ + 2) * momentConstant τ * C') *
          r ^ (-min μ 1)) * euclideanNorm v :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEle hK) hv0
    _ = _ := by ring

/-- `|M v| ≤ (K + Λ)|v|` from `|(M - A) v| ≤ K r^{-ε} |v|`, `r ≥ 1`, `|A v| ≤ Λ |v|` (the bound
`|a_{x,r}| ≤ Λ + K` used in Steps 2-4, fill). -/
theorem norm_mulVec_le_of_sub_le_l413 {M A : Mat d} {K r ε : ℝ} (hK : 0 ≤ K) (hr : 1 ≤ r)
    (hε : 0 ≤ ε) (hA : ∀ v : Vec d, euclideanNorm (A.mulVec v) ≤ Λ * euclideanNorm v)
    (h : ∀ v : Vec d, euclideanNorm ((M - A).mulVec v) ≤ K * r ^ (-ε) * euclideanNorm v)
    (v : Vec d) : euclideanNorm (M.mulVec v) ≤ (K + Λ) * euclideanNorm v := by
  have hrp : r ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith)
  have e : M.mulVec v = (M - A).mulVec v + A.mulVec v := by
    rw [Matrix.sub_mulVec, sub_add_cancel]
  rw [e]
  refine (euclideanNorm_add_le _ _).trans ?_
  have h1 := h v
  have h2 := hA v
  have h3 : K * r ^ (-ε) * euclideanNorm v ≤ K * euclideanNorm v :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK hrp) (euclideanNorm_nonneg v)
  linarith

/-- The triangle inequality `|∫ Φ (a - A) g| ≤ |∫ Φ (a - M) g| + δ` for `|(M - A) v| ≤ δ |v|` and
`‖g‖_{L²(Φ)} ≤ 1`, since `∫ Φ (a - A) g - ∫ Φ (a - M) g = (M - A) ∫ Φ g` and `|∫ Φ g| ≤ 1`. -/
theorem norm_integral_commutator_sub_le_l413 (a : CoefficientField d Λ) {z : Vec d} {r : ℝ}
    (hr : 0 < r) {A M : Mat d} {δ : ℝ} (hδ : 0 ≤ δ)
    (hMA : ∀ v : Vec d, euclideanNorm ((M - A).mulVec v) ≤ δ * euclideanNorm v)
    {g : Vec d → Vec d} (hg : AEMeasurable g volume)
    (hint : Integrable (fun x => heatKernel z r x * euclideanNorm (g x) ^ 2))
    (hE : Real.sqrt (∫ x, heatKernel z r x * euclideanNorm (g x) ^ 2) ≤ 1) :
    euclideanNorm (∫ x, heatKernel z r x • ((a x - A).mulVec (g x))) ≤
      euclideanNorm (∫ x, heatKernel z r x • ((a x - M).mulVec (g x))) + δ := by
  have h0 := heatKernel_nonneg z r
  have hΦ := integrable_heatKernel z hr
  have hG2 : Integrable (fun x => heatKernel z r x * euclideanSq (g x)) := by
    simpa only [euclideanNorm_sq] using hint
  have h1 := integrable_mask_smul h0 hΦ hg hG2
  have h2 := integrable_mask_smul h0 hΦ (aemeasurable_mulVec a hg)
    (integrable_mask_mul_euclideanSq_mulVec a h0 hΦ hg hG2)
  rw [integral_heatKernel_smul_sub_mulVec_l413 A h1 h2,
    integral_heatKernel_smul_sub_mulVec_l413 M h1 h2]
  have heq : (∫ x, heatKernel z r x • (a x).mulVec (g x)) -
      A.mulVec (∫ x, heatKernel z r x • g x) =
      ((∫ x, heatKernel z r x • (a x).mulVec (g x)) - M.mulVec (∫ x, heatKernel z r x • g x)) +
        (M - A).mulVec (∫ x, heatKernel z r x • g x) := by
    rw [Matrix.sub_mulVec]
    abel
  rw [heq]
  refine (euclideanNorm_add_le _ _).trans (add_le_add le_rfl ?_)
  have hJ : euclideanNorm (∫ x, heatKernel z r x • g x) ≤ 1 * 1 :=
    norm_integral_heatKernel_smul_le_l413 hr hg hint hE zero_le_one
      (fun x => (one_mul _).symm.le)
  refine (hMA _).trans ?_
  nlinarith [euclideanNorm_nonneg (∫ x, heatKernel z r x • g x)]

/-- **Lemma 4.13 above `r₀`, for one law**, with Lemma 3.23 at the rate `r^{-β}`, `α ≤ β`
(Proposition 4.11 extension; `lemma_4_13_step_4_rate`). -/
theorem lemma_4_13_at_law_rate_l413 (hd : 2 ≤ d) (hΛ : 1 < Λ) {s α CF : ℝ} (hs0 : 0 < s)
    (hα0 : 0 < α) (hCF : 0 < CF) (hP : LawHypotheses P) (S : HomogenizationData P)
    (hJ : IsBoundedJointVersion P J) (hF : FlucEstimateAt P J s α CF)
    {CE β : ℝ} (hCE : 0 < CE) (hE : ExpectedAveragesEstimateAt P S β CE) (hαd : α ≤ β)
    {CR μ : ℝ} (hCR : 0 < CR) (hμ : 0 < μ) (hrate : GaussianCorrectorRate P S (s * α) CR μ)
    {C₁₇ : ℝ} (hC₁₇ : 0 < C₁₇)
    (h17 : ∀ x : Vec d, ∃ X : CoefficientField d Λ → ℝ, OsBound P X 1 C₁₇ ∧ (∀ a, 0 ≤ X a) ∧
      ∀ᵐ a ∂P, ∀ r : ℝ, 1 ≤ r → ∀ ξ : Vec d,
        Integrable (fun y => heatKernel x r y * euclideanNorm (correctedField S a ξ y) ^ 2) ∧
        Real.sqrt (∫ y, heatKernel x r y * euclideanNorm (correctedField S a ξ y) ^ 2) ≤
          X a * euclideanNorm ξ)
    {K₈₆ CY : ℝ} (hK₈₆ : 0 < K₈₆)
    (h86 : ∀ x : Vec d, ∃ Y : CoefficientField d Λ → ℝ, OsBound P Y (s * α) CY ∧
      (∀ a, 1 ≤ Y a) ∧ ∀ e : Vec d, euclideanNorm e = 1 → ∀ᵐ a ∂P, ∀ r : ℝ, Y a ≤ r →
        ∫ y, heatKernel x r y * euclideanNorm (correctedField S a e y) ^ 2 ≤ K₈₆)
    {CX K₀ K₂ K₃ κ R : ℝ}
    (hCX : CX = 2 ^ (s * α)⁻¹ * max CR (max 1 ((5 * CR) ^ μ⁻¹) / Real.log 2 ^ (s * α)⁻¹))
    (hK₀ : K₀ = 24 * d * Λ * (1 + Λ) *
      (7 * CR + (|Λ| + Λ + 2) * momentConstant (s * α) * CX) + Λ)
    (hK₂ : K₂ = (2 * (2 : ℝ) ^ s⁻¹) ^ d * (2 * (2 : ℝ) ^ s⁻¹ * (1 + K₀)) *
      (((2 * (2 : ℝ) ^ (s / 2)⁻¹) ^ d * 8 ^ 2) ^ (1 / 2 : ℝ) * ((2 * (2 : ℝ) ^ s⁻¹) ^ 2 * CF)))
    (hK₃ : K₃ = 2 * (2 : ℝ) ^ s⁻¹ * (Real.sqrt 2 * Λ * ((2 * (2 : ℝ) ^ s⁻¹) ^ d * K₂) +
      (Λ + K₀) * CX ^ α))
    (hκ : κ = Real.sqrt d * (Real.sqrt K₈₆ * (K₃ * osMomentFactor_l413 s) +
      (Λ + K₀) * (C₁₇ * CY ^ α * osMomentFactor_l413 (1 * (s * α / α) / (1 + s * α / α)))))
    (hR : R = max (max 1 (max ((56 * CR * Λ) ^ μ⁻¹)
      (8 * ((|Λ| + Λ + 2) * momentConstant (s * α) * CX) * Λ)))
      (max ((7 * CR / (1 / (4 * Λ))) ^ μ⁻¹) ((CR / (1 / 4)) ^ μ⁻¹)))
    (z : Vec d) {r : ℝ} (hr : R ≤ r) :
    ∃ Z : CoefficientField d Λ → ℝ, OsBound P Z s (K₃ * r ^ (-α)) ∧ (∀ a, 0 ≤ Z a) ∧
      ∀ᵐ a ∂P, commutatorSup a S.homogenized z r ≤
        Z a + Real.sqrt d * (((K₀ + 1) * CE + κ) * r ^ (-α)) := by
  have hΛ1 : 1 ≤ Λ := hΛ.le
  have hΛ0 : 0 < Λ := by linarith
  have hσ0 : 0 < s * α := mul_pos hs0 hα0
  have : IsProbabilityMeasure P := hP.1
  have hA := S.homogenizedMatrixBounds hΛ0.le
  have hsym := S.symmetric
  have hspan := ae_gradientsOfA1AreCorrected_of_liouville firstOrderLiouville_printed hd hΛ hP S
  have hen := hasGaussianCorrectorEnergy_of_lawHypotheses hd hΛ hP S
  have hQ := isQuadraticInLoads_of_lawHypotheses hd hΛ hP S hJ
  -- Proposition 4.3 and its scale
  obtain ⟨X, hXm, hX1, hX⟩ := proposition43_at S hA hspan hσ0 hμ hrate
  have hX0 : ∀ a z, 0 ≤ X a z := fun a z => zero_le_one.trans (hX1 a z)
  have hXos : ∀ z, OsBound P (fun a => X a z) (s * α) CX := fun z => by
    rw [hCX]
    exact (hX z).1
  have hgood : ∀ z, ∀ᵐ a ∂P, ∀ r : ℝ, X a z ≤ r → ∀ p q : Vec d,
      |J1Heat a z r p q - homogenizedJ1 S.homogenized p q| ≤
        7 * (CR * r ^ (-μ)) * (euclideanNorm p ^ 2 + euclideanNorm q ^ 2) := fun z => (hX z).2
  have hCX0 : 0 < CX := (hXos z).scale_pos
  have hm := momentConstant_pos (s * α)
  have hK₀0 : 0 < K₀ := by rw [hK₀]; positivity
  have hK₂0 : 0 < K₂ := by rw [hK₂]; positivity
  have hK₃0 : 0 < K₃ := by rw [hK₃]; positivity
  set R₁ : ℝ := max 1 (max ((56 * CR * Λ) ^ μ⁻¹)
    (8 * ((|Λ| + Λ + 2) * momentConstant (s * α) * CX) * Λ)) with hR₁
  have hR₁1 : 1 ≤ R₁ := le_max_left _ _
  have hRR₁ : R₁ ≤ R := by rw [hR]; exact le_max_left _ _
  -- Step 1, and `|a_{x,r}| ≤ K₀`
  have hstep1 := fun (z' : Vec d) (r' : ℝ) (h : R₁ ≤ r') =>
    lemma_4_13_step_1_at hJ hQ hA hsym hΛ1 hXm hX0 hXos hCR.le hCX0.le hμ hgood z' h
  have hM0 : ∀ (z' : Vec d) (r' : ℝ), R₁ ≤ r' → ∀ v : Vec d,
      euclideanNorm ((lemma413Matrix P J z' r').mulVec v) ≤ K₀ * euclideanNorm v := by
    intro z' r' h v
    rw [hK₀]
    exact norm_mulVec_le_of_sub_le_l413 (by positivity) (hR₁1.trans h)
      (le_min hμ.le zero_le_one) (euclideanNorm_homogenized_mulVec_le hsym hA hΛ0.le)
      (hstep1 z' r' h).2 v
  -- Step 2, (4.37)
  have h2 : ∀ (z' : Vec d) (r' : ℝ), R₁ ≤ r' → ∀ q : Vec d, euclideanNorm q ≤ 1 →
      OsBound P (fun a => euclideanNorm (fluxPolarizationVectorOf J a z' r' 0 q -
        (lemma413Matrix P J z' r').mulVec (polarizationVectorOf J a z' r' 0 q))) s
        (K₂ * r' ^ (-α)) := by
    intro z' r' h q hq
    rw [hK₂]
    exact lemma_4_13_step_2_at hJ hQ hs0 hCF hF z' (hR₁1.trans h) (hstep1 z' r' h).1 hK₀0
      (hM0 z' r' h) q hq
  -- Step 3, (4.40)
  have hr' := hr
  rw [hR] at hr'
  have hr3 : max R₁ ((7 * CR / (1 / (4 * Λ))) ^ μ⁻¹) ≤ r :=
    max_le (hRR₁.trans hr) ((le_max_left _ _).trans ((le_max_right _ _).trans hr'))
  obtain ⟨Z, hZ, hZ0, hZw⟩ := lemma_4_13_step_3 S (ae_j1Structure hd hΛ hP S)
    (ae_j1Mask_heatKernel hd hΛ hP S) hJ hQ hA hΛ1 hX0 hs0 hα0 hCX0 hXos hCR.le hμ hgood hR₁1
    hK₀0.le hK₂0 hM0 h2 z hr3
  rw [← hK₃] at hZ
  -- Step 4, (4.44) and (4.42)
  have hr1 : 1 ≤ r := hR₁1.trans (hRR₁.trans hr)
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hMr := hM0 z r (hRR₁.trans hr)
  -- the scale of Step 4: Lemma 3.17 translated to `z`, where (3.86) gives the energy bound
  obtain ⟨Y, hYos, hY1, hYae⟩ := h86 z
  have hY0 : ∀ a, 0 ≤ Y a := fun a => zero_le_one.trans (hY1 a)
  have hCY0 : 0 < CY := hYos.scale_pos
  obtain ⟨X17, hX17, hX170, hX17ae⟩ := h17 z
  have hm1 := osMomentFactor_l413_pos s
  have hm2 := osMomentFactor_l413_pos (1 * (s * α / α) / (1 + s * α / α))
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have h44 : ∀ i : Fin d, euclideanNorm ((∫ a, fluxAverage S a z r (unitVector i) ∂P) -
      (lemma413Matrix P J z r).mulVec (∫ a, gradientAverage S a z r (unitVector i) ∂P)) ≤
      κ * r ^ (-α) := by
    intro i
    obtain ⟨hGi, hFi, -⟩ := hE z r hr1 (unitVector i)
    have hYg : ∀ᵐ a ∂P, Y a ≤ r → ∫ y, heatKernel z r y *
        euclideanNorm (correctedField S a (unitVector i) y) ^ 2 ≤ K₈₆ := by
      filter_upwards [hYae (unitVector i) (euclideanNorm_unitVector i)] with a ha hle
      exact ha r hle
    have h := norm_expected_commutator_le_l413 S hen hspan hΛ1 z hr1 hK₀0.le hMr
      (euclideanNorm_unitVector i) hGi hFi hZ hZ0 hZw hK₈₆ hYos hY0 hα0 hYg hX17 hX170
      (by filter_upwards [hX17ae] with a ha; exact ha r hr1 (unitVector i))
    refine h.trans (le_of_eq ?_)
    rw [hκ, Real.div_rpow hCY0.le hr0.le, Real.rpow_neg hr0.le]
    ring
  have hMA := lemma_4_13_step_4_rate S hCE.le hE hαd z hr1 hK₀0.le hκ0 hMr h44
  -- the conclusion above `R`
  refine ⟨Z, hZ, hZ0, ?_⟩
  filter_upwards [hZw] with a hZa
  have hδ0 : 0 ≤ Real.sqrt d * (((K₀ + 1) * CE + κ) * r ^ (-α)) := by positivity
  refine Real.sSup_le (fun e he => ?_) (add_nonneg (hZ0 a) hδ0)
  obtain ⟨w, hint, hE1, rfl⟩ := he
  exact (norm_integral_commutator_sub_le_l413 a hr0 hδ0 hMA w.aemeasurable_grad hint hE1).trans
    (add_le_add (hZa w hint hE1) le_rfl)

/-- **Lemma 4.13 above `r₀`, for one law** (pp. 135–138): with the inputs of Proposition 3.21 at
the exponent `sα` (constant `C_R`, rate `μ`), Lemma 3.23 (`C_E`), (3.87) (`C₁₇`) and (3.86) at the
scale of Lemma 3.17 translated to `z` (`∫ Φ_{z,r} |e + ∇φ_e|² ≤ K` for `r ≥ 𝒴`, `𝒴 = O_{sα}(C_Y)`,
`integral_heatKernel_mul_sq_correctedField_le_l413`), for every `z` and `r ≥ R`,
`H_r(z) ≤ Z + √d((K₀ + 1)C_E + κ) r^{-α}` almost surely with `Z = O_s(K₃ r^{-α})`. The constants
are given by explicit formulas in `d, Λ, s, α, C_F, C_R, μ, C_E, C₁₇, K, C_Y`. -/
theorem lemma_4_13_at_law_l413 (hd : 2 ≤ d) (hΛ : 1 < Λ) {s α CF : ℝ} (hs0 : 0 < s)
    (hα0 : 0 < α) (hαd : α ≤ d) (hCF : 0 < CF) (hP : LawHypotheses P) (S : HomogenizationData P)
    (hJ : IsBoundedJointVersion P J) (hF : FlucEstimateAt P J s α CF)
    {CE : ℝ} (hCE : 0 < CE) (hE : ExpectedAveragesEstimateAt P S d CE)
    {CR μ : ℝ} (hCR : 0 < CR) (hμ : 0 < μ) (hrate : GaussianCorrectorRate P S (s * α) CR μ)
    {C₁₇ : ℝ} (hC₁₇ : 0 < C₁₇)
    (h17 : ∀ x : Vec d, ∃ X : CoefficientField d Λ → ℝ, OsBound P X 1 C₁₇ ∧ (∀ a, 0 ≤ X a) ∧
      ∀ᵐ a ∂P, ∀ r : ℝ, 1 ≤ r → ∀ ξ : Vec d,
        Integrable (fun y => heatKernel x r y * euclideanNorm (correctedField S a ξ y) ^ 2) ∧
        Real.sqrt (∫ y, heatKernel x r y * euclideanNorm (correctedField S a ξ y) ^ 2) ≤
          X a * euclideanNorm ξ)
    {K₈₆ CY : ℝ} (hK₈₆ : 0 < K₈₆)
    (h86 : ∀ x : Vec d, ∃ Y : CoefficientField d Λ → ℝ, OsBound P Y (s * α) CY ∧
      (∀ a, 1 ≤ Y a) ∧ ∀ e : Vec d, euclideanNorm e = 1 → ∀ᵐ a ∂P, ∀ r : ℝ, Y a ≤ r →
        ∫ y, heatKernel x r y * euclideanNorm (correctedField S a e y) ^ 2 ≤ K₈₆)
    {CX K₀ K₂ K₃ κ R : ℝ}
    (hCX : CX = 2 ^ (s * α)⁻¹ * max CR (max 1 ((5 * CR) ^ μ⁻¹) / Real.log 2 ^ (s * α)⁻¹))
    (hK₀ : K₀ = 24 * d * Λ * (1 + Λ) *
      (7 * CR + (|Λ| + Λ + 2) * momentConstant (s * α) * CX) + Λ)
    (hK₂ : K₂ = (2 * (2 : ℝ) ^ s⁻¹) ^ d * (2 * (2 : ℝ) ^ s⁻¹ * (1 + K₀)) *
      (((2 * (2 : ℝ) ^ (s / 2)⁻¹) ^ d * 8 ^ 2) ^ (1 / 2 : ℝ) * ((2 * (2 : ℝ) ^ s⁻¹) ^ 2 * CF)))
    (hK₃ : K₃ = 2 * (2 : ℝ) ^ s⁻¹ * (Real.sqrt 2 * Λ * ((2 * (2 : ℝ) ^ s⁻¹) ^ d * K₂) +
      (Λ + K₀) * CX ^ α))
    (hκ : κ = Real.sqrt d * (Real.sqrt K₈₆ * (K₃ * osMomentFactor_l413 s) +
      (Λ + K₀) * (C₁₇ * CY ^ α * osMomentFactor_l413 (1 * (s * α / α) / (1 + s * α / α)))))
    (hR : R = max (max 1 (max ((56 * CR * Λ) ^ μ⁻¹)
      (8 * ((|Λ| + Λ + 2) * momentConstant (s * α) * CX) * Λ)))
      (max ((7 * CR / (1 / (4 * Λ))) ^ μ⁻¹) ((CR / (1 / 4)) ^ μ⁻¹)))
    (z : Vec d) {r : ℝ} (hr : R ≤ r) :
    ∃ Z : CoefficientField d Λ → ℝ, OsBound P Z s (K₃ * r ^ (-α)) ∧ (∀ a, 0 ≤ Z a) ∧
      ∀ᵐ a ∂P, commutatorSup a S.homogenized z r ≤
        Z a + Real.sqrt d * (((K₀ + 1) * CE + κ) * r ^ (-α)) :=
  lemma_4_13_at_law_rate_l413 hd hΛ hs0 hα0 hCF hP S hJ hF hCE hE hαd hCR hμ hrate hC₁₇ h17 hK₈₆
    h86 hCX hK₀ hK₂ hK₃ hκ hR z hr

/-- **The expectations (1) at the rate `r^{-β}`** (Proposition 4.11 extension): from
`UniformGaussianInputs`, for every `β > 0`, the homogenization data of each law also satisfy
`ExpectedAveragesEstimateAt` at the rate `r^{-β}`, with a constant chosen before the law, by the
argument of `uniformGaussianInputs_of_rate_heat` (`periodizationError_le_rpow` at `β`). -/
theorem UniformGaussianInputs.expectedAverages_rpow (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hG : UniformGaussianInputs d Λ) {β : ℝ} (hβ : 0 < β) :
    ∃ (C μ : ℝ → ℝ) (CE : ℝ), 0 < CE ∧ (∀ τ : ℝ, 0 < τ → τ < d → 0 < C τ ∧ 0 < μ τ) ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∃ S : HomogenizationData P,
        ExpectedAveragesEstimateAt P S β CE ∧
          ∀ τ : ℝ, 0 < τ → τ < d → GaussianCorrectorRate P S τ (C τ) (μ τ) := by
  obtain ⟨C, μ, _CE, _Ck, -, hCμ, hG'⟩ := hG
  have hd0 : 0 < d := by omega
  have h1d : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨hC1, hμ1⟩ := hCμ 1 one_pos h1d
  obtain ⟨Cβ, hCβ, hCβb⟩ := periodizationError_le_rpow (d := d) hβ
  set CN : ℝ := gaussianRateEnergyScale 1 (C 1) Λ with hCN
  have hCN0 : 0 < CN :=
    lt_max_of_lt_left (mul_pos (Real.rpow_pos_of_pos two_pos _) (lt_max_of_lt_left hC1))
  have hc0 : 0 < (cellHeatLower d)⁻¹ := inv_pos.mpr (cellHeatLower_pos d)
  have hm : 0 ≤ momentConstant (1 / d) * CN ^ (d : ℝ) :=
    mul_nonneg (momentConstant_pos _).le (Real.rpow_nonneg hCN0.le _)
  refine ⟨C, μ, ((d : ℝ) + 1) * Cβ * (cellHeatLower d)⁻¹ * (Λ + 1) *
    (1 + CN * (1 + momentConstant (1 / d) * CN ^ (d : ℝ))), by positivity, hCμ, fun P hP => ?_⟩
  have := hP.1
  obtain ⟨S, -, -, hS⟩ := hG' P hP
  have hA := S.homogenizedMatrixBounds hΛ0
  have hN := (gaussianEnergyBound_of_rate_at S (fun ξ => (hA ξ).2) one_pos hμ1.le
    (hS 1 one_pos h1d)).2
  exact ⟨S, expectedAveragesEstimateAt_of_energy_and_rate hd0 hP S hΛ0 hN hμ1 (hS 1 one_pos h1d)
    hCβ hCβb, hS⟩

/-- **Lemma 4.13**, (4.34), by the printed Steps 1-4, for `α < d/s` (Proposition 4.11 extension):
Step 3 needs `sα < d` only; Step 4 takes (4.43) at the rate `r^{-β}`, `β = max(d, α)`
(`UniformGaussianInputs.expectedAverages_rpow`). -/
theorem lemma_4_13_printed_ext (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s α CF : ℝ} (hs0 : 0 < s)
    (hα0 : 0 < α) (hαs : α < (d : ℝ) / s) (hCF : 0 < CF) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ (z : Vec d) (r : ℝ), 1 ≤ r →
          AEOsBound P (fun a => commutatorSup a (homogenizedMatrix P) z r) s (C * r ^ (-α)) := by
  obtain ⟨Cg, μg, CE, hCE, hCμ, hG⟩ := (uniformGaussianInputs_holds hd hΛ).expectedAverages_rpow
    hd hΛ (β := max (d : ℝ) α) (lt_max_of_lt_right hα0)
  obtain ⟨C₁₇, hC₁₇, h17⟩ := lemma_4_17_corrected_energy hd hΛ (s := 1) one_pos one_lt_two
  have hΛ0 : 0 < Λ := by linarith
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hαd : α ≤ max (d : ℝ) α := le_max_right _ _
  have hσ0 : 0 < s * α := mul_pos hs0 hα0
  have hσd : s * α < d := (lt_div_iff₀' hs0).mp hαs
  obtain ⟨hCR, hμ⟩ := hCμ (s * α) hσ0 hσd
  obtain ⟨K₈₆, hK₈₆, h86⟩ := integral_heatKernel_mul_sq_correctedField_le_l413 hd hΛ
  obtain ⟨CY, hCY, h86'⟩ := h86 (s * α) hσ0 hσd
  set CR := Cg (s * α) with hCRdef
  set μ := μg (s * α) with hμdef
  set CX : ℝ := 2 ^ (s * α)⁻¹ * max CR (max 1 ((5 * CR) ^ μ⁻¹) / Real.log 2 ^ (s * α)⁻¹)
    with hCX
  have hCX0 : 0 < CX := mul_pos (by positivity) (lt_max_of_lt_left hCR)
  have hm := momentConstant_pos (s * α)
  set K₀ : ℝ := 24 * d * Λ * (1 + Λ) *
    (7 * CR + (|Λ| + Λ + 2) * momentConstant (s * α) * CX) + Λ with hK₀
  have hK₀0 : 0 < K₀ := by positivity
  set K₂ : ℝ := (2 * (2 : ℝ) ^ s⁻¹) ^ d * (2 * (2 : ℝ) ^ s⁻¹ * (1 + K₀)) *
    (((2 * (2 : ℝ) ^ (s / 2)⁻¹) ^ d * 8 ^ 2) ^ (1 / 2 : ℝ) * ((2 * (2 : ℝ) ^ s⁻¹) ^ 2 * CF))
    with hK₂
  have hK₂0 : 0 < K₂ := by positivity
  set K₃ : ℝ := 2 * (2 : ℝ) ^ s⁻¹ * (Real.sqrt 2 * Λ * ((2 * (2 : ℝ) ^ s⁻¹) ^ d * K₂) +
    (Λ + K₀) * CX ^ α) with hK₃
  have hK₃0 : 0 < K₃ := by positivity
  have hm1 := osMomentFactor_l413_pos s
  have hm2 := osMomentFactor_l413_pos (1 * (s * α / α) / (1 + s * α / α))
  set κ : ℝ := Real.sqrt d * (Real.sqrt K₈₆ * (K₃ * osMomentFactor_l413 s) +
    (Λ + K₀) * (C₁₇ * CY ^ α * osMomentFactor_l413 (1 * (s * α / α) / (1 + s * α / α))))
    with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set R : ℝ := max (max 1 (max ((56 * CR * Λ) ^ μ⁻¹)
    (8 * ((|Λ| + Λ + 2) * momentConstant (s * α) * CX) * Λ)))
    (max ((7 * CR / (1 / (4 * Λ))) ^ μ⁻¹) ((CR / (1 / 4)) ^ μ⁻¹)) with hR
  have hR1 : 1 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  set L : ℝ := Real.log 2 ^ s⁻¹ with hL
  have hL0 : 0 < L := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  set δ : ℝ := Real.sqrt d * ((K₀ + 1) * CE + κ) with hδ
  have hδ0 : 0 < δ :=
    mul_pos (Real.sqrt_pos.mpr (by linarith)) (by positivity)
  refine ⟨2 * (2 : ℝ) ^ s⁻¹ * (K₃ + δ / L) + 2 * Λ * R ^ α / L, by positivity,
    fun P hP J hJ hF z r hr => ?_⟩
  have := hP.1
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  obtain ⟨S, hE, hrate⟩ := hG P hP
  have hA := S.homogenizedMatrixBounds hΛ0.le
  have hspan := ae_gradientsOfA1AreCorrected_of_liouville firstOrderLiouville_printed hd hΛ hP S
  have hen := hasGaussianCorrectorEnergy_of_lawHypotheses hd hΛ hP S
  rw [← S.homogenized_eq_homogenizedMatrix hP hΛ0.le]
  have hmeas := aemeasurable_commutatorSup (z := z) S S.symmetric hA hΛ0.le hr0 hspan hen
  by_cases hlow : r < R
  · -- the range `[1, r₀)`: the deterministic bound (4.15)
    have hc : 0 < 2 * Λ * (R / r) ^ α := by positivity
    have hos := osBound_of_le_const (P := P) measurable_const hs0 hc
      (Eventually.of_forall fun _ => le_rfl)
    have hscale : 2 * Λ * (R / r) ^ α / Real.log 2 ^ s⁻¹ ≤
        (2 * (2 : ℝ) ^ s⁻¹ * (K₃ + δ / L) + 2 * Λ * R ^ α / L) * r ^ (-α) := by
      have h1 : 0 ≤ 2 * (2 : ℝ) ^ s⁻¹ * (K₃ + δ / L) * r ^ (-α) := by positivity
      have e : 2 * Λ * (R / r) ^ α / Real.log 2 ^ s⁻¹ = 2 * Λ * R ^ α / L * r ^ (-α) := by
        rw [Real.div_rpow hR0.le hr0.le, Real.rpow_neg hr0.le, hL]
        ring
      rw [e, add_mul]
      exact le_add_of_nonneg_left h1
    refine ((hos.mono_scale hscale).aeOsBound_of_ae_eq (EventuallyEq.refl _ _)).of_le_ae
      hmeas (Eventually.of_forall fun a => ?_)
    show commutatorSup a S.homogenized z r ≤ 2 * Λ * (R / r) ^ α
    have hcap := commutatorSup_le a S.symmetric hA hΛ0.le z hr0
    have h1r : 1 ≤ (R / r) ^ α :=
      Real.one_le_rpow (by rw [le_div_iff₀ hr0, one_mul]; exact hlow.le) hα0.le
    exact hcap.trans (le_mul_of_one_le_right (by positivity) h1r)
  · -- the range `r ≥ r₀`: Steps 1-4
    have hRr : R ≤ r := not_lt.mp hlow
    obtain ⟨Z, hZ, -, hZae⟩ := lemma_4_13_at_law_rate_l413 hd hΛ hs0 hα0 hCF hP S hJ hF hCE hE hαd
      hCR hμ (hrate (s * α) hσ0 hσd) hC₁₇ (h17 P hP S) hK₈₆ (h86' P hP S) hCX hK₀ hK₂ hK₃ hκ hR z
      hRr
    have hc : 0 < δ * r ^ (-α) := by positivity
    have hM := osBound_add_le_sum hZ (osBound_of_le_const (P := P) measurable_const hs0 hc
      (Eventually.of_forall fun _ => le_rfl))
    have hscale : 2 * (2 : ℝ) ^ s⁻¹ * (K₃ * r ^ (-α) + δ * r ^ (-α) / Real.log 2 ^ s⁻¹) ≤
        (2 * (2 : ℝ) ^ s⁻¹ * (K₃ + δ / L) + 2 * Λ * R ^ α / L) * r ^ (-α) := by
      have h2 : 0 ≤ 2 * Λ * R ^ α / L * r ^ (-α) := by positivity
      have e : 2 * (2 : ℝ) ^ s⁻¹ * (K₃ * r ^ (-α) + δ * r ^ (-α) / Real.log 2 ^ s⁻¹) =
          2 * (2 : ℝ) ^ s⁻¹ * (K₃ + δ / L) * r ^ (-α) := by
        rw [hL]
        ring
      rw [e, add_mul]
      exact le_add_of_nonneg_right h2
    refine ((hM.mono_scale hscale).aeOsBound_of_ae_eq (EventuallyEq.refl _ _)).of_le_ae
      hmeas ?_
    filter_upwards [hZae] with a ha
    show commutatorSup a S.homogenized z r ≤ Z a + δ * r ^ (-α)
    rw [hδ]
    exact ha.trans (le_of_eq (by ring))

/-- **Lemma 4.13**, (4.34), by the printed Steps 1-4 (pp. 135–138): under `Fluc(s, α)` (for a
bounded jointly measurable version `J` of `J₁`, with constant `C_F`), for every `z` and `r ≥ 1`,
`sup_{u ∈ A₁(z,r)} |∫_{Φ_{z,r}} (a − ā)∇u| = O_s(C r^{-α})`, with `C` chosen before the law. For
`r ≥ r₀` this is (4.40) and (4.42) (`lemma_4_13_at_law_l413`); for `r ∈ [1, r₀)` it is the
deterministic bound (4.15) (`commutatorSup_le`) with `r₀ ≤ C`. -/
theorem lemma_4_13_printed (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s α CF : ℝ} (hs0 : 0 < s)
    (hs2 : s < 2) (hα0 : 0 < α) (hα : α ≤ (d : ℝ) / 2) (hCF : 0 < CF) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ (z : Vec d) (r : ℝ), 1 ≤ r →
          AEOsBound P (fun a => commutatorSup a (homogenizedMatrix P) z r) s (C * r ^ (-α)) :=
  lemma_4_13_printed_ext hd hΛ hs0 hα0 (lt_div_of_le_half_l411 (by omega) hs0 hs2 hα) hCF

/-- **Lemma 4.13**, (4.34): under `Fluc(s, α)` (for a bounded jointly measurable version of `J₁`,
with constant `C_F`), for every `z` and `r ≥ 1`,
`sup_{u ∈ A₁(z,r)} |∫_{Φ_{z,r}} (a − ā)∇u| = O_s(C r^{-α})`, with `C` chosen before the law.

The proof is the printed one, Steps 1-4 (`lemma_4_13_printed`): for `r ≥ r₀`, (4.40) against the
matrix `a_{z,r}` of Step 1 and (4.42) `|a_{z,r} − ā| ≤ C r^{-α}`; for `r ∈ [1, r₀)`, the
deterministic bound (4.15). -/
theorem lemma_4_13 (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s α CF : ℝ} (hs0 : 0 < s) (hs2 : s < 2)
    (hα0 : 0 < α) (hα : α ≤ (d : ℝ) / 2) (hCF : 0 < CF) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ (z : Vec d) (r : ℝ), 1 ≤ r →
          AEOsBound P (fun a => commutatorSup a (homogenizedMatrix P) z r) s (C * r ^ (-α)) :=
  lemma_4_13_printed hd hΛ hs0 hs2 hα0 hα hCF

end QSH
