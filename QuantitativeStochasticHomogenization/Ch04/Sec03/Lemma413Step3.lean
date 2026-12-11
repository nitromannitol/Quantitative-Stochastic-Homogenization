import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma413Step2
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma413Sup
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma413Inputs
import QuantitativeStochasticHomogenization.Ch04.Sec01.MinimalScaleMaximizers
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41Polarization

/-!
# Lemma 4.13, Step 3: (4.40) and (4.41)

Armstrong–Kuusi–Mourrat, Section 4.3, proof of Lemma 4.13, Step 3 (AKM 8904-8943):
`sup_{w ∈ A₁(x,r)} |∫ Φ_{x,r} (a - a_{x,r}) ∇w| = O_s(C r^{-α})` (4.40). On `{r ≥ 𝒴(x)}`, by (4.27)
every `w ∈ A₁(x, r)` has the gradient of a maximizer `v(·, Φ_{x,r}, 0, q)` with `|q| ≤ C`, and by
the linearity of `q ↦ ∇v(·, Φ_{x,r}, 0, q)` the supremum is at most `C Σⱼ` of (4.37) at `q = eⱼ`
(4.41). On `{r < 𝒴(x)}` the supremum is at most a constant, and `1{r < 𝒴(x)} = O_s(C r^{-α})`
by (4.24).

* `integral_heatKernel_smul_flux_eq_l413`: `∫ Φ a∇v(·, Φ, p, q)` is the polarization (4.16) of `J₁`
  in `p` (`fluxPolarizationVector`), as `IsJ1Maximizer.integral_heatKernel_smul_grad_eq` is in `q`.
* `norm_integral_commutator_le_of_maximizers_l413`: (4.41) on the event of Proposition 4.3,
  through `exists_isJ1Maximizer_grad_eq_heatKernel` ((4.27)).
* `norm_integral_commutator_le_l413`: the bound `Λ + K` for `|a_{x,r}| ≤ K` (fill).
* `lemma_4_13_step_3`: (4.40), as a pathwise bound by a random variable which is `O_s(C r^{-α})`.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

open BaseExponent

variable {d : ℕ} {Λ : ℝ}

/-- `c r^{-μ} ≤ η` for `r ≥ (c/η)^{1/μ}`. -/
theorem mul_rpow_neg_le_l413 {c μ η r : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) (hη : 0 < η) (hr : 0 < r)
    (hr' : (c / η) ^ μ⁻¹ ≤ r) : c * r ^ (-μ) ≤ η := by
  have h1 : c / η ≤ r ^ μ := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hc hη.le) _) hr' hμ.le
    rwa [Real.rpow_inv_rpow (div_nonneg hc hη.le) hμ.ne'] at this
  have hpos : 0 < r ^ μ := Real.rpow_pos_of_pos hr _
  rw [Real.rpow_neg hr.le, ← div_eq_mul_inv, div_le_iff₀ hpos]
  rw [div_le_iff₀ hη] at h1
  linarith [mul_comm η (r ^ μ)]

section Polarization

variable {P : Measure (CoefficientField d Λ)} {S : HomogenizationData P}
  {a : CoefficientField d Λ}

/-- **(4.16) with `p' = eᵢ`, `q' = 0`, at the slopes `(p/2, q/2)`**: the averaged flux of a
maximizer of `J₁(Φ_{x,r}, p, q)` is integrable and equals the polarization vector
`-4 (J₁((p + eᵢ)/2, q/2) - J₁(p/2, q/2) - J₁(eᵢ/2, 0))`. -/
theorem integral_heatKernel_smul_flux_eq_l413 {x : Vec d} {r : ℝ} {p q : Vec d}
    {v : HarmonicA1 a} (hv : IsJ1Maximizer a (heatKernel x r) p q v) (hS : J1Structure S a)
    (hΨ : J1Mask S a (heatKernel x r)) :
    Integrable (fun y => heatKernel x r y • (a y).mulVec (v.grad y)) ∧
      (∫ y, heatKernel x r y • (a y).mulVec (v.grad y)) = fluxPolarizationVector a x r p q := by
  have key : ∀ i : Fin d, ∫ y, heatKernel x r y * (a y).mulVec (v.grad y) i =
      -(J1 a (heatKernel x r) (p + unitVector i) q - J1 a (heatKernel x r) p q -
        J1 a (heatKernel x r) (unitVector i) 0) := by
    intro i
    obtain ⟨-, he⟩ := hv.J1_add_add hS hΨ (unitVector i) 0
    have hpt : (fun y => heatKernel x r y * dot (-(a y).mulVec (unitVector i) + 0) (v.grad y)) =
        fun y => -(heatKernel x r y * (a y).mulVec (v.grad y) i) := by
      funext y
      have hs := dot_mulVec_comm_of_symm (a.symmetric y) (unitVector i) (v.grad y)
      have hs' : dot (v.grad y) ((a y).mulVec (unitVector i)) =
          dot ((a y).mulVec (unitVector i)) (v.grad y) := by
        simp only [dot, mul_comm]
      rw [add_zero, dot_neg_left_vec, ← hs', ← hs, dot_unitVector_left]
      ring
    rw [hpt, integral_neg, add_zero] at he
    linarith
  have hint := hv.integrable_mask_smul_flux hS hΨ
  refine ⟨hint, funext fun i => ?_⟩
  rw [eval_integral (fun j => hint.eval j) i]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [key i]
  have h1 := hS.J1_smul_smul hΨ (1 / 2) (p + unitVector i) q
  have h2 := hS.J1_smul_smul hΨ (1 / 2) p q
  have h3 := hS.J1_smul_smul hΨ (1 / 2) (unitVector i) 0
  rw [smul_zero] at h3
  simp only [fluxPolarizationVector, J1Heat]
  rw [h1, h2, h3]
  ring

end Polarization

section Commutator

variable {a : CoefficientField d Λ} {z : Vec d} {r : ℝ}

/-- `∫ Φ (a - B) g = ∫ Φ a g - B ∫ Φ g` for a constant matrix `B`. -/
theorem integral_heatKernel_smul_sub_mulVec_l413 (B : Mat d) {g : Vec d → Vec d}
    (h1 : Integrable (fun x => heatKernel z r x • g x))
    (h2 : Integrable (fun x => heatKernel z r x • (a x).mulVec (g x))) :
    (∫ x, heatKernel z r x • ((a x - B).mulVec (g x))) =
      (∫ x, heatKernel z r x • (a x).mulVec (g x)) - B.mulVec (∫ x, heatKernel z r x • g x) := by
  set L : Vec d →L[ℝ] Vec d := LinearMap.toContinuousLinearMap (Matrix.mulVecLin B) with hL
  have hLx : ∀ v, L v = B.mulVec v := fun v => rfl
  have h3 : Integrable (fun x => B.mulVec (heatKernel z r x • g x)) := L.integrable_comp h1
  have heq : (fun x => heatKernel z r x • ((a x - B).mulVec (g x))) =
      fun x => heatKernel z r x • (a x).mulVec (g x) - B.mulVec (heatKernel z r x • g x) := by
    funext x
    rw [Matrix.sub_mulVec, smul_sub, Matrix.mulVec_smul]
  rw [heq, integral_sub h2 h3]
  have h4 : (∫ x, B.mulVec (heatKernel z r x • g x)) =
      B.mulVec (∫ x, heatKernel z r x • g x) := by
    simpa only [hLx] using L.integral_comp_comm h1
  rw [h4]

/-- `|∫ Φ F| ≤ δ E` when `|F| ≤ δ |g|` pointwise and `‖g‖_{L²(Φ)} ≤ E` (Jensen). -/
theorem norm_integral_heatKernel_smul_le_l413 (hr : 0 < r) {g F : Vec d → Vec d}
    (hFm : AEMeasurable F volume)
    (hint : Integrable (fun x => heatKernel z r x * euclideanNorm (g x) ^ 2)) {E : ℝ}
    (hE : Real.sqrt (∫ x, heatKernel z r x * euclideanNorm (g x) ^ 2) ≤ E) {δ : ℝ} (hδ : 0 ≤ δ)
    (hpt : ∀ x, euclideanNorm (F x) ≤ δ * euclideanNorm (g x)) :
    euclideanNorm (∫ x, heatKernel z r x • F x) ≤ δ * E := by
  have hΦ0 := heatKernel_nonneg z r
  have hΦ := integrable_heatKernel z hr
  have hsq : ∀ x, euclideanSq (F x) ≤ δ ^ 2 * euclideanNorm (g x) ^ 2 := by
    intro x
    rw [← euclideanNorm_sq, ← mul_pow]
    exact pow_le_pow_left₀ (euclideanNorm_nonneg _) (hpt x) 2
  have hF2 : Integrable (fun x => heatKernel z r x * euclideanSq (F x)) := by
    refine Integrable.mono' (hint.const_mul (δ ^ 2))
      ((hΦ.aestronglyMeasurable.aemeasurable.mul
        (aemeasurable_dot hFm hFm)).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hΦ0 x) (euclideanSq_nonneg _))]
    calc heatKernel z r x * euclideanSq (F x)
        ≤ heatKernel z r x * (δ ^ 2 * euclideanNorm (g x) ^ 2) :=
          mul_le_mul_of_nonneg_left (hsq x) (hΦ0 x)
      _ = δ ^ 2 * (heatKernel z r x * euclideanNorm (g x) ^ 2) := by ring
  have hJ := euclideanSq_maskIntegral_le hΦ0 hΦ (integral_heatKernel z hr).le hFm hF2
  obtain ⟨hE0, hE1⟩ := Real.sqrt_le_iff.mp hE
  have hv : euclideanSq (∫ x, heatKernel z r x • F x) ≤ (δ * E) ^ 2 := by
    refine hJ.trans ?_
    calc ∫ x, heatKernel z r x * euclideanSq (F x)
        ≤ ∫ x, δ ^ 2 * (heatKernel z r x * euclideanNorm (g x) ^ 2) :=
          integral_mono hF2 (hint.const_mul _) fun x => by
            have := mul_le_mul_of_nonneg_left (hsq x) (hΦ0 x)
            linarith
      _ = δ ^ 2 * ∫ x, heatKernel z r x * euclideanNorm (g x) ^ 2 := integral_const_mul _ _
      _ ≤ δ ^ 2 * E ^ 2 := mul_le_mul_of_nonneg_left hE1 (sq_nonneg _)
      _ = (δ * E) ^ 2 := by ring
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg hδ hE0, hv⟩

/-- **The deterministic bound below the scale** (fill): for a field `g` with
`‖g‖_{L²(Φ_{z,r})} ≤ E` and a constant matrix `B` with `|B v| ≤ K |v|`,
`|∫ Φ_{z,r} (a - B) g| ≤ (Λ + K) E`. -/
theorem norm_integral_commutator_le_l413 (a : CoefficientField d Λ) (hΛ : 0 ≤ Λ) {B : Mat d}
    {K : ℝ} (hK : 0 ≤ K) (hB : ∀ v : Vec d, euclideanNorm (B.mulVec v) ≤ K * euclideanNorm v)
    (z : Vec d) (hr : 0 < r) {g : Vec d → Vec d} (hg : AEMeasurable g volume)
    (hint : Integrable (fun x => heatKernel z r x * euclideanNorm (g x) ^ 2)) {E : ℝ}
    (hE : Real.sqrt (∫ x, heatKernel z r x * euclideanNorm (g x) ^ 2) ≤ E) :
    euclideanNorm (∫ x, heatKernel z r x • ((a x - B).mulVec (g x))) ≤ (Λ + K) * E := by
  have hFeq : (fun x => (a x - B).mulVec (g x)) =
      fun x => (a x).mulVec (g x) - B.mulVec (g x) :=
    funext fun x => Matrix.sub_mulVec _ _ _
  have hFm : AEMeasurable (fun x => (a x - B).mulVec (g x)) volume := by
    rw [hFeq]
    exact (aemeasurable_mulVec a hg).sub
      ((Continuous.matrix_mulVec continuous_const continuous_id).measurable.comp_aemeasurable hg)
  refine norm_integral_heatKernel_smul_le_l413 hr hFm hint hE (by linarith) fun x => ?_
  have h1 : euclideanNorm ((a x).mulVec (g x)) ≤ Λ * euclideanNorm (g x) := by
    have h := euclideanSq_mulVec_le a x (g x)
    rw [← euclideanNorm_sq, ← euclideanNorm_sq, ← mul_pow] at h
    exact (pow_le_pow_iff_left₀ (euclideanNorm_nonneg _)
      (mul_nonneg hΛ (euclideanNorm_nonneg _)) two_ne_zero).mp h
  rw [Matrix.sub_mulVec]
  have h3 := euclideanNorm_sub_le_l413 ((a x).mulVec (g x)) (B.mulVec (g x))
  have h2 := hB (g x)
  linarith

variable {P : Measure (CoefficientField d Λ)} {S : HomogenizationData P}
  {J : CoefficientField d Λ → Vec d → ℝ → Vec d → Vec d → ℝ}

/-- **(4.41) on the event of Proposition 4.3** (AKM 8925-8936): if (4.10) holds at `Φ_{z,r}` with
error `ε ≤ 1/(4Λ)`, then for every `w ∈ A₁(z, r)` and every matrix `B`,
`|∫ Φ_{z,r} (a - B)∇w|
≤ √2 Λ Σⱼ |∫ Φ_{z,r} a∇v(·, Φ_{z,r}, 0, eⱼ) - B ∫ Φ_{z,r} ∇v(·, Φ_{z,r}, 0, eⱼ)|`:
by (4.27) `∇w = ∇v(·, Φ_{z,r}, 0, q)` with `|q| ≤ √2 Λ`, and `q ↦ ∇v(·, Φ_{z,r}, 0, q)` is
linear. The averages are written through the polarizations of the version `J` (4.16), (4.20). -/
theorem norm_integral_commutator_le_of_maximizers_l413 (hS : J1Structure S a)
    (hΨ : J1Mask S a (heatKernel z r)) (hA : HomogenizedMatrixBounds S.homogenized Λ)
    (hΛ : 1 ≤ Λ) {ε : ℝ} (hε : ε ≤ 1 / (4 * Λ))
    (h43 : ∀ p q : Vec d, |J1Heat a z r p q - homogenizedJ1 S.homogenized p q| ≤
      ε * (euclideanNorm p ^ 2 + euclideanNorm q ^ 2))
    (hJa : ∀ (z : Vec d) (r : ℝ) (p q : Vec d), J a z r p q = J1Heat a z r p q)
    {V U M : Mat d} (hQ : ∀ p q, J a z r p q =
      1 / 2 * dot (V.mulVec p + U.mulVec q) (M.mulVec (V.mulVec p + U.mulVec q)))
    (B : Mat d) (w : HarmonicA1 a)
    (hE : Real.sqrt (∫ x, heatKernel z r x * euclideanNorm (w.grad x) ^ 2) ≤ 1) :
    euclideanNorm (∫ x, heatKernel z r x • ((a x - B).mulVec (w.grad x))) ≤
      Real.sqrt 2 * Λ * ∑ j, euclideanNorm (fluxPolarizationVectorOf J a z r 0 (unitVector j) -
        B.mulVec (polarizationVectorOf J a z r 0 (unitVector j))) := by
  obtain ⟨q, hq, ⟨v, hv⟩, hall⟩ :=
    exists_isJ1Maximizer_grad_eq_heatKernel hS hΨ hA hΛ hε h43 w hE
  obtain ⟨hg1, hg2⟩ := hv.integral_heatKernel_smul_grad_eq hS hΨ
  obtain ⟨hf1, hf2⟩ := integral_heatKernel_smul_flux_eq_l413 hv hS hΨ
  have h1 : (∫ x, heatKernel z r x • ((a x - B).mulVec (w.grad x))) =
      ∫ x, heatKernel z r x • ((a x - B).mulVec (v.grad x)) :=
    integral_congr_ae ((hall v hv).mono fun x hx => by simp only [hx])
  rw [h1, integral_heatKernel_smul_sub_mulVec_l413 B hg1 hf1, hg2, hf2,
    ← polarizationVectorOf_eq hJa, ← fluxPolarizationVectorOf_eq hJa]
  have hpl : polarizationVectorOf J a z r 0 q =
      ∑ j, q j • polarizationVectorOf J a z r 0 (unitVector j) := by
    funext i
    rw [polarizationVectorOf_linear_l413 hQ q i]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hfl : fluxPolarizationVectorOf J a z r 0 q =
      ∑ j, q j • fluxPolarizationVectorOf J a z r 0 (unitVector j) := by
    funext i
    rw [fluxPolarizationVectorOf_linear_l413 hQ q i]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : fluxPolarizationVectorOf J a z r 0 q -
      B.mulVec (polarizationVectorOf J a z r 0 q) =
      ∑ j, q j • (fluxPolarizationVectorOf J a z r 0 (unitVector j) -
        B.mulVec (polarizationVectorOf J a z r 0 (unitVector j))) := by
    rw [hpl, hfl, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, smul_sub, Finset.sum_sub_distrib]
  rw [hsum]
  refine (euclideanNorm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [euclideanNorm_smul]
  exact mul_le_mul_of_nonneg_right ((abs_apply_le_euclideanNorm_l413 q j).trans hq)
    (euclideanNorm_nonneg _)

end Commutator

section Step3

variable {P : Measure (CoefficientField d Λ)}
  {J : CoefficientField d Λ → Vec d → ℝ → Vec d → Vec d → ℝ}

/-- **Lemma 4.13, Step 3, (4.40)** (AKM 8904-8943): with the bound (4.37) of Step 2 at `q = eⱼ`
(constant `K₂`), `|a_{z,r}| ≤ K₀`, and the scale `X` of Proposition 4.3 with `X(z) = O_{sα}(C_X)`,
for `r ≥ r₀` large enough that the error of Proposition 4.3 is at most `1/(4Λ)`, there is `Z` with
`Z = O_s(C r^{-α})` and `|∫ Φ_{z,r} (a - a_{z,r})∇w| ≤ Z` for every `w ∈ A₁(z, r)`, almost surely.
On `{X(z) ≤ r}` this is (4.41); on `{r < X(z)}` it is the bound `Λ + K₀` times
`1{r ≤ X(z)} = O_s(C_X^α r^{-α})` ((4.24)).

(4.40) is stated as domination by an `O_s` variable: the measurability of the supremum is not
needed in Step 4, and the library proves it only against symmetric matrices. -/
theorem lemma_4_13_step_3 [IsProbabilityMeasure P] (S : HomogenizationData P)
    (hSa : ∀ᵐ a ∂P, J1Structure S a)
    (hMa : ∀ᵐ a ∂P, ∀ (z : Vec d) (r : ℝ), 0 < r → J1Mask S a (heatKernel z r))
    (hJ : IsBoundedJointVersion P J) (hQ : IsQuadraticInLoads P J)
    (hA : HomogenizedMatrixBounds S.homogenized Λ) (hΛ : 1 ≤ Λ)
    {X : CoefficientField d Λ → Vec d → ℝ} (hX0 : ∀ a z, 0 ≤ X a z) {s α CX C μ : ℝ}
    (hs0 : 0 < s) (hα0 : 0 < α) (hCX : 0 < CX)
    (hX : ∀ z, OsBound P (fun a => X a z) (s * α) CX) (hC : 0 ≤ C) (hμ : 0 < μ)
    (hgood : ∀ z, ∀ᵐ a ∂P, ∀ r : ℝ, X a z ≤ r → ∀ p q : Vec d,
      |J1Heat a z r p q - homogenizedJ1 S.homogenized p q| ≤
        7 * (C * r ^ (-μ)) * (euclideanNorm p ^ 2 + euclideanNorm q ^ 2))
    {r₀ K₀ K₂ : ℝ} (hr₀ : 1 ≤ r₀) (hK₀ : 0 ≤ K₀) (hK₂ : 0 < K₂)
    (hM0 : ∀ (z : Vec d) (r : ℝ), r₀ ≤ r → ∀ v : Vec d,
      euclideanNorm ((lemma413Matrix P J z r).mulVec v) ≤ K₀ * euclideanNorm v)
    (h2 : ∀ (z : Vec d) (r : ℝ), r₀ ≤ r → ∀ q : Vec d, euclideanNorm q ≤ 1 →
      OsBound P (fun a => euclideanNorm (fluxPolarizationVectorOf J a z r 0 q -
        (lemma413Matrix P J z r).mulVec (polarizationVectorOf J a z r 0 q))) s
        (K₂ * r ^ (-α)))
    (z : Vec d) {r : ℝ} (hr : max r₀ ((7 * C / (1 / (4 * Λ))) ^ μ⁻¹) ≤ r) :
    ∃ Z : CoefficientField d Λ → ℝ,
      OsBound P Z s (2 * (2 : ℝ) ^ s⁻¹ * (Real.sqrt 2 * Λ * ((2 * (2 : ℝ) ^ s⁻¹) ^ d * K₂) +
        (Λ + K₀) * CX ^ α) * r ^ (-α)) ∧ (∀ a, 0 ≤ Z a) ∧
      ∀ᵐ a ∂P, ∀ w : HarmonicA1 a,
        Integrable (fun x => heatKernel z r x * euclideanNorm (w.grad x) ^ 2) →
        Real.sqrt (∫ x, heatKernel z r x * euclideanNorm (w.grad x) ^ 2) ≤ 1 →
        euclideanNorm (∫ x, heatKernel z r x •
          ((a x - lemma413Matrix P J z r).mulVec (w.grad x))) ≤ Z a := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hrr₀ : r₀ ≤ r := (le_max_left _ _).trans hr
  have hr1 : 1 ≤ r := hr₀.trans hrr₀
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hρ : 0 < r ^ (-α) := Real.rpow_pos_of_pos hr0 _
  have hsum := osBound_finset_sum_of_pos (P := P) Finset.univ hs0 (mul_pos hK₂ hρ)
    fun j _ => h2 z r hrr₀ (unitVector j) (le_of_eq (euclideanNorm_unitVector j))
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  have hs2 : 0 < Real.sqrt 2 * Λ := mul_pos (Real.sqrt_pos.mpr two_pos) hΛ0
  have h1 := hsum.const_mul hs2
  have hind := (hX z).indicator_le_of (fun a => hX0 a z) hr0 hα0
  rw [mul_div_cancel_right₀ s hα0.ne'] at hind
  have h3 := hind.const_mul (by linarith : (0 : ℝ) < Λ + K₀)
  refine ⟨fun a => Real.sqrt 2 * Λ * ∑ j, euclideanNorm
      (fluxPolarizationVectorOf J a z r 0 (unitVector j) -
        (lemma413Matrix P J z r).mulVec (polarizationVectorOf J a z r 0 (unitVector j))) +
    (Λ + K₀) * Set.indicator {a | r ≤ X a z} (fun _ => (1 : ℝ)) a, ?_, fun a => ?_, ?_⟩
  · refine (osBound_add_le_sum h1 h3).mono_scale (le_of_eq ?_)
    rw [Real.div_rpow hCX.le hr0.le, Real.rpow_neg hr0.le]
    ring
  · exact add_nonneg (mul_nonneg hs2.le (Finset.sum_nonneg fun j _ => euclideanNorm_nonneg _))
      (mul_nonneg (by linarith) (Set.indicator_nonneg (fun _ _ => zero_le_one) a))
  · filter_upwards [hSa, hMa, hJ.2.2, hQ, hgood z] with a hSa hMa hJa hQa hga
    intro w hint hE
    have hT0 : 0 ≤ Real.sqrt 2 * Λ * ∑ j, euclideanNorm
        (fluxPolarizationVectorOf J a z r 0 (unitVector j) -
          (lemma413Matrix P J z r).mulVec (polarizationVectorOf J a z r 0 (unitVector j))) :=
      mul_nonneg hs2.le (Finset.sum_nonneg fun j _ => euclideanNorm_nonneg _)
    have hI0 : 0 ≤ Set.indicator {a | r ≤ X a z} (fun _ => (1 : ℝ)) a :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) a
    by_cases hbad : r < X a z
    · have h1' : Set.indicator {a | r ≤ X a z} (fun _ => (1 : ℝ)) a = 1 :=
        Set.indicator_of_mem (show a ∈ {a | r ≤ X a z} from hbad.le) _
      rw [h1', mul_one]
      have := norm_integral_commutator_le_l413 a hΛ0.le hK₀ (hM0 z r hrr₀) z hr0
        w.aemeasurable_grad hint hE
      linarith
    · have hgd : X a z ≤ r := not_lt.mp hbad
      have hε : 7 * (C * r ^ (-μ)) ≤ 1 / (4 * Λ) := by
        rw [← mul_assoc]
        exact mul_rpow_neg_le_l413 (by positivity) hμ (by positivity) hr0
          ((le_max_right _ _).trans hr)
      obtain ⟨V, U, M, hVUM⟩ := hQa z r hr0
      have := norm_integral_commutator_le_of_maximizers_l413 hSa (hMa z r hr0) hA hΛ hε
        (hga r hgd) hJa hVUM (lemma413Matrix P J z r) w hE
      have h4 : 0 ≤ (Λ + K₀) * Set.indicator {a | r ≤ X a z} (fun _ => (1 : ℝ)) a :=
        mul_nonneg (by linarith) hI0
      linarith

end Step3

end QSH
