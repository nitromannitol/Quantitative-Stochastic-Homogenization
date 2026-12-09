import QuantitativeStochasticHomogenization.Ch08.Sec06.Statements
import QuantitativeStochasticHomogenization.Ch09.HomogenizedKernel
import QuantitativeStochasticHomogenization.AppE.GreenSemigroup
import QuantitativeStochasticHomogenization.Ch04.Sec05.GaussianMasses

/-!
# Section 8.6: the elementary inputs on `P`, `P̄` and the Gaussians

Armstrong–Kuusi–Mourrat, Section 8.6, plan task G1. The facts on the Green function `P`, the
homogenized heat kernel `P̄` of (8.45) and the Gaussian envelope `t^{-d/2} exp(-α|x|²/(4t))`
(`gaussianDecay`) that the proofs of Lemmas 8.22–8.25 use without comment.

* The Gaussian envelope is a multiple of the heat kernel, `gaussianDecay α t = (4π/α)^{d/2} Φ(t/α)`;
  its mass is `(4π/α)^{d/2}`, and the convolution of two envelopes with the same `α` is
  `(4π/α)^{d/2}` times the envelope at the sum of the times (`integral_gaussianDecay_mul`). This is
  the Gaussian convolution used with (8.62) at the end of the proof of Lemma 8.22 (AKM 20821).
* `P̄(t, ·)` is bounded by `(4πt)^{-d/2} (det ā)^{-1/2}`, and by `C gaussianDecay α t` for every
  `α ∈ (0, Λ⁻¹)`.
* `P(t, x, ·)` and `P(t, ·, y)` are integrable with mass one ((E.4)).
* **Duhamel's formula** for `Q` of (8.77) (AKM 20748-20752): the integrand of `Q` is integrable, and
  `Q(t, x, s, y) - P(t, x, y) = ∫ (P̄(s, z - y) - P(s, z, y)) P(t - s, x, z) dz` by the semigroup
  property; `P̄(s, · - y) - P(s, ·, y)` has zero mass and is bounded by `C gaussianDecay α s (· - y)`
  (AKM 20753-20760, with the Aronson bound (E.7)).

The layer-cake formula (8.61)–(8.62) is `heatKernel_layerCake_statement` of Section 8.5 (plan task M1
of that section); it is not repeated here.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The Gaussian envelope -/

theorem gaussianDecay_pos {α t : ℝ} (ht : 0 < t) (x : Vec d) : 0 < gaussianDecay α t x :=
  mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)

/-- **The Gaussian envelope as a heat kernel**: `t^{-d/2} exp(-α|x|²/(4t)) = (4π/α)^{d/2} Φ(t/α, x)`. -/
theorem gaussianDecay_eq_mul_euclideanHeatKernel {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (x : Vec d) :
    gaussianDecay α t x = (4 * Real.pi / α) ^ ((d : ℝ) / 2) * euclideanHeatKernel (t / α) x := by
  have hc : 0 < 4 * Real.pi / α := by positivity
  have hne : (4 * Real.pi / α) ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  have key : (4 * Real.pi / α) ^ ((d : ℝ) / 2) * ((4 * Real.pi / α) ^ ((d : ℝ) / 2))⁻¹ = 1 :=
    mul_inv_cancel₀ hne
  unfold gaussianDecay euclideanHeatKernel
  have h1 : 4 * Real.pi * (t / α) = (4 * Real.pi / α) * t := by ring
  have h2 : -euclideanSq x / (4 * (t / α)) = -(α * euclideanSq x) / (4 * t) := by
    rw [show 4 * (t / α) = 4 * t / α by ring, div_div_eq_mul_div]
    ring
  rw [h1, Real.mul_rpow hc.le ht.le, h2, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
    Real.rpow_neg hc.le]
  linear_combination (-(t ^ (-((d : ℝ) / 2)) * Real.exp (-(α * euclideanSq x) / (4 * t)))) * key

theorem integrable_gaussianDecay {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    Integrable (gaussianDecay α t : Vec d → ℝ) := by
  have h := (integrable_euclideanHeatKernel (d := d) (div_pos ht hα)).const_mul
    ((4 * Real.pi / α) ^ ((d : ℝ) / 2))
  refine h.congr (Eventually.of_forall fun x => ?_)
  exact (gaussianDecay_eq_mul_euclideanHeatKernel hα ht x).symm

/-- **The mass of the Gaussian envelope**: `∫ t^{-d/2} exp(-α|x|²/(4t)) dx = (4π/α)^{d/2}`. -/
theorem integral_gaussianDecay {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    ∫ x : Vec d, gaussianDecay α t x = (4 * Real.pi / α) ^ ((d : ℝ) / 2) := by
  simp_rw [gaussianDecay_eq_mul_euclideanHeatKernel hα ht]
  rw [integral_const_mul, integral_euclideanHeatKernel (div_pos ht hα), mul_one]

/-- **The convolution of two Gaussian envelopes** with the same `α`:
`∫ gaussianDecay α s (x - y) gaussianDecay α t (y - z) dy = (4π/α)^{d/2} gaussianDecay α (s + t) (x - z)`,
from the semigroup property of the heat kernel. -/
theorem integral_gaussianDecay_mul {α s t : ℝ} (hα : 0 < α) (hs : 0 < s) (ht : 0 < t)
    (x z : Vec d) :
    ∫ y, gaussianDecay α s (x - y) * gaussianDecay α t (y - z) =
      (4 * Real.pi / α) ^ ((d : ℝ) / 2) * gaussianDecay α (s + t) (x - z) := by
  simp_rw [gaussianDecay_eq_mul_euclideanHeatKernel hα hs, gaussianDecay_eq_mul_euclideanHeatKernel hα ht]
  have hfun : ∀ y : Vec d,
      (4 * Real.pi / α) ^ ((d : ℝ) / 2) * euclideanHeatKernel (s / α) (x - y) *
          ((4 * Real.pi / α) ^ ((d : ℝ) / 2) * euclideanHeatKernel (t / α) (y - z)) =
        ((4 * Real.pi / α) ^ ((d : ℝ) / 2) * (4 * Real.pi / α) ^ ((d : ℝ) / 2)) *
          (euclideanHeatKernel (s / α) (x - y) * euclideanHeatKernel (t / α) (y - z)) := by
    intro y
    ring
  simp_rw [hfun]
  rw [integral_const_mul, integral_euclideanHeatKernel_mul (div_pos hs hα) (div_pos ht hα),
    gaussianDecay_eq_mul_euclideanHeatKernel hα (add_pos hs ht), add_div]
  ring

/-! ## Bounds of `P̄` -/

/-- **`P̄(t, ·)` is bounded**: `P̄(t, x) ≤ (4πt)^{-d/2} (det A)^{-1/2}`. -/
theorem homogenizedHeatKernel_le_prefactor {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) {t : ℝ} (ht : 0 < t) (x : Vec d) :
    homogenizedHeatKernel A t x ≤ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * A.det ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  have hq : 0 ≤ dot x (A⁻¹.mulVec x) := by
    rw [dot_inv_mulVec_eq hQ hinv]
    exact Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (by linarith [(hlam k).1])
  have hdet0 : 0 ≤ A.det := by
    have := one_le_det_of_frame hlam hdet
    linarith
  have hc : 0 ≤ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * A.det ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hdet0 _)
  have hq' : 0 ≤ dot x (A⁻¹.mulVec x) / (4 * t) := div_nonneg hq (by positivity)
  unfold homogenizedHeatKernel
  calc (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * A.det ^ (-(1 / 2 : ℝ)) *
        Real.exp (-dot x (A⁻¹.mulVec x) / (4 * t))
      ≤ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * A.det ^ (-(1 / 2 : ℝ)) * 1 := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr ?_) hc
        rw [neg_div]
        linarith
    _ = _ := mul_one _

/-- **The Gaussian bound of `P̄`**: for `α ∈ (0, Λ⁻¹)`, `P̄(t, x) ≤ C t^{-d/2} exp(-α|x|²/(4t))`. -/
theorem exists_homogenizedHeatKernel_le_gaussianDecay {A : Mat d} (hsymm : A.transpose = A)
    {Λ : ℝ} (hA : HomogenizedMatrixBounds A Λ) {α : ℝ} (hα : 0 < α) (hαΛ : α < Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ x : Vec d,
      homogenizedHeatKernel A t x ≤ C * gaussianDecay α t x := by
  obtain ⟨C, hC, h⟩ := exists_pow_mul_homogenizedHeatKernel_le hsymm hA 0 ⟨hα, hαΛ⟩
  refine ⟨C, hC, fun t ht x => ?_⟩
  have hb := h t ht x
  simp only [pow_zero, one_mul] at hb
  unfold gaussianDecay
  rw [← mul_assoc, show -(α * euclideanSq x) / (4 * t) = -α * euclideanSq x / (4 * t) by ring]
  exact hb

/-! ## The Green function: integrability and mass -/

section Green

variable {Λ : ℝ} {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
  {DxP DyP : ℝ → Vec d → Vec d → Vec d}

/-- `P(τ, x, ·)` is integrable, by the symmetry (E.3). -/
theorem integrable_green_slice_snd (hP : IsParabolicGreenFunction a P DxP DyP) {τ : ℝ}
    (hτ : 0 < τ) (x : Vec d) : Integrable (fun z => P τ x z) :=
  (integrable_green_slice hP hτ x).congr (Eventually.of_forall fun z => hP.symm τ hτ z x)

/-- **(E.4)**: `∫ P(τ, z, y) dz = 1`. -/
theorem integral_green_fst_eq_one (hP : IsParabolicGreenFunction a P DxP DyP) {τ : ℝ}
    (hτ : 0 < τ) (y : Vec d) : ∫ z, P τ z y = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => hP.nonneg τ hτ z y)
    (integrable_green_slice hP hτ y).aestronglyMeasurable]
  have h' : ∫⁻ z, ENNReal.ofReal (P τ z y) = 1 := by
    rw [← hP.mass_fst τ hτ y]
    refine lintegral_congr fun z => ?_
    rw [abs_of_nonneg (hP.nonneg τ hτ z y)]
  rw [h', ENNReal.toReal_one]

/-- **The integrand of `Q` is integrable** (AKM (8.77), Duhamel's formula (8.43)):
`z ↦ P̄(s, z - y) P(τ, x, z)` for `s, τ > 0`. -/
theorem integrable_homogenizedHeatKernel_mul_green {A : Mat d} (hsymm : A.transpose = A)
    {Λ' : ℝ} (hA : HomogenizedMatrixBounds A Λ') (hP : IsParabolicGreenFunction a P DxP DyP)
    {s τ : ℝ} (hs : 0 < s) (hτ : 0 < τ) (x y : Vec d) :
    Integrable (fun z => homogenizedHeatKernel A s (z - y) * P τ x z) := by
  refine (integrable_green_slice_snd hP hτ x).bdd_mul
    (c := (4 * Real.pi * s) ^ (-(d : ℝ) / 2) * A.det ^ (-(1 / 2 : ℝ)))
    ((contDiff_homogenizedHeatKernel A s).continuous.comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  obtain ⟨_, lam, -, hlam, hdet, -⟩ := exists_inverse_eigenframe hsymm hA
  have hdet0 : 0 ≤ A.det := by
    have := one_le_det_of_frame hlam hdet
    linarith
  rw [Real.norm_of_nonneg (homogenizedHeatKernel_nonneg hdet0 hs _)]
  exact homogenizedHeatKernel_le_prefactor hsymm hA hs _

/-- **`P̄(s, · - y) - P(s, ·, y)` has zero mass** (AKM 20753): `∫ P̄ = 1` and (E.4). -/
theorem integral_homogenizedHeatKernel_sub_green_eq_zero {A : Mat d} (hsymm : A.transpose = A)
    {Λ' : ℝ} (hA : HomogenizedMatrixBounds A Λ') (hP : IsParabolicGreenFunction a P DxP DyP)
    {s : ℝ} (hs : 0 < s) (y : Vec d) :
    ∫ z, (homogenizedHeatKernel A s (z - y) - P s z y) = 0 := by
  rw [integral_sub ((integrable_homogenizedHeatKernel hsymm hA hs).comp_sub_right y)
      (integrable_green_slice hP hs y),
    integral_sub_right_eq_self (homogenizedHeatKernel A s) y, integral_homogenizedHeatKernel hsymm hA hs,
    integral_green_fst_eq_one hP hs y, sub_self]

/-- **Duhamel's formula for `Q - P`** (AKM 20748-20752): for `0 < s < t`,
`Q(t, x, s, y) - P(t, x, y) = ∫ (P̄(s, z - y) - P(s, z, y)) P(t - s, x, z) dz`, from the semigroup
property `P(t, x, y) = ∫ P(t - s, x, z) P(s, z, y) dz`; both integrands are integrable. -/
theorem greenInitialValueApprox_sub_green_eq_integral (hd : 0 < d) {A : Mat d}
    (hsymm : A.transpose = A) {Λ' : ℝ} (hA : HomogenizedMatrixBounds A Λ')
    (hP : IsParabolicGreenFunction a P DxP DyP) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (x y : Vec d) :
    Integrable (fun z => P (t - s) x z * P s z y) ∧
      greenInitialValueApprox A P t x s y - P t x y =
        ∫ z, (homogenizedHeatKernel A s (z - y) - P s z y) * P (t - s) x z := by
  have hτ : 0 < t - s := sub_pos.mpr hst
  obtain ⟨M, hM⟩ := exists_green_le hd a hP hs
  have hint : Integrable (fun z => P (t - s) x z * P s z y) := by
    have h := (integrable_green_slice_snd hP hτ x).bdd_mul (c := M)
      (integrable_green_slice hP hs y).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (hP.nonneg s hs z y)]
        exact hM s le_rfl z y)
    refine h.congr (Eventually.of_forall fun z => ?_)
    show P s z y * P (t - s) x z = P (t - s) x z * P s z y
    exact mul_comm _ _
  refine ⟨hint, ?_⟩
  have hsg : P t x y = ∫ z, P (t - s) x z * P s z y := by
    have h := parabolicGreenFunction_semigroup a hP hτ hs x y
    rwa [sub_add_cancel] at h
  unfold greenInitialValueApprox
  rw [hsg, ← integral_sub (integrable_homogenizedHeatKernel_mul_green hsymm hA hP hs hτ x y) hint]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show homogenizedHeatKernel A s (z - y) * P (t - s) x z - P (t - s) x z * P s z y =
    (homogenizedHeatKernel A s (z - y) - P s z y) * P (t - s) x z
  ring

/-- **The difference `P̄(s, · - y) - P(s, ·, y)` under a Gaussian** (AKM 20754-20760, with the
Aronson bound (E.7)): for `α ∈ (0, Λ⁻¹)`,
`|P̄(s, z - y) - P(s, z, y)| ≤ C s^{-d/2} exp(-α|z - y|²/(4s))`. -/
theorem exists_abs_homogenizedHeatKernel_sub_green_le {A : Mat d} (hsymm : A.transpose = A)
    (hA : HomogenizedMatrixBounds A Λ) {CA : ℝ → ℝ} (hNA : IsNashAronsonBounded Λ P CA)
    {α : ℝ} (hα : 0 < α) (hαΛ : α < Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ z y : Vec d,
      |homogenizedHeatKernel A s (z - y) - P s z y| ≤ C * gaussianDecay α s (z - y) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_homogenizedHeatKernel_le_gaussianDecay hsymm hA hα hαΛ
  obtain ⟨_, lam, -, hlam, hdet, -⟩ := exists_inverse_eigenframe hsymm hA
  have hdet0 : 0 ≤ A.det := by
    have := one_le_det_of_frame hlam hdet
    linarith
  refine ⟨C₁ + max (CA α) 0, add_nonneg hC₁ (le_max_right _ _), fun s hs z y => ?_⟩
  have hg := (gaussianDecay_pos (α := α) hs (z - y)).le
  have hbar := h₁ s hs (z - y)
  have hP' : |P s z y| ≤ max (CA α) 0 * gaussianDecay α s (z - y) :=
    (hNA α hα hαΛ s hs z y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hg)
  calc |homogenizedHeatKernel A s (z - y) - P s z y|
      ≤ |homogenizedHeatKernel A s (z - y)| + |P s z y| := abs_sub _ _
    _ ≤ C₁ * gaussianDecay α s (z - y) + max (CA α) 0 * gaussianDecay α s (z - y) := by
        rw [abs_of_nonneg (homogenizedHeatKernel_nonneg hdet0 hs _)]
        exact add_le_add hbar hP'
    _ = (C₁ + max (CA α) 0) * gaussianDecay α s (z - y) := by ring

end Green

end QSH
