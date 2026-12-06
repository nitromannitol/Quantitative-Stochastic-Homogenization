import QuantitativeStochasticHomogenization.Ch04.Sec01.Lemma44

/-!
# (4.27) and the parametrization of `∇A₁` by maximizers of `J₁`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.1, (4.27): by Proposition 4.3 and (4.14), `r ≥ 𝒴_s(x)` implies
`c|q| ≤ ‖∇v(·, Φ_{x,r}, 0, q)‖_{L²(Φ_{x,r})} ≤ C|q|`; and the first step of the proof of
Lemma 4.15: from (4.27), `∇A₁(Φ_R) ⊆ {∇v(·, Φ_R, 0, q) : q ∈ B_C}`, and `q ↦ ∇v(·, Φ_R, 0, q)` is
linear.

The statements are deterministic, at one coefficient field: the event `r ≥ 𝒴_s(x)` enters through
the conclusion (4.10) of Proposition 4.3 at the mask with an error `ε ≤ 1/(4Λ)`, and the almost sure
facts used by Lemma 4.4, the description of `A₁` (`J1Structure`) and the mask (`J1Mask`).

* `J1Nondegenerate_of_abs_sub_le`: (4.10) with `ε ≤ 1/(4Λ)` gives the nondegeneracy (4.9).
* `IsJ1Maximizer.energy_bounds_right` and `IsJ1Maximizer.norm_bounds_heatKernel`: (4.27), with
  `c = 1/(√2 Λ)` and `C = √2`. The upper bound is (4.15); the lower bound is
  `|q|²/(4Λ) ≤ ¼ q·ā⁻¹q ≤ J₁(Φ, 0, q) = ½ ∫ Φ ∇v·a∇v ≤ (Λ/2) ∫ Φ |∇v|²` ((4.9) and (4.14)).
* `J1Structure.exists_isJ1Maximizer_grad_eq`: every `w ∈ A₁` has the gradient of a maximizer
  `v(·, Φ, 0, q)`. The map `q ↦ ∇v(·, Φ, 0, q)` is linear (Lemma 4.4) and injective (by the lower
  bound of (4.27): `J₁(Φ, 0, q) ≥ |q|²/(4Λ)`), and `∇A₁` has dimension `d`, so it is onto; here,
  with `∇A₁` the corrected affine gradients `∇ℓ_c + ∇φ_c`, the slope map `q ↦ M⁻¹ b(0, q)` is an
  injective linear endomorphism of `ℝᵈ`, hence onto.
* `exists_isJ1Maximizer_grad_eq_of_norm_le_one` and its heat kernel form
  `exists_isJ1Maximizer_grad_eq_heatKernel`: if moreover `‖∇w‖_{L²(Φ)} ≤ 1`, then `|q| ≤ √2 Λ`;
  this is the inclusion `∇A₁(Φ_R) ⊆ {∇v(·, Φ_R, 0, q) : q ∈ B_C}` used in Step 1 of the proof of
  Lemma 4.15, read with `A₁(Φ_R)` the set of `w ∈ A₁` with `‖∇w‖_{L²(Φ_R)} ≤ 1` over which the
  supremum of (4.47) is taken.
* `IsJ1Maximizer.grad_ae_eq_sum`: the linearity `∇v(·, Φ, 0, q) = Σⱼ qⱼ ∇v(·, Φ, 0, eⱼ)`.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

section Maximizers

variable {P : Measure (CoefficientField d Λ)} {S : HomogenizationData P} {a : CoefficientField d Λ}
  {Ψ : Vec d → ℝ}

private theorem euclideanNorm_zero' : euclideanNorm (0 : Vec d) = 0 := by
  simp [euclideanNorm, euclideanSq, dot]

private theorem homogenizedJ1_left (A : Mat d) (p : Vec d) :
    homogenizedJ1 A p 0 = (1 / 2 : ℝ) * dot p (A.mulVec p) := by
  simp [homogenizedJ1, dot]

private theorem homogenizedJ1_right (A : Mat d) (q : Vec d) :
    homogenizedJ1 A 0 q = (1 / 2 : ℝ) * dot q (A⁻¹.mulVec q) := by
  simp [homogenizedJ1, dot]

/-- **Nondegeneracy (4.9) from (4.10).** If `J₁(Ψ, ·, ·)` is within `ε (|p|² + |q|²)` of the
homogenized energy `½ p·āp + ½ q·ā⁻¹q - p·q` with `ε ≤ 1/(4Λ)`, then `J₁` is nondegenerate at
`Ψ` (Definition 4.2). -/
theorem J1Nondegenerate_of_abs_sub_le (hA : HomogenizedMatrixBounds S.homogenized Λ)
    (hΛ : 1 ≤ Λ) {ε : ℝ} (hε : ε ≤ 1 / (4 * Λ))
    (hJ : ∀ p q : Vec d, |J1 a Ψ p q - homogenizedJ1 S.homogenized p q| ≤
      ε * (euclideanNorm p ^ 2 + euclideanNorm q ^ 2)) :
    J1Nondegenerate S a Ψ := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hεΛ : ε * Λ ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_right hε hΛ0.le
    rwa [show 1 / (4 * Λ) * Λ = 1 / 4 by field_simp] at this
  intro p q
  constructor
  · have h := (abs_le.mp (hJ p 0)).1
    rw [homogenizedJ1_left, euclideanNorm_zero', euclideanNorm_sq] at h
    have hp := (hA p).1
    have hpn := euclideanSq_nonneg p
    have hε4 : ε ≤ 1 / 4 := by
      have : 1 / (4 * Λ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    nlinarith
  · have h := (abs_le.mp (hJ 0 q)).1
    rw [homogenizedJ1_right, euclideanNorm_zero', euclideanNorm_sq] at h
    have hq := euclideanSq_le_mul_dot_inv_mulVec hA S.symmetric hΛ0.le q
    have hX := (dot_inv_mulVec_nonneg_le (fun ξ => (hA ξ).1) q).1
    have hqn := euclideanSq_nonneg q
    rcases le_or_gt ε 0 with hε0 | hε0
    · nlinarith
    · have : ε * euclideanSq q ≤ ε * (Λ * dot q (S.homogenized⁻¹.mulVec q)) :=
        mul_le_mul_of_nonneg_left hq hε0.le
      nlinarith

/-- `|q|² ≤ 4Λ J₁(Ψ, 0, q)` when `J₁` is nondegenerate at `Ψ`. -/
theorem J1Nondegenerate.euclideanSq_le_right (hA : HomogenizedMatrixBounds S.homogenized Λ)
    (hΛ : 0 ≤ Λ) (hnd : J1Nondegenerate S a Ψ) (q : Vec d) :
    euclideanSq q ≤ 4 * Λ * J1 a Ψ 0 q := by
  have h1 := (hnd 0 q).2
  have h2 := euclideanSq_le_mul_dot_inv_mulVec hA S.symmetric hΛ q
  nlinarith

/-- **(4.27)**: for `J₁` nondegenerate at `Ψ`, the maximizer `v(·, Ψ, 0, q)` has Gaussian energy
`|q|²/(2Λ²) ≤ ∫ Ψ |∇v|² ≤ 2|q|²`. -/
theorem IsJ1Maximizer.energy_bounds_right (hS : J1Structure S a) (hΨ : J1Mask S a Ψ)
    (hA : HomogenizedMatrixBounds S.homogenized Λ) (hΛ : 1 ≤ Λ) (hnd : J1Nondegenerate S a Ψ)
    {q : Vec d} {v : HarmonicA1 a} (hv : IsJ1Maximizer a Ψ 0 q v) :
    Integrable (fun x => Ψ x * euclideanNorm (v.grad x) ^ 2) ∧
      euclideanNorm q ^ 2 / (2 * Λ ^ 2) ≤ ∫ x, Ψ x * euclideanNorm (v.grad x) ^ 2 ∧
      ∫ x, Ψ x * euclideanNorm (v.grad x) ^ 2 ≤ 2 * euclideanNorm q ^ 2 := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have e : (fun x => Ψ x * euclideanNorm (v.grad x) ^ 2) =
      fun x => Ψ x * euclideanSq (v.grad x) := funext fun x => by rw [euclideanNorm_sq]
  rw [e, euclideanNorm_sq]
  obtain ⟨hi2, hlow, hup⟩ := hv.bounds hS hΨ
  obtain ⟨hi, hJ⟩ := hv.J1_eq_integral hS hΨ
  have hle : ∀ x, Ψ x * dot (v.grad x) ((a x).mulVec (v.grad x)) ≤
      Λ * (Ψ x * euclideanSq (v.grad x)) := fun x => by
    have := mul_le_mul_of_nonneg_left (a.elliptic x (v.grad x)).2 (hΨ.nonneg x)
    linarith
  have hJle : J1 a Ψ 0 q ≤ (Λ / 2) * ∫ x, Ψ x * euclideanSq (v.grad x) := by
    rw [hJ]
    have := integral_mono hi (hi2.const_mul Λ) hle
    rw [integral_const_mul] at this
    linarith
  have hq := hnd.euclideanSq_le_right hA hΛ0.le q
  refine ⟨hi2, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · have h0 : euclideanSq (0 : Vec d) = 0 := by simp [euclideanSq, dot]
    rw [h0, mul_zero, zero_add] at hup
    change (1 / 2 : ℝ) * _ ≤ J1 a Ψ 0 q at hlow
    linarith

/-- **(4.27) at the heat kernel mask `Φ_{x,R}`**: if (4.10) holds at `Φ_{x,R}` with error
`ε ≤ 1/(4Λ)`, then `|q|/(√2 Λ) ≤ ‖∇v(·, Φ_{x,R}, 0, q)‖_{L²(Φ_{x,R})} ≤ √2 |q|`. -/
theorem IsJ1Maximizer.norm_bounds_heatKernel {x : Vec d} {R : ℝ} (hS : J1Structure S a)
    (hΨ : J1Mask S a (heatKernel x R)) (hA : HomogenizedMatrixBounds S.homogenized Λ)
    (hΛ : 1 ≤ Λ) {ε : ℝ} (hε : ε ≤ 1 / (4 * Λ))
    (hJ : ∀ p q : Vec d, |J1Heat a x R p q - homogenizedJ1 S.homogenized p q| ≤
      ε * (euclideanNorm p ^ 2 + euclideanNorm q ^ 2))
    {q : Vec d} {v : HarmonicA1 a} (hv : IsJ1Maximizer a (heatKernel x R) 0 q v) :
    Integrable (fun y => heatKernel x R y * euclideanNorm (v.grad y) ^ 2) ∧
      euclideanNorm q / (Real.sqrt 2 * Λ) ≤
        Real.sqrt (∫ y, heatKernel x R y * euclideanNorm (v.grad y) ^ 2) ∧
      Real.sqrt (∫ y, heatKernel x R y * euclideanNorm (v.grad y) ^ 2) ≤
        Real.sqrt 2 * euclideanNorm q := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hnd := J1Nondegenerate_of_abs_sub_le (S := S) (a := a) (Ψ := heatKernel x R) hA hΛ hε hJ
  obtain ⟨hi, hlow, hup⟩ := hv.energy_bounds_right hS hΨ hA hΛ hnd
  have hqn := euclideanNorm_nonneg q
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  refine ⟨hi, ?_, ?_⟩
  · have e : euclideanNorm q / (Real.sqrt 2 * Λ) =
        Real.sqrt (euclideanNorm q ^ 2 / (2 * Λ ^ 2)) := by
      rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hqn, Real.sqrt_mul two_pos.le,
        Real.sqrt_sq hΛ0.le]
    rw [e]
    exact Real.sqrt_le_sqrt hlow
  · have e : Real.sqrt 2 * euclideanNorm q = Real.sqrt (2 * euclideanNorm q ^ 2) := by
      rw [Real.sqrt_mul two_pos.le, Real.sqrt_sq hqn]
    rw [e]
    exact Real.sqrt_le_sqrt hup

/-- The slope `q ↦ M⁻¹ b(0, q)` of the maximizers `v(·, Ψ, 0, q)`, as a linear map. -/
private def slopeRightMap (hΨ : J1Mask S a Ψ) : Vec d →ₗ[ℝ] Vec d where
  toFun q := J1Slope S a Ψ 0 q
  map_add' q q' := by simpa using hΨ.J1Slope_add_smul 1 1 0 q 0 q'
  map_smul' t q := by simpa using hΨ.J1Slope_add_smul t 0 0 q 0 0

private theorem slopeRightMap_apply (hΨ : J1Mask S a Ψ) (q : Vec d) :
    slopeRightMap hΨ q = J1Slope S a Ψ 0 q := rfl

/-- The corrected affine gradient `c ↦ ∇ℓ_c + ∇φ_c` at a point, as a linear map. -/
private def correctedAffineGradMap (S : HomogenizationData P) (a : CoefficientField d Λ)
    (x : Vec d) : Vec d →ₗ[ℝ] Vec d where
  toFun c := correctedAffineGrad S a c x
  map_add' c c' := correctedAffineGrad_add S a c c' x
  map_smul' t c := correctedAffineGrad_smul S a t c x

/-- **The slope map is onto** for `J₁` nondegenerate at `Ψ`: it is injective, since
`J₁(Ψ, 0, q) = ½ b(0, q)·M⁻¹ b(0, q)` vanishes when the slope does, and `|q|² ≤ 4Λ J₁(Ψ, 0, q)`. -/
private theorem slopeRightMap_surjective (hS : J1Structure S a) (hΨ : J1Mask S a Ψ)
    (hA : HomogenizedMatrixBounds S.homogenized Λ) (hΛ : 0 ≤ Λ) (hnd : J1Nondegenerate S a Ψ) :
    Function.Surjective (slopeRightMap hΨ) := by
  refine LinearMap.injective_iff_surjective.mp ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro q hq
  rw [slopeRightMap_apply] at hq
  have hJ : J1 a Ψ 0 q = 0 := by
    rw [hS.J1_eq_half_dot_slope hΨ, hq]
    simp [dot]
  have h := hnd.euclideanSq_le_right hA hΛ q
  rw [hJ, mul_zero] at h
  exact eq_zero_of_euclideanSq_le_zero h

/-- **`∇A₁` is parametrized by the maximizers `v(·, Ψ, 0, q)`.** For `J₁` nondegenerate at `Ψ`,
every `w ∈ A₁` has, up to a null set, the gradient of every maximizer of `J₁(Ψ, 0, q)` for some
`q`, and such a maximizer exists. -/
theorem J1Structure.exists_isJ1Maximizer_grad_eq (hS : J1Structure S a) (hΨ : J1Mask S a Ψ)
    (hA : HomogenizedMatrixBounds S.homogenized Λ) (hΛ : 0 ≤ Λ) (hnd : J1Nondegenerate S a Ψ)
    (w : HarmonicA1 a) :
    ∃ q : Vec d, (∃ v : HarmonicA1 a, IsJ1Maximizer a Ψ 0 q v) ∧
      ∀ v : HarmonicA1 a, IsJ1Maximizer a Ψ 0 q v → w.grad =ᵐ[volume] v.grad := by
  obtain ⟨c, hc⟩ := hS.liouville w
  obtain ⟨q, hq⟩ := slopeRightMap_surjective hS hΨ hA hΛ hnd c
  rw [slopeRightMap_apply] at hq
  obtain ⟨v₀, hv₀, -⟩ := hS.exists_isJ1Maximizer hΨ 0 q
  refine ⟨q, ⟨v₀, hv₀⟩, fun v hv => ?_⟩
  filter_upwards [hc, hv.grad_ae_eq hS hΨ] with x h1 h2
  rw [h1, h2, hq]

/-- **Step 1 of the proof of Lemma 4.15, at a mask**: for `J₁` nondegenerate at `Ψ`, every `w ∈ A₁`
with `‖∇w‖_{L²(Ψ)} ≤ 1` has the gradient of the maximizers `v(·, Ψ, 0, q)` for some `|q| ≤ √2 Λ`. -/
theorem exists_isJ1Maximizer_grad_eq_of_norm_le_one (hS : J1Structure S a) (hΨ : J1Mask S a Ψ)
    (hA : HomogenizedMatrixBounds S.homogenized Λ) (hΛ : 1 ≤ Λ) (hnd : J1Nondegenerate S a Ψ)
    (w : HarmonicA1 a) (hw : Real.sqrt (∫ x, Ψ x * euclideanNorm (w.grad x) ^ 2) ≤ 1) :
    ∃ q : Vec d, euclideanNorm q ≤ Real.sqrt 2 * Λ ∧
      (∃ v : HarmonicA1 a, IsJ1Maximizer a Ψ 0 q v) ∧
      ∀ v : HarmonicA1 a, IsJ1Maximizer a Ψ 0 q v → w.grad =ᵐ[volume] v.grad := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  obtain ⟨q, ⟨v, hv⟩, hall⟩ := hS.exists_isJ1Maximizer_grad_eq hΨ hA hΛ0.le hnd w
  refine ⟨q, ?_, ⟨v, hv⟩, hall⟩
  obtain ⟨-, hlow, -⟩ := hv.energy_bounds_right hS hΨ hA hΛ hnd
  have heq : ∫ x, Ψ x * euclideanNorm (w.grad x) ^ 2 =
      ∫ x, Ψ x * euclideanNorm (v.grad x) ^ 2 :=
    integral_congr_ae (by filter_upwards [hall v hv] with x hx; rw [hx])
  have hI : ∫ x, Ψ x * euclideanNorm (w.grad x) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ ∫ x, Ψ x * euclideanNorm (w.grad x) ^ 2 :=
      integral_nonneg fun x => mul_nonneg (hΨ.nonneg x) (sq_nonneg _)
    rw [← Real.sq_sqrt h0]
    nlinarith [Real.sqrt_nonneg (∫ x, Ψ x * euclideanNorm (w.grad x) ^ 2)]
  rw [← heq] at hlow
  have hq2 : euclideanNorm q ^ 2 ≤ 2 * Λ ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at hlow
    nlinarith
  have hs : Real.sqrt 2 * Λ = Real.sqrt (2 * Λ ^ 2) := by
    rw [Real.sqrt_mul two_pos.le, Real.sqrt_sq hΛ0.le]
  rw [hs]
  exact Real.le_sqrt_of_sq_le hq2

/-- **Step 1 of the proof of Lemma 4.15** at the heat kernel mask `Φ_{x,R}`: if (4.10) holds at
`Φ_{x,R}` with error `ε ≤ 1/(4Λ)`, then
`∇A₁(Φ_{x,R}) ⊆ {∇v(·, Φ_{x,R}, 0, q) : |q| ≤ √2 Λ}`, with `A₁(Φ_{x,R})` the set of `w ∈ A₁` with
`‖∇w‖_{L²(Φ_{x,R})} ≤ 1`. -/
theorem exists_isJ1Maximizer_grad_eq_heatKernel {x : Vec d} {R : ℝ} (hS : J1Structure S a)
    (hΨ : J1Mask S a (heatKernel x R)) (hA : HomogenizedMatrixBounds S.homogenized Λ)
    (hΛ : 1 ≤ Λ) {ε : ℝ} (hε : ε ≤ 1 / (4 * Λ))
    (hJ : ∀ p q : Vec d, |J1Heat a x R p q - homogenizedJ1 S.homogenized p q| ≤
      ε * (euclideanNorm p ^ 2 + euclideanNorm q ^ 2))
    (w : HarmonicA1 a)
    (hw : Real.sqrt (∫ y, heatKernel x R y * euclideanNorm (w.grad y) ^ 2) ≤ 1) :
    ∃ q : Vec d, euclideanNorm q ≤ Real.sqrt 2 * Λ ∧
      (∃ v : HarmonicA1 a, IsJ1Maximizer a (heatKernel x R) 0 q v) ∧
      ∀ v : HarmonicA1 a, IsJ1Maximizer a (heatKernel x R) 0 q v →
        w.grad =ᵐ[volume] v.grad :=
  exists_isJ1Maximizer_grad_eq_of_norm_le_one hS hΨ hA hΛ
    (J1Nondegenerate_of_abs_sub_le (S := S) (a := a) (Ψ := heatKernel x R) hA hΛ hε hJ) w hw

/-- **Linearity of `q ↦ ∇v(·, Ψ, 0, q)`**: `∇v(·, Ψ, 0, q) = Σⱼ qⱼ ∇v(·, Ψ, 0, eⱼ)` almost
everywhere. -/
theorem IsJ1Maximizer.grad_ae_eq_sum (hS : J1Structure S a) (hΨ : J1Mask S a Ψ)
    {v : Fin d → HarmonicA1 a} (hvj : ∀ j, IsJ1Maximizer a Ψ 0 (unitVector j) (v j)) {q : Vec d}
    {u : HarmonicA1 a} (hu : IsJ1Maximizer a Ψ 0 q u) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), u.grad x = ∑ j, q j • (v j).grad x := by
  have hall : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ j,
      (v j).grad x = correctedAffineGrad S a (J1Slope S a Ψ 0 (unitVector j)) x :=
    ae_all_iff.mpr fun j => (hvj j).grad_ae_eq hS hΨ
  filter_upwards [hu.grad_ae_eq hS hΨ, hall] with x hx hj
  simp only [hj]
  have h1 : slopeRightMap hΨ q = ∑ j, q j • slopeRightMap hΨ (unitVector j) := by
    conv_lhs => rw [← sum_smul_unitVector_eq q]
    rw [map_sum]
    simp only [map_smul]
  simp only [slopeRightMap_apply] at h1
  rw [hx, h1]
  change correctedAffineGradMap S a x _ = ∑ j, q j • correctedAffineGradMap S a x _
  rw [map_sum]
  simp only [map_smul]

end Maximizers

end QSH
