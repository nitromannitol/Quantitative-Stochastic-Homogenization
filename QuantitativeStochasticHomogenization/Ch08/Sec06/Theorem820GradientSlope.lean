import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820Gradient

/-!
# Theorem 8.20, (8.71), Step 3: the slope `ξ` against `∇P̄(t, x - y)`

Armstrong–Kuusi–Mourrat, proof of Theorem 8.20, Step 3 (AKM.txt 21310-21345), for one realization
(plan row G10, part G10b). `green_corrected_slope` (Theorem820Gradient) bounds `r |q - ξ|` given a
Taylor bound for `P̄` on `Q_r(t + δ, x)` and a bound on `P - P̄` from (8.70). This file:

* the Taylor bound (the print's display "sup_{Q_r(t,x)} |P̄(s, z - y) - P̄(t, x - y) + …| ⩽ C r²
  ‖∇²P̄‖"): a second order Taylor bound in space through the Hessian norm, and the mean value
  theorem in time, with the Gaussian bounds of `HomogenizedHeatKernel` and `gaussian_shift_le`;
* the bound on `P - P̄` on `Q_{√t/8}(t + δ, x)` from `Theorem820PointwiseAbove`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Second order Taylor bounds in `ℝ^d` -/

private theorem eq_sum_smul_unitVector_g10 (a : Vec d) : a = ∑ i, a i • unitVector i := by
  funext k
  simp [unitVector, Finset.sum_apply, Pi.single_apply]

/-- A continuous bilinear form in the coordinates: `B a b = ∑ᵢⱼ aᵢ bⱼ B eᵢ eⱼ`. -/
theorem clm_bilinear_eq_sum (B : Vec d →L[ℝ] Vec d →L[ℝ] ℝ) (a b : Vec d) :
    B a b = ∑ i, ∑ j, a i * b j * B (unitVector i) (unitVector j) := by
  have h1 : B a b = ∑ i, a i * B (unitVector i) b := by
    conv_lhs => rw [eq_sum_smul_unitVector_g10 a]
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, _root_.smul_apply, smul_eq_mul]
  have h2 : ∀ i, B (unitVector i) b = ∑ j, b j * B (unitVector i) (unitVector j) := by
    intro i
    conv_lhs => rw [eq_sum_smul_unitVector_g10 b]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `Df(w) v = ∇f(w) · v` (a private copy of the lemma of `CorrectorHeatCalculus`, kept to avoid
the import). -/
private theorem fderiv_apply_eq_dot_gradient_g10 (f : Vec d → ℝ) (w v : Vec d) :
    fderiv ℝ f w v = dot (gradient f w) v := by
  conv_lhs => rw [eq_sum_smul_unitVector_g10 v]
  rw [map_sum]
  unfold dot gradient coordinateDerivative
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  ring

/-- The sup norm is at most the Euclidean norm. -/
private theorem norm_le_euclideanNorm_g10 (v : Vec d) : ‖v‖ ≤ euclideanNorm v := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  exact Real.abs_le_sqrt (sq_apply_le_euclideanSq_hk v i)

/-- **The second derivative from the Hessian norm**: `‖D²f(x)‖ ≤ d² |∇²f(x)|` for `f ∈ C²`. -/
theorem norm_fderiv_fderiv_le_hessianNorm {f : Vec d → ℝ} (hf : ContDiff ℝ 2 f) (x : Vec d) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ (d : ℝ) ^ 2 * hessianNorm f x := by
  have hdf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hent : ∀ i j : Fin d, fderiv ℝ (fderiv ℝ f) x (unitVector i) (unitVector j) =
      coordinateDerivative i (coordinateDerivative j f) x := by
    intro i j
    show _ = fderiv ℝ (fun y => fderiv ℝ f y (unitVector j)) x (unitVector i)
    rw [fderiv_clm_apply (hdf x) (differentiableAt_const _)]
    simp
  have hH : ∀ i j : Fin d, |coordinateDerivative i (coordinateDerivative j f) x| ≤
      hessianNorm f x := by
    intro i j
    refine Real.abs_le_sqrt ?_
    have h1 : coordinateDerivative i (coordinateDerivative j f) x ^ 2 ≤
        ∑ j' : Fin d, coordinateDerivative i (coordinateDerivative j' f) x ^ 2 :=
      Finset.single_le_sum (f := fun j' => coordinateDerivative i (coordinateDerivative j' f) x ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j' : Fin d, coordinateDerivative i (coordinateDerivative j' f) x ^ 2 ≤
        ∑ i' : Fin d, ∑ j' : Fin d, coordinateDerivative i' (coordinateDerivative j' f) x ^ 2 :=
      Finset.single_le_sum
        (f := fun i' => ∑ j' : Fin d, coordinateDerivative i' (coordinateDerivative j' f) x ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact h1.trans h2
  have hN : 0 ≤ hessianNorm f x := Real.sqrt_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun a b => ?_
  rw [clm_bilinear_eq_sum, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |∑ j, a i * b j * fderiv ℝ (fderiv ℝ f) x (unitVector i) (unitVector j)|
      ≤ ∑ _i : Fin d, ∑ _j : Fin d, ‖a‖ * ‖b‖ * hessianNorm f x := by
        refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun j _ => ?_
        rw [hent, abs_mul, abs_mul]
        have ha : |a i| ≤ ‖a‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm a i
        have hb : |b j| ≤ ‖b‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm b j
        exact mul_le_mul (mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)) (hH i j)
          (abs_nonneg _) (by positivity)
    _ = (d : ℝ) ^ 2 * hessianNorm f x * ‖a‖ * ‖b‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Second order Taylor bound**: `|f(w + v) - f(w) - Df(w) v| ≤ M ‖v‖²` when `‖D²f‖ ≤ M` on the
segment `[w, w + v]` (the mean value theorem twice). -/
private theorem abs_sub_sub_fderiv_le {f : Vec d → ℝ} (hf : ContDiff ℝ 2 f) {w v : Vec d} {M : ℝ}
    (hM : ∀ p ∈ segment ℝ w (w + v), ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ M) :
    |f (w + v) - f w - fderiv ℝ f w v| ≤ M * ‖v‖ ^ 2 := by
  have hdf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hs : Convex ℝ (segment ℝ w (w + v)) := convex_segment _ _
  have hw : w ∈ segment ℝ w (w + v) := left_mem_segment ℝ _ _
  have hwv : w + v ∈ segment ℝ w (w + v) := right_mem_segment ℝ _ _
  have hM0 : 0 ≤ M := (norm_nonneg (fderiv ℝ (fderiv ℝ f) w)).trans (hM w hw)
  have h1 : ∀ p ∈ segment ℝ w (w + v), ‖fderiv ℝ f p - fderiv ℝ f w‖ ≤ M * ‖v‖ := by
    intro p hp
    have h := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (hdf z).hasFDerivAt.hasFDerivWithinAt) hM hw hp
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hM0)
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
    have e : a • w + b • (w + v) - w = b • v := by
      rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul]
      abel
    rw [e, norm_smul, Real.norm_of_nonneg hb]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have hg : ∀ p ∈ segment ℝ w (w + v), HasFDerivWithinAt
      (fun x => f x - fderiv ℝ f w (x - w)) (fderiv ℝ f p - fderiv ℝ f w)
      (segment ℝ w (w + v)) p := by
    intro p _
    have hL : HasFDerivAt (fun x => fderiv ℝ f w (x - w)) (fderiv ℝ f w) p := by
      have := (fderiv ℝ f w).hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const w)
      rw [ContinuousLinearMap.comp_id] at this
      exact this
    exact ((hfd p).hasFDerivAt.sub hL).hasFDerivWithinAt
  have h2 := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hg h1 hw hwv
  rw [Real.norm_eq_abs] at h2
  have e1 : (f (w + v) - fderiv ℝ f w (w + v - w)) - (f w - fderiv ℝ f w (w - w)) =
      f (w + v) - f w - fderiv ℝ f w v := by
    rw [add_sub_cancel_left, sub_self, map_zero]
    ring
  rw [e1, add_sub_cancel_left] at h2
  calc _ ≤ M * ‖v‖ * ‖v‖ := h2
    _ = M * ‖v‖ ^ 2 := by ring

/-! ## The Taylor bound for `P̄` on `Q_r(t + δ, x)` -/

/-- The Gaussian shift in the form used here: for `τ ∈ [t/2, (1 + ε)t]` and
`|p - w| ≤ (d + 1)√t`, `τ^{-d/2} e^{-α₁|p|²/(4τ)} ≤ c(d, α, ε) t^{-d/2} e^{-α|w|²/(4t)}`. -/
private theorem gaussianDecay_shift_le_g10 {α α₁ ε t τ : ℝ} (hα : 0 ≤ α) (hε : 0 < ε)
    (hεα : α * (1 + ε) ^ 2 ≤ α₁) (ht : 0 < t) (hτ1 : t / 2 ≤ τ) (hτ2 : τ ≤ (1 + ε) * t)
    {p w : Vec d} (hp : euclideanNorm (p - w) ≤ ((d : ℝ) + 1) * Real.sqrt t) :
    gaussianDecay α₁ τ p ≤ envelopeConst d α ε * gaussianDecay α t w := by
  have h := gaussian_shift_le (y := (0 : Vec d)) hα hε hεα ht hτ1 hτ2 hp
  simp only [sub_zero] at h
  exact h

/-- **The Taylor bound for `P̄`** (AKM 21330-21336, "sup_{Q_r(t,x)} |P̄(s, z - y) - P̄(t, x - y) -
(z - x)·∇P̄(t, x - y)| ⩽ C r² ‖∇²P̄(·, y)‖_{L^∞}", the `L^∞` norms by (8.92)): for
`α₁ ∈ (0, Λ⁻¹)`, `α(1 + ε)² ≤ α₁`, `0 ≤ δ ≤ min(εt, r²)` and `0 < r ≤ √t/8`, on `Q_r(t + δ, x)`,
`|P̄(t, x - y) + ∇P̄(t, x - y)·(z - x) - P̄(s, z - y)|
≤ C c(d, α, ε) t⁻¹ t^{-d/2} e^{-α|x-y|²/(4t)} r²`.
The time derivative of `P̄` enters through `|s - t| ≤ r²`. -/
theorem exists_homogenizedHeatKernel_taylor_le {Λ α α₁ ε : ℝ} (hα₁ : α₁ ∈ Ioo (0 : ℝ) Λ⁻¹)
    (hα : 0 ≤ α) (hε : 0 < ε) (hεα : α * (1 + ε) ^ 2 ≤ α₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ (t δ r : ℝ) (x y : Vec d), 0 < t → 0 ≤ δ → δ ≤ ε * t → δ ≤ r ^ 2 → 0 < r →
        r ≤ Real.sqrt t / 8 → ∀ z ∈ backwardCylinder x (t + δ) r,
          |homogenizedHeatKernel A t (x - y) +
              dot (gradient (homogenizedHeatKernel A t) (x - y)) (z.1 - x) -
              homogenizedHeatKernel A z.2 (z.1 - y)| ≤
            C * envelopeConst d α ε * t⁻¹ * gaussianDecay α t (x - y) * r ^ 2 := by
  obtain ⟨CH, hCH0, hH⟩ := exists_hessianNorm_homogenizedHeatKernel_le_gaussianDecay (d := d) hα₁
  obtain ⟨CT, hCT0, hT⟩ := exists_deriv_time_homogenizedHeatKernel_le_gaussianDecay (d := d) hα₁
  refine ⟨(d : ℝ) ^ 2 * CH + 2 * CT, by positivity, fun A hsymm hA t δ r x y ht hδ0 hδt hδr hr
    hrt z hz => ?_⟩
  set E := envelopeConst d α ε * gaussianDecay α t (x - y) with hE
  have hst : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hr2 : r ^ 2 ≤ t / 64 := by
    have := pow_le_pow_left₀ hr.le hrt 2
    rw [div_pow, hsq] at this
    linarith
  have hz1 : euclideanNorm (z.1 - x) < r := hz.1
  have hdist : ∀ p : Vec d, euclideanNorm (p - (x - y)) ≤ euclideanNorm (z.1 - x) →
      euclideanNorm (p - (x - y)) ≤ ((d : ℝ) + 1) * Real.sqrt t := by
    intro p hp
    have h8 : r ≤ Real.sqrt t := by linarith
    have : Real.sqrt t ≤ ((d : ℝ) + 1) * Real.sqrt t := by
      have : (0 : ℝ) ≤ d * Real.sqrt t := by positivity
      linarith
    linarith
  -- the space part, at the time `t`
  set w := x - y
  set v := z.1 - x
  have hwv : w + v = z.1 - y := by simp only [w, v]; abel
  have hspace : |homogenizedHeatKernel A t (w + v) - homogenizedHeatKernel A t w -
      fderiv ℝ (homogenizedHeatKernel A t) w v| ≤ (d : ℝ) ^ 2 * (CH * t⁻¹ * E) * r ^ 2 := by
    have hf : ContDiff ℝ 2 (homogenizedHeatKernel A t) :=
      (contDiff_homogenizedHeatKernel A t).of_le le_top
    refine (abs_sub_sub_fderiv_le hf (M := (d : ℝ) ^ 2 * (CH * t⁻¹ * E)) fun p hp => ?_).trans ?_
    · refine (norm_fderiv_fderiv_le_hessianNorm hf p).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have h1 := hH A hsymm hA t ht p
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
      have hpw : a • w + b • (w + v) - w = b • v := by
        rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul]
        abel
      have hsh := gaussianDecay_shift_le_g10 (τ := t) hα hε hεα ht (by linarith)
        (by nlinarith [mul_pos hε ht])
        (p := a • w + b • (w + v)) (w := w) (hdist _ (by
          rw [hpw, euclideanNorm_smul_abs, abs_of_nonneg hb]
          exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (by linarith)))
      have hinv : 0 ≤ t⁻¹ := inv_nonneg.2 ht.le
      calc hessianNorm (homogenizedHeatKernel A t) (a • w + b • (w + v))
          = t⁻¹ * (t * hessianNorm (homogenizedHeatKernel A t) (a • w + b • (w + v))) := by
            field_simp
        _ ≤ t⁻¹ * (CH * gaussianDecay α₁ t (a • w + b • (w + v))) :=
            mul_le_mul_of_nonneg_left h1 hinv
        _ ≤ t⁻¹ * (CH * E) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsh hCH0) hinv
        _ = CH * t⁻¹ * E := by ring
    · have hv : ‖v‖ ≤ r := (norm_le_euclideanNorm_g10 v).trans hz1.le
      have hE0 : 0 ≤ E := by
        have := gaussianDecay_nonneg (α := α) ht (x - y)
        rw [hE]; unfold envelopeConst; positivity
      have hinv : 0 ≤ t⁻¹ := inv_nonneg.2 ht.le
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) (by positivity)
  -- the time part, at the point `z - y`
  have hs1 : t - r ^ 2 < z.2 := by linarith [hz.2.1]
  have hs2 : z.2 < t + δ := hz.2.2
  have htime : |homogenizedHeatKernel A z.2 (w + v) - homogenizedHeatKernel A t (w + v)| ≤
      CT * (2 * t⁻¹) * E * r ^ 2 := by
    have hI : ∀ τ ∈ uIcc t z.2, t / 2 ≤ τ ∧ τ ≤ (1 + ε) * t := by
      intro τ hτ
      rcases le_total t z.2 with h | h
      · rw [uIcc_of_le h] at hτ
        exact ⟨by linarith [hτ.1], by nlinarith [hτ.2]⟩
      · rw [uIcc_of_ge h] at hτ
        exact ⟨by linarith [hτ.1], by nlinarith [hτ.2]⟩
    have hder : ∀ τ ∈ uIcc t z.2, HasDerivWithinAt (fun τ => homogenizedHeatKernel A τ (w + v))
        (deriv (fun τ => homogenizedHeatKernel A τ (w + v)) τ) (uIcc t z.2) τ := by
      intro τ hτ
      have hτ0 : 0 < τ := by linarith [(hI τ hτ).1]
      exact (hasDerivAt_homogenizedHeatKernel_time A hτ0 (w + v)).differentiableAt.hasDerivAt
        |>.hasDerivWithinAt
    have hbd : ∀ τ ∈ uIcc t z.2, ‖deriv (fun τ => homogenizedHeatKernel A τ (w + v)) τ‖ ≤
        CT * (2 * t⁻¹) * E := by
      intro τ hτ
      obtain ⟨hτ1, hτ2⟩ := hI τ hτ
      have hτ0 : 0 < τ := by linarith
      have h1 := hT A hsymm hA τ hτ0 (w + v)
      have hsh := gaussianDecay_shift_le_g10 hα hε hεα ht hτ1 hτ2 (p := w + v) (w := w)
        (hdist _ (by rw [add_sub_cancel_left]))
      rw [Real.norm_eq_abs]
      have hτinv : τ⁻¹ ≤ 2 * t⁻¹ := by
        rw [inv_le_comm₀ hτ0 (by positivity), mul_inv, inv_inv]
        linarith
      have hg0 : 0 ≤ gaussianDecay α₁ τ (w + v) := gaussianDecay_nonneg hτ0 _
      calc |deriv (fun τ => homogenizedHeatKernel A τ (w + v)) τ|
          = τ⁻¹ * (τ * |deriv (fun τ => homogenizedHeatKernel A τ (w + v)) τ|) := by
            field_simp
        _ ≤ τ⁻¹ * (CT * gaussianDecay α₁ τ (w + v)) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hτ0.le)
        _ ≤ (2 * t⁻¹) * (CT * E) := mul_le_mul hτinv
            (mul_le_mul_of_nonneg_left hsh hCT0) (by positivity) (by positivity)
        _ = CT * (2 * t⁻¹) * E := by ring
    have h := (convex_uIcc t z.2).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd
      left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ ?_)
    · rw [abs_le]; constructor <;> nlinarith
    · have := gaussianDecay_nonneg (α := α) ht (x - y)
      rw [hE]; unfold envelopeConst; positivity
  rw [← fderiv_apply_eq_dot_gradient_g10, ← hwv]
  have e : homogenizedHeatKernel A t w + fderiv ℝ (homogenizedHeatKernel A t) w v -
      homogenizedHeatKernel A z.2 (w + v) =
      -((homogenizedHeatKernel A t (w + v) - homogenizedHeatKernel A t w -
        fderiv ℝ (homogenizedHeatKernel A t) w v) +
        (homogenizedHeatKernel A z.2 (w + v) - homogenizedHeatKernel A t (w + v))) := by ring
  rw [e, abs_neg]
  refine (abs_add_le _ _).trans ?_
  have := add_le_add hspace htime
  rw [hE] at this
  calc _ ≤ _ := this
    _ = _ := by ring

/-! ## The bound on `P̄ - P` from (8.70) -/

/-- **(8.70) on `Q_{√t/8}(t + δ, x)`** (the term "(8.70)" of AKM 21323-21328): if
`Y(y) ≤ √(t/2)` and `0 ≤ δ ≤ εt`, then at every `(s, z)` of the cylinder,
`|P̄(s, z - y) - P(s, z, y)| ≤ c (t/2)^{-δ'(d-σ)} c(d, α, ε) t^{-d/2} e^{-α|x-y|²/(4t)}`. -/
theorem homogenized_sub_green_le_on_cylinder {Λ : ℝ} {Pr : Measure (CoefficientField d Λ)}
    (S : HomogenizationData Pr) {Pg : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {Y : Vec d → CoefficientField d Λ → ℝ} {δ' σ cB α α₁ ε t δ : ℝ} {a : CoefficientField d Λ}
    {x y : Vec d} (h870 : Theorem820PointwiseAbove S Pg Y δ' σ cB α₁ a) (hcB : 0 ≤ cB)
    (hκ : 0 ≤ δ' * ((d : ℝ) - σ)) (hα : 0 ≤ α) (hε : 0 < ε) (hεα : α * (1 + ε) ^ 2 ≤ α₁)
    (ht : 0 < t) (hδ0 : 0 ≤ δ) (hδt : δ ≤ ε * t) (hY : Y y a ≤ Real.sqrt (t / 2)) :
    ∀ z ∈ backwardCylinder x (t + δ) (Real.sqrt t / 8),
      |homogenizedHeatKernel (homogenizedMatrix Pr) z.2 (z.1 - y) - Pg a z.2 z.1 y| ≤
        cB * (t / 2) ^ (-δ' * ((d : ℝ) - σ)) *
          (envelopeConst d α ε * gaussianDecay α t (x - y)) := by
  intro z hz
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hR2 : (Real.sqrt t / 8) ^ 2 = t / 64 := by rw [div_pow, hsq]; norm_num
  have hs1 : t / 2 ≤ z.2 := by have := hz.2.1; rw [hR2] at this; linarith
  have hs2 : z.2 ≤ (1 + ε) * t := by linarith [hz.2.2]
  have hs0 : 0 < z.2 := by linarith
  have h := (h870 z.1 y z.2 hs0).2 (hY.trans (Real.sqrt_le_sqrt hs1))
  have h1 : |homogenizedHeatKernel (homogenizedMatrix Pr) z.2 (z.1 - y) - Pg a z.2 z.1 y| ≤
      cB * z.2 ^ (-δ' * ((d : ℝ) - σ)) * gaussianDecay α₁ z.2 (z.1 - y) := by
    rw [abs_sub_comm]
    linarith [abs_nonneg (greenTwoScaleExpansion (homogenizedMatrix Pr)
      (fun e => (S.corrector e).potential a) z.2 z.1 y - Pg a z.2 z.1 y)]
  have he : -δ' * ((d : ℝ) - σ) ≤ 0 := by rw [neg_mul]; linarith
  have hpow : z.2 ^ (-δ' * ((d : ℝ) - σ)) ≤ (t / 2) ^ (-δ' * ((d : ℝ) - σ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hs1 he
  have hz1 : euclideanNorm (z.1 - x) < Real.sqrt t / 8 := hz.1
  have hsh := gaussianDecay_shift_le_g10 hα hε hεα ht hs1 hs2 (p := z.1 - y) (w := x - y) (by
    rw [show z.1 - y - (x - y) = z.1 - x by abel]
    have : (0 : ℝ) ≤ d * Real.sqrt t := by positivity
    have : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
    nlinarith)
  exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow hcB) hsh
    (gaussianDecay_nonneg hs0 _) (by positivity))

/-! ## The absorption of `|ξ|` and the choice of `r` -/

/-- **The absorption of `|ξ|`** (Filled gap: the print bounds `‖φ_ξ - (φ_ξ)_{B_r}‖` by
`C r^{1-γ(d-σ)} |ξ|` and then uses `|ξ| ≲ t^{-1/2-d/2} e^{…}` without saying so, AKM 21364-21368).
Here `∑ₖ |ξₖ| ≤ d (|q| + |q - ξ|)`, and when `2^{d+1} d K r^{-θ} ≤ ½` the `|q - ξ|` part is
absorbed: from `r |q - ξ| ≤ 2^{d+1} (R + ∑ₖ |ξₖ| K r^{1-θ})`,
`|q - ξ| ≤ 2^{d+2} (R/r + d K r^{-θ} |q|)`. -/
theorem euclideanNorm_sub_le_of_absorb {r R K θ : ℝ} {q ξ : Vec d} (hr : 0 < r) (hK : 0 ≤ K)
    (h : r * euclideanNorm (q - ξ) ≤ 2 * 2 ^ d * (R + (∑ k, |ξ k|) * (K * r ^ (1 - θ))))
    (habs : 2 * 2 ^ d * (d : ℝ) * K * r ^ (-θ) ≤ 1 / 2) :
    euclideanNorm (q - ξ) ≤ 4 * 2 ^ d * (R / r + (d : ℝ) * K * r ^ (-θ) * euclideanNorm q) := by
  set e := euclideanNorm (q - ξ) with he
  set n := euclideanNorm q with hn
  set u := r ^ (-θ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hr.le _
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  have hn0 : 0 ≤ n := Real.sqrt_nonneg _
  have hξ : euclideanNorm ξ ≤ n + e := by
    have h1 := euclideanNorm_add_le q ((-1 : ℝ) • (q - ξ))
    rw [euclideanNorm_smul_abs, abs_neg, abs_one, one_mul] at h1
    have e1 : q + (-1 : ℝ) • (q - ξ) = ξ := by
      funext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [e1] at h1
    exact h1
  have hsum : ∑ k, |ξ k| ≤ (d : ℝ) * (n + e) := by
    calc ∑ k, |ξ k| ≤ ∑ _k : Fin d, euclideanNorm ξ :=
          Finset.sum_le_sum fun k _ => Real.abs_le_sqrt (sq_apply_le_euclideanSq_hk ξ k)
      _ = (d : ℝ) * euclideanNorm ξ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (d : ℝ) * (n + e) := mul_le_mul_of_nonneg_left hξ (Nat.cast_nonneg d)
  have hrp : r ^ (1 - θ) = r * u := by
    rw [hu, Real.rpow_sub hr, Real.rpow_one, Real.rpow_neg hr.le, div_eq_mul_inv]
  have h2 : (∑ k, |ξ k|) * (K * r ^ (1 - θ)) ≤ ((d : ℝ) * (n + e)) * (K * (r * u)) := by
    rw [hrp]
    exact mul_le_mul_of_nonneg_right hsum (by positivity)
  have h3 : r * e ≤ 2 * 2 ^ d * R + 2 * 2 ^ d * ((d : ℝ) * K * u) * (r * n) +
      (2 * 2 ^ d * (d : ℝ) * K * u) * (r * e) := by
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * 2 ^ d)
    nlinarith
  have h4 : (2 * 2 ^ d * (d : ℝ) * K * u) * (r * e) ≤ 1 / 2 * (r * e) :=
    mul_le_mul_of_nonneg_right habs (by positivity)
  have h5 : r * e ≤ r * (4 * 2 ^ d * (R / r + (d : ℝ) * K * u * n)) := by
    have e2 : r * (4 * 2 ^ d * (R / r + (d : ℝ) * K * u * n)) =
        4 * 2 ^ d * R + 4 * 2 ^ d * ((d : ℝ) * K * u) * (r * n) := by
      field_simp
    rw [e2]
    linarith
  exact le_of_mul_le_mul_left h5 hr

/-- **`|∇P̄(t, x - y) - ξ|` with `r = ½ t^{(1-θ)/2}`** (AKM 21336-21364), for one realization,
with the two exponents of the print: `θ` of Step 1 for the radius `r₀ = ½ t^{(1-θ)/2}` and the
exponent `γ` of the `L²` oscillation (3.85) of the correctors at `x` (the print's `γ(d-σ)`,
`CorrectorL2Above … x X γ K`). Under the hypotheses of `green_corrected_slope` with `P = P(a)` and
`P̄ = P̄_{ā}`, the Taylor bound of `P̄` with the constant `C_T`
(`exists_homogenizedHeatKernel_taylor_le`), the gradient bound
`√t |∇P̄(t, ·)| ≤ C_g t^{-d/2} e^{-α₁|·|²/(4t)}` (`exists_gradient_…`), (8.70) above `Y` with
`Y(y) ≤ √(t/2)`, `X ≤ r₀ ≤ √t/8` and `2^{d+1} d K r₀^{-γ} ≤ ½`: there is `ξ` with (8.94) at every
`r ∈ [X, √t/8]` and
`|∇P̄(t, x - y) - ξ| ≤ 2^{d+2} (R/r₀ + d K r₀^{-γ} C_g t^{-1/2} G)`, where
`G = t^{-d/2} e^{-α|x-y|²/(4t)}`,
`M = CA(α₁) c(d,α,ε) G` and
`R = C₁ (2r₀/√t)² M + C_T c(d,α,ε) t⁻¹ G r₀² + c (t/2)^{-δ'(d-σ)} c(d,α,ε) G`.
With `r₀ = ½ t^{(1-θ)/2}` the three terms of `R/r₀` and the corrector term are
`C t^{-1/2} G` times `t^{-θ/2}`, `t^{-θ/2}`, `t^{θ/2-δ'(d-σ)}` and `t^{-γ(1-θ)/2}`; the choice
of the exponents ("after shrinking δ") is made where Theorem 8.20 is assembled. -/
theorem green_slope_le {Λ : ℝ} {Pr : Measure (CoefficientField d Λ)}
    (S : HomogenizationData Pr) {a : CoefficientField d Λ}
    {Pg : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ} {Y : Vec d → CoefficientField d Λ → ℝ}
    {DxP DyP : ℝ → Vec d → Vec d → Vec d} {CA : ℝ → ℝ}
    {C₁ C81 C82 X α α₁ ε t δ θ γ K δ' σ cB CT Cg : ℝ} {x y : Vec d}
    (h81 : CentredLemma81 d Λ C81) (h82 : CentredLemma82 d Λ C82)
    (hC81 : 0 ≤ C81) (hC82 : 0 ≤ C82) (hC₁ : 0 ≤ C₁)
    (hP : IsParabolicGreenFunction a (Pg a) DxP DyP)
    (hDx : ∀ τ : ℝ, 0 < τ → HasWeakGradient univ (fun w => Pg a τ w y) (fun w => DxP τ w y))
    (hNA : IsNashAronsonBounded Λ (Pg a) CA) (hCA : 0 ≤ CA α₁)
    (hφc : ∀ k : Fin d, Continuous ((S.corrector (unitVector k)).potential a))
    (hφg : ∀ k : Fin d, HasWeakGradient univ ((S.corrector (unitVector k)).potential a)
      ((S.corrector (unitVector k)).grad a))
    (hC11 : CaloricC11At S a X C₁ x) (hα : 0 ≤ α) (hα₁ : 0 < α₁) (hα₁Λ : α₁ < Λ⁻¹) (hε : 0 < ε)
    (hεα : α * (1 + ε) ^ 2 ≤ α₁) (ht : 0 < t) (hX : 0 < X) (hδ : 0 < δ) (hδt : δ ≤ ε * t)
    (hδX : δ ≤ X ^ 2) (hK : 0 ≤ K)
    (hosc : CorrectorL2Above (fun e => (S.corrector e).potential a) x X γ K)
    (hCT0 : 0 ≤ CT)
    (hCT : ∀ (t δ r : ℝ) (x y : Vec d), 0 < t → 0 ≤ δ → δ ≤ ε * t → δ ≤ r ^ 2 → 0 < r →
      r ≤ Real.sqrt t / 8 → ∀ z ∈ backwardCylinder x (t + δ) r,
        |homogenizedHeatKernel (homogenizedMatrix Pr) t (x - y) +
            dot (gradient (homogenizedHeatKernel (homogenizedMatrix Pr) t) (x - y)) (z.1 - x) -
            homogenizedHeatKernel (homogenizedMatrix Pr) z.2 (z.1 - y)| ≤
          CT * envelopeConst d α ε * t⁻¹ * gaussianDecay α t (x - y) * r ^ 2)
    (hCg : Real.sqrt t *
        euclideanNorm (gradient (homogenizedHeatKernel (homogenizedMatrix Pr) t) (x - y)) ≤
      Cg * gaussianDecay α₁ t (x - y))
    (h870 : Theorem820PointwiseAbove S Pg Y δ' σ cB α₁ a) (hcB : 0 ≤ cB)
    (hκ : 0 ≤ δ' * ((d : ℝ) - σ)) (hY : Y y a ≤ Real.sqrt (t / 2))
    (hXr : X ≤ t ^ ((1 - θ) / 2) / 2) (hr8 : t ^ ((1 - θ) / 2) / 2 ≤ Real.sqrt t / 8)
    (habs : 2 * 2 ^ d * (d : ℝ) * K * (t ^ ((1 - θ) / 2) / 2) ^ (-γ) ≤ 1 / 2) :
    ∃ ξ : Vec d,
      (∀ r : ℝ, X ≤ r → r ≤ Real.sqrt t / 8 →
        (∀ i, MemLp (fun w => (DxP t w y - correctedAffineGrad S a ξ w) i) 2
          (volume.restrict (ball x r))) ∧
        vectorRms volume (ball x r) (fun w => DxP t w y - correctedAffineGrad S a ξ w) ≤
          C82 * (C81 * (2 * r)⁻¹ * (C₁ * (2 * (2 * r) / (Real.sqrt t / 2)) ^ 2 *
            (CA α₁ * envelopeConst d α ε * gaussianDecay α t (x - y))))) ∧
      euclideanNorm (gradient (homogenizedHeatKernel (homogenizedMatrix Pr) t) (x - y) - ξ) ≤
        4 * 2 ^ d *
          ((C₁ * (t ^ ((1 - θ) / 2) / 2 / (Real.sqrt t / 2)) ^ 2 *
                (CA α₁ * envelopeConst d α ε * gaussianDecay α t (x - y)) +
              (CT * envelopeConst d α ε * t⁻¹ * gaussianDecay α t (x - y) *
                  (t ^ ((1 - θ) / 2) / 2) ^ 2 +
                cB * (t / 2) ^ (-δ' * ((d : ℝ) - σ)) *
                  (envelopeConst d α ε * gaussianDecay α t (x - y)))) /
              (t ^ ((1 - θ) / 2) / 2) +
            (d : ℝ) * K * (t ^ ((1 - θ) / 2) / 2) ^ (-γ) *
              (Cg * (Real.sqrt t)⁻¹ * gaussianDecay α t (x - y))) := by
  set r₀ := t ^ ((1 - θ) / 2) / 2 with hr₀
  set A := homogenizedMatrix Pr
  set G := gaussianDecay α t (x - y) with hG
  have hr0 : 0 < r₀ := hX.trans_le hXr
  have hXt : X ≤ Real.sqrt t / 8 := hXr.trans hr8
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hG0 : 0 ≤ G := gaussianDecay_nonneg ht _
  have hE0 : 0 ≤ envelopeConst d α ε := by unfold envelopeConst; positivity
  have hB0 : 0 ≤ cB * (t / 2) ^ (-δ' * ((d : ℝ) - σ)) * (envelopeConst d α ε * G) := by
    have : 0 ≤ (t / 2) ^ (-δ' * ((d : ℝ) - σ)) := Real.rpow_nonneg (by positivity) _
    positivity
  obtain ⟨ξ, hξ⟩ := green_corrected_slope (Pbar := homogenizedHeatKernel A)
    (q := gradient (homogenizedHeatKernel A t) (x - y)) (T := CT * envelopeConst d α ε * t⁻¹ * G)
    (B := cB * (t / 2) ^ (-δ' * ((d : ℝ) - σ)) * (envelopeConst d α ε * G))
    S h81 h82 hC81 hC82 hC₁ hP hDx hNA hCA hφc hφg hC11 hα hα₁ hα₁Λ hε hεα ht hX hXt hδ hδt
    hδX (by have := inv_nonneg.2 ht.le; positivity) hB0 hosc
    (fun r hr1 hr2 => hCT t δ r x y ht hδ.le hδt
      (hδX.trans (pow_le_pow_left₀ hX.le hr1 2)) (hX.trans_le hr1) hr2)
    (homogenized_sub_green_le_on_cylinder S h870 hcB hκ hα hε hεα ht hδ.le hδt hY)
  obtain ⟨_, hslope⟩ := hξ r₀ hXr hr8
  refine ⟨ξ, fun r hr1 hr2 => (hξ r hr1 hr2).1, ?_⟩
  have habs' := euclideanNorm_sub_le_of_absorb
    (R := C₁ * (r₀ / (Real.sqrt t / 2)) ^ 2 * (CA α₁ * envelopeConst d α ε * G) +
      (CT * envelopeConst d α ε * t⁻¹ * G * r₀ ^ 2 +
        cB * (t / 2) ^ (-δ' * ((d : ℝ) - σ)) * (envelopeConst d α ε * G)))
    hr0 hK (hslope.trans_eq (by ring)) habs
  refine habs'.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
  refine mul_le_mul_of_nonneg_left ?_ (by
    have : 0 ≤ r₀ ^ (-γ) := Real.rpow_nonneg hr0.le _
    positivity)
  -- `|∇P̄(t, x - y)| ≤ C_g t^{-1/2} G`
  have hanti : gaussianDecay α₁ t (x - y) ≤ G := by
    have hαα₁ : α ≤ α₁ := by nlinarith [sq_nonneg ε]
    have hsq0 : 0 ≤ euclideanSq (x - y) := euclideanSq_nonneg_hk _
    rw [hG]
    unfold gaussianDecay
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg ht.le _)
    have hm : α * euclideanSq (x - y) ≤ α₁ * euclideanSq (x - y) :=
      mul_le_mul_of_nonneg_right hαα₁ hsq0
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hCg0 : 0 ≤ Cg := by
    have h0 : 0 ≤ Real.sqrt t *
        euclideanNorm (gradient (homogenizedHeatKernel A t) (x - y)) :=
      mul_nonneg hst.le (Real.sqrt_nonneg _)
    have hg : 0 < gaussianDecay α₁ t (x - y) := by
      unfold gaussianDecay; exact mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)
    by_contra hneg
    rw [not_le] at hneg
    nlinarith [mul_neg_of_neg_of_pos hneg hg]
  calc euclideanNorm (gradient (homogenizedHeatKernel A t) (x - y))
      = (Real.sqrt t)⁻¹ *
          (Real.sqrt t * euclideanNorm (gradient (homogenizedHeatKernel A t) (x - y))) := by
        field_simp
    _ ≤ (Real.sqrt t)⁻¹ * (Cg * G) :=
        mul_le_mul_of_nonneg_left (hCg.trans (mul_le_mul_of_nonneg_left hanti hCg0))
          (inv_nonneg.2 hst.le)
    _ = Cg * (Real.sqrt t)⁻¹ * G := by ring

end QSH
