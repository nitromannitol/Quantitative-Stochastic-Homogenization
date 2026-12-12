import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Display94

/-!
# Lemma 9.19, Step 2: tools for (9.102)

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, Step 2, AKM.txt 24038-24099. The tools of the
near/far split of erratum L919-S2 (`teams/C/errata/L919-S2.md`; design `tasks/c95S2.out.md` §2, §4):

* `twoScale_sub_terminal_eq`: the decomposition of Step 2 (AKM.txt 24056-24069),
  `K(t′, z, y) − K̄(z) = A(z) + B(z) − B̄(z)` with
  `A(z) = Q(t′, z, y) − Q(T, x, y) − ∇ₓQ(T, x, y) · (z − x)`,
  `B(z) = ∑_k (φ_{e_k}(z) − (φ_{e_k} ∗ Φ(t′, ·))(y)) ∂_{x_k}Q(t′, z, y)`,
  `B̄(z) = ∑_k (φ_{e_k}(z) − (φ_{e_k} ∗ Φ(T, ·))(y)) ∂_{x_k}Q(T, x, y)`.
* N1 `abs_time_sub_le`: the time increment of the printed "by (9.90)": the mean value inequality
  on `[t′, T] ⊂ [T/3, T]` with `τ|∂ₜQ| ≤ CΦ(τ/β, ·)` and `Φ(τ/β, w) ≤ 3^{d/2}Φ(T/β, w)`
  (`phiShort_le_three`).
* N2 `abs_taylor_two_le`: Taylor's formula to second order on the segment `[x, z]`,
  `|f(z) − f(x) − ∇f(x) · (z − x)| ≤ |z − x|² sup_{[x,z]} |∇²f|`, the space increment of "by (9.90)".
* N3 `phiShort_le_of_mem_ball`: (8.63) (`heatKernel_div_le_of_mem_ball_left`, AKM.txt 20430-20453)
  in the shorthand `Φ(T/β, ·)`: `Φ(T/β, w − y) ≤ cΦ(T/α, x − y)` for `|w − x| < √T`.
* N6: the Gaussian tail of the Nash–Aronson majorant on `|z − x| ≥ √T`, `r ≤ 2`
  (`greenGauss_le_tail`), the moment absorption `(1 + |z − x|²)Γ(r/γ′) ≤ cΓ(r/γ)`
  (`one_add_sq_mul_greenGauss_le`), its mass (`integral_greenGauss`), and
  `e^{−cT} ≤ c^{−1/2}T^{−1/2}` (`exp_neg_mul_le_inv_sqrt`).
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

namespace Lemma919

variable {d : ℕ}

/-! ## The decomposition of Step 2 -/

/-- **The decomposition of Step 2** (AKM.txt 24056-24069), exact from (9.59) and the definition of
`K̄` (AKM.txt 23705-23709): `K(t′, z, y) − K̄(z) = A(z) + B(z) − B̄(z)`. -/
theorem twoScale_sub_terminal_eq (A : Mat d) (G : ℝ → Vec d → Vec d → ℝ) (φ : Fin d → Vec d → ℝ)
    (t' T : ℝ) (x y z : Vec d) :
    twoScaleFirstMoment A G φ t' z y - terminalExpansion A G φ T x y z =
      (firstMomentHeatKernel A G t' z y - firstMomentHeatKernel A G T x y -
          dot (gradient (fun x' => firstMomentHeatKernel A G T x' y) x) (z - x)) +
        ∑ k : Fin d, (φ k z - correctorHeatAverage (φ k) t' y) * kernelCoeffB A G y k t' z -
        ∑ k : Fin d, (φ k z - correctorHeatAverage (φ k) T y) * terminalCoeffB A G T x y k z := by
  simp only [twoScaleFirstMoment, terminalExpansion, kernelCoeffB, terminalCoeffB]
  ring

/-! ## N1: the time increment -/

/-- `Φ(τ/β, w) ≤ 3^{d/2}Φ(T/β, w)` for `T/3 ≤ τ ≤ T`, `β ≥ 0`. -/
theorem phiShort_le_three {β τ T : ℝ} (hβ : 0 ≤ β) (hτ : T / 3 ≤ τ) (hτT : τ ≤ T) (hT : 0 < T)
    (w : Vec d) : phiShort β τ w ≤ 3 ^ ((d : ℝ) / 2) * phiShort β T w := by
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτ
  unfold phiShort
  have h1 : τ ^ (-(d : ℝ) / 2) ≤ (T / 3) ^ (-(d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hτ (by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith)
  have h2 : (T / 3) ^ (-(d : ℝ) / 2) = 3 ^ ((d : ℝ) / 2) * T ^ (-(d : ℝ) / 2) := by
    rw [Real.div_rpow hT.le (by norm_num), show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_eq_mul_inv, inv_inv, mul_comm]
  have hq : 0 ≤ euclideanSq w := by
    unfold euclideanSq dot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h3 : Real.exp (-β * euclideanSq w / (4 * τ)) ≤ Real.exp (-β * euclideanSq w / (4 * T)) := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (mul_nonneg hβ hq) (by positivity) (by linarith)
  calc τ ^ (-(d : ℝ) / 2) * Real.exp (-β * euclideanSq w / (4 * τ))
      ≤ (T / 3) ^ (-(d : ℝ) / 2) * Real.exp (-β * euclideanSq w / (4 * T)) :=
        mul_le_mul h1 h3 (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [h2]; ring

/-- **N1, the time increment of "by (9.90)"** (AKM.txt 24070-24078, erratum L919-S2, R1): for
`g` differentiable on `[t′, T]` with `τ|g′(τ)| ≤ CΦ(τ/β, w)`, `1 ≤ t′`, `t′ ≤ T ≤ t′ + 2`,
`|g(t′) − g(T)| ≤ 6 · 3^{d/2} C T⁻¹ Φ(T/β, w)` (mean value inequality). -/
theorem abs_time_sub_le {g : ℝ → ℝ} {β C t' T : ℝ} (hβ : 0 ≤ β) (ht' : 1 ≤ t') (htT : t' ≤ T)
    (hT2 : T ≤ t' + 2) (w : Vec d) (hg : ∀ τ ∈ Icc t' T, DifferentiableAt ℝ g τ)
    (hD : ∀ τ ∈ Icc t' T, τ * |deriv g τ| ≤ C * phiShort β τ w) :
    |g t' - g T| ≤ 6 * 3 ^ ((d : ℝ) / 2) * C * T⁻¹ * phiShort β T w := by
  have hT : 0 < T := by linarith
  have hT3 : T / 3 ≤ t' := by linarith
  set B := 3 * 3 ^ ((d : ℝ) / 2) * C * T⁻¹ * phiShort β T w with hB
  have hbound : ∀ τ ∈ Ico t' T, ‖deriv g τ‖ ≤ B := by
    intro τ hτ
    have hτ0 : 0 < τ := by linarith [hτ.1]
    have h1 := hD τ (Ico_subset_Icc_self hτ)
    have h2 := phiShort_le_three hβ (le_trans hT3 hτ.1) hτ.2.le hT w
    have hC : 0 ≤ C := by
      by_contra hC
      have : C * phiShort β τ w < 0 :=
        mul_neg_of_neg_of_pos (lt_of_not_ge hC) (phiShort_pos β hτ0 w)
      nlinarith [abs_nonneg (deriv g τ)]
    rw [Real.norm_eq_abs]
    have h3 : |deriv g τ| ≤ τ⁻¹ * (C * phiShort β τ w) := by
      rw [le_inv_mul_iff₀ hτ0]; exact h1
    have h4 : τ⁻¹ ≤ 3 * T⁻¹ := by
      rw [inv_le_comm₀ hτ0 (by positivity), mul_inv, inv_inv]
      have : T / 3 ≤ τ := le_trans hT3 hτ.1
      calc 3⁻¹ * T = T / 3 := by ring
        _ ≤ τ := this
    have hp := phiShort_pos β hτ0 w
    calc |deriv g τ| ≤ τ⁻¹ * (C * phiShort β τ w) := h3
      _ ≤ (3 * T⁻¹) * (C * (3 ^ ((d : ℝ) / 2) * phiShort β T w)) :=
          mul_le_mul h4 (mul_le_mul_of_nonneg_left h2 hC) (by positivity) (by positivity)
      _ = B := by rw [hB]; ring
  have hderiv : ∀ τ ∈ Icc t' T, HasDerivWithinAt g (deriv g τ) (Icc t' T) τ :=
    fun τ hτ => (hg τ hτ).hasDerivAt.hasDerivWithinAt
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound T ⟨htT, le_rfl⟩
  rw [Real.norm_eq_abs] at hmv
  have hC0 : 0 ≤ C := by
    have h1 := hD t' ⟨le_rfl, htT⟩
    have hp := phiShort_pos β (by linarith : (0 : ℝ) < t') w
    by_contra hC
    have : C * phiShort β t' w < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hC) hp
    nlinarith [abs_nonneg (deriv g t'), mul_nonneg (by linarith : (0 : ℝ) ≤ t') (abs_nonneg (deriv g t'))]
  have hB0 : 0 ≤ B := by rw [hB]; have := phiShort_pos β hT w; positivity
  rw [abs_sub_comm]
  calc |g T - g t'| ≤ B * (T - t') := hmv
    _ ≤ B * 2 := mul_le_mul_of_nonneg_left (by linarith) hB0
    _ = _ := by rw [hB]; ring

/-! ## N2: Taylor's formula to second order -/

/-- `Df(x)h = ∇f(x) · h`. -/
theorem fderiv_apply_eq_dot_gradient_s2 (v : Vec d → ℝ) (x h : Vec d) :
    fderiv ℝ v x h = dot (gradient v x) h := by
  conv_lhs => rw [← Finset.univ_sum_single h]
  rw [map_sum]
  unfold dot gradient
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : Pi.single k (h k) = h k • unitVector k := by
    ext j
    by_cases hj : j = k
    · subst hj; simp [unitVector]
    · simp [unitVector, hj]
  rw [e, map_smul, smul_eq_mul, mul_comm]
  rfl

/-- The Hessian quadratic form against the Frobenius norm (Cauchy–Schwarz):
`|∑_{i,j} v_i v_j ∂_j∂_i f(p)| ≤ |v|² |∇²f(p)|`. -/
theorem abs_hessian_form_le (f : Vec d → ℝ) (p v : Vec d) :
    |∑ i, ∑ j, v i * v j * coordinateDerivative j (coordinateDerivative i f) p| ≤
      euclideanSq v * hessianNorm f p := by
  set H : Fin d × Fin d → ℝ := fun q => coordinateDerivative q.2 (coordinateDerivative q.1 f) p
  set a : Fin d × Fin d → ℝ := fun q => v q.1 * v q.2
  have hS : ∑ i, ∑ j, v i * v j * coordinateDerivative j (coordinateDerivative i f) p =
      ∑ q : Fin d × Fin d, a q * H q := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
  have ha : ∑ q : Fin d × Fin d, a q ^ 2 = euclideanSq v ^ 2 := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    unfold euclideanSq dot
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [a]; ring
  have hH : ∑ q : Fin d × Fin d, H q ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, coordinateDerivative i (coordinateDerivative j f) p ^ 2 := by
    rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a H
  rw [ha, hH] at hcs
  rw [hS]
  have hq : 0 ≤ euclideanSq v := by
    unfold euclideanSq dot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h := Real.abs_le_sqrt hcs
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq] at h

/-- The derivative of `θ ↦ F(x + θv)` for `F` differentiable. -/
theorem hasDerivAt_line {F : Vec d → ℝ} (hF : Differentiable ℝ F) (x v : Vec d) (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => F (x + θ • v)) (dot (gradient F (x + θ • v)) v) θ := by
  have hl : HasDerivAt (fun θ : ℝ => x + θ • v) v θ := by
    simpa using ((hasDerivAt_id θ).smul_const v).const_add x
  have h := (hF (x + θ • v)).hasFDerivAt.comp_hasDerivAt θ hl
  rw [fderiv_apply_eq_dot_gradient_s2] at h
  exact h

/-- **N2, Taylor's formula to second order on `[x, z]`** (the space increment of "by (9.90)",
AKM.txt 24070-24078, erratum L919-S2, R1): for `f` of class `C²`, if `|∇²f| ≤ S` on the segment,
then `|f(z) − f(x) − ∇f(x) · (z − x)| ≤ |z − x|² S`. -/
theorem abs_taylor_two_le {f : Vec d → ℝ} (hf : ContDiff ℝ 2 f) (x z : Vec d) {S : ℝ}
    (hS : ∀ θ ∈ Icc (0 : ℝ) 1, hessianNorm f (x + θ • (z - x)) ≤ S) :
    |f z - f x - dot (gradient f x) (z - x)| ≤ euclideanSq (z - x) * S := by
  set v := z - x with hv
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hDi : ∀ i : Fin d, Differentiable ℝ (coordinateDerivative i f) := by
    intro i
    have h1 : ContDiff ℝ 1 (fun p => fderiv ℝ f p) := hf.fderiv_right (by norm_num)
    have h2 : ContDiff ℝ 1 (fun p => fderiv ℝ f p (unitVector i)) :=
      h1.clm_apply contDiff_const
    exact h2.differentiable (by norm_num)
  have hq : 0 ≤ euclideanSq v := by
    unfold euclideanSq dot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  -- `W(θ) = ∇f(x + θv) · v`
  set W : ℝ → ℝ := fun θ => ∑ i, coordinateDerivative i f (x + θ • v) * v i with hW
  have hWd : ∀ θ, HasDerivAt W
      (∑ i, dot (gradient (coordinateDerivative i f) (x + θ • v)) v * v i) θ := by
    intro θ
    have h := HasDerivAt.sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_line (hDi i) x v θ).mul_const (v i)
    convert h using 1
    funext θ'
    simp only [hW, Finset.sum_apply]
  have hW'le : ∀ θ ∈ Icc (0 : ℝ) 1,
      |∑ i, dot (gradient (coordinateDerivative i f) (x + θ • v)) v * v i| ≤
        euclideanSq v * S := by
    intro θ hθ
    have e : ∑ i, dot (gradient (coordinateDerivative i f) (x + θ • v)) v * v i =
        ∑ i, ∑ j, v i * v j *
          coordinateDerivative j (coordinateDerivative i f) (x + θ • v) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold dot gradient
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    exact (abs_hessian_form_le f _ v).trans (mul_le_mul_of_nonneg_left (hS θ hθ) hq)
  have hS0 : 0 ≤ euclideanSq v * S :=
    le_trans (abs_nonneg _) (hW'le 0 ⟨le_rfl, zero_le_one⟩)
  have hWmv : ∀ θ ∈ Icc (0 : ℝ) 1, |W θ - W 0| ≤ euclideanSq v * S := by
    intro θ hθ
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := W) (fun τ _ => (hWd τ).hasDerivWithinAt)
      (fun τ hτ => by rw [Real.norm_eq_abs]; exact hW'le τ (Ico_subset_Icc_self hτ)) θ hθ
    rw [Real.norm_eq_abs, sub_zero] at h
    exact h.trans (by nlinarith [hθ.2])
  -- `u(θ) = f(x + θv) − θW(0)`
  have hud : ∀ θ, HasDerivAt (fun θ : ℝ => f (x + θ • v) - θ * W 0) (W θ - W 0) θ := by
    intro θ
    have h1 := hasDerivAt_line hf1 x v θ
    have h2 := (hasDerivAt_id θ).mul_const (W 0)
    have e : dot (gradient f (x + θ • v)) v = W θ := by
      simp only [hW, dot, gradient]
    rw [e] at h1
    have h4 : HasDerivAt (fun θ : ℝ => f (x + θ • v) - θ * W 0) (W θ - 1 * W 0) θ := h1.sub h2
    rw [one_mul] at h4
    exact h4
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun θ : ℝ => f (x + θ • v) - θ * W 0) (fun τ _ => (hud τ).hasDerivWithinAt)
    (fun τ hτ => by rw [Real.norm_eq_abs]; exact hWmv τ (Ico_subset_Icc_self hτ)) 1
    ⟨zero_le_one, le_rfl⟩
  have e1 : x + (1 : ℝ) • v = z := by rw [one_smul, hv]; abel
  have e0 : x + (0 : ℝ) • v = x := by rw [zero_smul, add_zero]
  have eW : W 0 = dot (gradient f x) v := by
    simp only [hW, dot, gradient, e0]
  rw [Real.norm_eq_abs, e1, e0, eW] at h
  calc |f z - f x - dot (gradient f x) (z - x)|
      = |f z - 1 * dot (gradient f x) v - (f x - 0 * dot (gradient f x) v)| := by
        rw [hv]; ring_nf
    _ ≤ euclideanSq v * S * (1 - 0) := h
    _ = euclideanSq (z - x) * S := by rw [hv]; ring

/-! ## N3: (8.63) in the shorthand -/

/-- The constant of `phiShort_le_of_mem_ball`. -/
def nearConst (d : ℕ) (α β : ℝ) : ℝ :=
  (4 * Real.pi / β) ^ ((d : ℝ) / 2) * lemma819StepTwoConst d α β /
    (4 * Real.pi / α) ^ ((d : ℝ) / 2)

theorem nearConst_pos {α β : ℝ} (hα : 0 < α) (hαβ : α < β) : 0 < nearConst d α β := by
  have hβ : 0 < β := hα.trans hαβ
  unfold nearConst
  have := lemma819StepTwoConst_pos (d := d) hα hαβ
  positivity

/-- **N3, (8.63)** (AKM.txt 20430-20453, `heatKernel_div_le_of_mem_ball_left` with `s := T` and
centre `x`), in the shorthand `Φ(T/γ, w) = T^{−d/2}exp(−γ|w|²/(4T))`: for `|w − x| < √T`,
`Φ(T/β, w − y) ≤ cΦ(T/α, x − y)`, `c = nearConst d α β`. -/
theorem phiShort_le_of_mem_ball {α β T : ℝ} (hα : 0 < α) (hαβ : α < β) (hT : 0 < T)
    (x y w : Vec d) (hw : euclideanNorm (w - x) < Real.sqrt T) :
    phiShort β T (w - y) ≤ nearConst d α β * phiShort α T (x - y) := by
  have hβ : 0 < β := hα.trans hαβ
  have h := heatKernel_div_le_of_mem_ball_left (d := d) hα hαβ hT y x w hw
  rw [show y - w = -(w - y) by abel, euclideanHeatKernel_neg,
    show y - x = -(x - y) by abel, euclideanHeatKernel_neg] at h
  rw [phiShort_eq_heatKernel hβ hT, phiShort_eq_heatKernel hα hT]
  have hKα : 0 < (4 * Real.pi / α) ^ ((d : ℝ) / 2) := by positivity
  have hKβ : 0 ≤ (4 * Real.pi / β) ^ ((d : ℝ) / 2) := by positivity
  calc (4 * Real.pi / β) ^ ((d : ℝ) / 2) * euclideanHeatKernel (T / β) (w - y)
      ≤ (4 * Real.pi / β) ^ ((d : ℝ) / 2) *
          (lemma819StepTwoConst d α β * euclideanHeatKernel (T / α) (x - y)) :=
        mul_le_mul_of_nonneg_left h hKβ
    _ = _ := by unfold nearConst; field_simp

/-! ## N6: the Gaussian weights -/

theorem euclideanSq_nonneg_s2 (w : Vec d) : 0 ≤ euclideanSq w := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem euclideanNorm_sq_s2 (w : Vec d) : euclideanNorm w ^ 2 = euclideanSq w :=
  Real.sq_sqrt (euclideanSq_nonneg_s2 w)

/-- `greenGauss γ r x z = Φ(r/γ, z − x)`. -/
theorem greenGauss_eq_phiShort (γ r : ℝ) (x z : Vec d) :
    greenGauss γ r x z = phiShort γ r (z - x) := by
  unfold greenGauss phiShort
  ring_nf

/-- **N6, the Gaussian tail** (erratum L919-S2, R2): on `|z − x|² ≥ T`, for `r ≤ 2` and
`γ ≤ γ′`, `Γ(r/γ′) ≤ e^{−(γ′ − γ)T/8}Γ(r/γ)`, with `Γ = greenGauss` the Nash–Aronson majorant. -/
theorem greenGauss_le_tail {γ γ' r T : ℝ} (hγ : γ ≤ γ') (hr : 0 < r) (hr2 : r ≤ 2) (x z : Vec d)
    (hzx : T ≤ euclideanSq (z - x)) :
    greenGauss γ' r x z ≤ Real.exp (-((γ' - γ) * T / 8)) * greenGauss γ r x z := by
  unfold greenGauss
  have hp : 0 ≤ r ^ (-(d : ℝ) / 2) := Real.rpow_nonneg hr.le _
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hp
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hq := euclideanSq_nonneg_s2 (z - x)
  have h1 : (γ' - γ) * T / 8 ≤ (γ' - γ) * euclideanSq (z - x) / (4 * r) := by
    rcases le_or_gt T 0 with hT | hT
    · have : (γ' - γ) * T ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hT
      have : 0 ≤ (γ' - γ) * euclideanSq (z - x) / (4 * r) :=
        div_nonneg (mul_nonneg (by linarith) hq) (by positivity)
      linarith
    · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have h2 : (γ' - γ) * T ≤ (γ' - γ) * euclideanSq (z - x) :=
        mul_le_mul_of_nonneg_left hzx (by linarith)
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ γ' - γ) hT.le]
  have e : -(γ' * euclideanSq (z - x)) / (4 * r) =
      -((γ' - γ) * euclideanSq (z - x) / (4 * r)) + -(γ * euclideanSq (z - x)) / (4 * r) := by
    ring
  rw [e]
  linarith

/-- `q e^{−cq} ≤ c⁻¹` for `c > 0` (from `u ≤ e^u`). -/
theorem mul_exp_neg_le_inv {c : ℝ} (hc : 0 < c) (q : ℝ) :
    q * Real.exp (-(c * q)) ≤ c⁻¹ := by
  have h : c * q ≤ Real.exp (c * q) := by linarith [Real.add_one_le_exp (c * q)]
  have h2 : (c * q) * Real.exp (-(c * q)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact h
  calc q * Real.exp (-(c * q)) = c⁻¹ * ((c * q) * Real.exp (-(c * q))) := by field_simp
    _ ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hc.le)
    _ = c⁻¹ := mul_one _

/-- **N6, the moment absorption**: for `γ < γ′` and `0 < r ≤ 2`,
`(1 + |z − x|²)Γ(r/γ′) ≤ (1 + 8/(γ′ − γ))Γ(r/γ)`. -/
theorem one_add_sq_mul_greenGauss_le {γ γ' r : ℝ} (hγ : γ < γ') (hr : 0 < r) (hr2 : r ≤ 2)
    (x z : Vec d) :
    (1 + euclideanSq (z - x)) * greenGauss γ' r x z ≤
      (1 + 8 / (γ' - γ)) * greenGauss γ r x z := by
  set q := euclideanSq (z - x) with hqdef
  have hq := euclideanSq_nonneg_s2 (z - x)
  have hc : 0 < (γ' - γ) / (4 * r) := div_pos (by linarith) (by positivity)
  unfold greenGauss
  rw [← hqdef]
  have hp : 0 ≤ r ^ (-(d : ℝ) / 2) := Real.rpow_nonneg hr.le _
  have e : Real.exp (-(γ' * q) / (4 * r)) =
      Real.exp (-((γ' - γ) / (4 * r) * q)) * Real.exp (-(γ * q) / (4 * r)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have h1 := mul_exp_neg_le_inv hc q
  have h2 : ((γ' - γ) / (4 * r))⁻¹ ≤ 8 / (γ' - γ) := by
    rw [inv_div, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h3 : Real.exp (-((γ' - γ) / (4 * r) * q)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [hc])
  have hE := Real.exp_pos (-(γ * q) / (4 * r))
  rw [e]
  have key : (1 + q) * Real.exp (-((γ' - γ) / (4 * r) * q)) ≤ 1 + 8 / (γ' - γ) := by
    have := h1.trans h2
    nlinarith
  calc (1 + q) * (r ^ (-(d : ℝ) / 2) *
        (Real.exp (-((γ' - γ) / (4 * r) * q)) * Real.exp (-(γ * q) / (4 * r))))
      = ((1 + q) * Real.exp (-((γ' - γ) / (4 * r) * q))) *
          (r ^ (-(d : ℝ) / 2) * Real.exp (-(γ * q) / (4 * r))) := by ring
    _ ≤ (1 + 8 / (γ' - γ)) * (r ^ (-(d : ℝ) / 2) * Real.exp (-(γ * q) / (4 * r))) :=
        mul_le_mul_of_nonneg_right key (mul_nonneg hp hE.le)

/-- `1 + |w| ≤ 2(1 + |w|²)`. -/
theorem one_add_norm_le_two_mul (w : Vec d) :
    1 + euclideanNorm w ≤ 2 * (1 + euclideanSq w) := by
  have h := euclideanNorm_sq_s2 w
  have hn : 0 ≤ euclideanNorm w := Real.sqrt_nonneg _
  nlinarith [sq_nonneg (euclideanNorm w - 1)]

/-- **N6, the mass of the Nash–Aronson majorant**: `∫Γ(r/γ)(z) dz = (4π/γ)^{d/2}`. -/
theorem integral_greenGauss {γ r : ℝ} (hγ : 0 < γ) (hr : 0 < r) (x : Vec d) :
    Integrable (greenGauss γ r x) ∧ ∫ z, greenGauss γ r x z = (4 * Real.pi / γ) ^ ((d : ℝ) / 2) := by
  have e : greenGauss γ r x = fun z =>
      (4 * Real.pi / γ) ^ ((d : ℝ) / 2) * euclideanHeatKernel (r / γ) (z - x) := by
    funext z
    rw [greenGauss_eq_phiShort, phiShort_eq_heatKernel hγ hr]
  have hi : Integrable (fun z : Vec d => euclideanHeatKernel (r / γ) (z - x)) :=
    (integrable_euclideanHeatKernel (by positivity)).comp_sub_right x
  rw [e]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self (fun z => euclideanHeatKernel (r / γ) z) x,
    integral_euclideanHeatKernel (by positivity), mul_one]

/-- **N6**: `e^{−cT} ≤ (√c)⁻¹(√T)⁻¹` for `c, T > 0` (`√u ≤ e^u`). -/
theorem exp_neg_mul_le_inv_sqrt {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    Real.exp (-(c * T)) ≤ (Real.sqrt c)⁻¹ * (Real.sqrt T)⁻¹ := by
  have hu : Real.sqrt (c * T) ≤ Real.exp (c * T) := by
    have h1 : Real.sqrt (c * T) ≤ 1 + c * T := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [sq_nonneg (c * T)]
    linarith [Real.add_one_le_exp (c * T)]
  have hs : 0 < Real.sqrt (c * T) := Real.sqrt_pos.2 (by positivity)
  rw [← mul_inv, ← Real.sqrt_mul hc.le, Real.exp_neg]
  exact inv_anti₀ hs hu

end Lemma919

end QSH
