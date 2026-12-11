import QuantitativeStochasticHomogenization.Ch09.HomogenizedKernel
import QuantitativeStochasticHomogenization.AppA.AlmostSureOsBound
import QuantitativeStochasticHomogenization.Ch04.Opening.Theorem41
import QuantitativeStochasticHomogenization.Ch04.Sec05.GaussianMasses
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41Gradient
import QuantitativeStochasticHomogenization.Ch06.Sec02.Bridge
import QuantitativeStochasticHomogenization.Ch03.Sec04.HeatKernelConvolution
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleIdentity

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

namespace Lemma917

/-! ## Elementary facts -/

theorem eSq_nonneg (v : Vec d) : 0 ≤ euclideanSq v := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem eSq_sub_comm (u v : Vec d) : euclideanSq (u - v) = euclideanSq (v - u) := by
  unfold euclideanSq dot
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

theorem eNorm_sq (v : Vec d) : euclideanNorm v ^ 2 = euclideanSq v :=
  Real.sq_sqrt (eSq_nonneg v)

theorem eSq_sub_le_eps {ε : ℝ} (hε : 0 < ε) (u b : Vec d) :
    euclideanSq (u - b) ≤ (1 + ε) * euclideanSq u + (1 + ε⁻¹) * euclideanSq b := by
  unfold euclideanSq dot
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply]
  have h : 0 ≤ (ε * u i + b i) ^ 2 / ε := by positivity
  have e : (1 + ε) * (u i * u i) + (1 + ε⁻¹) * (b i * b i) - (u i - b i) * (u i - b i) =
      (ε * u i + b i) ^ 2 / ε := by
    field_simp
    ring
  linarith

theorem eSq_smul (c : ℝ) (v : Vec d) : euclideanSq (c • v) = c ^ 2 * euclideanSq v := by
  unfold euclideanSq dot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- `u e^{-δu} ≤ δ⁻¹`. -/
theorem mul_exp_neg_le {δ u : ℝ} (hδ : 0 < δ) : u * Real.exp (-(δ * u)) ≤ δ⁻¹ := by
  have h := Real.add_one_le_exp (δ * u)
  have he : Real.exp (δ * u) * Real.exp (-(δ * u)) = 1 := by rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos (-(δ * u))
  have h1 : δ * u * Real.exp (-(δ * u)) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right h hpos.le]
  calc u * Real.exp (-(δ * u)) = (δ * u * Real.exp (-(δ * u))) / δ := by field_simp
    _ ≤ 1 / δ := by gcongr
    _ = δ⁻¹ := one_div δ

/-- A linear form in coordinates: `L v = ∑ⱼ vⱼ L eⱼ`. -/
theorem clm_apply_eq_sum (L : Vec d →L[ℝ] ℝ) (v : Vec d) :
    L v = ∑ j, v j * L (unitVector j) := by
  conv_lhs => rw [← sum_smul_unitVector v]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

/-- The derivative of `f` along the line `r ↦ w + r v`. -/
theorem hasDerivAt_line_sum {f : Vec d → ℝ} (hf : Differentiable ℝ f) (w v : Vec d) (τ : ℝ) :
    HasDerivAt (fun r : ℝ => f (w + r • v))
      (∑ j, v j * coordinateDerivative j f (w + τ • v)) τ := by
  have hl : HasDerivAt (fun r : ℝ => w + r • v) v τ := by
    simpa using ((hasDerivAt_id τ).smul_const v).const_add w
  have h := (hf (w + τ • v)).hasFDerivAt.comp_hasDerivAt τ hl
  rw [clm_apply_eq_sum (fderiv ℝ f (w + τ • v)) v] at h
  exact h

theorem differentiable_coordinateDerivative {f : Vec d → ℝ} (hf : ContDiff ℝ ⊤ f) (i : Fin d) :
    Differentiable ℝ (coordinateDerivative i f) := by
  have h : ContDiff ℝ 1 (fun x => fderiv ℝ f x (unitVector i)) :=
    (hf.fderiv_right (m := 1) le_top).clm_apply contDiff_const
  exact h.differentiable one_ne_zero

/-- Taylor's theorem with remainder at order two, in the form used: the remainder is bounded by
a bound of the second derivative on `[0, 1]` (two applications of the mean value theorem).
FILL: the book writes the remainder as `∫₀¹∫₀¹ θ₁ ∇²P̄(s, y − x + θ₁θ₂(z − y)) dθ₁ dθ₂ (z − y)^{⊗2}`
(AKM.txt 23405-23407) and bounds it by the size of `∇²P̄` on the segment; this is that bound. -/
theorem abs_taylor_two_le {g k k2 : ℝ → ℝ} {M : ℝ}
    (hg : ∀ τ, HasDerivAt g (k τ) τ) (hk : ∀ τ, HasDerivAt k (k2 τ) τ)
    (hM : ∀ τ ∈ Icc (0 : ℝ) 1, |k2 τ| ≤ M) : |g 1 - g 0 - k 0| ≤ M := by
  have h1 : ∀ τ ∈ Icc (0 : ℝ) 1, ‖k τ - k 0‖ ≤ M * (τ - 0) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (fun τ _ => (hk τ).hasDerivWithinAt)
      (fun τ hτ => by rw [Real.norm_eq_abs]; exact hM τ (Ico_subset_Icc_self hτ))
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have h2 : ‖(fun τ => g τ - τ * k 0) 1 - (fun τ => g τ - τ * k 0) 0‖ ≤ M := by
    refine norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun τ => g τ - τ * k 0)
      (f' := fun τ => k τ - k 0)
      (fun τ _ => ?_) (fun τ hτ => ?_)
    · have h := (hg τ).sub ((hasDerivAt_id τ).mul_const (k 0))
      simp only [id, one_mul] at h
      exact h.hasDerivWithinAt
    · calc ‖k τ - k 0‖ ≤ M * (τ - 0) := h1 τ (Ico_subset_Icc_self hτ)
        _ ≤ M * 1 := by gcongr; linarith [hτ.2]
        _ = M := mul_one M
  simp only [one_mul, zero_mul, sub_zero, Real.norm_eq_abs] at h2
  convert h2 using 2
  ring

/-! ## Bounds on `P̄` uniform in the matrix -/

section Kernel

variable {A : Mat d} {Λ : ℝ}

/-- `P̄(-v) = P̄(v)`. -/
theorem homogenizedHeatKernel_neg (s : ℝ) (v : Vec d) :
    homogenizedHeatKernel A s (-v) = homogenizedHeatKernel A s v := by
  unfold homogenizedHeatKernel
  rw [Matrix.mulVec_neg]
  congr 3
  unfold dot
  simp

/-- `P̄(s, w) ≤ (4π)^{-d/2} s^{-d/2} exp(-Λ⁻¹|w|²/(4s))`. -/
theorem homogenizedHeatKernel_le_gauss (hsymm : A.transpose = A)
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) {s : ℝ} (hs : 0 < s) (w : Vec d) :
    homogenizedHeatKernel A s w ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) *
      Real.exp (-(Λ⁻¹) * euclideanSq w / (4 * s)) := by
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  have hdet1 := one_le_det_of_frame hlam hdet
  have hq := (homogenizedKernel_frame_bounds hQ hlam hinv w).1
  unfold homogenizedHeatKernel
  rw [Real.mul_rpow (by positivity) hs.le]
  have hd1 : A.det ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hdet1 (by norm_num)
  have he : Real.exp (-dot w (A⁻¹.mulVec w) / (4 * s)) ≤
      Real.exp (-(Λ⁻¹) * euclideanSq w / (4 * s)) := by
    apply Real.exp_le_exp.2
    rw [div_le_div_iff_of_pos_right (by positivity)]
    have : Λ⁻¹ * euclideanSq w = euclideanSq w / Λ := by field_simp
    nlinarith
  calc (4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) * A.det ^ (-(1 / 2 : ℝ)) *
        Real.exp (-dot w (A⁻¹.mulVec w) / (4 * s))
      ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) * 1 *
        Real.exp (-dot w (A⁻¹.mulVec w) / (4 * s)) := by gcongr
    _ ≤ _ := by rw [mul_one]; gcongr

/-- `|∂_i∂_jP̄(s, w)| ≤ P̄(s, w)(|w|²/(4s²) + 1/(2s))`. -/
theorem abs_hess_le (hsymm : A.transpose = A) (hA : HomogenizedMatrixBounds A Λ) {s : ℝ}
    (hs : 0 < s) (w : Vec d) (i j : Fin d) :
    |coordinateDerivative i (coordinateDerivative j (homogenizedHeatKernel A s)) w| ≤
      homogenizedHeatKernel A s w * (euclideanSq w / (4 * s ^ 2) + 1 / (2 * s)) := by
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  have hp := homogenizedHeatKernel_nonneg (by linarith [one_le_det_of_frame hlam hdet]) hs w
  rw [coordinateDerivative_two_homogenizedHeatKernel hsymm, abs_mul, abs_of_nonneg hp]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ ?_)) hp
  · rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * s ^ 2)]
    have h1 := abs_inv_mulVec_apply_le hQ hlam hinv w i
    have h2 := abs_inv_mulVec_apply_le hQ hlam hinv w j
    rw [← eNorm_sq w]
    gcongr
    rw [sq]
    exact mul_le_mul h1 h2 (abs_nonneg _) (Real.sqrt_nonneg _)
  · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * s)]
    gcongr
    exact abs_inv_apply_le_one hQ hlam hinv i j


/-- **The remainder of Taylor's theorem for `P̄(s, · − x)` at `y`**, first display of the estimate
(AKM.txt 23410-23418), with `β ∈ (0, Λ⁻¹)` in place of `(α + Λ⁻¹)/2`. -/
theorem taylor_remainder_le (hsymm : A.transpose = A) (hA : HomogenizedMatrixBounds A Λ)
    (hΛ : 0 < Λ) {β : ℝ} (hβ : 0 < β) (hβΛ : β < Λ⁻¹) {s : ℝ} (hs : 0 < s) (x y z : Vec d) :
    |homogenizedHeatKernel A s (z - x) - homogenizedHeatKernel A s (y - x) -
        dot (gradient (homogenizedHeatKernel A s) (y - x)) (z - y)| ≤
      (d : ℝ) ^ 2 * ((((Λ⁻¹ - β) / 2)⁻¹ + 1 / 2) * (4 * Real.pi) ^ (-(d : ℝ) / 2)) *
        (euclideanSq (z - y) / s) * s ^ (-(d : ℝ) / 2) *
        Real.exp (-β * euclideanSq (y - x) / (4 * s)) *
        Real.exp (β * ((Λ⁻¹ + β) / 2) / ((Λ⁻¹ - β) / 2) * euclideanSq (z - y) / (4 * s)) := by
  set δ := (Λ⁻¹ - β) / 2 with hδ
  set β' := (Λ⁻¹ + β) / 2 with hβ'
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set ce := β * β' / δ with hce
  have hce0 : 0 ≤ ce := by rw [hce, hβ']; have : 0 < Λ⁻¹ := by positivity
                           positivity
  set f := homogenizedHeatKernel A s with hf
  have hfc : ContDiff ℝ ⊤ f := contDiff_homogenizedHeatKernel A s
  set v := z - y with hv
  set w₀ := y - x with hw₀
  have hg : ∀ τ, HasDerivAt (fun r : ℝ => f (w₀ + r • v))
      (∑ j, v j * coordinateDerivative j f (w₀ + τ • v)) τ :=
    hasDerivAt_line_sum (hfc.differentiable (by simp)) w₀ v
  have hk : ∀ τ, HasDerivAt (fun r : ℝ => ∑ j, v j * coordinateDerivative j f (w₀ + r • v))
      (∑ j, v j * ∑ i, v i * coordinateDerivative i (coordinateDerivative j f) (w₀ + τ • v)) τ :=
    fun τ => HasDerivAt.fun_sum fun j _ =>
      (hasDerivAt_line_sum (differentiable_coordinateDerivative hfc j) w₀ v τ).const_mul (v j)
  have hv0 := eSq_nonneg v
  have hM : ∀ τ ∈ Icc (0 : ℝ) 1,
      |∑ j, v j * ∑ i, v i * coordinateDerivative i (coordinateDerivative j f) (w₀ + τ • v)| ≤
      (d : ℝ) ^ 2 * ((δ⁻¹ + 1 / 2) * (4 * Real.pi) ^ (-(d : ℝ) / 2)) *
        (euclideanSq v / s) * s ^ (-(d : ℝ) / 2) *
        Real.exp (-β * euclideanSq w₀ / (4 * s)) * Real.exp (ce * euclideanSq v / (4 * s)) := by
    intro τ hτ
    set w := w₀ + τ • v with hwdef
    have hp : 0 ≤ f w := by
      obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
      exact homogenizedHeatKernel_nonneg (by linarith [one_le_det_of_frame hlam hdet]) hs w
    have hw0 := eSq_nonneg w
    set H := f w * (euclideanSq w / (4 * s ^ 2) + 1 / (2 * s)) with hH
    have h1 : |∑ j, v j * ∑ i, v i * coordinateDerivative i (coordinateDerivative j f) w| ≤
        (d : ℝ) ^ 2 * euclideanSq v * H := by
      calc |∑ j, v j * ∑ i, v i * coordinateDerivative i (coordinateDerivative j f) w|
          ≤ ∑ j, |v j| * ∑ i, |v i| * |coordinateDerivative i (coordinateDerivative j f) w| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (le_of_eq (Finset.sum_congr rfl fun i _ => abs_mul _ _))) (abs_nonneg _)
        _ ≤ ∑ _j : Fin d, euclideanNorm v * ∑ _i : Fin d, euclideanNorm v * H := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul (abs_apply_le_euclideanNorm v j)
              (Finset.sum_le_sum fun i _ => mul_le_mul (abs_apply_le_euclideanNorm v i)
                (abs_hess_le hsymm hA hs w i j) (abs_nonneg _) (Real.sqrt_nonneg _))
              (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
              (Real.sqrt_nonneg _)
        _ = (d : ℝ) ^ 2 * euclideanSq v * H := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [← eNorm_sq v]
            ring
    set u := euclideanSq w / (4 * s) with hu
    have hu0 : 0 ≤ u := by positivity
    have hpoly : euclideanSq w / (4 * s ^ 2) + 1 / (2 * s) = (u + 1 / 2) / s := by
      rw [hu]; field_simp
    have hsplit : Real.exp (-(Λ⁻¹) * euclideanSq w / (4 * s)) =
        Real.exp (-(β' * u)) * Real.exp (-(δ * u)) := by
      rw [← Real.exp_add]; congr 1; rw [hu, hβ', hδ]; field_simp; ring
    have hpoly2 : (u + 1 / 2) * Real.exp (-(δ * u)) ≤ δ⁻¹ + 1 / 2 := by
      have h := mul_exp_neg_le (u := u) hδ0
      have he1 : Real.exp (-(δ * u)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      nlinarith
    have hw : β * euclideanSq w₀ ≤ β' * euclideanSq w + ce * euclideanSq v := by
      have hε : 0 < δ / β := div_pos hδ0 hβ
      have h := eSq_sub_le_eps hε w (τ • v)
      have hw0' : w - τ • v = w₀ := by rw [hwdef]; abel
      rw [hw0', eSq_smul] at h
      have hτ2 : τ ^ 2 ≤ 1 := by nlinarith [hτ.1, hτ.2]
      have e1 : β * (1 + δ / β) = β' := by rw [hβ', hδ]; field_simp; ring
      have e2 : β * (1 + (δ / β)⁻¹) = ce := by
        rw [hce, inv_div, show β' = δ + β by rw [hβ', hδ]; ring]
        field_simp
      calc β * euclideanSq w₀
          ≤ β * ((1 + δ / β) * euclideanSq w + (1 + (δ / β)⁻¹) * (τ ^ 2 * euclideanSq v)) :=
            mul_le_mul_of_nonneg_left h hβ.le
        _ = β' * euclideanSq w + ce * (τ ^ 2 * euclideanSq v) := by rw [← e1, ← e2]; ring
        _ ≤ β' * euclideanSq w + ce * euclideanSq v := by
            have : τ ^ 2 * euclideanSq v ≤ euclideanSq v := by nlinarith
            nlinarith
    have hexpw : Real.exp (-(β' * u)) ≤
        Real.exp (-β * euclideanSq w₀ / (4 * s)) * Real.exp (ce * euclideanSq v / (4 * s)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      rw [hu, show -β * euclideanSq w₀ / (4 * s) + ce * euclideanSq v / (4 * s) =
          (-β * euclideanSq w₀ + ce * euclideanSq v) / (4 * s) by ring,
        show -(β' * (euclideanSq w / (4 * s))) = (-(β' * euclideanSq w)) / (4 * s) by ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hG := homogenizedHeatKernel_le_gauss hsymm hA hΛ hs w
    have hHle : H ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) / s *
        ((Real.exp (-β * euclideanSq w₀ / (4 * s)) * Real.exp (ce * euclideanSq v / (4 * s))) *
          (δ⁻¹ + 1 / 2)) := by
      have hc0 : 0 ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) / s := by positivity
      calc H = f w * ((u + 1 / 2) / s) := by rw [hH, hpoly]
        _ ≤ ((4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) *
              Real.exp (-(Λ⁻¹) * euclideanSq w / (4 * s))) * ((u + 1 / 2) / s) :=
            mul_le_mul_of_nonneg_right hG (by positivity)
        _ = (4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) / s *
              (Real.exp (-(β' * u)) * ((u + 1 / 2) * Real.exp (-(δ * u)))) := by
            rw [hsplit]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hexpw hpoly2 (by positivity)
              (by positivity)) hc0
    calc |∑ j, v j * ∑ i, v i * coordinateDerivative i (coordinateDerivative j f) w|
        ≤ (d : ℝ) ^ 2 * euclideanSq v * H := h1
      _ ≤ (d : ℝ) ^ 2 * euclideanSq v * ((4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) / s *
          ((Real.exp (-β * euclideanSq w₀ / (4 * s)) * Real.exp (ce * euclideanSq v / (4 * s))) *
            (δ⁻¹ + 1 / 2))) := mul_le_mul_of_nonneg_left hHle (by positivity)
      _ = _ := by ring
  have hT := abs_taylor_two_le hg hk hM
  have e1 : w₀ + (1 : ℝ) • v = z - x := by rw [one_smul, hw₀, hv]; abel
  have e0 : w₀ + (0 : ℝ) • v = w₀ := by rw [zero_smul, add_zero]
  have ek : ∑ j, v j * coordinateDerivative j f w₀ = dot (gradient f w₀) v := by
    unfold dot gradient; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [e1, e0, ek] at hT
  exact hT

/-- **The estimate of the Taylor remainder used in Lemma 9.17**, AKM.txt 23401-23440: for
`s ⩾ M₀ t`, the remainder of `P̄(s, · − x)` at `y` is at most
`C (t/s)^{1/2} t^{1/2} (t + s)^{−1/2−d/2} exp(−α|x − y|²/(4(t + s))) exp((α/2)|y − z|²/(4t))`;
`C` and `M₀` depend only on `(α, d, Λ)`. -/
theorem exists_taylor_remainder_le {Λ α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C M₀ : ℝ, 0 ≤ C ∧ 1 ≤ M₀ ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ t s : ℝ, 0 < t → M₀ * t ≤ s → ∀ x y z : Vec d,
        |homogenizedHeatKernel A s (z - x) - homogenizedHeatKernel A s (y - x) -
            dot (gradient (homogenizedHeatKernel A s) (y - x)) (z - y)| ≤
          C * Real.sqrt (t / s) * Real.sqrt t * ((t + s) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * (t + s)))) *
            Real.exp (α / 2 * euclideanSq (y - z) / (4 * t)) := by
  obtain ⟨hα0, hαΛ⟩ := hα
  have hΛi : 0 < Λ⁻¹ := hα0.trans hαΛ
  have hΛ : 0 < Λ := inv_pos.mp hΛi
  set β := (α + Λ⁻¹) / 2 with hβ
  have hβ0 : 0 < β := by positivity
  have hβΛ : β < Λ⁻¹ := by rw [hβ]; linarith
  have hαβ : α < β := by rw [hβ]; linarith
  have hδ0 : 0 < (Λ⁻¹ - β) / 2 := by linarith
  set K₁ := (d : ℝ) ^ 2 * ((((Λ⁻¹ - β) / 2)⁻¹ + 1 / 2) * (4 * Real.pi) ^ (-(d : ℝ) / 2))
    with hK₁
  set ce := β * ((Λ⁻¹ + β) / 2) / ((Λ⁻¹ - β) / 2) with hce
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hce0 : 0 ≤ ce := by positivity
  set p : ℝ := 1 / 2 + (d : ℝ) / 2 with hp
  refine ⟨K₁ * (16 / α) * 2 ^ p, max 1 (4 * ce / α), by positivity, le_max_left _ _, ?_⟩
  intro A hsymm hA t s ht hts x y z
  have hM1 : t ≤ s := by have := le_max_left 1 (4 * ce / α); nlinarith
  have hs : 0 < s := ht.trans_le hM1
  have hMc : 4 * ce / α * t ≤ s := by have := le_max_right 1 (4 * ce / α); nlinarith
  have h' : 4 * ce * t ≤ α * s := by
    have := mul_le_mul_of_nonneg_left hMc hα0.le
    rwa [show α * (4 * ce / α * t) = 4 * ce * t by field_simp] at this
  have hR := taylor_remainder_le hsymm hA hΛ hβ0 hβΛ hs x y z
  set e := euclideanSq (z - y) with he
  have he0 : 0 ≤ e := eSq_nonneg _
  have hyz : euclideanSq (y - z) = e := by rw [he, eSq_sub_comm]
  rw [hyz]
  -- `C/s ≤ α/(16t)`
  have ha : Real.exp (ce * e / (4 * s)) ≤ Real.exp (α * e / (16 * t)) := by
    apply Real.exp_le_exp.2
    have hc : ce / (4 * s) ≤ α / (16 * t) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc ce * e / (4 * s) = e * (ce / (4 * s)) := by ring
      _ ≤ e * (α / (16 * t)) := mul_le_mul_of_nonneg_left hc he0
      _ = α * e / (16 * t) := by ring
  -- `(|y − z|²/s) exp(C|y − z|²/s) ⩽ C t s⁻¹ exp((α/2)|y − z|²/(4t))`
  have hb : e / s * Real.exp (ce * e / (4 * s)) ≤
      t / s * (16 / α) * Real.exp (α / 2 * e / (4 * t)) := by
    have h := mul_exp_neg_le (δ := α / 16) (u := e / t) (by positivity)
    have hE : Real.exp (-(α / 16 * (e / t))) * Real.exp (α * e / (16 * t)) = 1 := by
      rw [← Real.exp_add]; field_simp; simp
    have h2 : e / t ≤ 16 / α * Real.exp (α * e / (16 * t)) := by
      have hpos := Real.exp_pos (α * e / (16 * t))
      calc e / t = e / t * Real.exp (-(α / 16 * (e / t))) * Real.exp (α * e / (16 * t)) := by
            rw [mul_assoc, hE, mul_one]
        _ ≤ (α / 16)⁻¹ * Real.exp (α * e / (16 * t)) := mul_le_mul_of_nonneg_right h hpos.le
        _ = 16 / α * Real.exp (α * e / (16 * t)) := by rw [inv_div]
    have hsq : Real.exp (α * e / (16 * t)) * Real.exp (α * e / (16 * t)) =
        Real.exp (α / 2 * e / (4 * t)) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    calc e / s * Real.exp (ce * e / (4 * s)) = t / s * (e / t) * Real.exp (ce * e / (4 * s)) := by
          field_simp
      _ ≤ t / s * (16 / α * Real.exp (α * e / (16 * t))) * Real.exp (α * e / (16 * t)) := by
          gcongr
      _ = t / s * (16 / α) * Real.exp (α / 2 * e / (4 * t)) := by rw [← hsq]; ring
  -- `((α + Λ⁻¹)/2) s⁻¹ ⩾ α/(t + s)`
  have hc : Real.exp (-β * euclideanSq (y - x) / (4 * s)) ≤
      Real.exp (-α * euclideanSq (x - y) / (4 * (t + s))) := by
    apply Real.exp_le_exp.2
    rw [eSq_sub_comm y x]
    have hq := eSq_nonneg (x - y)
    have h1 : α * euclideanSq (x - y) / (4 * (t + s)) ≤ α * euclideanSq (x - y) / (4 * s) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h2 : α * euclideanSq (x - y) / (4 * s) ≤ β * euclideanSq (x - y) / (4 * s) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have e1 : -β * euclideanSq (x - y) / (4 * s) = -(β * euclideanSq (x - y) / (4 * s)) := by ring
    have e2 : -α * euclideanSq (x - y) / (4 * (t + s)) =
        -(α * euclideanSq (x - y) / (4 * (t + s))) := by ring
    rw [e1, e2]
    linarith
  -- `t s⁻¹ s^{−d/2} ⩽ 2^p (t/s)^{1/2} t^{1/2} (t + s)^{−p}` with `t + s ⩽ 2s`
  have hd : t / s * s ^ (-(d : ℝ) / 2) ≤
      2 ^ p * (Real.sqrt (t / s) * Real.sqrt t * (t + s) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2)) := by
    have hsp : 0 < s ^ p := by positivity
    have htsp : 0 < (t + s) ^ p := by positivity
    have hle : (t + s) ^ p ≤ 2 ^ p * s ^ p := by
      rw [← Real.mul_rpow (by norm_num) hs.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have hneg : (t + s) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) = ((t + s) ^ p)⁻¹ := by
      rw [← Real.rpow_neg (by positivity)]; congr 1; rw [hp]; ring
    have hsd : s ^ (-(d : ℝ) / 2) = s ^ (1 / 2 : ℝ) * (s ^ p)⁻¹ := by
      rw [← Real.rpow_neg hs.le, ← Real.rpow_add hs]; congr 1; rw [hp]; ring
    have hsq : Real.sqrt (t / s) * Real.sqrt t = t / s ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_div' t hs.le, ← Real.sqrt_eq_rpow, div_mul_eq_mul_div,
        Real.mul_self_sqrt ht.le]
    have hs12 : 0 < s ^ (1 / 2 : ℝ) := by positivity
    have hs12sq : s ^ (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ) = s := by
      rw [← Real.rpow_add hs]; norm_num
    rw [hneg, hsd, hsq]
    have key : (s ^ p)⁻¹ ≤ 2 ^ p * ((t + s) ^ p)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ htsp]
      calc (s ^ p)⁻¹ * (t + s) ^ p ≤ (s ^ p)⁻¹ * (2 ^ p * s ^ p) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 2 ^ p := by field_simp
    calc t / s * (s ^ (1 / 2 : ℝ) * (s ^ p)⁻¹) = t / s ^ (1 / 2 : ℝ) * (s ^ p)⁻¹ := by
          conv_lhs => rw [show t / s = t / (s ^ (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ)) by rw [hs12sq]]
          field_simp
      _ ≤ t / s ^ (1 / 2 : ℝ) * (2 ^ p * ((t + s) ^ p)⁻¹) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = _ := by ring
  have hE1 := Real.exp_pos (-β * euclideanSq (y - x) / (4 * s))
  calc _ ≤ K₁ * (e / s) * s ^ (-(d : ℝ) / 2) * Real.exp (-β * euclideanSq (y - x) / (4 * s)) *
          Real.exp (ce * e / (4 * s)) := hR
    _ = K₁ * Real.exp (-β * euclideanSq (y - x) / (4 * s)) * s ^ (-(d : ℝ) / 2) *
          (e / s * Real.exp (ce * e / (4 * s))) := by ring
    _ ≤ K₁ * Real.exp (-β * euclideanSq (y - x) / (4 * s)) * s ^ (-(d : ℝ) / 2) *
          (t / s * (16 / α) * Real.exp (α / 2 * e / (4 * t))) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = K₁ * (16 / α) * Real.exp (α / 2 * e / (4 * t)) *
          Real.exp (-β * euclideanSq (y - x) / (4 * s)) * (t / s * s ^ (-(d : ℝ) / 2)) := by ring
    _ ≤ K₁ * (16 / α) * Real.exp (α / 2 * e / (4 * t)) *
          Real.exp (-α * euclideanSq (x - y) / (4 * (t + s))) *
          (2 ^ p * (Real.sqrt (t / s) * Real.sqrt t *
            (t + s) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2))) := by
        gcongr
    _ = _ := by ring

end Kernel

/-! ## Measurability -/

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The partial derivatives of a jointly measurable family of differentiable functions are
jointly measurable (limits of difference quotients). -/
theorem measurable_coordinateDerivative_of {F : Ω → Vec d → ℝ}
    (hF : Measurable (fun p : Ω × Vec d => F p.1 p.2)) (hd : ∀ a, Differentiable ℝ (F a))
    (k : Fin d) : Measurable (fun p : Ω × Vec d => coordinateDerivative k (F p.1) p.2) := by
  have hn : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    positivity
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) (p : Ω × Vec d) =>
      (1 / ((n : ℝ) + 1))⁻¹ • (F p.1 (p.2 + (0 + 1 / ((n : ℝ) + 1)) • unitVector k) -
        F p.1 (p.2 + (0 : ℝ) • unitVector k))) (fun n => ?_) ?_
  · simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    exact measurable_const.mul
      ((hF.comp (measurable_fst.prodMk (measurable_snd.add_const _))).sub hF)
  · rw [tendsto_pi_nhds]
    intro p
    have hlin : HasDerivAt (fun h : ℝ => p.2 + h • unitVector k) (unitVector k) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unitVector k)).const_add p.2
    have hl : HasDerivAt (fun h : ℝ => F p.1 (p.2 + h • unitVector k))
        (coordinateDerivative k (F p.1) p.2) 0 := by
      have := (hd p.1 (p.2 + (0 : ℝ) • unitVector k)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hlin
      rw [zero_smul, add_zero] at this
      exact this
    exact hl.tendsto_slope_zero.comp hn

end Measurability

/-- `∫ exp(−a|z − y|²/(4t)) dz = (4πt/a)^{d/2}`, and the integrand is integrable. -/
theorem integral_exp_neg_euclideanSq_sub {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (y : Vec d) :
    Integrable (fun z : Vec d => Real.exp (-a * euclideanSq (z - y) / (4 * t))) ∧
      ∫ z : Vec d, Real.exp (-a * euclideanSq (z - y) / (4 * t)) =
        (4 * Real.pi * (t / a)) ^ ((d : ℝ) / 2) := by
  have hτ : 0 < t / a := div_pos ht ha
  have hpt : ∀ z : Vec d, Real.exp (-a * euclideanSq (z - y) / (4 * t)) =
      (4 * Real.pi * (t / a)) ^ ((d : ℝ) / 2) * euclideanHeatKernel (t / a) (z - y) := by
    intro z
    unfold euclideanHeatKernel
    have h4 : 0 < 4 * Real.pi * (t / a) := by positivity
    rw [← mul_assoc, ← Real.rpow_add h4]
    have e : (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 := by ring
    rw [e, Real.rpow_zero, one_mul]
    congr 1
    field_simp
  have hint : Integrable (fun z : Vec d => euclideanHeatKernel (t / a) (z - y)) :=
    (integrable_euclideanHeatKernel hτ).comp_sub_right y
  refine ⟨(hint.const_mul _).congr (Eventually.of_forall fun z => (hpt z).symm), ?_⟩
  simp_rw [hpt]
  rw [integral_const_mul, integral_sub_right_eq_self (fun z => euclideanHeatKernel (t / a) z) y,
    integral_euclideanHeatKernel hτ, mul_one]

/-- **The deterministic estimate of the proof of Lemma 9.17** (AKM.txt 23396-23465), for one
coefficient field: by (9.76) the integral of `(P − Q)(t, ·, y) P̄(s, x − ·)` equals the integral of
`(P − Q)(t, ·, y)` against the remainder `R` of Taylor's theorem for `P̄(s, · − x)` at `y`; a bound
`|R(z)| ⩽ c exp((α/2)|y − z|²/(4t))` then gives the bound by `c ∫ X` for any integrable `X` above
`|P − Q|(t, z, y) exp((α/2)|y − z|²/(4t))`.
FILL: the integrability of `(P − Q)(t, ·, y)` and of its first moments (from that of `X`), needed to
split the integral, is not written in the book. -/
theorem abs_integral_sub_mul_kernel_le {Λ : ℝ} {A : Mat d} (hsymm : A.transpose = A)
    (hAb : HomogenizedMatrixBounds A Λ) (hΛ0 : 0 < Λ) {a : CoefficientField d Λ}
    {Gf : ℝ → Vec d → Vec d → ℝ} {Dx Dy : ℝ → Vec d → Vec d → Vec d}
    (hgreen : IsParabolicGreenFunction a Gf Dx Dy) {α t s c : ℝ} (hα0 : 0 < α) (ht0 : 0 < t)
    (hs0 : 0 < s) (hc0 : 0 ≤ c) (x y : Vec d) (hGm : Measurable (fun z => Gf t z y))
    (X : Vec d → ℝ) (hXi : Integrable X)
    (hFX : ∀ z, |Gf t z y - firstMomentHeatKernel A Gf t z y| *
      Real.exp (α / 2 * euclideanSq (y - z) / (4 * t)) ≤ X z)
    (hRle : ∀ z, |homogenizedHeatKernel A s (z - x) - homogenizedHeatKernel A s (y - x) -
        dot (gradient (homogenizedHeatKernel A s) (y - x)) (z - y)| ≤
      c * Real.exp (α / 2 * euclideanSq (y - z) / (4 * t))) :
    |∫ z, (Gf t z y - firstMomentHeatKernel A Gf t z y) * homogenizedHeatKernel A s (x - z)| ≤
      c * ∫ z, X z := by
  set w : Vec d → ℝ := fun z => Real.exp (α / 2 * euclideanSq (y - z) / (4 * t)) with hw
  have hw1 : ∀ z, 1 ≤ w z := fun z => Real.one_le_exp (by have := eSq_nonneg (y - z); positivity)
  set Qf : Vec d → ℝ := fun z => firstMomentHeatKernel A Gf t z y with hQf
  have hc := contDiff_homogenizedHeatKernel A t
  have hcs := contDiff_homogenizedHeatKernel A s
  have hQm : Measurable Qf := by
    simp only [hQf, firstMomentHeatKernel, dot, gradient]
    refine Measurable.sub (hc.continuous.measurable.comp (measurable_id.sub_const y))
      (Finset.measurable_sum _ fun i _ => ?_)
    exact measurable_const.mul
      ((continuous_coordinateDerivative (hc.of_le le_top) i).measurable.comp
      (measurable_id.sub_const y))
  set F : Vec d → ℝ := fun z => Gf t z y - Qf z with hF
  have hFm : Measurable F := hGm.sub hQm
  have hFle : ∀ z, |F z| ≤ X z := fun z =>
    le_trans (le_mul_of_one_le_right (abs_nonneg _) (hw1 z)) (hFX z)
  set R : Vec d → ℝ := fun z => homogenizedHeatKernel A s (z - x) -
    homogenizedHeatKernel A s (y - x) -
    dot (gradient (homogenizedHeatKernel A s) (y - x)) (z - y) with hRdef
  have hFi : Integrable F := hXi.mono' hFm.aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hFle z)
  have hmom : ∀ i, Integrable (fun z => F z * (z - y) i) := by
    intro i
    refine (hXi.const_mul (1 + 8 * t / α)).mono'
      (hFm.mul ((measurable_pi_apply i).comp (measurable_id.sub_const y))).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hv : |(z - y) i| ≤ 1 + 8 * t / α * w z := by
      have h1 := abs_apply_le_euclideanNorm (z - y) i
      have h2 : euclideanNorm (z - y) ≤ 1 + euclideanSq (z - y) := by
        have e := eNorm_sq (z - y)
        have := Real.sqrt_nonneg (euclideanSq (z - y))
        unfold euclideanNorm at e ⊢
        nlinarith [sq_nonneg (Real.sqrt (euclideanSq (z - y)) - 1)]
      have h3 : euclideanSq (z - y) ≤ 8 * t / α * w z := by
        have hδ : 0 < α / (8 * t) := by positivity
        have h := mul_exp_neg_le (u := euclideanSq (z - y)) hδ
        have hwz : w z = Real.exp (α / (8 * t) * euclideanSq (z - y)) := by
          simp only [hw]; rw [eSq_sub_comm y z]; congr 1; field_simp; ring
        have hEE : Real.exp (-(α / (8 * t) * euclideanSq (z - y))) *
            Real.exp (α / (8 * t) * euclideanSq (z - y)) = 1 := by
          rw [← Real.exp_add]; simp
        rw [hwz]
        calc euclideanSq (z - y) = euclideanSq (z - y) *
              Real.exp (-(α / (8 * t) * euclideanSq (z - y))) *
              Real.exp (α / (8 * t) * euclideanSq (z - y)) := by rw [mul_assoc, hEE, mul_one]
          _ ≤ (α / (8 * t))⁻¹ * Real.exp (α / (8 * t) * euclideanSq (z - y)) :=
              mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
          _ = 8 * t / α * Real.exp (α / (8 * t) * euclideanSq (z - y)) := by rw [inv_div]
      linarith
    calc |F z| * |(z - y) i| ≤ |F z| * (1 + 8 * t / α * w z) :=
          mul_le_mul_of_nonneg_left hv (abs_nonneg _)
      _ = |F z| + 8 * t / α * (|F z| * w z) := by ring
      _ ≤ X z + 8 * t / α * X z :=
          add_le_add (hFle z) (mul_le_mul_of_nonneg_left (hFX z) (by positivity))
      _ = (1 + 8 * t / α) * X z := by ring
  -- `Q` and its first moments are integrable
  set m := greenFirstMoment Gf t y with hm
  have hMo := fun i j => integrable_moments_homogenizedHeatKernel hsymm hAb hΛ0 ht0 i j
  have hQeq : ∀ z, Qf z = homogenizedHeatKernel A t (z - y) -
      ∑ j, m j * coordinateDerivative j (homogenizedHeatKernel A t) (z - y) := fun z => rfl
  have hQi : Integrable Qf := by
    refine (((integrable_homogenizedHeatKernel hsymm hAb ht0).comp_sub_right y).sub
      (integrable_finsetSum Finset.univ fun j _ =>
        ((hMo j j).1.const_mul (m j)).comp_sub_right y)).congr
      (Eventually.of_forall fun z => ?_)
    rw [hQeq]
    simp only [Pi.sub_apply]
  have hQmom : ∀ i, Integrable (fun z => Qf z * (z - y) i) := by
    intro i
    refine (((hMo i i).2.1.comp_sub_right y).sub (integrable_finsetSum Finset.univ fun j _ =>
      ((hMo j i).2.2.const_mul (m j)).comp_sub_right y)).congr
      (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply, hQeq]
    have e : (∑ j, m j * coordinateDerivative j (homogenizedHeatKernel A t) (z - y)) *
        (z i - y i) =
        ∑ j, m j * ((z i - y i) * coordinateDerivative j (homogenizedHeatKernel A t) (z - y)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    linear_combination e
  have hGi : Integrable (fun z => Gf t z y) :=
    (hFi.add hQi).congr (Eventually.of_forall fun z => by simp only [hF, Pi.add_apply]; ring)
  have hGmom : ∀ i, Integrable (fun z => Gf t z y * (z - y) i) := fun i =>
    ((hmom i).add (hQmom i)).congr
      (Eventually.of_forall fun z => by simp only [hF, Pi.add_apply]; ring)
  -- (9.76)
  have hgreen := hgreen
  have hint1 : ∫ z, Gf t z y = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun z => hgreen.nonneg t ht0 z y) hGi.aestronglyMeasurable]
    have e : (fun z => ENNReal.ofReal (Gf t z y)) = fun z => ENNReal.ofReal |Gf t z y| :=
      funext fun z => by rw [abs_of_nonneg (hgreen.nonneg t ht0 z y)]
    rw [e, hgreen.mass_fst t ht0 y]
    simp
  have h976a : ∫ z, F z = 0 := by
    simp only [hF]
    rw [integral_sub hGi hQi, hint1, integral_firstMomentHeatKernel hsymm hAb hΛ0 Gf ht0 y,
      sub_self]
  have h976b : ∀ i, ∫ z, F z * (z - y) i = 0 := by
    intro i
    have hcG : ∀ j, Integrable (fun z => (Gf t z y • (z - y)) j) := fun j =>
      (hGmom j).congr (Eventually.of_forall fun z => by simp [Pi.smul_apply])
    have hcQ : ∀ j, Integrable (fun z => (Qf z • (z - y)) j) := fun j =>
      (hQmom j).congr (Eventually.of_forall fun z => by simp [Pi.smul_apply])
    have hG' : ∫ z, Gf t z y * (z - y) i = m i := by
      rw [hm]; unfold greenFirstMoment
      rw [eval_integral hcG i]
      simp [Pi.smul_apply]
    have hQ' : ∫ z, Qf z * (z - y) i = m i := by
      rw [hm, ← integral_firstMomentHeatKernel_smul hsymm hAb hΛ0 Gf ht0 y]
      rw [eval_integral hcQ i]
      simp [Pi.smul_apply, hQf]
    have e : (fun z => F z * (z - y) i) =
        fun z => Gf t z y * (z - y) i - Qf z * (z - y) i := by
      funext z; simp only [hF]; ring
    rw [e, integral_sub (hGmom i) (hQmom i), hG', hQ', sub_self]
  -- Taylor's theorem
  have hPbar : ∀ z, homogenizedHeatKernel A s (x - z) = homogenizedHeatKernel A s (z - x) :=
    fun z => by rw [← neg_sub, homogenizedHeatKernel_neg]
  have hPb : ∀ z, |homogenizedHeatKernel A s (x - z)| ≤
      (4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) := by
    intro z
    obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hAb
    rw [abs_of_nonneg (homogenizedHeatKernel_nonneg
      (by linarith [one_le_det_of_frame hlam hdet]) hs0 _)]
    refine (homogenizedHeatKernel_le_gauss hsymm hAb hΛ0 hs0 _).trans ?_
    have : Real.exp (-(Λ⁻¹) * euclideanSq (x - z) / (4 * s)) ≤ 1 := by
      apply Real.exp_le_one_iff.2
      have := eSq_nonneg (x - z)
      have : 0 < Λ⁻¹ := by positivity
      have : 0 ≤ Λ⁻¹ * euclideanSq (x - z) / (4 * s) := by positivity
      linarith [show -(Λ⁻¹) * euclideanSq (x - z) / (4 * s) =
        -(Λ⁻¹ * euclideanSq (x - z) / (4 * s)) by ring]
    calc _ ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) * 1 := by gcongr
      _ = _ := mul_one _
  have hFP : Integrable (fun z => F z * homogenizedHeatKernel A s (x - z)) := by
    refine (hFi.norm.mul_const ((4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2))).mono'
      (hFm.mul (hcs.continuous.measurable.comp
        (measurable_const.sub measurable_id))).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hPb z) (abs_nonneg _)
  have hFR : ∫ z, F z * homogenizedHeatKernel A s (x - z) = ∫ z, F z * R z := by
    have hexp : ∀ z, F z * R z = F z * homogenizedHeatKernel A s (x - z) -
        homogenizedHeatKernel A s (y - x) * F z -
        ∑ i, gradient (homogenizedHeatKernel A s) (y - x) i * (F z * (z - y) i) := by
      intro z
      have hsum : F z * dot (gradient (homogenizedHeatKernel A s) (y - x)) (z - y) =
          ∑ i, gradient (homogenizedHeatKernel A s) (y - x) i * (F z * (z - y) i) := by
        unfold dot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [← hsum, hPbar z, hRdef]
      ring
    simp_rw [hexp]
    have hI1 : Integrable (fun z => F z * homogenizedHeatKernel A s (x - z) -
        homogenizedHeatKernel A s (y - x) * F z) := hFP.sub (hFi.const_mul _)
    have hI2 : Integrable (fun z =>
        ∑ i, gradient (homogenizedHeatKernel A s) (y - x) i * (F z * (z - y) i)) :=
      integrable_finsetSum Finset.univ fun i _ => (hmom i).const_mul _
    rw [integral_sub hI1 hI2,
      integral_sub hFP (hFi.const_mul _),
      integral_finsetSum _ fun i _ => (hmom i).const_mul _]
    simp only [integral_const_mul, h976a, h976b, mul_zero, Finset.sum_const_zero, sub_zero]
  calc |∫ z, (Gf t z y - firstMomentHeatKernel A Gf t z y) *
        homogenizedHeatKernel A s (x - z)| = |∫ z, F z * R z| := by rw [← hFR]
    _ ≤ ∫ z, c * X z := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hXi.const_mul c) (Eventually.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        calc |F z| * |R z| ≤ |F z| * (c * w z) :=
              mul_le_mul_of_nonneg_left (hRle z) (abs_nonneg _)
          _ = c * (|F z| * w z) := by ring
          _ ≤ c * X z := mul_le_mul_of_nonneg_left (hFX z) hc0
    _ = c * ∫ z, X z := integral_const_mul c _

/-- FILL: the joint measurability in `(a, z)` of `P(t, z, y)`, `Q(t, z, y)` and `K(t, z, y)`, not
discussed in the book, from the measurability hypotheses on `G` and on the correctors; used by
Lemma A.4 (AKM.txt 23466-23468) and for the measurability of the conclusion. -/
theorem measurable_green_Q_K {Λ : ℝ} {P : Measure (CoefficientField d Λ)} (A : Mat d)
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    (hG : Measurable
      (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d => G p.1 p.2.1 p.2.2.1 p.2.2.2))
    {φ : (k : Fin d) → Corrector P (unitVector k)}
    (hφ : ∀ k, Measurable (fun p : CoefficientField d Λ × Vec d => (φ k).potential p.1 p.2))
    (t : ℝ) (y : Vec d) :
    Measurable (fun p : CoefficientField d Λ × Vec d => G p.1 t p.2 y) ∧
      Measurable (fun p : CoefficientField d Λ × Vec d =>
        firstMomentHeatKernel A (G p.1) t p.2 y) ∧
      Measurable (fun p : CoefficientField d Λ × Vec d =>
        twoScaleFirstMoment A (G p.1) (fun k => (φ k).potential p.1) t p.2 y) := by
  have hc := contDiff_homogenizedHeatKernel A t
  have hGm : Measurable (fun p : CoefficientField d Λ × Vec d => G p.1 t p.2 y) :=
    hG.comp (measurable_fst.prodMk
      (measurable_const.prodMk (measurable_snd.prodMk measurable_const)))
  have hmm : Measurable (fun a => greenFirstMoment (G a) t y) := by
    unfold greenFirstMoment
    exact ((hGm.smul (measurable_snd.sub_const y)).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Vec d)))).measurable
  have hQm : Measurable (fun p : CoefficientField d Λ × Vec d =>
      firstMomentHeatKernel A (G p.1) t p.2 y) := by
    simp only [firstMomentHeatKernel, dot, gradient]
    refine Measurable.sub (hc.continuous.measurable.comp (measurable_snd.sub_const y))
      (Finset.measurable_sum _ fun i _ => ?_)
    exact ((measurable_pi_apply i).comp (hmm.comp measurable_fst)).mul
      ((continuous_coordinateDerivative (hc.of_le le_top) i).measurable.comp
        (measurable_snd.sub_const y))
  have hQd : ∀ a, Differentiable ℝ (fun z => firstMomentHeatKernel A (G a) t z y) := fun a => by
    simp only [firstMomentHeatKernel, dot, gradient]
    refine ((hc.differentiable (by simp)).comp (differentiable_id.sub_const y)).sub
      (Differentiable.fun_sum fun i _ => ?_)
    exact (differentiable_const _).mul
      ((differentiable_coordinateDerivative hc i).comp (differentiable_id.sub_const y))
  have hav : ∀ k, Measurable (fun a => correctorHeatAverage ((φ k).potential a) t y) := by
    intro k
    unfold correctorHeatAverage
    exact (((hφ k).mul ((continuous_euclideanHeatKernel t).measurable.comp
      (measurable_const.sub measurable_snd))).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Vec d)))).measurable
  refine ⟨hGm, hQm, ?_⟩
  simp only [twoScaleFirstMoment]
  exact hQm.add (Finset.measurable_sum _ fun k _ =>
    ((hφ k).sub ((hav k).comp measurable_fst)).mul (measurable_coordinateDerivative_of hQm hQd k))

/-- **The choice of `M`** (AKM.txt 23503-23505): if `s ⩾ ((4B)² + 1) t`, then `B (t/s)^{1/2} ⩽ 1/4`,
and the bound of the previous display is at most `(1/4) C L E`. -/
theorem choice_of_M_le {CR cA cS cG C₁ Cs L E t s B r : ℝ}
    (hB : B = (CR + 1) * cA * cS * cG * (1 + |C₁|)) (hCR : 0 ≤ CR) (hcA : 0 < cA)
    (hcS0 : 0 < cS) (hcG0 : 0 < cG) (hCs : 1 ≤ Cs) (hL : 0 ≤ L) (hE0 : 0 < E) (ht0 : 0 < t)
    (hs0 : 0 < s) (hsB : ((4 * B) ^ 2 + 1) * t ≤ s) (hr : r = 1) :
    (CR + 1) * Real.sqrt (t / s) * E * (cA * (cS * (Cs + C₁) * L * cG)) * r ≤
      1 / 4 * (Cs * L * E) := by
  rw [hr, mul_one]
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hr0 := Real.sqrt_nonneg (t / s)
  have hsq : B * Real.sqrt (t / s) ≤ 1 / 4 := by
    have hts : 16 * (B ^ 2 * t) ≤ s := by nlinarith
    have hrr := Real.sq_sqrt (div_nonneg ht0.le hs0.le)
    have h2 : (B * Real.sqrt (t / s)) ^ 2 ≤ (1 / 4) ^ 2 := by
      rw [mul_pow, hrr, show B ^ 2 * (t / s) = (B ^ 2 * t) / s by ring, div_le_iff₀ hs0]
      nlinarith
    nlinarith [mul_nonneg hB0 hr0]
  have hCC : Cs + C₁ ≤ (1 + |C₁|) * Cs := by nlinarith [le_abs_self C₁, abs_nonneg C₁]
  have hk0 : 0 ≤ (CR + 1) * cA * cS * cG := by positivity
  have hLE : 0 ≤ L * E * Real.sqrt (t / s) := by positivity
  calc (CR + 1) * Real.sqrt (t / s) * E * (cA * (cS * (Cs + C₁) * L * cG))
      = ((CR + 1) * cA * cS * cG) * (Cs + C₁) * (L * E * Real.sqrt (t / s)) := by ring
    _ ≤ ((CR + 1) * cA * cS * cG) * ((1 + |C₁|) * Cs) * (L * E * Real.sqrt (t / s)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCC hk0) hLE
    _ = (B * Real.sqrt (t / s)) * (Cs * L * E) := by rw [hB]; ring
    _ ≤ 1 / 4 * (Cs * L * E) := mul_le_mul_of_nonneg_right hsq (by positivity)

end Lemma917

open Lemma917 in
/-- **Lemma 9.15 implies Lemma 9.17** (AKM.txt 23375-23507): printed step proved; inputs open
(Lemma 9.15). The printed proof, in its order: (9.76) and Taylor's theorem for `P̄(s, · − x)` at `y`
with the estimate of the remainder (`exists_taylor_remainder_le`, `abs_integral_sub_mul_kernel_le`);
Lemmas 9.15 and A.4 with `S(T, C, σ, α)` (`osBound_integral`, `osBound_integral_of_lt_one`, the
triangle inequality `AEOsBound.add_le_sum`); `M` enlarged so that `C (t/s)^{1/2} ⩽ 1/4`
(`choice_of_M_le`). FILL: the measurability in `(a, z)` (`measurable_green_Q_K`). -/
theorem lemma_9_17_of (h915 : lemma_9_15_statement) : lemma_9_17_statement := by
  intro d hd Λ hΛ σ hσ α hα
  obtain ⟨C₁, h915'⟩ := h915 d hd Λ hΛ σ hσ α hα
  obtain ⟨CR, M₀, hCR, hM₀, hR⟩ := exists_taylor_remainder_le (d := d) hα
  have hα0 : 0 < α := hα.1
  have hσ0 : 0 < σ := hσ.1
  set cA : ℝ := if σ < 1 then (1 + (1 - σ) / (σ * Real.log 2)) ^ σ⁻¹ else 1 with hcAdef
  have hcA : 0 < cA := by
    rw [hcAdef]
    split_ifs with h
    · apply Real.rpow_pos_of_pos
      have : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have : 0 ≤ (1 - σ) / (σ * Real.log 2) := div_nonneg (by linarith) (by positivity)
      linarith
    · norm_num
  set cS : ℝ := 2 * (2 : ℝ) ^ σ⁻¹ with hcS
  set cG : ℝ := (4 * Real.pi * (1 / (α / 2))) ^ ((d : ℝ) / 2) with hcG
  set B : ℝ := (CR + 1) * cA * cS * cG * (1 + |C₁|) with hB
  refine ⟨max M₀ ((4 * B) ^ 2 + 1), ?_⟩
  intro P G DxG DyG φ hdata hφ hcont Cs T hCs hT hS x y t ht s hs
  have : IsProbabilityMeasure P := hdata.law.1
  obtain ⟨hsymm, hAb⟩ := homogenizedMatrix_symmetric_elliptic hΛ hdata.law
  set A := homogenizedMatrix P with hAdef
  have hΛ0 : 0 < Λ := by linarith
  have ht1 : 1 ≤ t := ht.1.le
  have ht0 : 0 < t := by linarith [ht.1]
  have hsM0 : M₀ * t ≤ s := le_trans (by gcongr; exact le_max_left _ _) hs
  have hsB : ((4 * B) ^ 2 + 1) * t ≤ s := le_trans (by gcongr; exact le_max_right _ _) hs
  have hs0 : 0 < s := by nlinarith
  set L := dimLog d (1 + t) with hLdef
  have hL : 0 ≤ L := by
    rw [hLdef]; unfold dimLog
    split_ifs
    · norm_num
    · exact Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  set q : ℝ := -(1 / 2 : ℝ) - (d : ℝ) / 2 with hq
  set E := (t + s) ^ q * Real.exp (-α * euclideanSq (x - y) / (4 * (t + s))) with hE
  have hE0 : 0 < E := by positivity
  -- the functions of the proof
  set Qf : CoefficientField d Λ → Vec d → ℝ :=
    fun a z => firstMomentHeatKernel A (G a) t z y with hQf
  set Kf : CoefficientField d Λ → Vec d → ℝ :=
    fun a z => twoScaleFirstMoment A (G a) (fun k => (φ k).potential a) t z y with hKf
  set w : Vec d → ℝ := fun z => Real.exp (α / 2 * euclideanSq (y - z) / (4 * t)) with hw
  have hw1 : ∀ z, 1 ≤ w z := fun z => Real.one_le_exp (by have := eSq_nonneg (y - z); positivity)
  set X : Vec d → CoefficientField d Λ → ℝ :=
    fun z a => w z * (|G a t z y - Kf a z| + |Kf a z - Qf a z|) with hX
  -- measurability
  obtain ⟨hGm, hQm, hKm⟩ := measurable_green_Q_K A hdata.family.measurable_green hφ t y
  have hwc : Continuous w := by
    simp only [hw]; unfold euclideanSq dot; fun_prop
  have hXm' : Measurable (fun p : CoefficientField d Λ × Vec d => X p.2 p.1) := by
    simp only [hX, hKf, hQf]
    exact (hwc.measurable.comp measurable_snd).mul
      (((hGm.sub hKm).abs).add ((hKm.sub hQm).abs))
  have hXm : Measurable (Function.uncurry X) := by
    have e : Function.uncurry X =
        (fun p : CoefficientField d Λ × Vec d => X p.2 p.1) ∘ Prod.swap := by
      funext ⟨z, a⟩
      rfl
    rw [e]
    exact hXm'.comp measurable_swap
  -- the bounds `S(T)` and Lemma 9.15 at every `z`, summed (Lemma A.4's input)
  set θ : Vec d → ℝ := fun z => w z * (cS * (Cs * L * t ^ q *
      Real.exp (-α * euclideanSq (z - y) / (4 * t)) + C₁ * L * t ^ q *
      Real.exp (-α * euclideanSq (z - y) / (4 * t)))) with hθ
  have hXz : ∀ z, OsBound P (X z) σ (θ z) := by
    intro z
    have h1 := hS t ht1 (ENNReal.ofReal_le_ofReal ht.2) z y
    have h2 := h915' P G DxG DyG φ hdata hφ hcont z y t ht1
    have h3 := (h1.add_le_sum h2).const_mul (Real.exp_pos (α / 2 * euclideanSq (y - z) / (4 * t)))
    have hXzm : Measurable (X z) := by
      have e : X z = (fun p : CoefficientField d Λ × Vec d => X p.2 p.1) ∘ fun a => (a, z) := by
        funext a
        rfl
      rw [e]
      exact hXm'.comp (measurable_id.prodMk measurable_const)
    refine AEOsBound.osBound_of_measurable ?_ hXzm
    rw [hX, hθ, hw, hKf, hQf]
    simpa only [hAdef, hLdef, hq, hcS] using h3
  have hX0 : ∀ z a, 0 ≤ X z a := fun z a =>
    mul_nonneg (by linarith [hw1 z]) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  -- `θ` and its integral
  set g : Vec d → ℝ := fun z => Real.exp (-(α / 2) * euclideanSq (z - y) / (4 * t)) with hg
  have hθeq : θ = fun z => cS * (Cs + C₁) * L * t ^ q * g z := by
    funext z
    simp only [hθ, hw, hg]
    rw [eSq_sub_comm y z]
    have e : Real.exp (α / 2 * euclideanSq (z - y) / (4 * t)) *
        Real.exp (-α * euclideanSq (z - y) / (4 * t)) =
        Real.exp (-(α / 2) * euclideanSq (z - y) / (4 * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination (cS * (Cs + C₁) * L * t ^ q) * e
  obtain ⟨hgi, hgint⟩ := integral_exp_neg_euclideanSq_sub (a := α / 2) (by positivity) ht0 y
  have hgc : Continuous g := by simp only [hg]; unfold euclideanSq dot; fun_prop
  have hθm : Measurable θ := by rw [hθeq]; exact (continuous_const.mul hgc).measurable
  have hθi : Integrable θ := by rw [hθeq]; exact hgi.const_mul _
  have hθint : ∫ z, θ z =
      cS * (Cs + C₁) * L * t ^ q * (4 * Real.pi * (t / (α / 2))) ^ ((d : ℝ) / 2) := by
    rw [hθeq, integral_const_mul, hgint]
  have hKpos : 0 < cS * (Cs + C₁) * L * t ^ q := by
    have h := (hXz y).2.2.1
    rw [hθeq] at h
    exact (mul_pos_iff_of_pos_right (Real.exp_pos _)).1 h
  have hθpos : 0 < ∫ z, θ z := by rw [hθint]; exact mul_pos hKpos (by positivity)
  -- Lemma A.4
  have hA4 : (∀ᵐ a ∂P, Integrable (fun z => X z a)) ∧
      OsBound P (fun a => ∫ z, X z a) σ (cA * ∫ z, θ z) := by
    rw [hcAdef]
    split_ifs with h
    · exact osBound_integral_of_lt_one h hXm hX0 hθm hθi hθpos hXz
    · rw [one_mul]; exact osBound_integral (not_lt.1 h) hXm hX0 hθm hθi hθpos hXz
  -- the deterministic estimate, for every `a` at which `z ↦ X z a` is integrable
  set c := (CR + 1) * Real.sqrt (t / s) * Real.sqrt t * E with hc_def
  have hcpos : 0 < c := by
    have := Real.sqrt_pos.2 (div_pos ht0 hs0)
    have := Real.sqrt_pos.2 ht0
    rw [hc_def]; positivity
  have hcs := contDiff_homogenizedHeatKernel A s
  have key : ∀ a, Integrable (fun z => X z a) →
      |∫ z, (G a t z y - firstMomentHeatKernel A (G a) t z y) *
        homogenizedHeatKernel A s (x - z)| ≤ c * ∫ z, X z a := by
    intro a hXi
    refine abs_integral_sub_mul_kernel_le hsymm hAb hΛ0 (hdata.family.green a) hα0 ht0 hs0
      hcpos.le x y (hGm.comp (measurable_const.prodMk measurable_id)) (fun z => X z a) hXi
      (fun z => ?_) (fun z => ?_)
    · simp only [hX]
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith [hw1 z])
      calc |G a t z y - Qf a z| = |(G a t z y - Kf a z) + (Kf a z - Qf a z)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    · have h := hR A hsymm hAb t s ht0 hsM0 x y z
      have hpos : 0 ≤ Real.sqrt (t / s) * Real.sqrt t * E * w z := by
        have := hw1 z; positivity
      calc _ ≤ CR * Real.sqrt (t / s) * Real.sqrt t * E * w z := h
        _ ≤ (CR + 1) * Real.sqrt (t / s) * Real.sqrt t * E * w z := by nlinarith
        _ = c * w z := by rw [hc_def]
  -- conclusion
  have hpt : ∀ᵐ a ∂P, |∫ z, (G a t z y - firstMomentHeatKernel A (G a) t z y) *
      homogenizedHeatKernel A s (x - z)| ≤ c * ∫ z, X z a := by
    filter_upwards [hA4.1] with a hXi
    exact key a hXi
  have hAE : AEOsBound P (fun a => c * ∫ z, X z a) σ (c * (cA * ∫ z, θ z)) :=
    (hA4.2.const_mul hcpos).aeOsBound_of_ae_eq (Eventually.of_forall fun _ => rfl)
  have hLm : Measurable (fun a => |∫ z, (G a t z y - firstMomentHeatKernel A (G a) t z y) *
      homogenizedHeatKernel A s (x - z)|) :=
    continuous_abs.measurable.comp ((((hGm.sub hQm).mul
      (hcs.continuous.measurable.comp
        (measurable_const.sub measurable_snd))).stronglyMeasurable.integral_prod_right'
        (ν := (volume : Measure (Vec d)))).measurable)
  refine (hAE.of_le_ae hLm.aemeasurable hpt).mono_scale ?_
  -- the choice of `M`
  rw [hθint]
  have ht12 : Real.sqrt t * t ^ q * t ^ ((d : ℝ) / 2) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht0, ← Real.rpow_add ht0, hq]
    ring_nf
    simp
  have hcGt : (4 * Real.pi * (t / (α / 2))) ^ ((d : ℝ) / 2) = cG * t ^ ((d : ℝ) / 2) := by
    rw [hcG, ← Real.mul_rpow (by positivity) ht0.le]; congr 1; ring
  rw [hcGt]
  have hcS0 : 0 < cS := by rw [hcS]; positivity
  have hcG0 : 0 < cG := by rw [hcG]; positivity
  calc c * (cA * (cS * (Cs + C₁) * L * t ^ q * (cG * t ^ ((d : ℝ) / 2))))
      = (CR + 1) * Real.sqrt (t / s) * E * (cA * (cS * (Cs + C₁) * L * cG)) *
          (Real.sqrt t * t ^ q * t ^ ((d : ℝ) / 2)) := by rw [hc_def]; ring
    _ ≤ 1 / 4 * (Cs * L * E) :=
        choice_of_M_le hB hCR hcA hcS0 hcG0 hCs hL hE0 ht0 hs0 hsB ht12
    _ = _ := by rw [hE]; ring

end QSH
