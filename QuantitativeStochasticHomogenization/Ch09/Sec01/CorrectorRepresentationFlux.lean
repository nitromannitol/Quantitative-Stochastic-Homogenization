import QuantitativeStochasticHomogenization.Ch09.Sec01.CorrectorRepresentationInitial
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Heat
import QuantitativeStochasticHomogenization.Ch08.Sec06.Lemma824Identity
import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820Random

/-!
# The representation (9.3) of the corrector: the kernel as a divergence (library, piece E1 of P4)

Filled gap: the derivation of (9.3), which the book gives only formally, behind
`correctorRepresentation_9_3_statement` (named input b23, AKM.txt 21580–21595), in its restated
form (b23r, RULING b23-R4): the limit `T → ∞` in probability. The route sketched in
batches/b23r-chk2.md (c) (lc-team-c) writes `∫ φ_e P_T K = ⟨P(T)φ_e, K⟩` with `K = ∇·F` for a
field `F` at unit scale, and then
`⟨v, K⟩ = −⟨∇v, F⟩`. This file gives `F` and that identity.

For `K(y) = P̄(s', x − y) − P̄(s, x − y)` (`kernelDiff`), the heat equation `∂_rP̄ = ∇·ā∇P̄`
(`heatT_eq`) and `K(y) = ∫_s^{s'} ∂_rP̄(r, y − x) dr` give `K = ∇·F` with
`F(y) = ∫_s^{s'} ā∇P̄(r, y − x) dr` (`kernelFlux`), and for every `v` with weak gradient `Dv` whose
products with Gaussians centred at `x` are integrable:

`∫ v K = −∫ F · Dv` (`integral_mul_kernelDiff_eq`).

* `gaussian_unif_le`: Gaussian bounds at times `r ∈ [m, M]`, `0 < m`, with one constant.
* `exists_heatKernel_unif_bounds`: `P̄`, `∇P̄`, `∇²P̄` and `∂_rP̄` on `[m, M]` below `B e^{-c|z|²}`.
* `integral_mul_heatT_eq`: `∫ v ∂_rP̄(r, · − x) = −∫ ā∇P̄(r, · − x) · Dv` at one time
  (`integral_mulVec_gradient_dot`).
* `exists_kernelFlux_gaussBound`: `|F(y)| ≤ B e^{-c|y − x|²}`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology Interval Matrix

noncomputable section

namespace QSH

namespace CorrectorRepresentation

variable {d : ℕ}

/-- **The flux of the kernel** `K = P̄(s', x − ·) − P̄(s, x − ·)`:
`F(y) = ∫_s^{s'} ā∇P̄(r, y − x) dr`, componentwise. -/
def kernelFlux (A : Mat d) (x : Vec d) (s s' : ℝ) (y : Vec d) : Vec d :=
  fun i => ∫ r in s..s', (A *ᵥ gradient (homogenizedHeatKernel A r) (y - x)) i

/-! ## Uniform Gaussian bounds on a compact time interval -/

/-- `C r^{-d/2} e^{-α|z|²/(4r)} ≤ C m^{-d/2} e^{-(α/(4M))|z|²}` for `r ∈ [m, M]`, `0 < m`. -/
theorem gaussian_unif_le {C α m M r : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α) (hm : 0 < m)
    (hr : r ∈ Icc m M) (z : Vec d) :
    C * r ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq z / (4 * r)) ≤
      C * m ^ (-(d : ℝ) / 2) * Real.exp (-(α / (4 * M)) * euclideanSq z) := by
  have hr0 : 0 < r := hm.trans_le hr.1
  have hM : 0 < M := hr0.trans_le hr.2
  have hz := zero_le_euclideanSq z
  have h1 : r ^ (-(d : ℝ) / 2) ≤ m ^ (-(d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hm hr.1 (by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith)
  have h2 : Real.exp (-α * euclideanSq z / (4 * r)) ≤
      Real.exp (-(α / (4 * M)) * euclideanSq z) := by
    apply Real.exp_le_exp.2
    have e1 : -α * euclideanSq z / (4 * r) = -(α * euclideanSq z / (4 * r)) := by ring
    have e2 : -(α / (4 * M)) * euclideanSq z = -(α * euclideanSq z / (4 * M)) := by ring
    rw [e1, e2, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (mul_nonneg hα hz) (by positivity) (by linarith [hr.2])
  have h3 : 0 ≤ C * r ^ (-(d : ℝ) / 2) := mul_nonneg hC (Real.rpow_nonneg hr0.le _)
  calc C * r ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq z / (4 * r))
      ≤ C * r ^ (-(d : ℝ) / 2) * Real.exp (-(α / (4 * M)) * euclideanSq z) :=
        mul_le_mul_of_nonneg_left h2 h3
    _ ≤ C * m ^ (-(d : ℝ) / 2) * Real.exp (-(α / (4 * M)) * euclideanSq z) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC) (Real.exp_pos _).le

/-- **Uniform Gaussian bounds of `P̄` and its derivatives on `[m, M]`**, `0 < m`: one `B` and one
`c > 0` with `|P̄|, |∇P̄|, |∇²P̄|, |∂_rP̄| ≤ B e^{-c|z|²}` at every `r ∈ [m, M]`. -/
theorem exists_heatKernel_unif_bounds {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hΛ : 1 ≤ Λ) (hA : HomogenizedMatrixBounds A Λ) {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) :
    ∃ B c : ℝ, 0 ≤ B ∧ 0 < c ∧ ∀ r ∈ Icc m M, ∀ z : Vec d,
      |homogenizedHeatKernel A r z| ≤ B * Real.exp (-c * euclideanSq z) ∧
      euclideanNorm (gradient (homogenizedHeatKernel A r) z) ≤ B * Real.exp (-c * euclideanSq z) ∧
      hessianNorm (homogenizedHeatKernel A r) z ≤ B * Real.exp (-c * euclideanSq z) ∧
      |deriv (fun τ => homogenizedHeatKernel A τ z) r| ≤ B * Real.exp (-c * euclideanSq z) := by
  have hΛ0 : 0 < Λ := by linarith
  set α : ℝ := (2 * Λ)⁻¹ with hαdef
  have hα : α ∈ Ioo (0 : ℝ) Λ⁻¹ := ⟨by positivity, inv_strictAnti₀ hΛ0 (by linarith)⟩
  obtain ⟨C0, hC0, h0⟩ := exists_homogenizedHeatKernel_le hsymm hA hα
  obtain ⟨C1, hC1, h1⟩ := exists_gradient_homogenizedHeatKernel_le hsymm hA hα
  obtain ⟨C2, hC2, h2⟩ := exists_hessianNorm_homogenizedHeatKernel_le hsymm hA hα
  obtain ⟨C3, hC3, h3⟩ := exists_deriv_time_homogenizedHeatKernel_le hsymm hA hα
  have hM : 0 < M := hm.trans_le hmM
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  set D : ℝ := C0 + C1 / Real.sqrt m + C2 / m + C3 / m with hDdef
  have hD : 0 ≤ D := by positivity
  have hpw : 0 ≤ m ^ (-(d : ℝ) / 2) := Real.rpow_nonneg hm.le _
  refine ⟨D * m ^ (-(d : ℝ) / 2), α / (4 * M), mul_nonneg hD hpw,
    div_pos hα.1 (by positivity), fun r hr z => ?_⟩
  have hr0 : 0 < r := hm.trans_le hr.1
  have hsr : Real.sqrt m ≤ Real.sqrt r := Real.sqrt_le_sqrt hr.1
  have hg := fun C (hC : 0 ≤ C) => gaussian_unif_le (d := d) hC hα.1.le hm hr z
  set E := Real.exp (-(α / (4 * M)) * euclideanSq z) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hfin : ∀ C' : ℝ, 0 ≤ C' → C' ≤ D → C' * m ^ (-(d : ℝ) / 2) * E ≤
      D * m ^ (-(d : ℝ) / 2) * E := fun C' _ hC' =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' hpw) hE0.le
  -- a weighted bound `w f ≤ C(...)` with `w ≥ w₀ > 0` gives `f ≤ (C/w₀)(...)`
  have hdiv : ∀ {f w w₀ C : ℝ}, 0 ≤ f → 0 < w₀ → w₀ ≤ w → 0 ≤ C →
      w * f ≤ C * r ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq z / (4 * r)) →
      f ≤ C / w₀ * m ^ (-(d : ℝ) / 2) * E := by
    intro f w w₀ C hf hw₀ hw hC h
    have h' := h.trans (hg C hC)
    have hwf : w₀ * f ≤ C * m ^ (-(d : ℝ) / 2) * E :=
      (mul_le_mul_of_nonneg_right hw hf).trans h'
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hw₀]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_of_nonneg (homogenizedHeatKernel_nonneg (le_trans zero_le_one
      (by obtain ⟨Q, lam, -, hlam, hdet, -⟩ := exists_inverse_eigenframe hsymm hA
          exact one_le_det_of_frame hlam hdet)) hr0 z)]
    refine ((h0 r hr0 z).trans (hg C0 hC0)).trans (hfin C0 hC0 ?_)
    rw [hDdef]
    have : 0 ≤ C1 / Real.sqrt m + C2 / m + C3 / m := by positivity
    linarith
  · refine (hdiv (Real.sqrt_nonneg _) hsm hsr hC1 (h1 r hr0 z)).trans
      (hfin _ (by positivity) ?_)
    rw [hDdef]
    have : 0 ≤ C0 + C2 / m + C3 / m := by positivity
    linarith
  · refine (hdiv (Real.sqrt_nonneg _) hm hr.1 hC2 (h2 r hr0 z)).trans
      (hfin _ (by positivity) ?_)
    rw [hDdef]
    have : 0 ≤ C0 + C1 / Real.sqrt m + C3 / m := by positivity
    linarith
  · refine (hdiv (abs_nonneg _) hm hr.1 hC3 (h3 r hr0 z)).trans (hfin _ (by positivity) ?_)
    rw [hDdef]
    have : 0 ≤ C0 + C1 / Real.sqrt m + C2 / m := by positivity
    linarith

/-! ## Integrability against Gaussians -/

/-- `|(Aw)_k| ≤ (∑|A_{ij}|) |w|`. -/
theorem abs_mulVec_apply_le_cr (A : Mat d) (w : Vec d) (k : Fin d) :
    |(A *ᵥ w) k| ≤ (∑ i, ∑ j, |A i j|) * euclideanNorm w := by
  have hw : ∀ j, |w j| ≤ euclideanNorm w := fun j =>
    Real.abs_le_sqrt (sq_apply_le_euclideanSq w j)
  calc |(A *ᵥ w) k| = |∑ j, A k j * w j| := rfl
    _ ≤ ∑ j, |A k j * w j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |A k j| * euclideanNorm w := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hw j) (abs_nonneg _)
    _ = (∑ j, |A k j|) * euclideanNorm w := by rw [Finset.sum_mul]
    _ ≤ (∑ i, ∑ j, |A i j|) * euclideanNorm w := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        exact Finset.single_le_sum (f := fun i => ∑ j, |A i j|)
          (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ k)

/-- A function bounded by a Gaussian centred at `x`, times `u`, is integrable when `u` times every
Gaussian centred at `x` is. -/
theorem integrable_mul_of_gauss {u k : Vec d → ℝ} {x : Vec d} (hu : AEStronglyMeasurable u volume)
    (hk : AEStronglyMeasurable k volume)
    (hug : ∀ c : ℝ, 0 < c → Integrable (fun y => u y * Real.exp (-c * euclideanSq (y - x))))
    {B c : ℝ} (hc : 0 < c) (hkb : ∀ y, |k y| ≤ B * Real.exp (-c * euclideanSq (y - x))) :
    Integrable (fun y => u y * k y) := by
  refine ((hug c hc).norm.const_mul B).mono' (hu.mul hk) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |u y| * |k y| ≤ |u y| * (B * Real.exp (-c * euclideanSq (y - x))) :=
        mul_le_mul_of_nonneg_left (hkb y) (abs_nonneg _)
    _ = B * (|u y| * Real.exp (-c * euclideanSq (y - x))) := by ring

/-! ## The identity at one time -/

/-- `∇` commutes with translations. -/
theorem gradient_comp_sub_cr (f : Vec d → ℝ) (x z : Vec d) :
    gradient (fun w => f (w - x)) z = gradient f (z - x) := by
  funext i
  simp only [gradient, coordinateDerivative, fderiv_comp_sub]

/-- `∂_k(A∇f)_k = ∑_j A_{kj} ∂_k∂_jf` for a smooth `f`, bounded by `(∑|A_{ij}|) |∇²f|`. -/
theorem abs_coordinateDerivative_mulVec_gradient_le (A : Mat d) {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : Fin d) (z : Vec d) :
    |coordinateDerivative k (fun z' => (A *ᵥ gradient f z') k) z| ≤
      (∑ i, ∑ j, |A i j|) * hessianNorm f z := by
  have hd : ∀ j, DifferentiableAt ℝ (coordinateDerivative j f) z := fun j =>
    ((contDiff_top_coordinateDerivative hf j).differentiable (by simp)) z
  have e : (fun z' => (A *ᵥ gradient f z') k) =
      fun z' => ∑ j : Fin d, A k j * coordinateDerivative j f z' := by
    funext z'
    rfl
  have e2 : coordinateDerivative k (fun z' => (A *ᵥ gradient f z') k) z =
      ∑ j : Fin d, A k j * coordinateDerivative k (coordinateDerivative j f) z := by
    rw [e]
    show (fderiv ℝ (fun z' => ∑ j : Fin d, A k j * coordinateDerivative j f z') z)
      (unitVector k) = ∑ j : Fin d, A k j * (fderiv ℝ (coordinateDerivative j f) z) (unitVector k)
    rw [fderiv_fun_sum fun j _ => ((hd j).const_mul (A k j))]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fderiv_const_mul (hd j)]
    rfl
  rw [e2]
  calc |∑ j : Fin d, A k j * coordinateDerivative k (coordinateDerivative j f) z|
      ≤ ∑ j : Fin d, |A k j| * hessianNorm f z := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (Lemma919.abs_secondDerivative_le_hessianNorm f k j z)
          (abs_nonneg _)
    _ = (∑ j, |A k j|) * hessianNorm f z := by rw [Finset.sum_mul]
    _ ≤ (∑ i, ∑ j, |A i j|) * hessianNorm f z := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        exact Finset.single_le_sum (f := fun i => ∑ j, |A i j|)
          (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ k)

/-- **`∫ v ∂_rP̄(r, · − x) = −∫ ā∇P̄(r, · − x) · Dv`** at one time `r > 0`, for `v` with weak
gradient `Dv` whose products with Gaussians centred at `x` are integrable (the heat equation
`∂_rP̄ = ∇·ā∇P̄`, `heatT_eq`, and `integral_mulVec_gradient_dot`). -/
theorem integral_mul_heatT_eq {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hA : HomogenizedMatrixBounds A Λ) {v : Vec d → ℝ} {Dv : Vec d → Vec d}
    (hw : HasWeakGradient univ v Dv) (hvm : AEStronglyMeasurable v volume)
    (hDm : AEStronglyMeasurable Dv volume) (x : Vec d)
    (hv : ∀ c : ℝ, 0 < c → Integrable (fun y => v y * Real.exp (-c * euclideanSq (y - x))))
    (hDv : ∀ c : ℝ, 0 < c →
      Integrable (fun y => euclideanNorm (Dv y) * Real.exp (-c * euclideanSq (y - x))))
    {r : ℝ} (hr : 0 < r) :
    ∫ y, v y * Lemma919.heatT A r x y =
      -∫ y, dot (A *ᵥ gradient (homogenizedHeatKernel A r) (y - x)) (Dv y) := by
  obtain ⟨B, c, hB, hc, hb⟩ := exists_heatKernel_unif_bounds hsymm hΛ hA hr le_rfl
  have hb' := fun z => hb r ⟨le_rfl, le_rfl⟩ z
  set Q : Vec d → ℝ := fun w => homogenizedHeatKernel A r (w - x) with hQdef
  have hP : ContDiff ℝ (⊤ : ℕ∞) (homogenizedHeatKernel A r) :=
    (contDiff_homogenizedHeatKernel A r).of_le le_top
  have hQ : ContDiff ℝ (⊤ : ℕ∞) Q := hP.comp (contDiff_id.sub contDiff_const)
  have hgQ : ∀ z, gradient Q z = gradient (homogenizedHeatKernel A r) (z - x) := fun z =>
    gradient_comp_sub_cr _ x z
  set a₀ : ℝ := ∑ i, ∑ j, |A i j| with ha₀
  have ha₀0 : 0 ≤ a₀ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hcontg : ∀ k, Continuous (fun z => (A *ᵥ gradient Q z) k) := fun k =>
    (Lemma919.contDiff_mulVec_gradient A hQ k).continuous
  have hbg : ∀ k z, |(A *ᵥ gradient Q z) k| ≤ a₀ * B * Real.exp (-c * euclideanSq (z - x)) :=
    fun k z => by
      rw [hgQ, mul_assoc]
      exact (abs_mulVec_apply_le_cr A _ k).trans
        (mul_le_mul_of_nonneg_left (hb' (z - x)).2.1 ha₀0)
  -- the divergence term
  have hdivQ : ∀ k z, coordinateDerivative k (fun z' => (A *ᵥ gradient Q z') k) z =
      coordinateDerivative k (fun z' => (A *ᵥ gradient (homogenizedHeatKernel A r) z') k)
        (z - x) := fun k z => by
    have e : (fun z' => (A *ᵥ gradient Q z') k) =
        fun z' => (fun w => (A *ᵥ gradient (homogenizedHeatKernel A r) w) k) (z' - x) := by
      funext z'
      rw [hgQ]
    rw [e]
    have h := fderiv_comp_sub (𝕜 := ℝ)
      (f := fun w => (A *ᵥ gradient (homogenizedHeatKernel A r) w) k) (x := z) x
    simp only [coordinateDerivative]
    rw [h]
  have hbd : ∀ k z, |coordinateDerivative k (fun z' => (A *ᵥ gradient Q z') k) z| ≤
      a₀ * B * Real.exp (-c * euclideanSq (z - x)) := fun k z => by
    rw [hdivQ, mul_assoc]
    exact (abs_coordinateDerivative_mulVec_gradient_le A hP k (z - x)).trans
      (mul_le_mul_of_nonneg_left (hb' (z - x)).2.2.1 ha₀0)
  have hcontd : ∀ k, Continuous (fun z => coordinateDerivative k
      (fun z' => (A *ᵥ gradient Q z') k) z) := fun k =>
    (contDiff_top_coordinateDerivative (Lemma919.contDiff_mulVec_gradient A hQ k) k).continuous
  have hDi : ∀ k, AEStronglyMeasurable (fun z => Dv z k) volume := fun k =>
    (continuous_apply k).comp_aestronglyMeasurable hDm
  have hDvk : ∀ k, ∀ c : ℝ, 0 < c →
      Integrable (fun y => Dv y k * Real.exp (-c * euclideanSq (y - x))) := fun k c hc =>
    (hDv c hc).mono' ((hDi k).mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_euclideanSq.comp (continuous_id.sub continuous_const)))).aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (Real.abs_le_sqrt (sq_apply_le_euclideanSq _ k))
          (Real.exp_pos _).le)
  have h1 : ∀ k, Integrable fun z => (A *ᵥ gradient Q z) k * Dv z k := fun k => by
    have := integrable_mul_of_gauss (hDi k) (hcontg k).aestronglyMeasurable (hDvk k) hc (hbg k)
    exact this.congr (Eventually.of_forall fun z => mul_comm _ _)
  have h2 : ∀ k, Integrable fun z =>
      v z * coordinateDerivative k (fun z' => (A *ᵥ gradient Q z') k) z := fun k =>
    integrable_mul_of_gauss hvm (hcontd k).aestronglyMeasurable hv hc (hbd k)
  have h3 : ∀ k, Integrable fun z => (A *ᵥ gradient Q z) k * v z := fun k => by
    have := integrable_mul_of_gauss hvm (hcontg k).aestronglyMeasurable hv hc (hbg k)
    exact this.congr (Eventually.of_forall fun z => mul_comm _ _)
  have h := Lemma919.integral_mulVec_gradient_dot A hQ hw h1 h2 h3
  have hdiv : ∀ y, Lemma919.divMulVecGrad A Q y = Lemma919.heatT A r x y := fun y => by
    rw [Lemma919.heatT_eq hsymm hA hr x y]
    exact Lemma919.divMulVecGrad_comp_sub A (homogenizedHeatKernel A r) x y
  have e1 : (fun y => dot (A *ᵥ gradient (homogenizedHeatKernel A r) (y - x)) (Dv y)) =
      fun y => dot (A *ᵥ gradient Q y) (Dv y) := by
    funext y
    rw [hgQ]
  have e2 : (fun y => v y * Lemma919.heatT A r x y) =
      fun y => Lemma919.divMulVecGrad A Q y * v y := by
    funext y
    rw [hdiv, mul_comm]
  rw [e1, e2, h, neg_neg]

/-! ## Joint continuity in `(y, r)` -/

/-- `(y, r) ↦ ∂_rP̄(r, y − x)` is continuous on `{r > 0}`. -/
theorem continuousOn_heatT (A : Mat d) (x : Vec d) :
    ContinuousOn (fun p : Vec d × ℝ => Lemma919.heatT A p.2 x p.1) (posTime d) := by
  have hP := continuousOn_homogenizedHeatKernel_joint A x
  have hq : Continuous (fun p : Vec d × ℝ => dot (p.1 - x) (A⁻¹ *ᵥ (p.1 - x))) := by
    unfold dot
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hR : ContinuousOn (fun p : Vec d × ℝ =>
      -(d : ℝ) / (2 * p.2) + dot (p.1 - x) (A⁻¹ *ᵥ (p.1 - x)) / (4 * p.2 ^ 2)) (posTime d) := by
    refine ContinuousOn.add ?_ ?_
    · exact continuousOn_const.div (by fun_prop) fun p hp => by
        have : (0 : ℝ) < p.2 := hp
        positivity
    · exact hq.continuousOn.div (by fun_prop) fun p hp => by
        have : (0 : ℝ) < p.2 := hp
        positivity
  refine (hP.mul hR).congr fun p hp => ?_
  have h0 : (0 : ℝ) < p.2 := hp
  exact (hasDerivAt_homogenizedHeatKernel_time A h0 (p.1 - x)).deriv

/-- `(y, r) ↦ (ā∇P̄(r, y − x))_i` is continuous on `{r > 0}`. -/
theorem continuousOn_mulVec_gradient (A : Mat d) (hsymm : A.transpose = A) (x : Vec d)
    (i : Fin d) :
    ContinuousOn (fun p : Vec d × ℝ =>
      (A *ᵥ gradient (homogenizedHeatKernel A p.2) (p.1 - x)) i) (posTime d) := by
  have hP := continuousOn_homogenizedHeatKernel_joint A x
  have hq : Continuous (fun p : Vec d × ℝ => (A *ᵥ (A⁻¹ *ᵥ (p.1 - x))) i) := by
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hR : ContinuousOn (fun p : Vec d × ℝ =>
      -homogenizedHeatKernel A p.2 (p.1 - x) / (2 * p.2) * (A *ᵥ (A⁻¹ *ᵥ (p.1 - x))) i)
      (posTime d) := by
    refine ContinuousOn.mul ?_ hq.continuousOn
    exact hP.neg.div (by fun_prop) fun p hp => by
      have : (0 : ℝ) < p.2 := hp
      positivity
  refine hR.congr fun p _ => ?_
  simp only
  rw [gradient_homogenizedHeatKernel hsymm, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

/-! ## The identity `∫ v K = −∫ F · Dv` -/

/-- A bounded measurable function on `Ι a b` is interval integrable. -/
theorem intervalIntegrable_of_abs_le_cr {f : ℝ → ℝ} {lo hi M : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ι lo hi)))
    (hb : ∀ t ∈ Ι lo hi, |f t| ≤ M) : IntervalIntegrable f volume lo hi := by
  rw [intervalIntegrable_iff]
  exact (integrableOn_const (C := M)
    (measure_Ioc_lt_top (a := min lo hi) (b := max lo hi)).ne).mono' hf
    ((ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun t ht => by
      rw [Real.norm_eq_abs]; exact hb t ht))

/-- `P̄(s', x − y) − P̄(s, x − y) = ∫_s^{s'} ∂_rP̄(r, y − x) dr` for `s, s' > 0`. -/
theorem kernelDiff_eq_integral_heatT {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hΛ : 1 ≤ Λ) (hA : HomogenizedMatrixBounds A Λ) (x : Vec d) {s s' : ℝ} (hs : 0 < s)
    (hs' : 0 < s') (y : Vec d) :
    kernelDiff A x s s' y = ∫ r in s..s', Lemma919.heatT A r x y := by
  have hm : 0 < min s s' := lt_min hs hs'
  obtain ⟨B, c, hB, hc, hb⟩ := exists_heatKernel_unif_bounds hsymm hΛ hA hm
    (min_le_max (a := s) (b := s'))
  have hpos : ∀ r ∈ uIcc s s', 0 < r := fun r hr => hm.trans_le hr.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun τ => homogenizedHeatKernel A τ
    (y - x))]
  · unfold kernelDiff
    rw [show x - y = -(y - x) by abel, QSH.homogenizedHeatKernel_neg A,
      QSH.homogenizedHeatKernel_neg A]
  · intro r hr
    exact (hasDerivAt_homogenizedHeatKernel_time A (hpos r hr) (y - x)).differentiableAt.hasDerivAt
  · refine intervalIntegrable_of_abs_le_cr (M := B) ?_ fun r hr => ?_
    · exact (measurable_deriv _).aestronglyMeasurable
    · have hr' : r ∈ Icc (min s s') (max s s') := Ioc_subset_Icc_self hr
      refine ((hb r hr' (y - x)).2.2.2).trans ?_
      have : Real.exp (-c * euclideanSq (y - x)) ≤ 1 := Real.exp_le_one_iff.2 (by
        have := zero_le_euclideanSq (y - x)
        nlinarith)
      nlinarith

/-- **The kernel as a divergence**, AKM.txt 21580–21595 (behind the formal (9.3)): for `s, s' > 0`
and every `v` with weak gradient `Dv` on `ℝ^d` whose products with Gaussians centred at `x` are
integrable, `∫ v(y) (P̄(s', x − y) − P̄(s, x − y)) dy = −∫ F(y) · Dv(y) dy` with
`F(y) = ∫_s^{s'} ā∇P̄(r, y − x) dr` (`kernelFlux`).

Filled gap (route b23r-chk2 (c), `K = ∇·F`): the heat equation of `P̄` in the time variable and
`integral_mul_heatT_eq` at each time, Fubini in `(y, r)`. -/
theorem integral_mul_kernelDiff_eq {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hA : HomogenizedMatrixBounds A Λ) {v : Vec d → ℝ} {Dv : Vec d → Vec d}
    (hw : HasWeakGradient univ v Dv) (hvm : AEStronglyMeasurable v volume)
    (hDm : AEStronglyMeasurable Dv volume) (x : Vec d)
    (hv : ∀ c : ℝ, 0 < c → Integrable (fun y => v y * Real.exp (-c * euclideanSq (y - x))))
    (hDv : ∀ c : ℝ, 0 < c →
      Integrable (fun y => euclideanNorm (Dv y) * Real.exp (-c * euclideanSq (y - x))))
    {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') :
    ∫ y, v y * kernelDiff A x s s' y = -∫ y, dot (kernelFlux A x s s' y) (Dv y) := by
  -- reduction to `s ≤ s'`
  wlog hss : s ≤ s' generalizing s s'
  · have h := this hs' hs (le_of_not_ge hss)
    have e1 : ∀ y, kernelDiff A x s s' y = -kernelDiff A x s' s y := fun y => by
      unfold kernelDiff; ring
    have e2 : ∀ y, kernelFlux A x s s' y = -kernelFlux A x s' s y := fun y => by
      funext i
      simp only [kernelFlux, Pi.neg_apply]
      exact intervalIntegral.integral_symm _ _
    have e3 : ∀ y, dot (-kernelFlux A x s' s y) (Dv y) = -dot (kernelFlux A x s' s y) (Dv y) :=
      fun y => by simp only [dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    simp_rw [e1, e2, e3, mul_neg, integral_neg, h]
  obtain ⟨B, c, hB, hc, hb⟩ := exists_heatKernel_unif_bounds hsymm hΛ hA hs hss
  set a₀ : ℝ := ∑ i, ∑ j, |A i j| with ha₀
  have ha₀0 : 0 ≤ a₀ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  set ν : Measure ℝ := volume.restrict (Ioc s s') with hν
  have hνf : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hS : MeasurableSet (univ ×ˢ Ioc s s' : Set (Vec d × ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ioc
  have hSpos : univ ×ˢ Ioc s s' ⊆ posTime d := fun p hp => hs.trans hp.2.1
  have hprod : (volume : Measure (Vec d)).prod ν =
      ((volume : Measure (Vec d)).prod volume).restrict (univ ×ˢ Ioc s s') := by
    rw [hν, ← Measure.prod_restrict, Measure.restrict_univ]
  have hmeas : ∀ {f : Vec d × ℝ → ℝ}, ContinuousOn f (posTime d) →
      AEStronglyMeasurable f ((volume : Measure (Vec d)).prod ν) := fun hf => by
    rw [hprod]
    exact (hf.mono hSpos).aestronglyMeasurable hS
  have hgauss : Continuous (fun y : Vec d => Real.exp (-c * euclideanSq (y - x))) :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_euclideanSq.comp (continuous_id.sub continuous_const)))
  have hone : Integrable (fun _ : ℝ => (1 : ℝ)) ν := integrable_const 1
  have hIcc : ∀ r ∈ Ioc s s', r ∈ Icc s s' := fun r hr => Ioc_subset_Icc_self hr
  -- step A: the kernel as an integral in time, and Fubini
  have hA1 : Integrable (Function.uncurry fun (y : Vec d) (r : ℝ) =>
      v y * Lemma919.heatT A r x y) ((volume : Measure (Vec d)).prod ν) := by
    refine (((hv c hc).norm.const_mul B).mul_prod hone).mono'
      (hvm.comp_fst.mul (hmeas (continuousOn_heatT A x))) ?_
    rw [hprod]
    refine (ae_restrict_iff' hS).2 (Eventually.of_forall fun p hp => ?_)
    obtain ⟨y, r⟩ := p
    simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, mul_one,
      abs_of_pos (Real.exp_pos _)]
    have h := (hb r (hIcc r hp.2) (y - x)).2.2.2
    calc |v y| * |Lemma919.heatT A r x y|
        ≤ |v y| * (B * Real.exp (-c * euclideanSq (y - x))) :=
          mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = B * (|v y| * Real.exp (-c * euclideanSq (y - x))) := by ring
  have hstepA : ∫ y, v y * kernelDiff A x s s' y =
      ∫ r in Ioc s s', ∫ y, v y * Lemma919.heatT A r x y := by
    have e : ∀ y, v y * kernelDiff A x s s' y = ∫ r in Ioc s s', v y * Lemma919.heatT A r x y :=
      fun y => by
        rw [kernelDiff_eq_integral_heatT hsymm hΛ hA x hs hs' y,
          intervalIntegral.integral_of_le hss, integral_const_mul]
    simp_rw [e]
    exact integral_integral_swap hA1
  -- step B: the identity at each time
  have hstepB : ∫ r in Ioc s s', ∫ y, v y * Lemma919.heatT A r x y =
      ∫ r in Ioc s s', -∫ y, dot (A *ᵥ gradient (homogenizedHeatKernel A r) (y - x)) (Dv y) :=
    setIntegral_congr_fun measurableSet_Ioc fun r hr =>
      integral_mul_heatT_eq hsymm hΛ hA hw hvm hDm x hv hDv (hs.trans hr.1)
  -- step C: Fubini for each component of the flux
  have hDi : ∀ i, AEStronglyMeasurable (fun y => Dv y i) volume := fun i =>
    (continuous_apply i).comp_aestronglyMeasurable hDm
  have hC1 : ∀ i, Integrable (Function.uncurry fun (y : Vec d) (r : ℝ) =>
      (A *ᵥ gradient (homogenizedHeatKernel A r) (y - x)) i * Dv y i)
      ((volume : Measure (Vec d)).prod ν) := fun i => by
    refine (((hDv c hc).const_mul (a₀ * B)).mul_prod hone).mono'
      ((hmeas (continuousOn_mulVec_gradient A hsymm x i)).mul (hDi i).comp_fst) ?_
    rw [hprod]
    refine (ae_restrict_iff' hS).2 (Eventually.of_forall fun p hp => ?_)
    obtain ⟨y, r⟩ := p
    simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, mul_one]
    have h := (abs_mulVec_apply_le_cr A (gradient (homogenizedHeatKernel A r) (y - x)) i).trans
      (mul_le_mul_of_nonneg_left (hb r (hIcc r hp.2) (y - x)).2.1 ha₀0)
    have hDb : |Dv y i| ≤ euclideanNorm (Dv y) := Real.abs_le_sqrt (sq_apply_le_euclideanSq _ i)
    calc |(A *ᵥ gradient (homogenizedHeatKernel A r) (y - x)) i| * |Dv y i|
        ≤ (a₀ * (B * Real.exp (-c * euclideanSq (y - x)))) * euclideanNorm (Dv y) :=
          mul_le_mul h hDb (abs_nonneg _) (by positivity)
      _ = a₀ * B * (euclideanNorm (Dv y) * Real.exp (-c * euclideanSq (y - x))) := by ring
  have hC2 : ∀ i, ∫ r in Ioc s s', ∫ y,
      (A *ᵥ gradient (homogenizedHeatKernel A r) (y - x)) i * Dv y i =
        ∫ y, kernelFlux A x s s' y i * Dv y i := fun i => by
    rw [← integral_integral_swap (hC1 i)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [kernelFlux]
    rw [integral_mul_const, intervalIntegral.integral_of_le hss]
  have hC3 : ∀ i, Integrable (fun r => ∫ y,
      (A *ᵥ gradient (homogenizedHeatKernel A r) (y - x)) i * Dv y i) ν := fun i =>
    (hC1 i).integral_prod_right
  have hC4 : ∀ i, ∀ᵐ r ∂ν, Integrable (fun y =>
      (A *ᵥ gradient (homogenizedHeatKernel A r) (y - x)) i * Dv y i) := fun i =>
    (hC1 i).prod_left_ae
  have hC5 : ∀ i, Integrable (fun y => kernelFlux A x s s' y i * Dv y i) := fun i => by
    have h := (hC1 i).integral_prod_left
    refine h.congr (Eventually.of_forall fun y => ?_)
    simp only [kernelFlux, Function.uncurry_apply_pair]
    rw [integral_mul_const, intervalIntegral.integral_of_le hss]
  rw [hstepA, hstepB, integral_neg]
  congr 1
  have e1 : ∀ᵐ r ∂ν, ∫ y, dot (A *ᵥ gradient (homogenizedHeatKernel A r) (y - x)) (Dv y) =
      ∑ i, ∫ y, (A *ᵥ gradient (homogenizedHeatKernel A r) (y - x)) i * Dv y i := by
    filter_upwards [ae_all_iff.2 hC4] with r hr
    rw [← integral_finsetSum _ fun i _ => hr i]
    rfl
  rw [integral_congr_ae e1, integral_finsetSum _ fun i _ => hC3 i]
  rw [Finset.sum_congr rfl fun i _ => hC2 i]
  rw [← integral_finsetSum _ fun i _ => hC5 i]
  rfl

/-- **Gaussian bound of the flux**: for `s, s' > 0`, `|F(y)| ≤ B e^{-c|y − x|²}` with `c > 0`. -/
theorem exists_kernelFlux_gaussBound {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hA : HomogenizedMatrixBounds A Λ) (x : Vec d) {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') :
    ∃ B c : ℝ, 0 ≤ B ∧ 0 < c ∧ ∀ y,
      euclideanNorm (kernelFlux A x s s' y) ≤ B * Real.exp (-c * euclideanSq (y - x)) := by
  have hm : 0 < min s s' := lt_min hs hs'
  obtain ⟨B, c, hB, hc, hb⟩ := exists_heatKernel_unif_bounds hsymm hΛ hA hm
    (min_le_max (a := s) (b := s'))
  set a₀ : ℝ := ∑ i, ∑ j, |A i j| with ha₀
  have ha₀0 : 0 ≤ a₀ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨Real.sqrt d * (a₀ * B * |s' - s|), c, by positivity, hc, fun y => ?_⟩
  set E := Real.exp (-c * euclideanSq (y - x)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hcomp : ∀ i, |kernelFlux A x s s' y i| ≤ a₀ * B * E * |s' - s| := fun i => by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := s')
      (f := fun r => (A *ᵥ gradient (homogenizedHeatKernel A r) (y - x)) i)
      (C := a₀ * B * E) fun r hr => by
        rw [Real.norm_eq_abs, mul_assoc]
        exact (abs_mulVec_apply_le_cr A _ i).trans (mul_le_mul_of_nonneg_left
          (hb r (Ioc_subset_Icc_self hr) (y - x)).2.1 ha₀0)
    rw [Real.norm_eq_abs] at h
    exact h
  have hM : 0 ≤ a₀ * B * E * |s' - s| := by positivity
  have hsq : euclideanSq (kernelFlux A x s s' y) ≤ (d : ℝ) * (a₀ * B * E * |s' - s|) ^ 2 := by
    unfold euclideanSq dot
    calc ∑ i, kernelFlux A x s s' y i * kernelFlux A x s s' y i
        ≤ ∑ _i : Fin d, (a₀ * B * E * |s' - s|) ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [← sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcomp i) 2
      _ = (d : ℝ) * (a₀ * B * E * |s' - s|) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc euclideanNorm (kernelFlux A x s s' y)
      ≤ Real.sqrt ((d : ℝ) * (a₀ * B * E * |s' - s|) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt d * (a₀ * B * E * |s' - s|) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hM]
    _ = Real.sqrt d * (a₀ * B * |s' - s|) * E := by ring

end CorrectorRepresentation

end QSH
