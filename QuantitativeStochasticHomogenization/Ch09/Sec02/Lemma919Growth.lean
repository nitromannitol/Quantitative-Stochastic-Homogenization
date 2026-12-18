import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Kernel
import QuantitativeStochasticHomogenization.Ch09.HomogenizedKernel

/-!
# Lemma 9.19, setup (fourth part): polynomial growth of the derivatives of `P̄`

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, pp. 381–382: the class `IsTwoScaleCoefficients`
of `duhamelTwoScale_statement` asks for `|F| + |∇F| + |∂ₜF| ≤ M(1 + |z|)^N` on `[t₀, t₁] × ℝ^d` for the coefficients of `K`
(9.59), which contain derivatives of `P̄` of order up to three in space and one in time.

Contents:
* `IsPolyCoeff`: polynomials in `x` whose coefficients are `C^∞` functions of `t > 0`; smooth
  (`contDiff_slice`, `contDiffOn`), closed under `∂_{x_i}` (`sliceD`) and, at positive times,
  under `∂ₜ` (`sliceT`), with polynomial growth on `[t₀, t₁] × ℝ^d` (`growth`);
* `gradCoeff`, `timeCoeff`: `∂_{x_i}P̄ = P̄ · gradCoeff`, `∂ₜP̄ = P̄ · timeCoeff`;
* `GaussClass A F`: `F = g P̄` at positive times with `g` as above; it contains `P̄`, is closed under
  `∂_{x_i}` and `∂ₜ` (`GaussClass.sliceD`, `GaussClass.sliceT`), and has polynomial growth on
  `[t₀, t₁] × ℝ^d` (`GaussClass.growth`);
* `PolyBound` (`S ≤ M(1 + |z|)^N` on `[t₀, t₁] × ℝ^d`), `polyBound_combFun` (combinations with bounded
  coefficients) and `kernelCoeffB_growth`: the growth field of the class for `B_k`,
  `|B_k| + |∇B_k| + |B′_k| ≤ M(1 + |z|)^N`, from (9.63) and the bounds of `ā`.
-/

open MeasureTheory Set Filter
open scoped Topology Matrix

noncomputable section

namespace QSH

namespace Lemma919

variable {d : ℕ}

/-! ## Polynomials in `x` with coefficients smooth in `t > 0` -/

/-- **Polynomials in `x` whose coefficients are `C^∞` functions of `t > 0`.** -/
inductive IsPolyCoeff : (ℝ × Vec d → ℝ) → Prop
  | time (a : ℝ → ℝ) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a (Ioi 0)) : IsPolyCoeff fun p => a p.1
  | coord (i : Fin d) : IsPolyCoeff fun p => p.2 i
  | add {f g : ℝ × Vec d → ℝ} : IsPolyCoeff f → IsPolyCoeff g → IsPolyCoeff fun p => f p + g p
  | mul {f g : ℝ × Vec d → ℝ} : IsPolyCoeff f → IsPolyCoeff g → IsPolyCoeff fun p => f p * g p

namespace IsPolyCoeff

theorem const (c : ℝ) : IsPolyCoeff (d := d) fun _ => c :=
  time (fun _ => c) contDiffOn_const

theorem sum {f : Fin d → ℝ × Vec d → ℝ} (h : ∀ j, IsPolyCoeff (f j)) :
    IsPolyCoeff fun p => ∑ j, f j p := by
  have hs : ∀ s : Finset (Fin d), IsPolyCoeff fun p => ∑ j ∈ s, f j p := by
    intro s
    refine Finset.induction_on s ?_ fun j s hj ih => ?_
    · simpa using const (d := d) 0
    · simp_rw [Finset.sum_insert hj]
      exact (h j).add ih
  exact hs Finset.univ

/-- Smooth in `x` at every time. -/
theorem contDiff_slice {g : ℝ × Vec d → ℝ} (hg : IsPolyCoeff g) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun w => g (t, w)) := by
  induction hg with
  | time a ha => exact (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : Vec d => a t)
  | coord i => exact (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun w : Vec d => w i)
  | add _ _ ihf ihg => exact ihf.add ihg
  | mul _ _ ihf ihg => exact ihf.mul ihg

/-- Smooth in `(t, x)` at positive times. -/
theorem contDiffOn {g : ℝ × Vec d → ℝ} (hg : IsPolyCoeff g) :
    ContDiffOn ℝ (⊤ : ℕ∞) g (Ioi (0 : ℝ) ×ˢ univ) := by
  induction hg with
  | time a ha => exact ha.comp contDiff_fst.contDiffOn fun p hp => hp.1
  | coord i => exact (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × Vec d => p.2 i).contDiffOn
  | add _ _ ihf ihg => exact ihf.add ihg
  | mul _ _ ihf ihg => exact ihf.mul ihg

/-- **Closed under spatial derivatives.** -/
theorem sliceD {g : ℝ × Vec d → ℝ} (hg : IsPolyCoeff g) (i : Fin d) :
    IsPolyCoeff (Lemma919.sliceD i g) := by
  induction hg with
  | time a ha =>
    have e : Lemma919.sliceD i (fun p : ℝ × Vec d => a p.1) = fun _ => (0 : ℝ) := by
      funext p
      simp [Lemma919.sliceD, coordinateDerivative]
    rw [e]
    exact const 0
  | coord j =>
    have e : Lemma919.sliceD i (fun p : ℝ × Vec d => p.2 j) = fun _ => unitVector i j := by
      funext p
      simp only [Lemma919.sliceD, coordinateDerivative]
      rw [(hasFDerivAt_apply j p.2).fderiv]
      rfl
    rw [e]
    exact const _
  | @add f g hf hg ihf ihg =>
    have e : Lemma919.sliceD i (fun p => f p + g p) =
        fun p => Lemma919.sliceD i f p + Lemma919.sliceD i g p := by
      funext p
      simp only [Lemma919.sliceD, coordinateDerivative]
      rw [show (fun x' => f (p.1, x') + g (p.1, x')) =
          (fun w => f (p.1, w)) + (fun w => g (p.1, w)) from rfl, fderiv_add ((hf.contDiff_slice p.1).differentiable (by simp) _)
        ((hg.contDiff_slice p.1).differentiable (by simp) _)]
      rfl
    rw [e]
    exact ihf.add ihg
  | @mul f g hf hg ihf ihg =>
    have e : Lemma919.sliceD i (fun p => f p * g p) =
        fun p => Lemma919.sliceD i f p * g p + f p * Lemma919.sliceD i g p := by
      funext p
      simp only [Lemma919.sliceD, coordinateDerivative]
      rw [show (fun x' => f (p.1, x') * g (p.1, x')) =
          (fun w => f (p.1, w)) * (fun w => g (p.1, w)) from rfl, fderiv_mul ((hf.contDiff_slice p.1).differentiable (by simp) _)
        ((hg.contDiff_slice p.1).differentiable (by simp) _)]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Prod.mk.eta]
      ring
    rw [e]
    exact (ihf.mul hg).add (hf.mul ihg)

theorem hasDerivAt_time {g : ℝ × Vec d → ℝ} (hg : IsPolyCoeff g) {p : ℝ × Vec d}
    (hp : 0 < p.1) : HasDerivAt (fun τ => g (τ, p.2)) (sliceT g p) p.1 := by
  have hmem : p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (Vec d)) := ⟨hp, mem_univ _⟩
  exact (deriv_slice ((hg.contDiffOn.differentiableOn (by simp) p hmem).differentiableAt
    (isOpen_posTime.mem_nhds hmem))).differentiableAt.hasDerivAt

/-- **Closed under the time derivative** (at positive times). -/
theorem sliceT {g : ℝ × Vec d → ℝ} (hg : IsPolyCoeff g) :
    ∃ h, IsPolyCoeff h ∧ EqOn (Lemma919.sliceT g) h (Ioi (0 : ℝ) ×ˢ univ) := by
  induction hg with
  | time a ha =>
    exact ⟨fun p => deriv a p.1, time _ (ha.deriv_of_isOpen isOpen_Ioi (by simp)),
      fun p _ => rfl⟩
  | coord j =>
    exact ⟨fun _ => 0, const 0, fun p _ => by simp [Lemma919.sliceT]⟩
  | @add f g hf hg ihf ihg =>
    obtain ⟨f', hf', ef⟩ := ihf
    obtain ⟨g', hg', eg⟩ := ihg
    refine ⟨fun p => f' p + g' p, hf'.add hg', fun p hp => ?_⟩
    show deriv (fun τ => f (τ, p.2) + g (τ, p.2)) p.1 = _
    rw [show (fun τ => f (τ, p.2) + g (τ, p.2)) =
        (fun τ => f (τ, p.2)) + (fun τ => g (τ, p.2)) from rfl,
      ((hf.hasDerivAt_time hp.1).add (hg.hasDerivAt_time hp.1)).deriv, ef hp, eg hp]
  | @mul f g hf hg ihf ihg =>
    obtain ⟨f', hf', ef⟩ := ihf
    obtain ⟨g', hg', eg⟩ := ihg
    refine ⟨fun p => f' p * g p + f p * g' p, (hf'.mul hg).add (hf.mul hg'), fun p hp => ?_⟩
    show deriv (fun τ => f (τ, p.2) * g (τ, p.2)) p.1 = _
    rw [show (fun τ => f (τ, p.2) * g (τ, p.2)) =
        (fun τ => f (τ, p.2)) * (fun τ => g (τ, p.2)) from rfl,
      ((hf.hasDerivAt_time hp.1).mul (hg.hasDerivAt_time hp.1)).deriv, ef hp, eg hp]

/-- **Polynomial growth** on `[t₀, t₁] × ℝ^d`, `t₀ > 0`. -/
theorem growth {g : ℝ × Vec d → ℝ} (hg : IsPolyCoeff g) {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) :
    ∃ M : ℝ, ∃ N : ℕ, ∀ t ∈ Icc t₀ t₁, ∀ w,
      |g (t, w)| ≤ M * (1 + euclideanNorm w) ^ N := by
  induction hg with
  | time a ha =>
    have hsub : Icc t₀ t₁ ⊆ Ioi 0 := fun _ ht => lt_of_lt_of_le ht₀ ht.1
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (ha.continuousOn.mono hsub)
    exact ⟨M, 0, fun t ht w => by simpa using hM t ht⟩
  | coord i =>
    exact ⟨1, 1, fun t _ w => by
      simp only [pow_one, one_mul]
      linarith [abs_apply_le_euclideanNorm w i]⟩
  | @add f g _ _ ihf ihg =>
    obtain ⟨M₁, N₁, h₁⟩ := ihf
    obtain ⟨M₂, N₂, h₂⟩ := ihg
    refine ⟨|M₁| + |M₂|, N₁ + N₂, fun t ht w => ?_⟩
    have hw : 1 ≤ 1 + euclideanNorm w := by linarith [euclidNorm_nonneg w]
    have e1 := mul_pow_le_abs_mul_pow_add (M := M₁) hw N₁ N₂
    have e2 := mul_pow_le_abs_mul_pow_add (M := M₂) hw N₂ N₁
    rw [add_comm N₂ N₁] at e2
    have := abs_add_le (f (t, w)) (g (t, w))
    nlinarith [h₁ t ht w, h₂ t ht w]
  | @mul f g _ _ ihf ihg =>
    obtain ⟨M₁, N₁, h₁⟩ := ihf
    obtain ⟨M₂, N₂, h₂⟩ := ihg
    refine ⟨M₁ * M₂, N₁ + N₂, fun t ht w => ?_⟩
    rw [abs_mul, pow_add]
    calc |f (t, w)| * |g (t, w)|
        ≤ (M₁ * (1 + euclideanNorm w) ^ N₁) * (M₂ * (1 + euclideanNorm w) ^ N₂) :=
          mul_le_mul (h₁ t ht w) (h₂ t ht w) (abs_nonneg _) ((abs_nonneg _).trans (h₁ t ht w))
      _ = M₁ * M₂ * ((1 + euclideanNorm w) ^ N₁ * (1 + euclideanNorm w) ^ N₂) := by ring

end IsPolyCoeff

/-! ## `P̄` times a polynomial: closed under derivatives, polynomial growth -/

/-- `∂_{x_i}P̄ = P̄ · gradCoeff`: `gradCoeff A i (t, x) = -(A⁻¹x)_i / (2t)`. -/
def gradCoeff (A : Mat d) (i : Fin d) (p : ℝ × Vec d) : ℝ := -(A⁻¹ *ᵥ p.2) i / (2 * p.1)

/-- `∂ₜP̄ = P̄ · timeCoeff`: `timeCoeff A (t, x) = -d/(2t) + x·A⁻¹x/(4t²)`. -/
def timeCoeff (A : Mat d) (p : ℝ × Vec d) : ℝ :=
  -(d : ℝ) / (2 * p.1) + dot p.2 (A⁻¹ *ᵥ p.2) / (4 * p.1 ^ 2)

theorem contDiffOn_const_div (c k : ℝ) (hk : 0 < k) (n : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ => c / (k * t ^ n)) (Ioi 0) :=
  contDiffOn_const.div (contDiffOn_const.mul (contDiffOn_id.pow n)) fun _ ht =>
    (mul_pos hk (pow_pos (mem_Ioi.1 ht) n)).ne'

theorem isPolyCoeff_gradCoeff (A : Mat d) (i : Fin d) : IsPolyCoeff (gradCoeff A i) := by
  have e : gradCoeff A i = fun p => ∑ j, (fun t : ℝ => -(A⁻¹ i j) / (2 * t ^ 1)) p.1 * p.2 j := by
    funext p
    simp only [gradCoeff, Matrix.mulVec, dotProduct, pow_one]
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  exact IsPolyCoeff.sum fun j =>
    (IsPolyCoeff.time _ (contDiffOn_const_div _ 2 two_pos 1)).mul (IsPolyCoeff.coord j)

theorem isPolyCoeff_timeCoeff (A : Mat d) : IsPolyCoeff (timeCoeff A) := by
  have e : timeCoeff A = fun p => (fun t : ℝ => -(d : ℝ) / (2 * t ^ 1)) p.1 +
      ∑ i, ∑ j, (fun t : ℝ => A⁻¹ i j / (4 * t ^ 2)) p.1 * p.2 i * p.2 j := by
    funext p
    simp only [timeCoeff, dot, Matrix.mulVec, dotProduct, pow_one]
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  exact (IsPolyCoeff.time _ (contDiffOn_const_div _ 2 two_pos 1)).add
    (IsPolyCoeff.sum fun i => IsPolyCoeff.sum fun j =>
      ((IsPolyCoeff.time _ (contDiffOn_const_div _ 4 four_pos 2)).mul
        (IsPolyCoeff.coord i)).mul (IsPolyCoeff.coord j))

theorem sliceD_kernelST {A : Mat d} (hsymm : A.transpose = A) (i : Fin d) (p : ℝ × Vec d) :
    sliceD i (kernelST A) p = kernelST A p * gradCoeff A i p := by
  have h := congrFun (gradient_homogenizedHeatKernel hsymm p.1 p.2) i
  change gradient (homogenizedHeatKernel A p.1) p.2 i = _
  rw [h]
  change -(homogenizedHeatKernel A p.1 p.2) / (2 * p.1) * (A⁻¹ *ᵥ p.2) i = _
  simp only [kernelST, gradCoeff]
  ring

theorem sliceD_mul_kernelST {A : Mat d} (hsymm : A.transpose = A) {g : ℝ × Vec d → ℝ}
    (hg : IsPolyCoeff g) (i : Fin d) (p : ℝ × Vec d) :
    sliceD i (fun q => g q * kernelST A q) p =
      (sliceD i g p + g p * gradCoeff A i p) * kernelST A p := by
  have hd1 : DifferentiableAt ℝ (fun x' => g (p.1, x')) p.2 :=
    (hg.contDiff_slice p.1).differentiable (by simp) _
  have hd2 : DifferentiableAt ℝ (fun x' => kernelST A (p.1, x')) p.2 :=
    (contDiff_homogenizedHeatKernel A p.1).differentiable (by simp) _
  have hK := sliceD_kernelST hsymm i p
  simp only [sliceD, coordinateDerivative] at hK ⊢
  rw [show (fun x' => g (p.1, x') * kernelST A (p.1, x')) =
      (fun x' => g (p.1, x')) * (fun x' => kernelST A (p.1, x')) from rfl, fderiv_mul hd1 hd2]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Prod.mk.eta]
  rw [hK]
  ring

theorem sliceT_mul_kernelST (A : Mat d) {g : ℝ × Vec d → ℝ} (hg : IsPolyCoeff g)
    {p : ℝ × Vec d} (hp : 0 < p.1) :
    sliceT (fun q => g q * kernelST A q) p = (sliceT g p + g p * timeCoeff A p) * kernelST A p := by
  have hK : HasDerivAt (fun τ => kernelST A (τ, p.2)) (kernelST A p * timeCoeff A p) p.1 :=
    hasDerivAt_homogenizedHeatKernel_time A hp p.2
  have h := (hg.hasDerivAt_time hp).mul hK
  show deriv (fun τ => g (τ, p.2) * kernelST A (τ, p.2)) p.1 = _
  rw [show (fun τ => g (τ, p.2) * kernelST A (τ, p.2)) =
      (fun τ => g (τ, p.2)) * (fun τ => kernelST A (τ, p.2)) from rfl, h.deriv]
  simp only [Prod.mk.eta]
  ring

/-- **The Gaussian class**: `F = g P̄` at positive times, `g` a polynomial in `x` with smooth
coefficients in `t`. -/
def GaussClass (A : Mat d) (F : ℝ × Vec d → ℝ) : Prop :=
  ∃ g, IsPolyCoeff g ∧ EqOn F (fun q => g q * kernelST A q) (Ioi (0 : ℝ) ×ˢ univ)

theorem gaussClass_kernelST (A : Mat d) : GaussClass A (kernelST A) :=
  ⟨fun _ => 1, IsPolyCoeff.const 1, fun _ _ => (one_mul _).symm⟩

theorem GaussClass.sliceD {A : Mat d} (hsymm : A.transpose = A) {F : ℝ × Vec d → ℝ}
    (hF : GaussClass A F) (i : Fin d) : GaussClass A (Lemma919.sliceD i F) := by
  obtain ⟨g, hg, hFg⟩ := hF
  refine ⟨fun q => Lemma919.sliceD i g q + g q * gradCoeff A i q,
    (hg.sliceD i).add (hg.mul (isPolyCoeff_gradCoeff A i)), fun p hp => ?_⟩
  have e : (fun x' => F (p.1, x')) = fun x' => g (p.1, x') * kernelST A (p.1, x') :=
    funext fun x' => hFg ⟨hp.1, mem_univ x'⟩
  show coordinateDerivative i (fun x' => F (p.1, x')) p.2 = _
  rw [e]
  exact sliceD_mul_kernelST hsymm hg i p

theorem GaussClass.sliceT {A : Mat d} {F : ℝ × Vec d → ℝ} (hF : GaussClass A F) :
    GaussClass A (Lemma919.sliceT F) := by
  obtain ⟨g, hg, hFg⟩ := hF
  obtain ⟨h, hh, egh⟩ := hg.sliceT
  refine ⟨fun q => h q + g q * timeCoeff A q, hh.add (hg.mul (isPolyCoeff_timeCoeff A)),
    fun p hp => ?_⟩
  have e : (fun τ => F (τ, p.2)) =ᶠ[𝓝 p.1] fun τ => g (τ, p.2) * kernelST A (τ, p.2) := by
    filter_upwards [Ioi_mem_nhds hp.1] with τ hτ
    exact hFg ⟨hτ, mem_univ _⟩
  show deriv (fun τ => F (τ, p.2)) p.1 = _
  rw [e.deriv_eq]
  have h2 := sliceT_mul_kernelST A hg hp.1
  rw [egh hp] at h2
  exact h2

/-- **Polynomial growth of the Gaussian class** on `[t₀, t₁] × ℝ^d`, `t₀ > 0`. -/
theorem GaussClass.growth {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) {F : ℝ × Vec d → ℝ} (hF : GaussClass A F)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) :
    ∃ M : ℝ, ∃ N : ℕ, ∀ t ∈ Icc t₀ t₁, ∀ w,
      |F (t, w)| ≤ M * (1 + euclideanNorm w) ^ N := by
  obtain ⟨g, hg, hFg⟩ := hF
  obtain ⟨M, N, hM⟩ := hg.growth (t₁ := t₁) ht₀
  have hΛ' : 0 < Λ⁻¹ := inv_pos.2 hΛ
  obtain ⟨C, hC, hb⟩ := exists_homogenizedHeatKernel_le hsymm hA (α := Λ⁻¹ / 2)
    ⟨by positivity, by linarith⟩
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  have hdet0 : 0 ≤ A.det := by linarith [one_le_det_of_frame hlam hdet]
  refine ⟨M * (C * t₀ ^ (-(d : ℝ) / 2)), N, fun t ht w => ?_⟩
  have htpos : 0 < t := lt_of_lt_of_le ht₀ ht.1
  have hP0 := homogenizedHeatKernel_nonneg hdet0 htpos w
  have hP : homogenizedHeatKernel A t w ≤ C * t₀ ^ (-(d : ℝ) / 2) := by
    refine (hb t htpos w).trans ?_
    have hw := euclideanSq_nonneg_hk w
    have he : Real.exp (-(Λ⁻¹ / 2) * euclideanSq w / (4 * t)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      nlinarith
    have hr : t ^ (-(d : ℝ) / 2) ≤ t₀ ^ (-(d : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos ht₀ ht.1 (by have := Nat.cast_nonneg (α := ℝ) d; linarith)
    calc C * t ^ (-(d : ℝ) / 2) * Real.exp (-(Λ⁻¹ / 2) * euclideanSq w / (4 * t))
        ≤ C * t ^ (-(d : ℝ) / 2) * 1 := mul_le_mul_of_nonneg_left he (by positivity)
      _ ≤ C * t₀ ^ (-(d : ℝ) / 2) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left hr hC
  rw [hFg (show ((t, w) : ℝ × Vec d) ∈ Ioi (0 : ℝ) ×ˢ univ from ⟨htpos, mem_univ _⟩)]
  show |g (t, w) * homogenizedHeatKernel A t w| ≤ _
  rw [abs_mul, abs_of_nonneg hP0]
  calc |g (t, w)| * homogenizedHeatKernel A t w
      ≤ (M * (1 + euclideanNorm w) ^ N) * (C * t₀ ^ (-(d : ℝ) / 2)) :=
        mul_le_mul (hM t ht w) hP hP0 ((abs_nonneg _).trans (hM t ht w))
    _ = _ := by ring

/-! ## Polynomial bounds, growth of combinations and of `B_k` -/

/-- `S ≤ M(1 + |z|)^N` on `[t₀, t₁] × ℝ^d`. -/
def PolyBound (t₀ t₁ : ℝ) (S : ℝ → Vec d → ℝ) : Prop :=
  ∃ M : ℝ, ∃ N : ℕ, ∀ t ∈ Icc t₀ t₁, ∀ z, S t z ≤ M * (1 + euclideanNorm z) ^ N

namespace PolyBound

variable {t₀ t₁ : ℝ}

theorem mono {S S' : ℝ → Vec d → ℝ} (h : PolyBound t₀ t₁ S)
    (hle : ∀ t ∈ Icc t₀ t₁, ∀ z, S' t z ≤ S t z) : PolyBound t₀ t₁ S' := by
  obtain ⟨M, N, hM⟩ := h
  exact ⟨M, N, fun t ht z => (hle t ht z).trans (hM t ht z)⟩

theorem add {S₁ S₂ : ℝ → Vec d → ℝ} (h₁ : PolyBound t₀ t₁ S₁) (h₂ : PolyBound t₀ t₁ S₂) :
    PolyBound t₀ t₁ fun t z => S₁ t z + S₂ t z := by
  obtain ⟨M₁, N₁, h₁⟩ := h₁
  obtain ⟨M₂, N₂, h₂⟩ := h₂
  refine ⟨|M₁| + |M₂|, N₁ + N₂, fun t ht z => ?_⟩
  have hw : 1 ≤ 1 + euclideanNorm z := by linarith [euclidNorm_nonneg z]
  have e1 := mul_pow_le_abs_mul_pow_add (M := M₁) hw N₁ N₂
  have e2 := mul_pow_le_abs_mul_pow_add (M := M₂) hw N₂ N₁
  rw [add_comm N₂ N₁] at e2
  nlinarith [h₁ t ht z, h₂ t ht z]

theorem sum {S : Fin d → ℝ → Vec d → ℝ} (h : ∀ i, PolyBound t₀ t₁ (S i)) :
    PolyBound t₀ t₁ fun t z => ∑ i, S i t z := by
  have hs : ∀ s : Finset (Fin d), PolyBound t₀ t₁ fun t z => ∑ i ∈ s, S i t z := by
    intro s
    refine Finset.induction_on s ⟨0, 0, fun t _ z => by simp⟩ fun i s hi ih => ?_
    simp_rw [Finset.sum_insert hi]
    exact (h i).add ih
  exact hs Finset.univ

end PolyBound

variable {ι : Type*} [Fintype ι]

theorem one_add_norm_sub_le (z y : Vec d) :
    1 + euclideanNorm (z - y) ≤ (1 + euclideanNorm y) * (1 + euclideanNorm z) := by
  have h := euclidNorm_sub_le z y
  have hy := euclidNorm_nonneg y
  have hz := euclidNorm_nonneg z
  nlinarith [mul_nonneg hy hz]

/-- **A combination with bounded coefficients of functions of polynomial growth has polynomial
growth.** -/
theorem polyBound_combFun {c : ι → ℝ → ℝ} {H : ι → ℝ × Vec d → ℝ} {t₀ t₁ : ℝ}
    (hc : ∀ l, ∃ C, ∀ t ∈ Icc t₀ t₁, |c l t| ≤ C)
    (hH : ∀ l, ∃ M : ℝ, ∃ N : ℕ, ∀ t ∈ Icc t₀ t₁, ∀ w,
      |H l (t, w)| ≤ M * (1 + euclideanNorm w) ^ N)
    (y : Vec d) : PolyBound t₀ t₁ fun t z => |combFun c H y t z| := by
  choose C hC using hc
  choose M N hMN using hH
  refine ⟨∑ l, |C l| * |M l| * (1 + euclideanNorm y) ^ (∑ l, N l), ∑ l, N l,
    fun t ht z => ?_⟩
  set N₀ := ∑ l, N l
  have hw : 1 ≤ 1 + euclideanNorm (z - y) := by linarith [euclidNorm_nonneg (z - y)]
  have hterm : ∀ l, |c l t * H l (t, z - y)| ≤
      |C l| * |M l| * (1 + euclideanNorm y) ^ N₀ * (1 + euclideanNorm z) ^ N₀ := by
    intro l
    have hNl : N l ≤ N₀ := Finset.single_le_sum (fun l _ => Nat.zero_le (N l)) (Finset.mem_univ l)
    have h1 : |H l (t, z - y)| ≤ |M l| * (1 + euclideanNorm (z - y)) ^ N₀ := by
      have := mul_pow_le_abs_mul_pow_add (M := M l) hw (N l) (N₀ - N l)
      rw [Nat.add_sub_cancel' hNl] at this
      exact (hMN l t ht (z - y)).trans this
    have h2 : (1 + euclideanNorm (z - y)) ^ N₀ ≤
        (1 + euclideanNorm y) ^ N₀ * (1 + euclideanNorm z) ^ N₀ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) (one_add_norm_sub_le z y) N₀
    rw [abs_mul]
    calc |c l t| * |H l (t, z - y)|
        ≤ |C l| * (|M l| * ((1 + euclideanNorm y) ^ N₀ * (1 + euclideanNorm z) ^ N₀)) :=
          mul_le_mul ((hC l t ht).trans (le_abs_self _))
            (h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))) (abs_nonneg _)
            (abs_nonneg _)
      _ = _ := by ring
  calc |combFun c H y t z| = |∑ l, c l t * H l (t, z - y)| := rfl
    _ ≤ ∑ l, |c l t * H l (t, z - y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, |C l| * |M l| * (1 + euclideanNorm y) ^ N₀ * (1 + euclideanNorm z) ^ N₀ :=
        Finset.sum_le_sum fun l _ => hterm l
    _ = _ := by rw [Finset.sum_mul]

theorem gaussClass_qFun {A : Mat d} (hsymm : A.transpose = A) (l : Option (Fin d)) :
    GaussClass A (qFun A l) := by
  cases l with
  | none => exact gaussClass_kernelST A
  | some j => exact (gaussClass_kernelST A).sliceD hsymm j

theorem bound_qCoeff {G : ℝ → Vec d → Vec d → ℝ} {y : Vec d}
    (hm : ∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment G τ y) t)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (l : Option (Fin d)) :
    ∃ C, ∀ t ∈ Icc t₀ t₁, |qCoeff G y l t| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_qCoeff hm ht₀ l)
  exact ⟨C, fun t ht => by simpa [Real.norm_eq_abs] using hC t ht⟩

theorem bound_qCoeffTime {G : ℝ → Vec d → Vec d → ℝ} {y : Vec d} {t₀ t₁ M : ℝ}
    (hmb : ∀ r ∈ Icc t₀ t₁, euclideanNorm (deriv (fun τ => greenFirstMoment G τ y) r) ≤ M)
    (l : Option (Fin d)) : ∃ C, ∀ t ∈ Icc t₀ t₁, |qCoeffTime G y l t| ≤ C := by
  cases l with
  | none => exact ⟨0, fun t _ => by simp [qCoeffTime]⟩
  | some j =>
    exact ⟨M, fun t ht => (abs_neg _).le.trans ((abs_apply_le_euclideanNorm _ j).trans (hmb t ht))⟩

/-- **`B_k` (9.59): the growth field of the two-scale class** on `[t₀, t₁]`, `t₀ > 0`:
`|B_k| + |∇B_k| + |B′_k| ≤ M(1 + |z|)^N`. -/
theorem kernelCoeffB_growth {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) {G : ℝ → Vec d → Vec d → ℝ} {y : Vec d}
    (hm : ∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment G τ y) t)
    {t₀ t₁ M : ℝ} (ht₀ : 0 < t₀)
    (hmb : ∀ r ∈ Icc t₀ t₁, euclideanNorm (deriv (fun τ => greenFirstMoment G τ y) r) ≤ M)
    (k : Fin d) :
    PolyBound t₀ t₁ fun t z => |kernelCoeffB A G y k t z| +
      euclideanNorm (gradient (kernelCoeffB A G y k t) z) + |kernelCoeffBTime A G y k t z| := by
  have hH : ∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (sliceD k (qFun A l)) (Ioi (0 : ℝ) ×ˢ univ) :=
    fun l => contDiffOn_sliceD (contDiffOn_qFun A l) k
  have hG : ∀ l, GaussClass A (sliceD k (qFun A l)) :=
    fun l => (gaussClass_qFun hsymm l).sliceD hsymm k
  have h₁ := polyBound_combFun (bound_qCoeff hm ht₀ (t₁ := t₁))
    (fun l => (hG l).growth hsymm hA hΛ ht₀) y
  have h₂ : ∀ i : Fin d, PolyBound t₀ t₁ fun t z =>
      |combFun (qCoeff G y) (fun l => sliceD i (sliceD k (qFun A l))) y t z| := fun i =>
    polyBound_combFun (bound_qCoeff hm ht₀ (t₁ := t₁))
      (fun l => ((hG l).sliceD hsymm i).growth hsymm hA hΛ ht₀) y
  have h₃ := polyBound_combFun (c := Sum.elim (qCoeffTime G y) (qCoeff G y))
    (H := Sum.elim (fun l => sliceD k (qFun A l)) fun l => sliceT (sliceD k (qFun A l)))
    (t₀ := t₀) (t₁ := t₁)
    (by rintro (l | l); exacts [bound_qCoeffTime hmb l, bound_qCoeff hm ht₀ l])
    (by
      rintro (l | l)
      · exact (hG l).growth hsymm hA hΛ ht₀
      · exact (hG l).sliceT.growth hsymm hA hΛ ht₀) y
  refine ((h₁.add (PolyBound.sum h₂)).add h₃).mono fun t ht z => ?_
  have htpos : 0 < t := lt_of_lt_of_le ht₀ ht.1
  have e : kernelCoeffB A G y k t = combFun (qCoeff G y) (fun l => sliceD k (qFun A l)) y t :=
    funext (kernelCoeffB_eq_combFun A G y k htpos)
  have hgrad := euclideanNorm_le_sum_abs_apply
    (gradient (combFun (qCoeff G y) (fun l => sliceD k (qFun A l)) y t) z)
  have hsum : ∑ j, |gradient (combFun (qCoeff G y) (fun l => sliceD k (qFun A l)) y t) z j| =
      ∑ i, |combFun (qCoeff G y) (fun l => sliceD i (sliceD k (qFun A l))) y t z| :=
    Finset.sum_congr rfl fun j _ => congrArg abs (coordinateDerivative_combFun hH htpos y z j)
  rw [e]
  unfold kernelCoeffBTime
  linarith

end Lemma919

end QSH
