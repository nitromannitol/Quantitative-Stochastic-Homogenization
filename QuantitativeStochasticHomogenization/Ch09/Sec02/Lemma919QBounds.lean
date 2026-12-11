import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919GreenL2
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Growth

/-!
# Lemma 9.19, Step 1: Gaussian bounds of the derivatives of `Q` at one time

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, Step 1, AKM.txt 23766-23790. The weighted form
`abs_integral_le_9_87_of_weight` (Lemma919FluxWeighted) asks for `|∂_kQ|, |∂_j∂_kQ| ≤ Mω` and a
bounded `∇·(ā∇Q)`, with a weight `ω`; here `ω(z) = exp(-β|z − y|²)` (`gaussWeight`), at a fixed
time `t′ > 0`, `Q(t′, ·, y)` of (9.57).

Filled gap (c95i): the functions of the Gaussian class (`GaussClass`: a polynomial in `x` with
smooth coefficients in `t`, times `P̄`) decay like a Gaussian at each fixed time
(`GaussClass.decay`: `(1 + r)^N e^{-βr²} ≤ e^{N²/(4β)}` against half of the Gaussian of `P̄`), and
`Q` and its derivatives are combinations of such functions with constant coefficients at a fixed
time (`firstMomentHeatKernel_eq_combFun`, `coordinateDerivative_combFun`).
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

namespace Lemma919

variable {d : ℕ}

/-- **The Gaussian weight** `ω(z) = exp(-β|z − y|²)`. -/
def gaussWeight (y : Vec d) (β : ℝ) (z : Vec d) : ℝ := Real.exp (-β * euclideanSq (z - y))

theorem isWeight_gaussWeight (y : Vec d) {β : ℝ} (hβ : 0 < β) : IsWeight (gaussWeight y β) where
  nonneg z := (Real.exp_pos _).le
  le_one z := by
    rw [gaussWeight, Real.exp_le_one_iff]
    have := euclideanSq_nonneg_hk (z - y)
    nlinarith
  integrable := by
    have hc : Continuous fun z : Vec d => Real.exp (-β * euclideanSq z) := by
      simp only [euclideanSq, dot]
      fun_prop
    have h := (integrable_of_le_gaussian hc (C := 1) (α := 4 * β) (t := 1) (by positivity)
      one_pos fun z => by
        rw [abs_of_nonneg (Real.exp_pos _).le, one_mul]
        exact le_of_eq (by congr 1; ring)).comp_sub_right y
    exact h

/-- `(1 + r)^N e^{-βr²} ≤ e^{N²/(4β)}` for `r ≥ 0`. -/
theorem pow_mul_exp_neg_sq_le (N : ℕ) {β : ℝ} (hβ : 0 < β) {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) ^ N * Real.exp (-β * r ^ 2) ≤ Real.exp ((N : ℝ) ^ 2 / (4 * β)) := by
  have h1 : (1 + r) ^ N ≤ Real.exp r ^ N :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp r]) N
  rw [← Real.exp_nat_mul] at h1
  calc (1 + r) ^ N * Real.exp (-β * r ^ 2) ≤ Real.exp (N * r) * Real.exp (-β * r ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (N * r + -β * r ^ 2) := (Real.exp_add _ _).symm
    _ ≤ _ := by
        rw [Real.exp_le_exp]
        have e : (N : ℝ) ^ 2 / (4 * β) - (N * r + -β * r ^ 2) =
            (2 * β * r - N) ^ 2 / (4 * β) := by
          field_simp
          ring
        have : 0 ≤ (2 * β * r - N) ^ 2 / (4 * β) := by positivity
        linarith

/-- **Gaussian decay of the Gaussian class at a fixed time `t > 0`**:
`|F(t, w)| ≤ M exp(-|w|²/(16Λt))`. -/
theorem GaussClass.decay {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) {F : ℝ × Vec d → ℝ} (hF : GaussClass A F)
    {t : ℝ} (ht : 0 < t) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w, |F (t, w)| ≤ M * Real.exp (-(Λ⁻¹ / (16 * t)) * euclideanSq w) := by
  obtain ⟨g, hg, hFg⟩ := hF
  obtain ⟨M, N, hM⟩ := hg.growth (t₁ := t) ht
  have hΛ' : 0 < Λ⁻¹ := inv_pos.2 hΛ
  obtain ⟨C, hC, hb⟩ := exists_homogenizedHeatKernel_le hsymm hA (α := Λ⁻¹ / 2)
    ⟨by positivity, by linarith⟩
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  have hdet0 : 0 ≤ A.det := by linarith [one_le_det_of_frame hlam hdet]
  set β : ℝ := Λ⁻¹ / (16 * t) with hβ
  have hβ0 : 0 < β := by positivity
  refine ⟨|M| * C * t ^ (-(d : ℝ) / 2) * Real.exp ((N : ℝ) ^ 2 / (4 * β)), by positivity,
    fun w => ?_⟩
  have hP0 := homogenizedHeatKernel_nonneg hdet0 ht w
  have hn0 : 0 ≤ euclideanNorm w := Real.sqrt_nonneg _
  have hn : euclideanNorm w ^ 2 = euclideanSq w := euclideanNorm_sq_hk w
  rw [hFg (show ((t, w) : ℝ × Vec d) ∈ Ioi (0 : ℝ) ×ˢ univ from ⟨ht, mem_univ _⟩)]
  show |g (t, w) * homogenizedHeatKernel A t w| ≤ _
  rw [abs_mul, abs_of_nonneg hP0]
  have hgM : |g (t, w)| ≤ |M| * (1 + euclideanNorm w) ^ N :=
    (hM t ⟨le_rfl, le_rfl⟩ w).trans
      (mul_le_mul_of_nonneg_right (le_abs_self M) (pow_nonneg (by linarith) N))
  have hsplit : Real.exp (-(Λ⁻¹ / 2) * euclideanSq w / (4 * t)) =
      Real.exp (-β * euclideanNorm w ^ 2) * Real.exp (-β * euclideanSq w) := by
    rw [← Real.exp_add, hn, hβ]
    congr 1
    field_simp
    ring
  calc |g (t, w)| * homogenizedHeatKernel A t w
      ≤ (|M| * (1 + euclideanNorm w) ^ N) *
          (C * t ^ (-(d : ℝ) / 2) * Real.exp (-(Λ⁻¹ / 2) * euclideanSq w / (4 * t))) :=
        mul_le_mul hgM (hb t ht w) hP0 (by positivity)
    _ = |M| * C * t ^ (-(d : ℝ) / 2) *
          ((1 + euclideanNorm w) ^ N * Real.exp (-β * euclideanNorm w ^ 2)) *
          Real.exp (-β * euclideanSq w) := by rw [hsplit]; ring
    _ ≤ |M| * C * t ^ (-(d : ℝ) / 2) * Real.exp ((N : ℝ) ^ 2 / (4 * β)) *
          Real.exp (-β * euclideanSq w) := by
        gcongr
        exact pow_mul_exp_neg_sq_le N hβ0 hn0

/-- **Gaussian decay of a combination** `∑_l c_l(t) H_l(t, z − y)` of the Gaussian class. -/
theorem combFun_decay {ι : Type*} [Fintype ι] {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) {H : ι → ℝ × Vec d → ℝ}
    (hH : ∀ l, GaussClass A (H l)) (c : ι → ℝ → ℝ) {t : ℝ} (ht : 0 < t) (y : Vec d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |combFun c H y t z| ≤ M * gaussWeight y (Λ⁻¹ / (16 * t)) z := by
  choose M hM0 hM using fun l => (hH l).decay hsymm hA hΛ ht
  refine ⟨∑ l, |c l t| * M l, Finset.sum_nonneg fun l _ => mul_nonneg (abs_nonneg _) (hM0 l),
    fun z => ?_⟩
  unfold combFun
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hM l (z - y)) (abs_nonneg _)

/-- **The bounds of `Q(t, ·, y)` (9.57) used in (9.87)**, at a fixed time `t > 0`:
`|∂_kQ|, |∂_j∂_kQ| ≤ M exp(-|z − y|²/(16Λt))` and `|∂_k(ā∇Q)_k| ≤ M`. -/
theorem firstMoment_bounds {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) (G : ℝ → Vec d → Vec d → ℝ) (y : Vec d)
    {t : ℝ} (ht : 0 < t) :
    ∃ M : ℝ,
      (∀ k z, |coordinateDerivative k (fun x' => firstMomentHeatKernel A G t x' y) z| ≤
        M * gaussWeight y (Λ⁻¹ / (16 * t)) z) ∧
      (∀ j k z, |coordinateDerivative j (coordinateDerivative k
          (fun x' => firstMomentHeatKernel A G t x' y)) z| ≤
        M * gaussWeight y (Λ⁻¹ / (16 * t)) z) ∧
      ∀ k z, |coordinateDerivative k (fun z' => A.mulVec (gradient
          (fun x' => firstMomentHeatKernel A G t x' y) z') k) z| ≤ M := by
  set Qf : Vec d → ℝ := fun x' => firstMomentHeatKernel A G t x' y with hQf
  set ω := gaussWeight y (Λ⁻¹ / (16 * t)) with hω
  have hω1 : ∀ z, ω z ≤ 1 := (isWeight_gaussWeight y (by positivity)).le_one
  have hc := contDiffOn_qFun (d := d) A
  have hQ : Qf = combFun (qCoeff G y) (qFun A) y t :=
    funext fun x' => firstMomentHeatKernel_eq_combFun A G t x' y
  have d1 : ∀ k, coordinateDerivative k Qf =
      combFun (qCoeff G y) (fun l => sliceD k (qFun A l)) y t := fun k => by
    rw [hQ]
    exact funext fun z => coordinateDerivative_combFun hc ht y z k
  have d2 : ∀ j k, coordinateDerivative j (coordinateDerivative k Qf) =
      combFun (qCoeff G y) (fun l => sliceD j (sliceD k (qFun A l))) y t := fun j k => by
    rw [d1 k]
    exact funext fun z => coordinateDerivative_combFun (fun l => contDiffOn_sliceD (hc l) k)
      ht y z j
  have hAQ : ∀ k, (fun z' => A.mulVec (gradient Qf z') k) =
      combFun (fun p : Fin d × Option (Fin d) => fun τ => A k p.1 * qCoeff G y p.2 τ)
        (fun p => sliceD p.1 (qFun A p.2)) y t := fun k => by
    funext z'
    show ∑ j, A k j * coordinateDerivative j Qf z' = _
    simp only [combFun, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [d1 j]
    simp only [combFun, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have d3 : ∀ k, coordinateDerivative k (fun z' => A.mulVec (gradient Qf z') k) =
      combFun (fun p : Fin d × Option (Fin d) => fun τ => A k p.1 * qCoeff G y p.2 τ)
        (fun p : Fin d × Option (Fin d) => sliceD k (sliceD p.1 (qFun A p.2))) y t := fun k => by
    rw [hAQ k]
    exact funext fun z => coordinateDerivative_combFun
      (fun p : Fin d × Option (Fin d) => contDiffOn_sliceD (hc p.2) p.1) ht y z k
  choose M1 hM1 hb1 using fun k : Fin d => combFun_decay hsymm hA hΛ
    (H := fun l => sliceD k (qFun A l)) (fun l => (gaussClass_qFun hsymm l).sliceD hsymm k)
    (qCoeff G y) ht y
  choose M2 hM2 hb2 using fun jk : Fin d × Fin d => combFun_decay hsymm hA hΛ
    (H := fun l => sliceD jk.1 (sliceD jk.2 (qFun A l)))
    (fun l => ((gaussClass_qFun hsymm l).sliceD hsymm jk.2).sliceD hsymm jk.1)
    (qCoeff G y) ht y
  choose M3 hM3 hb3 using fun k : Fin d => combFun_decay hsymm hA hΛ
    (H := fun p : Fin d × Option (Fin d) => sliceD k (sliceD p.1 (qFun A p.2)))
    (fun p : Fin d × Option (Fin d) =>
      ((gaussClass_qFun hsymm p.2).sliceD hsymm p.1).sliceD hsymm k)
    (fun p : Fin d × Option (Fin d) => fun τ => A k p.1 * qCoeff G y p.2 τ) ht y
  set M : ℝ := ∑ k, M1 k + ∑ jk, M2 jk + ∑ k, M3 k with hMdef
  have l1 : ∀ k, M1 k ≤ M := fun k => by
    have := Finset.single_le_sum (f := M1) (fun k _ => hM1 k) (Finset.mem_univ k)
    have := Finset.sum_nonneg fun jk (_ : jk ∈ Finset.univ) => hM2 jk
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hM3 k
    linarith
  have l2 : ∀ jk, M2 jk ≤ M := fun jk => by
    have := Finset.single_le_sum (f := M2) (fun jk _ => hM2 jk) (Finset.mem_univ jk)
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hM1 k
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hM3 k
    linarith
  have l3 : ∀ k, M3 k ≤ M := fun k => by
    have := Finset.single_le_sum (f := M3) (fun k _ => hM3 k) (Finset.mem_univ k)
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hM1 k
    have := Finset.sum_nonneg fun jk (_ : jk ∈ Finset.univ) => hM2 jk
    linarith
  have hω0 : ∀ z, 0 ≤ ω z := fun z => (Real.exp_pos _).le
  refine ⟨M, fun k z => ?_, fun j k z => ?_, fun k z => ?_⟩
  · rw [d1 k]
    exact (hb1 k z).trans (mul_le_mul_of_nonneg_right (l1 k) (hω0 z))
  · rw [d2 j k]
    exact (hb2 (j, k) z).trans (mul_le_mul_of_nonneg_right (l2 (j, k)) (hω0 z))
  · rw [d3 k]
    refine (hb3 k z).trans ?_
    calc M3 k * ω z ≤ M3 k * 1 := mul_le_mul_of_nonneg_left (hω1 z) (hM3 k)
      _ ≤ M := by rw [mul_one]; exact l3 k

end Lemma919

end QSH
