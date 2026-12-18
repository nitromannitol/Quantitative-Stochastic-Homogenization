import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427Kernels
import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevRescaled

/-!
# Proposition 4.27, Steps 1-4 in the metric of `ā`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 4.27, Steps 1-4 (pp. 182–185), in the coordinates `x = Q y` of the gap
erratum E-4.27-S6 (`Q = ā^{1/2}`; items 2-3 of the erratum).

* Step 1, (4.152^ā): the cutoffs of the metric of `ā` are `η_k^ā = η_k ∘ Q⁻¹`
  (`p427StepCutoff`). Their derivatives obey the printed bounds times `‖Q⁻¹‖^m`
  (`norm_iteratedFDeriv_p427StepCutoff_le`, `norm_iteratedFDeriv_p427StepCutoff_le_of_bound`).
* Step 2, the reduction to (4.149): one random factor per component bounds
  `|∫ g · ∇φ_e|` for every test field `g` supported in `B_L` with `‖g_j‖_{H^m(B_L)} ≤ B`
  (`p427_abs_sum_integral_le_of_rescaled`).
* Step 4, the triangle inequality that gives (4.159) from (4.150), (4.151), (4.154) and (4.157)
  (`p427_step4_triangle`).
-/

open MeasureTheory
open scoped ContDiff Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Step 1: the cutoffs `η_k^ā` -/

/-- Departure from the printed proof (erratum E-4.27-S6): the cutoff `η_k^ā := η_k ∘ Q⁻¹` of Step 1 in the metric
of `ā`, in place of the printed `η_k` (pp. 182–183). -/
def p427StepCutoff (Q : Mat d) (η : Vec d → ℝ) (x : Vec d) : ℝ := η (Q⁻¹ *ᵥ x)

/-- Departure from the printed proof (erratum E-4.27-S6): the partition of unity (4.151) transfers. If
`Σ_k η_k = 1`, then `Σ_k η_k^ā = 1`. -/
theorem p427StepCutoff_sum_eq_one (Q : Mat d) {ι : Type*} (s : Finset ι) (η : ι → Vec d → ℝ)
    (h : ∀ y, ∑ k ∈ s, η k y = 1) (x : Vec d) : ∑ k ∈ s, p427StepCutoff Q (η k) x = 1 :=
  h (Q⁻¹ *ᵥ x)

/-- Departure from the printed proof (erratum E-4.27-S6): the support condition of Step 1 transfers. `η_k^ā`
vanishes outside `Q A_k`, i.e. where `Q⁻¹x ∉ A_k`. -/
theorem p427StepCutoff_eq_zero (Q : Mat d) {η : Vec d → ℝ} {A : Set (Vec d)}
    (h : ∀ y, y ∉ A → η y = 0) {x : Vec d} (hx : Q⁻¹ *ᵥ x ∉ A) : p427StepCutoff Q η x = 0 :=
  h _ hx

/-- Departure from the printed proof (erratum E-4.27-S6): (4.152^ā), the derivatives of `η_k^ā`:
`‖∇^m η_k^ā(x)‖ ≤ ‖∇^m η_k(Q⁻¹x)‖ ‖Q⁻¹‖^m` (change of variables `x = Q y`). -/
theorem norm_iteratedFDeriv_p427StepCutoff_le (Q : Mat d) {η : Vec d → ℝ}
    (hη : ContDiff ℝ ∞ η) (m : ℕ) (x : Vec d) :
    ‖iteratedFDeriv ℝ m (p427StepCutoff Q η) x‖ ≤
      ‖iteratedFDeriv ℝ m η (Q⁻¹ *ᵥ x)‖ * ‖p427MulVecCLM Q⁻¹‖ ^ m :=
  norm_iteratedFDeriv_comp_mulVec_le Q⁻¹ hη m x

/-- Departure from the printed proof (erratum E-4.27-S6): (4.152^ā) from the printed (4.152). If
`‖∇^m η_k‖ ≤ B` on `A_k`, then `‖∇^m η_k^ā‖ ≤ B ‖Q⁻¹‖^m` on `Q A_k`. -/
theorem norm_iteratedFDeriv_p427StepCutoff_le_of_bound (Q : Mat d) {η : Vec d → ℝ}
    (hη : ContDiff ℝ ∞ η) {A : Set (Vec d)} {m : ℕ} {B : ℝ}
    (hB : ∀ y ∈ A, ‖iteratedFDeriv ℝ m η y‖ ≤ B) {x : Vec d} (hx : Q⁻¹ *ᵥ x ∈ A) :
    ‖iteratedFDeriv ℝ m (p427StepCutoff Q η) x‖ ≤ B * ‖p427MulVecCLM Q⁻¹‖ ^ m :=
  (norm_iteratedFDeriv_p427StepCutoff_le Q hη m x).trans
    (mul_le_mul_of_nonneg_right (hB _ hx) (pow_nonneg (norm_nonneg _) _))

/-! ## Step 2: the reduction to (4.149) -/

/-- Departure from the printed proof (erratum E-4.27-S6): Step 2 (p. 183), "By (4.149) it suffices to
check" the `H^m` bound, for the test fields of the metric of `ā` (`g = η_k^ā ā∇H^ā`, and
`g = η_k^ā ā(∇G^ā − ∇H^ā)` in Step 3). One random factor `Z_j` of (4.149) per component bounds
`|Σ_j ∫ g_j ∂_jφ_e| ≤ (Σ_j Z_j⁺) B` for every test field supported in `B_L` with
`‖g_j‖_{H^m(B_L)} ≤ B`. -/
theorem p427_abs_sum_integral_le_of_rescaled {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
    {S : HomogenizationData P} {e : Vec d} {L : ℝ} {m : ℕ}
    (Z : Fin d → CoefficientField d Λ → ℝ)
    (hZ : ∀ j : Fin d, ∀ᵐ a ∂P, ∀ f : Vec d → ℝ, IsSpatialTest (originBall d L) f →
      |∫ x, f x * (S.corrector e).grad a x j| ≤
        Z j a * integerSobolevTestNorm m (originBall d L) f)
    (g : Vec d → Vec d) (hg : ∀ j, IsSpatialTest (originBall d L) (fun x => g x j)) {B : ℝ}
    (hB : ∀ j, integerSobolevTestNorm m (originBall d L) (fun x => g x j) ≤ B) :
    ∀ᵐ a ∂P, |∑ j, ∫ x, g x j * (S.corrector e).grad a x j| ≤ (∑ j, max (Z j a) 0) * B := by
  filter_upwards [ae_all_iff.mpr hZ] with a ha
  calc |∑ j, ∫ x, g x j * (S.corrector e).grad a x j|
      ≤ ∑ j, |∫ x, g x j * (S.corrector e).grad a x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, max (Z j a) 0 * B := Finset.sum_le_sum fun j _ => by
        have h1 := ha j (fun x => g x j) (hg j)
        have hT := integerSobolevTestNorm_nonneg' (m := m) (originBall d L) (fun x => g x j)
        calc |∫ x, g x j * (S.corrector e).grad a x j|
            ≤ Z j a * integerSobolevTestNorm m (originBall d L) (fun x => g x j) := h1
          _ ≤ max (Z j a) 0 * integerSobolevTestNorm m (originBall d L) (fun x => g x j) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hT
          _ ≤ max (Z j a) 0 * B := mul_le_mul_of_nonneg_left (hB j) (le_max_right _ _)
    _ = (∑ j, max (Z j a) 0) * B := (Finset.sum_mul _ _ _).symm

/-! ## Step 4: the triangle inequality -/

/-- **Step 4 of the proof of Proposition 4.27** (p. 185), the triangle inequality. Write
the left side of (4.150) as `Σ_{k<N} a_k` (by (4.151)), with `a_k` the `k`-th dyadic term and
`k* < N`. Then `|Σ_{k<N} a_k − Σ_{k=1}^{k*} Y_k|` is at most the sum of three parts: `|a_0|`
((4.154) at `k = 0`), `|Σ_{k* < k < N} a_k|` ((4.154) for `k > k*`), and
`|Σ_{k=1}^{k*} (a_k − Y_k)|` ((4.157)). The indices `k = 1, …, k*` are written `k + 1`,
`k < k*`. -/
theorem p427_step4_triangle {N kstar : ℕ} (hk : kstar < N) (a Y : ℕ → ℝ) :
    |∑ k ∈ Finset.range N, a k - ∑ k ∈ Finset.range kstar, Y (k + 1)| ≤
      |a 0| + |∑ k ∈ Finset.Ico (kstar + 1) N, a k| +
        |∑ k ∈ Finset.range kstar, (a (k + 1) - Y (k + 1))| := by
  rw [← Finset.sum_range_add_sum_Ico a (Nat.succ_le_of_lt hk), Finset.sum_range_succ',
    Finset.sum_sub_distrib]
  have e : (∑ k ∈ Finset.range kstar, a (k + 1)) + a 0 + ∑ k ∈ Finset.Ico (kstar + 1) N, a k -
      ∑ k ∈ Finset.range kstar, Y (k + 1) =
      (a 0 + ∑ k ∈ Finset.Ico (kstar + 1) N, a k) +
        ((∑ k ∈ Finset.range kstar, a (k + 1)) - ∑ k ∈ Finset.range kstar, Y (k + 1)) := by
    ring
  rw [e]
  have h1 := abs_add_le (a 0) (∑ k ∈ Finset.Ico (kstar + 1) N, a k)
  have h2 := abs_add_le (a 0 + ∑ k ∈ Finset.Ico (kstar + 1) N, a k)
    ((∑ k ∈ Finset.range kstar, a (k + 1)) - ∑ k ∈ Finset.range kstar, Y (k + 1))
  linarith

end QSH
