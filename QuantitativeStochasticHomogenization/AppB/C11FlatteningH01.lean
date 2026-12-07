import QuantitativeStochasticHomogenization.AppB.C11Flattening
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyTests
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyBounds

/-!
# Flattening a `C^{1,1}` chart: `H¹₀` and the flattened coefficients

Armstrong–Kuusi–Mourrat, Appendix B, Proposition B.18 (through Grisvard 2.4.2.5): the flattening
`Φ` of a chart `(Q, i, γ, W)` of Definition B.1 and its inverse `Ψ` (`chartFlatten`,
`chartUnflatten`), continued.

* `H01.comp_chartUnflatten`: if `u ∈ H¹₀(V)` with gradient `Du`, then `u ∘ Ψ ∈ H¹₀(Φ(V))` with
  gradient `DΨᵀ (Du ∘ Ψ)`, when the slopes `∂γ/∂y_k` are bounded by `M` on `W`. The approximants
  `v_n ∘ Ψ` are only `C¹`; they are mollified (`exists_isSpatialTest_near_of_contDiff_one`).
* `flattenedCoefficient_elliptic`: `B = (DΦ A DΦᵀ) ∘ Ψ` is elliptic with the constants of `A`
  multiplied by `2 (1 + d M²)`.
* `abs_flattenedCoefficient_sub_le`: for a constant `A` with entries bounded by `Λ`, the entries of
  `B` are Lipschitz with constant `2 d⁴ Λ (1 + M) L`, `L` the Lipschitz constant of the entries of
  the shear Jacobian (`exists_abs_shearMatrix_sub_le`).
-/

open MeasureTheory Set Filter Metric
open scoped Matrix NNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Elementary bounds -/

theorem euclideanSq_nonneg_flat (v : Vec d) : 0 ≤ euclideanSq v :=
  show 0 ≤ ∑ k, v k * v k from Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem euclideanSq_add_le (v w : Vec d) :
    euclideanSq (v + w) ≤ 2 * euclideanSq v + 2 * euclideanSq w := by
  unfold euclideanSq dot
  simp only [Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (v i - w i)]

theorem euclideanSq_orthogonal_mulVec {Q : Mat d}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (w : Vec d) :
    euclideanSq (Q *ᵥ w) = euclideanSq w := by
  change (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w) = w ⬝ᵥ w
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, orthogonal_transpose_mulVec_mulVec hQ]

theorem abs_entry_le_one_of_mem_orthogonalGroup {Q : Mat d}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (m c : Fin d) : |Q m c| ≤ 1 := by
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).1 hQ) m) m
  simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h1 : Q m c * Q m c ≤ 1 := h ▸ Finset.single_le_sum (f := fun c => Q m c * Q m c)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ c)
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

theorem shearSlope_neg (i : Fin d) (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ) (k : Fin d)
    (p : {j : Fin d // j ≠ i} → ℝ) : shearSlope i (fun z => -γ z) k p = -shearSlope i γ k p := by
  simp only [shearSlope]
  rw [show fderiv ℝ (fun z => -γ z) p = -fderiv ℝ γ p from fderiv_neg]
  rfl

theorem shearMatrix_apply (i : Fin d) (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ) (y : Vec d)
    (a b : Fin d) : shearMatrix i γ y a b =
      (1 : Mat d) a b + if a = i then shearSlope i γ b (coordsExcept i y) else 0 := by
  simp only [shearMatrix, shearMatrixOf, shearSlope, Matrix.add_apply, Matrix.of_apply]

/-- `|DSᵀ w|² ≤ 2 (1 + d M²) |w|²` when the slopes of `γ` at `y'` are bounded by `M`. -/
theorem euclideanSq_shearMatrix_transpose_mulVec_le {i : Fin d}
    {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {M : ℝ} {y : Vec d}
    (hM : ∀ k, |shearSlope i γ k (coordsExcept i y)| ≤ M) (w : Vec d) :
    euclideanSq ((shearMatrix i γ y)ᵀ *ᵥ w) ≤ 2 * (1 + d * M ^ 2) * euclideanSq w := by
  have hw : w i * w i ≤ euclideanSq w :=
    Finset.single_le_sum (f := fun k => w k * w k) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  have hk : ∀ k, ((shearMatrix i γ y)ᵀ *ᵥ w) k * ((shearMatrix i γ y)ᵀ *ᵥ w) k ≤
      2 * (w k * w k) + 2 * (M ^ 2 * euclideanSq w) := fun k => by
    rw [shearMatrix_transpose_mulVec_apply]
    set s := shearSlope i γ k (coordsExcept i y)
    have h1 : s ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [(abs_le.1 (hM k)).1])
      (abs_le.1 (hM k)).2
    have h2 : (s * w i) * (s * w i) ≤ M ^ 2 * euclideanSq w := by
      rw [show (s * w i) * (s * w i) = s ^ 2 * (w i * w i) by ring]
      exact mul_le_mul h1 hw (mul_self_nonneg _) (sq_nonneg _)
    nlinarith [sq_nonneg (w k - s * w i)]
  have e : euclideanSq w = ∑ k, w k * w k := rfl
  calc euclideanSq ((shearMatrix i γ y)ᵀ *ᵥ w) =
        ∑ k, ((shearMatrix i γ y)ᵀ *ᵥ w) k * ((shearMatrix i γ y)ᵀ *ᵥ w) k := rfl
    _ ≤ ∑ k : Fin d, (2 * (w k * w k) + 2 * (M ^ 2 * euclideanSq w)) :=
        Finset.sum_le_sum fun k _ => hk k
    _ = 2 * (1 + d * M ^ 2) * euclideanSq w := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← e, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring

/-- `|DΨᵀ w|² ≤ 2 (1 + d M²) |w|²`. -/
theorem euclideanSq_chartUnflattenJacobian_transpose_mulVec_le {Q : Mat d}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d}
    {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {M : ℝ} {y : Vec d}
    (hM : ∀ k, |shearSlope i γ k (coordsExcept i y)| ≤ M) (w : Vec d) :
    euclideanSq ((chartUnflattenJacobian Q i γ y)ᵀ *ᵥ w) ≤ 2 * (1 + d * M ^ 2) * euclideanSq w := by
  rw [chartUnflattenJacobian, Matrix.transpose_mul, Matrix.transpose_transpose,
    ← Matrix.mulVec_mulVec, ← euclideanSq_orthogonal_mulVec hQ w]
  exact euclideanSq_shearMatrix_transpose_mulVec_le hM _

/-- `|DΦ(Ψ)ᵀ ξ|² ≤ 2 (1 + d M²) |ξ|²`. -/
theorem euclideanSq_chartFlattenJacobian_transpose_mulVec_le {Q : Mat d}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d}
    {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {M : ℝ} {y : Vec d}
    (hM : ∀ k, |shearSlope i γ k (coordsExcept i y)| ≤ M) (ξ : Vec d) :
    euclideanSq ((chartFlattenJacobian Q i γ y)ᵀ *ᵥ ξ) ≤ 2 * (1 + d * M ^ 2) * euclideanSq ξ := by
  have hQt : Qᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 hQ
  rw [chartFlattenJacobian, Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
    euclideanSq_orthogonal_mulVec hQt]
  refine euclideanSq_shearMatrix_transpose_mulVec_le (fun k => ?_) ξ
  rw [shearSlope_neg, abs_neg]
  exact hM k

/-! ## Ellipticity and Lipschitz bound of the flattened coefficient -/

/-- **Ellipticity of the flattened coefficient** `B = (DΦ A DΦᵀ) ∘ Ψ`: if `A` at `Ψ(y)` satisfies
`|ξ|² ≤ ξ·Aξ ≤ Λ|ξ|²` and the slopes of `γ` at `y'` are bounded by `M`, then
`|ξ|² ≤ 2(1 + dM²) ξ·Bξ` and `ξ·Bξ ≤ 2(1 + dM²) Λ |ξ|²`. -/
theorem flattenedCoefficient_elliptic {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {M Λ : ℝ} {y : Vec d}
    (hM : ∀ k, |shearSlope i γ k (coordsExcept i y)| ≤ M) {A : Vec d → Mat d}
    (hA : ∀ ξ, euclideanSq ξ ≤ dot ξ (A (chartUnflatten Q i γ y) *ᵥ ξ) ∧
      dot ξ (A (chartUnflatten Q i γ y) *ᵥ ξ) ≤ Λ * euclideanSq ξ) (ξ : Vec d) :
    euclideanSq ξ ≤ 2 * (1 + d * M ^ 2) * dot ξ (flattenedCoefficient Q i γ A y *ᵥ ξ) ∧
      dot ξ (flattenedCoefficient Q i γ A y *ᵥ ξ) ≤ 2 * (1 + d * M ^ 2) * Λ * euclideanSq ξ := by
  set P := chartFlattenJacobian Q i γ y
  set η := Pᵀ *ᵥ ξ with hη
  have hdot : dot ξ (flattenedCoefficient Q i γ A y *ᵥ ξ) =
      dot η (A (chartUnflatten Q i γ y) *ᵥ η) := by
    change ξ ⬝ᵥ _ = η ⬝ᵥ _
    rw [flattenedCoefficient, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hξ : ξ = (chartUnflattenJacobian Q i γ y)ᵀ *ᵥ η := by
    rw [hη, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      chartFlattenJacobian_mul_chartUnflattenJacobian hQ, Matrix.transpose_one,
      Matrix.one_mulVec]
  have hc : 0 ≤ 2 * (1 + d * M ^ 2) := by positivity
  have h1 : euclideanSq ξ ≤ 2 * (1 + d * M ^ 2) * euclideanSq η := by
    conv_lhs => rw [hξ]
    exact euclideanSq_chartUnflattenJacobian_transpose_mulVec_le hQ hM η
  have h2 : euclideanSq η ≤ 2 * (1 + d * M ^ 2) * euclideanSq ξ :=
    euclideanSq_chartFlattenJacobian_transpose_mulVec_le hQ hM ξ
  obtain ⟨hA1, hA2⟩ := hA η
  have hη0 := euclideanSq_nonneg_flat η
  have hξ0 := euclideanSq_nonneg_flat ξ
  rw [hdot]
  refine ⟨h1.trans (mul_le_mul_of_nonneg_left hA1 hc), hA2.trans ?_⟩
  rcases le_or_gt 0 Λ with hΛ | hΛ
  · calc Λ * euclideanSq η ≤ Λ * (2 * (1 + d * M ^ 2) * euclideanSq ξ) :=
          mul_le_mul_of_nonneg_left h2 hΛ
      _ = 2 * (1 + d * M ^ 2) * Λ * euclideanSq ξ := by ring
  · have hη' : euclideanSq η = 0 := by nlinarith
    have hξ' : euclideanSq ξ = 0 := le_antisymm (by rw [hη', mul_zero] at h1; exact h1) hξ0
    rw [hη', hξ']
    simp

/-- The entries of `P A Pᵀ` move by at most `2 d² Λ K δ` when the entries of `P` (bounded by `K`)
move by at most `δ` and those of `A` are bounded by `Λ`. -/
theorem abs_mul_mul_transpose_sub_le {P P' A : Mat d} {K δ Λ : ℝ}
    (hP : ∀ a c, |P a c| ≤ K) (hP' : ∀ a c, |P' a c| ≤ K) (hPP : ∀ a c, |P a c - P' a c| ≤ δ)
    (hA : ∀ a c, |A a c| ≤ Λ) (a b : Fin d) :
    |(P * A * Pᵀ) a b - (P' * A * P'ᵀ) a b| ≤ 2 * d ^ 2 * Λ * K * δ := by
  have e : (P * A * Pᵀ) a b - (P' * A * P'ᵀ) a b =
      ∑ e, ∑ c, A c e * (P a c * P b e - P' a c * P' b e) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => by ring
  have hterm : ∀ c e, |A c e * (P a c * P b e - P' a c * P' b e)| ≤ Λ * (2 * K * δ) := by
    intro c e
    rw [abs_mul]
    have h1 : |P a c * P b e - P' a c * P' b e| ≤ 2 * K * δ := by
      rw [show P a c * P b e - P' a c * P' b e =
        (P a c - P' a c) * P b e + P' a c * (P b e - P' b e) by ring]
      calc _ ≤ |(P a c - P' a c) * P b e| + |P' a c * (P b e - P' b e)| := abs_add_le _ _
        _ = |P a c - P' a c| * |P b e| + |P' a c| * |P b e - P' b e| := by
            rw [abs_mul, abs_mul]
        _ ≤ δ * K + K * δ := add_le_add
            (mul_le_mul (hPP a c) (hP b e) (abs_nonneg _) ((abs_nonneg _).trans (hPP a c)))
            (mul_le_mul (hP' a c) (hPP b e) (abs_nonneg _) ((abs_nonneg _).trans (hP a c)))
        _ = 2 * K * δ := by ring
    exact mul_le_mul (hA c e) h1 (abs_nonneg _) ((abs_nonneg _).trans (hA c e))
  rw [e]
  calc _ ≤ ∑ e, |∑ c, A c e * (P a c * P b e - P' a c * P' b e)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e : Fin d, ∑ c : Fin d, |A c e * (P a c * P b e - P' a c * P' b e)| :=
        Finset.sum_le_sum fun e _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e : Fin d, ∑ c : Fin d, Λ * (2 * K * δ) :=
        Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun c _ => hterm c e
    _ = 2 * d ^ 2 * Λ * K * δ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Lipschitz bound of the flattened coefficient** for a constant `A` with `|A_{ab}| ≤ Λ`: if the
slopes of `γ` are bounded by `M` on `W` and the entries of the shear Jacobian are `L`-Lipschitz on
`{y' ∈ W}` (`exists_abs_shearMatrix_sub_le`), the entries of `B` are `2 d⁴ Λ (1 + M) L`-Lipschitz
there. -/
theorem abs_flattenedCoefficient_sub_le {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {W : Set ({j : Fin d // j ≠ i} → ℝ)}
    {M L Λ : ℝ} (hM : ∀ k, ∀ p ∈ W, |shearSlope i γ k p| ≤ M)
    (hL : ∀ y ∈ chartFlatDomain i W, ∀ z ∈ chartFlatDomain i W, ∀ a b : Fin d,
      |shearMatrix i γ y a b - shearMatrix i γ z a b| ≤ L * ‖y - z‖)
    {A : Mat d} (hA : ∀ a b, |A a b| ≤ Λ) {y z : Vec d} (hy : y ∈ chartFlatDomain i W)
    (hz : z ∈ chartFlatDomain i W) (a b : Fin d) :
    |flattenedCoefficient Q i γ (fun _ => A) y a b - flattenedCoefficient Q i γ (fun _ => A) z a b|
      ≤ 2 * d ^ 4 * Λ * (1 + M) * L * ‖y - z‖ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM i _ hy)
  have hS : ∀ x ∈ chartFlatDomain i W, ∀ a m : Fin d,
      |shearMatrix i (fun z => -γ z) x a m| ≤ 1 + M := by
    intro x hx a m
    rw [shearMatrix_apply, shearSlope_neg]
    have h1 : |(1 : Mat d) a m| ≤ 1 := by
      rw [Matrix.one_apply]; split_ifs <;> simp
    refine (abs_add_le _ _).trans (add_le_add h1 ?_)
    split_ifs
    · rw [abs_neg]; exact hM m _ hx
    · simpa using hM0
  have hSS : ∀ a m : Fin d, |shearMatrix i (fun z => -γ z) y a m -
      shearMatrix i (fun z => -γ z) z a m| ≤ L * ‖y - z‖ := by
    intro a m
    have h := hL y hy z hz a m
    rw [shearMatrix_apply, shearMatrix_apply] at h ⊢
    simp only [shearSlope_neg] at ⊢
    split_ifs at h ⊢
    · rw [show (1 : Mat d) a m + -shearSlope i γ m (coordsExcept i y) -
        ((1 : Mat d) a m + -shearSlope i γ m (coordsExcept i z)) =
        -((1 : Mat d) a m + shearSlope i γ m (coordsExcept i y) -
        ((1 : Mat d) a m + shearSlope i γ m (coordsExcept i z))) by ring, abs_neg]
      exact h
    · exact h
  have hQ1 := abs_entry_le_one_of_mem_orthogonalGroup hQ
  have hPb : ∀ x ∈ chartFlatDomain i W, ∀ a c : Fin d,
      |chartFlattenJacobian Q i γ x a c| ≤ d * (1 + M) := by
    intro x hx a c
    simp only [chartFlattenJacobian, Matrix.mul_apply]
    calc _ ≤ ∑ m, |shearMatrix i (fun z => -γ z) x a m * Q m c| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m : Fin d, (1 + M) * 1 := Finset.sum_le_sum fun m _ => by
          rw [abs_mul]
          exact mul_le_mul (hS x hx a m) (hQ1 m c) (abs_nonneg _) (by linarith)
      _ = d * (1 + M) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hPL : ∀ a c : Fin d, |chartFlattenJacobian Q i γ y a c - chartFlattenJacobian Q i γ z a c|
      ≤ d * (L * ‖y - z‖) := by
    intro a c
    simp only [chartFlattenJacobian, Matrix.mul_apply, ← Finset.sum_sub_distrib, ← sub_mul]
    calc _ ≤ ∑ m, |(shearMatrix i (fun z => -γ z) y a m - shearMatrix i (fun z => -γ z) z a m) *
          Q m c| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m : Fin d, L * ‖y - z‖ * 1 := Finset.sum_le_sum fun m _ => by
          rw [abs_mul]
          exact mul_le_mul (hSS a m) (hQ1 m c) (abs_nonneg _)
            ((abs_nonneg _).trans (hSS a m))
      _ = d * (L * ‖y - z‖) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have h := abs_mul_mul_transpose_sub_le (hPb y hy) (hPb z hz) hPL hA a b
  calc _ = |(chartFlattenJacobian Q i γ y * A * (chartFlattenJacobian Q i γ y)ᵀ) a b -
        (chartFlattenJacobian Q i γ z * A * (chartFlattenJacobian Q i γ z)ᵀ) a b| := rfl
    _ ≤ 2 * d ^ 2 * Λ * (d * (1 + M)) * (d * (L * ‖y - z‖)) := h
    _ = 2 * d ^ 4 * Λ * (1 + M) * L * ‖y - z‖ := by ring

/-! ## Smooth approximation of `C¹` functions in `H¹` -/

private theorem setIntegral_le_mul_measureReal {O K : Set (Vec d)} (hO : MeasurableSet O)
    (hK : IsCompact K) (hKO : K ⊆ O) {f : Vec d → ℝ} {c : ℝ} (hfc : ∀ x, |f x| ≤ c)
    (hfK : ∀ x ∉ K, f x = 0) : ∫ x in O, f x ≤ c * volume.real K := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hO hKO fun x hx => hfK x hx.2]
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := f) hK.measure_lt_top
    fun x _ => by rw [Real.norm_eq_abs]; exact hfc x
  rw [Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

private theorem hasCompactSupport_gradient_of_contDiff {χ : Vec d → ℝ}
    (hc : HasCompactSupport χ) : HasCompactSupport (gradient χ) :=
  hc.mono' fun x hx => by
    by_contra h
    exact hx (funext fun k => coordinateDerivative_eq_zero_of_notMem_tsupport h k)

/-- **A `C¹` function with compact support in an open `O` is approximated in `H¹(O)` by smooth
tests of `O`** (mollification). -/
theorem exists_isSpatialTest_near_of_contDiff_one {O : Set (Vec d)} (hO : IsOpen O)
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) (hχO : tsupport χ ⊆ O)
    {η : ℝ} (hη : 0 < η) :
    ∃ ζ : Vec d → ℝ, IsSpatialTest O ζ ∧ ∫ x in O, (ζ x - χ x) ^ 2 ≤ η ∧
      ∫ x in O, euclideanSq (gradient ζ x - gradient χ x) ≤ η := by
  obtain ⟨δ, hδ, hδO⟩ := hc.isCompact.exists_cthickening_subset_open hO hχO
  set K := cthickening δ (tsupport χ)
  have hK : IsCompact K := hc.isCompact.cthickening
  set m := volume.real K
  have hm : 0 ≤ m := measureReal_nonneg
  set ε := min 1 (η / ((d + 1) * (m + 1))) with hεdef
  have hpos : 0 < (d + 1 : ℝ) * (m + 1) := by positivity
  have hε : 0 < ε := lt_min one_pos (div_pos hη hpos)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεη : (d + 1 : ℝ) * (m + 1) * ε ≤ η := by
    have := min_le_right 1 (η / ((d + 1) * (m + 1)))
    rw [← hεdef, le_div_iff₀ hpos] at this
    linarith
  have hbound : ((d : ℝ) + 1) * ε ^ 2 * m ≤ η := by
    have h1 : ε ^ 2 ≤ ε := by nlinarith
    calc ((d : ℝ) + 1) * ε ^ 2 * m ≤ (d + 1) * ε * (m + 1) := by
          have : (d + 1 : ℝ) * ε ^ 2 * m ≤ (d + 1) * ε * m :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hm
          nlinarith
      _ ≤ η := by linarith
  obtain ⟨ζ, hζs, hζc, hζK, hζ0, hζ1⟩ := exists_contDiff_near_of_contDiff_one hχ hc hδ hε
  have hζ1' : ContDiff ℝ 1 ζ := hζs.of_le (by exact_mod_cast le_top)
  have hχK : tsupport χ ⊆ K := self_subset_cthickening _
  have hoff : ∀ x ∉ K, ζ x = 0 ∧ χ x = 0 ∧ gradient ζ x = 0 ∧ gradient χ x = 0 := fun x hx =>
    ⟨image_eq_zero_of_notMem_tsupport fun h => hx (hζK h),
      image_eq_zero_of_notMem_tsupport fun h => hx (hχK h),
      funext fun k => coordinateDerivative_eq_zero_of_notMem_tsupport (fun h => hx (hζK h)) k,
      funext fun k => coordinateDerivative_eq_zero_of_notMem_tsupport (fun h => hx (hχK h)) k⟩
  refine ⟨ζ, ⟨hζs, hζc, hζK.trans hδO⟩, ?_, ?_⟩
  · refine (setIntegral_le_mul_measureReal hO.measurableSet hK hδO (c := (d + 1) * ε ^ 2)
      (fun x => ?_) fun x hx => by simp [(hoff x hx).1, (hoff x hx).2.1]).trans hbound
    rw [abs_of_nonneg (sq_nonneg _)]
    have h := hζ0 x
    have : (ζ x - χ x) ^ 2 ≤ ε ^ 2 := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
    nlinarith [sq_nonneg ε]
  · refine (setIntegral_le_mul_measureReal hO.measurableSet hK hδO (c := (d + 1) * ε ^ 2)
      (fun x => ?_) fun x hx => ?_).trans hbound
    · rw [abs_of_nonneg (euclideanSq_nonneg_flat _)]
      have hk : ∀ k, (gradient ζ x - gradient χ x) k * (gradient ζ x - gradient χ x) k ≤ ε ^ 2 :=
        fun k => by
          have h := hζ1 k x
          have : (gradient ζ x - gradient χ x) k ^ 2 ≤ ε ^ 2 :=
            sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
          nlinarith
      calc euclideanSq (gradient ζ x - gradient χ x) =
            ∑ k, (gradient ζ x - gradient χ x) k * (gradient ζ x - gradient χ x) k := rfl
        _ ≤ ∑ _k : Fin d, ε ^ 2 := Finset.sum_le_sum fun k _ => hk k
        _ = d * ε ^ 2 := by simp
        _ ≤ (d + 1) * ε ^ 2 := by nlinarith [sq_nonneg ε]
    · rw [(hoff x hx).2.2.1, (hoff x hx).2.2.2, sub_zero]
      simp [euclideanSq, dot]

/-! ## `H¹₀` under the flattening -/

/-- **Transport of `H¹₀` by the flattening** (H5b): if `u ∈ H¹₀(V)` with gradient `Du` for an open
`V ⊆ {(Qx)' ∈ W}`, and the slopes of `γ` are bounded by `M` on `W`, then `u ∘ Ψ ∈ H¹₀(Φ(V))` with
gradient `DΨᵀ (Du ∘ Ψ)`. -/
theorem H01.comp_chartUnflatten {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {W : Set ({j : Fin d // j ≠ i} → ℝ)}
    (hW : IsOpen W) (hγ : ContDiffOn ℝ 1 γ W) {M : ℝ}
    (hM : ∀ k, ∀ p ∈ W, |shearSlope i γ k p| ≤ M) {V : Set (Vec d)} (hV : IsOpen V)
    (hVW : V ⊆ chartDomain Q i W) {u : Vec d → ℝ} {Du : Vec d → Vec d} (hu : H01 V u Du) :
    H01 (chartUnflatten Q i γ ⁻¹' V) (fun y => u (chartUnflatten Q i γ y))
      (fun y => (chartUnflattenJacobian Q i γ y)ᵀ *ᵥ Du (chartUnflatten Q i γ y)) := by
  have hγd : DifferentiableOn ℝ γ W := hγ.differentiableOn one_ne_zero
  set Ψ := chartUnflatten Q i γ with hΨdef
  set O := Ψ ⁻¹' V with hOdef
  have hOflat : O ⊆ chartFlatDomain i W := preimage_chartUnflatten_subset hQ hVW
  have hOo : IsOpen O := isOpen_preimage_chartUnflatten hQ hW hγ.continuousOn hV hVW
  have hOm : MeasurableSet O := hOo.measurableSet
  have hmap : Measure.map Ψ (volume.restrict O) = volume.restrict V :=
    map_restrict_preimage_chartUnflatten hQ hW hγd hV.measurableSet hVW
  have hΨm : AEMeasurable Ψ (volume.restrict O) :=
    aemeasurable_chartUnflatten hQ hW hγd hV.measurableSet hVW
  have hcv : ∀ g : Vec d → ℝ, ∫ y in O, g (Ψ y) = ∫ x in V, g x :=
    setIntegral_preimage_chartUnflatten hQ hW hγd hV.measurableSet hVW
  have hint : ∀ g : Vec d → ℝ, IntegrableOn g V → IntegrableOn (fun y => g (Ψ y)) O := fun g hg =>
    (integrableOn_preimage_chartUnflatten_iff hQ hW hγd hV.measurableSet hVW g).2 hg
  set C := 2 * (1 + d * M ^ 2)
  set G : Vec d → Vec d := fun y => (chartUnflattenJacobian Q i γ y)ᵀ *ᵥ Du (Ψ y) with hGdef
  obtain ⟨hu1, hu2, hu3, v, hv, hv1, hv2⟩ := hu
  -- `L²` of `u ∘ Ψ` and of the new gradient
  have hmemu : MemLp (fun y => u (Ψ y)) 2 (volume.restrict O) := by
    have h := hu1
    rw [← hmap] at h
    exact h.comp_of_map hΨm
  have hmemDu : MemLp (fun y => Du (Ψ y)) 2 (volume.restrict O) := by
    have h := hu2
    rw [← hmap] at h
    exact h.comp_of_map hΨm
  set w : Vec d → Vec d := fun y => Q *ᵥ Du (Ψ y) with hwdef
  have hw : MemLp w 2 (volume.restrict O) :=
    (Matrix.toLin' Q).toContinuousLinearMap.comp_memLp' hmemDu
  set s : Vec d → Vec d := fun y k => shearSlope i γ k (coordsExcept i y) with hsdef
  have hcW : ∀ k, ContinuousOn (shearSlope i γ k) W := fun k =>
    (hγ.continuousOn_fderiv_of_isOpen hW le_rfl).clm_apply continuousOn_const
  have hs : AEStronglyMeasurable s (volume.restrict O) :=
    (continuousOn_pi.2 fun k => ((hcW k).comp (continuous_coordsExcept i).continuousOn
      fun _ hy => hy).mono hOflat).aestronglyMeasurable hOm
  have hG : G = fun y => w y + w y i • s y := funext fun y => by
    funext k
    simp only [hGdef, hwdef, hsdef, chartUnflattenJacobian, Matrix.transpose_mul,
      Matrix.transpose_transpose, ← Matrix.mulVec_mulVec, shearMatrix_transpose_mulVec_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hmemG : MemLp G 2 (volume.restrict O) := by
    rw [hG]
    refine hw.add (MemLp.of_le_mul (c := M) (MemLp.eval hw i)
      ((MemLp.eval hw i).aestronglyMeasurable.smul hs) (ae_restrict_of_forall_mem hOm fun y hy => ?_))
    have hy' : coordsExcept i y ∈ W := hOflat hy
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM i _ hy')
    rw [norm_smul, mul_comm]
    refine mul_le_mul_of_nonneg_right ((pi_norm_le_iff_of_nonneg hM0).2 fun k => ?_)
      (norm_nonneg _)
    rw [Real.norm_eq_abs]
    exact hM k _ hy'
  -- the approximants
  have hΨc : ∀ y ∈ chartFlatDomain i W, ContDiffAt ℝ 1 Ψ y := fun y hy =>
    (Matrix.toLin' Qᵀ).toContinuousLinearMap.contDiff.contDiffAt.comp y
      (contDiffAt_chartShear (hγ.contDiffAt (hW.mem_nhds hy)))
  have hχ : ∀ n, ContDiff ℝ 1 (fun y => v n (Ψ y)) ∧ HasCompactSupport (fun y => v n (Ψ y)) ∧
      tsupport (fun y => v n (Ψ y)) ⊆ O := fun n => by
    obtain ⟨h1, h2, h3⟩ := contDiff_comp_of_leftInverse ((hv n).1.of_le (by exact_mod_cast le_top))
      (hv n).2.1 (f := Ψ) (g := chartFlatten Q i γ) (chartFlatten_chartUnflatten hQ i γ)
      (continuousOn_chartFlatten Q hγ.continuousOn) ((hv n).2.2.trans hVW) (fun x hx => by
        obtain ⟨z, hz, rfl⟩ := hx
        exact hΨc _ (mapsTo_chartFlatten Q i γ W (hVW ((hv n).2.2 hz))))
    refine ⟨h1, h2, h3.trans ?_⟩
    rw [hOdef, ← chartFlatten_image_eq_preimage hQ]
    exact image_mono (hv n).2.2
  have happ : ∀ n : ℕ, ∃ ζ : Vec d → ℝ, IsSpatialTest O ζ ∧
      ∫ x in O, (ζ x - v n (Ψ x)) ^ 2 ≤ 1 / ((n : ℝ) + 1) ∧
      ∫ x in O, euclideanSq (gradient ζ x - gradient (fun y => v n (Ψ y)) x) ≤
        1 / ((n : ℝ) + 1) := fun n =>
    exists_isSpatialTest_near_of_contDiff_one hOo (hχ n).1 (hχ n).2.1 (hχ n).2.2 (by positivity)
  choose ζ hζ hζ0 hζ1 using happ
  refine ⟨hmemu, hmemG, hu3.comp_chartUnflatten hQ hW hγ hV hVW, ζ, hζ, ?_, ?_⟩
  · have hb : ∀ n : ℕ, ∫ x in O, (ζ n x - u (Ψ x)) ^ 2 ≤
        2 * (1 / ((n : ℝ) + 1)) + 2 * ∫ x in V, (v n x - u x) ^ 2 := fun n => by
      have hI1 : IntegrableOn (fun x => (ζ n x - v n (Ψ x)) ^ 2) O :=
        ((((hζ n).memLp_two (volume.restrict O)).sub
          ((hχ n).1.continuous.memLp_of_hasCompactSupport (hχ n).2.1)).integrable_sq)
      have hI2 : IntegrableOn (fun x => (v n (Ψ x) - u (Ψ x)) ^ 2) O :=
        hint (fun x => (v n x - u x) ^ 2) (((hv n).memLp_two _).sub hu1).integrable_sq
      calc ∫ x in O, (ζ n x - u (Ψ x)) ^ 2 ≤
            ∫ x in O, (2 * (ζ n x - v n (Ψ x)) ^ 2 + 2 * (v n (Ψ x) - u (Ψ x)) ^ 2) :=
            integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
              ((hI1.const_mul 2).add (hI2.const_mul 2)) (Eventually.of_forall fun x => by
                nlinarith [sq_nonneg (ζ n x - 2 * v n (Ψ x) + u (Ψ x))])
        _ = 2 * (∫ x in O, (ζ n x - v n (Ψ x)) ^ 2) +
            2 * ∫ x in O, (v n (Ψ x) - u (Ψ x)) ^ 2 := by
            rw [integral_add (hI1.const_mul 2) (hI2.const_mul 2), integral_const_mul,
              integral_const_mul]
        _ ≤ 2 * (1 / ((n : ℝ) + 1)) + 2 * ∫ x in V, (v n x - u x) ^ 2 := by
            rw [hcv (fun x => (v n x - u x) ^ 2)]
            linarith [hζ0 n]
    refine squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) hb ?_
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2).add (hv1.const_mul 2)
  · have hgrad : ∀ n, ∀ y ∈ O, gradient (fun x => v n (Ψ x)) y =
        (chartUnflattenJacobian Q i γ y)ᵀ *ᵥ gradient (v n) (Ψ y) := fun n y hy =>
      gradient_comp_of_hasFDerivAt ((hv n).differentiable _)
        (hasFDerivAt_chartUnflatten_of_mem hW hγd (hOflat hy))
    have hb : ∀ n : ℕ, ∫ x in O, euclideanSq (gradient (ζ n) x - G x) ≤
        2 * (1 / ((n : ℝ) + 1)) + 2 * C * ∫ x in V, euclideanSq (gradient (v n) x - Du x) :=
        fun n => by
      have hI1 : IntegrableOn
          (fun x => euclideanSq (gradient (ζ n) x - gradient (fun y => v n (Ψ y)) x)) O :=
        integrable_euclideanSq_of_memLp (((hζ n).memLp_gradient _).sub
          ((continuous_pi fun k => continuous_coordinateDerivative (hχ n).1 k).memLp_of_hasCompactSupport
            (hasCompactSupport_gradient_of_contDiff (hχ n).2.1)))
      have hI2 : IntegrableOn (fun x => euclideanSq (gradient (v n) (Ψ x) - Du (Ψ x))) O :=
        hint (fun x => euclideanSq (gradient (v n) x - Du x))
          (integrable_euclideanSq_of_memLp (((hv n).memLp_gradient _).sub hu2))
      calc ∫ x in O, euclideanSq (gradient (ζ n) x - G x) ≤
            ∫ x in O, (2 * euclideanSq (gradient (ζ n) x - gradient (fun y => v n (Ψ y)) x) +
              2 * C * euclideanSq (gradient (v n) (Ψ x) - Du (Ψ x))) :=
            integral_mono_of_nonneg (Eventually.of_forall fun x => euclideanSq_nonneg_flat _)
              ((hI1.const_mul 2).add (hI2.const_mul (2 * C)))
              (ae_restrict_of_forall_mem hOm fun x hx => by
                have h1 := euclideanSq_add_le
                  (gradient (ζ n) x - gradient (fun y => v n (Ψ y)) x)
                  (gradient (fun y => v n (Ψ y)) x - G x)
                rw [sub_add_sub_cancel] at h1
                have h2 : euclideanSq (gradient (fun y => v n (Ψ y)) x - G x) ≤
                    C * euclideanSq (gradient (v n) (Ψ x) - Du (Ψ x)) := by
                  rw [hgrad n x hx, hGdef, ← Matrix.mulVec_sub]
                  exact euclideanSq_chartUnflattenJacobian_transpose_mulVec_le hQ
                    (fun k => hM k _ (hOflat hx)) _
                nlinarith)
        _ = 2 * (∫ x in O, euclideanSq (gradient (ζ n) x - gradient (fun y => v n (Ψ y)) x)) +
            2 * C * ∫ x in O, euclideanSq (gradient (v n) (Ψ x) - Du (Ψ x)) := by
            rw [integral_add (hI1.const_mul 2) (hI2.const_mul (2 * C)), integral_const_mul,
              integral_const_mul]
        _ ≤ 2 * (1 / ((n : ℝ) + 1)) + 2 * C * ∫ x in V, euclideanSq (gradient (v n) x - Du x) := by
            rw [hcv (fun x => euclideanSq (gradient (v n) x - Du x))]
            linarith [hζ1 n]
    refine squeeze_zero (fun n => integral_nonneg fun x => euclideanSq_nonneg_flat _) hb ?_
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2).add (hv2.const_mul (2 * C))

end QSH
