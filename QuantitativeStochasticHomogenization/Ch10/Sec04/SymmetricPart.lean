import QuantitativeStochasticHomogenization.Ch10.Sec01.GeneralCoefficients
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakLocalization
import QuantitativeStochasticHomogenization.AppD.DerivativeCommutation

/-!
# The symmetric part of a constant matrix in a weak divergence equation

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 10.4, the passage from the (possibly nonsymmetric) homogenized matrix `ā` to its symmetric
part: if `u` has the weak gradient `g` in `U` and `A` is a constant matrix, then
`∇·(A g) = 0` weakly in `U` if and only if `∇·((sym A) g) = 0` weakly in `U`
(`hasWeakDivergence_mulVec_iff_symmetricPart`).

The antisymmetric part `M` of `A` does not contribute: for a test function `ψ`,
`∫_U Mg·∇ψ = Σ_{ij} M_ij ∫ ∂_j u ∂_i ψ = -Σ_{ij} M_ij ∫ u ∂_j∂_i ψ = 0`, because `∂_iψ` is again a
test function and `∂_j∂_iψ` is symmetric in `(i, j)`
(`integral_dot_mulVec_gradient_eq_zero_of_transpose_eq_neg`).

The bounds of the symmetric part follow from those of `A`: it is a symmetric matrix with
`|ξ|² ≤ ξ·(sym A)ξ` if `|ξ|² ≤ ξ·Aξ` (`euclideanSq_le_dot_symmetricPart_mulVec`) and
`ξ·(sym A)ξ ≤ Λ|ξ|²` if `|Aξ| ≤ Λ|ξ|` (`dot_symmetricPart_mulVec_le`), which is the form of the
hypotheses of the interior estimates, multipliers and Meyers estimates for constant symmetric
matrices.
-/

open MeasureTheory
open scoped ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem gradient_apply_eq (ψ : Vec d → ℝ) (x : Vec d) (i : Fin d) :
    gradient ψ x i = coordinateDerivative i ψ x := rfl

private theorem dot_mulVec_eq_double_sum_aux (B : Mat d) (v w : Vec d) :
    dot (B.mulVec v) w = ∑ i, ∑ j, B i j * (v j * w i) := by
  unfold dot
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem dot_eq_dotProduct_aux (x y : Vec d) : dot x y = x ⬝ᵥ y := rfl

theorem antisymmetricPart_transpose (A : Mat d) :
    (antisymmetricPart A).transpose = -antisymmetricPart A := by
  unfold antisymmetricPart
  rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose, ← smul_neg,
    neg_sub]

/-- Every entry of `B g` is locally integrable on `U` when `g` is a weak gradient on `U`. -/
theorem locallyIntegrableOn_mulVec_apply {U : Set (Vec d)} {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hu : HasWeakGradient U u g) (B : Mat d) (i : Fin d) :
    LocallyIntegrableOn (fun x => (B.mulVec (g x)) i) U volume := by
  have h : (fun x => (B.mulVec (g x)) i) = ∑ j, fun x => B i j * g x j := by
    funext x
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply]
  rw [h]
  refine Finset.sum_induction _ (fun f : Vec d → ℝ => LocallyIntegrableOn f U volume)
    (fun a b ha hb => ha.add hb) ?_ fun j _ => ?_
  · exact (integrable_zero _ _ _).locallyIntegrable.locallyIntegrableOn _
  · exact (hu j).2.1.smul (B i j)

/-- The pairing of `B g` with the gradient of a test function is integrable on `U`. -/
theorem integrableOn_dot_mulVec_gradient {U : Set (Vec d)} {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hu : HasWeakGradient U u g) (B : Mat d) {ψ : Vec d → ℝ} (hψ : IsSpatialTest U ψ) :
    IntegrableOn (fun x => dot (B.mulVec (g x)) (gradient ψ x)) U volume := by
  simp_rw [dot_mulVec_eq_double_sum_aux, gradient_apply_eq]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  exact Integrable.const_mul
    (integrableOn_mul_spatialTest (hu j).2.1 (isSpatialTest_coordinateDerivative hψ i)) (B i j)

/-- **A constant antisymmetric matrix does not contribute**: for `u` with weak gradient `g` in `U`,
`M` with `Mᵀ = -M` and a test function `ψ`, `∫_U Mg·∇ψ = 0`. -/
theorem integral_dot_mulVec_gradient_eq_zero_of_transpose_eq_neg {U : Set (Vec d)}
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hu : HasWeakGradient U u g) {M : Mat d}
    (hM : M.transpose = -M) {ψ : Vec d → ℝ} (hψ : IsSpatialTest U ψ) :
    ∫ x in U, dot (M.mulVec (g x)) (gradient ψ x) = 0 := by
  have hint : ∀ i j, IntegrableOn (fun x => g x j * coordinateDerivative i ψ x) U volume :=
    fun i j => integrableOn_mul_spatialTest (hu j).2.1 (isSpatialTest_coordinateDerivative hψ i)
  have hc : ∀ i j, ∫ x in U, g x j * coordinateDerivative i ψ x =
      -∫ x in U, u x * coordinateDerivative j (coordinateDerivative i ψ) x := fun i j => by
    have h := (hu j).2.2 (coordinateDerivative i ψ) (isSpatialTest_coordinateDerivative hψ i)
    beta_reduce at h
    linarith
  have hsymm : ∀ i j, ∫ x in U, g x j * coordinateDerivative i ψ x =
      ∫ x in U, g x i * coordinateDerivative j ψ x := fun i j => by
    rw [hc i j, hc j i, coordinateDerivative_comm hψ.1 j i]
  have e : ∫ x in U, dot (M.mulVec (g x)) (gradient ψ x) =
      ∑ i, ∑ j, M i j * ∫ x in U, g x j * coordinateDerivative i ψ x := by
    simp_rw [dot_mulVec_eq_double_sum_aux, gradient_apply_eq]
    rw [integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => Integrable.const_mul (hint i j) (M i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => Integrable.const_mul (hint i j) (M i j)]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have hM' : ∀ i j, M j i = -M i j := fun i j => by
    have h := congrFun (congrFun hM i) j
    simpa using h
  rw [e]
  set S := ∑ i, ∑ j, M i j * ∫ x in U, g x j * coordinateDerivative i ψ x with hS
  have h2 : S = -S := by
    calc S = ∑ j, ∑ i, M i j * ∫ x in U, g x j * coordinateDerivative i ψ x := Finset.sum_comm
      _ = ∑ i, ∑ j, -(M i j * ∫ x in U, g x j * coordinateDerivative i ψ x) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hM' i j, hsymm i j]
          ring
      _ = -S := by
          rw [hS, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_neg_distrib _
  linarith

/-- **The symmetric part of `A` gives the same weak divergence equation as `A`.** If `u` has the
weak gradient `g` in `U` and `A` is a constant matrix, then `∇·(A g) = 0` weakly in `U` if and only
if `∇·((sym A) g) = 0` weakly in `U`. -/
theorem hasWeakDivergence_mulVec_iff_symmetricPart {U : Set (Vec d)} {u : Vec d → ℝ}
    {g : Vec d → Vec d} (hu : HasWeakGradient U u g) (A : Mat d) :
    HasWeakDivergence U (fun x => A.mulVec (g x)) (fun _ => 0) ↔
      HasWeakDivergence U (fun x => (symmetricPart A).mulVec (g x)) (fun _ => 0) := by
  have key : ∀ ψ, IsSpatialTest U ψ → ∫ x in U, dot (A.mulVec (g x)) (gradient ψ x) =
      ∫ x in U, dot ((symmetricPart A).mulVec (g x)) (gradient ψ x) := by
    intro ψ hψ
    have h1 := integrableOn_dot_mulVec_gradient hu (symmetricPart A) hψ
    have h2 := integrableOn_dot_mulVec_gradient hu (antisymmetricPart A) hψ
    have h3 := integral_dot_mulVec_gradient_eq_zero_of_transpose_eq_neg hu
      (antisymmetricPart_transpose A) hψ
    have hsplit : (fun x => dot (A.mulVec (g x)) (gradient ψ x)) = fun x =>
        dot ((symmetricPart A).mulVec (g x)) (gradient ψ x) +
          dot ((antisymmetricPart A).mulVec (g x)) (gradient ψ x) := by
      funext x
      have hA : A.mulVec (g x) =
          (symmetricPart A).mulVec (g x) + (antisymmetricPart A).mulVec (g x) := by
        rw [← Matrix.add_mulVec, symmetricPart_add_antisymmetricPart]
      rw [hA]
      simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hsplit, integral_add h1 h2, h3, add_zero]
  constructor
  · intro h
    exact ⟨fun i => locallyIntegrableOn_mulVec_apply hu _ i, h.2.1, fun ψ hψ => by
      rw [← key ψ hψ]
      exact h.2.2 ψ hψ⟩
  · intro h
    exact ⟨fun i => locallyIntegrableOn_mulVec_apply hu _ i, h.2.1, fun ψ hψ => by
      rw [key ψ hψ]
      exact h.2.2 ψ hψ⟩

/-- `|ξ|² ≤ ξ·(sym A)ξ` if `|ξ|² ≤ ξ·Aξ`. -/
theorem euclideanSq_le_dot_symmetricPart_mulVec {A : Mat d}
    (hA : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (A.mulVec ξ)) (ξ : Vec d) :
    euclideanSq ξ ≤ dot ξ ((symmetricPart A).mulVec ξ) := by
  rw [dot_eq_dotProduct_aux, dotProduct_symmetricPart_self, ← dot_eq_dotProduct_aux]
  exact hA ξ

/-- `ξ·(sym A)ξ = ξ·Aξ`. -/
theorem dot_symmetricPart_mulVec (A : Mat d) (ξ : Vec d) :
    dot ξ ((symmetricPart A).mulVec ξ) = dot ξ (A.mulVec ξ) := by
  rw [dot_eq_dotProduct_aux, dot_eq_dotProduct_aux]
  exact dotProduct_symmetricPart_self A ξ

/-- `ξ·(sym A)ξ ≤ Λ|ξ|²` if `|Aξ| ≤ Λ|ξ|`. -/
theorem dot_symmetricPart_mulVec_le {A : Mat d} {Λ : ℝ}
    (hA : ∀ ξ : Vec d, euclideanNorm (A.mulVec ξ) ≤ Λ * euclideanNorm ξ) (ξ : Vec d) :
    dot ξ ((symmetricPart A).mulVec ξ) ≤ Λ * euclideanSq ξ := by
  calc dot ξ ((symmetricPart A).mulVec ξ) = dot ξ (A.mulVec ξ) := dot_symmetricPart_mulVec A ξ
    _ ≤ euclideanNorm ξ * euclideanNorm (A.mulVec ξ) := dot_le_euclideanNorm_mul _ _
    _ ≤ euclideanNorm ξ * (Λ * euclideanNorm ξ) :=
        mul_le_mul_of_nonneg_left (hA ξ) (Real.sqrt_nonneg _)
    _ = Λ * euclideanSq ξ := by rw [← euclideanNorm_mul_self]; ring

end QSH
