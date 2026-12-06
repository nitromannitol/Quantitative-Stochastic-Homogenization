import QuantitativeStochasticHomogenization.Ch05.Sec02.WhiteNoiseL2

/-!
# Vector white noise

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 5.1, Definition 5.5 (`IsVectorWhiteNoise`) and Exercise 5.6 (`exists_isVectorWhiteNoise`).
A vector white noise on `ℝᵈ` with covariance matrix `Q ∈ ℝⁿˣⁿ` is a family of real random
variables `W(f)`, `f ∈ L²(ℝᵈ; ℝⁿ)`, which is linear almost surely and such that `W(f)` is a
centered Gaussian of variance `∫ f · Q f`. It is built from one Gaussian linear family on the
Hilbert space `L²(ℝᵈ; ℝⁿ)` and a square root of `Q`.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal

noncomputable section

namespace QSH.WhiteNoise

/-- A vector white noise on `ℝᵈ` with values in `ℝⁿ` and covariance matrix `Q` (Definition 5.5):
a family of real random variables `W f`, `f ∈ L²(ℝᵈ; ℝⁿ)`, which is linear almost surely, the
exceptional set depending on the scalar and the functions, and such that `W f` is a centered
Gaussian of variance `∫ f · Q f`. As in `IsScalarWhiteNoise`, each `W f` is measurable. For
a nonnegative matrix `Q` the integral is nonnegative, so the variance is its value. -/
def IsVectorWhiteNoise {Ω : Type*} [MeasurableSpace Ω] (d n : ℕ) (P : Measure Ω)
    [IsProbabilityMeasure P] (Q : Matrix (Fin n) (Fin n) ℝ)
    (W : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume : Measure (Fin d → ℝ)) → Ω → ℝ) : Prop :=
  (∀ f, Measurable (W f)) ∧
  (∀ (a : ℝ) f g, W (a • f + g) =ᵐ[P] a • W f + W g) ∧
  (∀ f, P.map (W f) =
    gaussianReal 0 (∫ x, inner ℝ (f x) (Matrix.toEuclideanLin Q (f x))).toNNReal)

private theorem inner_toEuclideanLin_conjTranspose_mul_self {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ y (Matrix.toEuclideanLin (Bᴴ * B) y) = ‖Matrix.toEuclideanLin B y‖ ^ 2 := by
  rw [toLpLin_mul 2 2 2 Bᴴ B, LinearMap.comp_apply,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]

open scoped MatrixOrder Matrix.Norms.L2Operator in
private theorem exists_eq_conjTranspose_mul_self {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) : ∃ B : Matrix (Fin n) (Fin n) ℝ, Q = Bᴴ * B :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.nonneg_iff_posSemidef.2 hQ)

/-- Existence of a vector white noise with a given nonnegative symmetric covariance matrix
(Exercise 5.6), on a Gaussian product probability space. -/
theorem exists_isVectorWhiteNoise (d n : ℕ) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) :
    ∃ (ι : Type) (W : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume : Measure (Fin d → ℝ)) →
        (ι → ℝ) → ℝ), IsVectorWhiteNoise d n (gaussSeq ι) Q W := by
  obtain ⟨B, rfl⟩ := exists_eq_conjTranspose_mul_self hQ
  obtain ⟨ι, W₀, hW₀⟩ := exists_whiteNoise (E := Lp (EuclideanSpace ℝ (Fin n)) 2
    (volume : Measure (Fin d → ℝ))) 1
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)
  let T : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume : Measure (Fin d → ℝ)) →ₗ[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) 2 (volume : Measure (Fin d → ℝ)) :=
    L.compLpₗ 2 volume
  refine ⟨ι, fun f => W₀ (T f), fun f => (Lp.stronglyMeasurable (W₀ (T f))).measurable, ?_, ?_⟩
  · intro a f g
    change ⇑(W₀ (T (a • f + g))) =ᵐ[gaussSeq ι] a • ⇑(W₀ (T f)) + ⇑(W₀ (T g))
    rw [map_add, map_smul, map_add, map_smul]
    filter_upwards [Lp.coeFn_add (a • W₀ (T f)) (W₀ (T g)), Lp.coeFn_smul a (W₀ (T f))]
      with ω h₁ h₂
    simp only [Pi.add_apply, Pi.smul_apply] at h₁ h₂ ⊢
    rw [h₁, h₂]
  · intro f
    refine (hW₀ (T f)).trans ?_
    congr 1
    have h : ∫ x, inner ℝ (f x) (Matrix.toEuclideanLin (Bᴴ * B) (f x)) = ‖T f‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ContinuousLinearMap.coeFn_compLp L f] with x hx
      rw [inner_toEuclideanLin_conjTranspose_mul_self, ← real_inner_self_eq_norm_sq]
      change _ = inner ℝ ((L.compLp f) x) ((L.compLp f) x)
      rw [hx]
      rfl
    rw [h]
    ext
    simp

end QSH.WhiteNoise
