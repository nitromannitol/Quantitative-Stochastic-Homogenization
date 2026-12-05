import QuantitativeStochasticHomogenization.Ch11.Sec02.MuDerivative
import QuantitativeStochasticHomogenization.Ch11.Sec03.EffectiveLagrangianConvexity

/-!
# Comparing gradients through values

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.4, proof of Lemma 11.11, Step 2.

Two convex functions with the same quadratic (Bregman) bounds at `p` have close gradients at `p`
as soon as their values are close at `p` and at the points `p + η e_k`.  Indeed, if
`0 ≤ f(p + η e_k) - f(p) - η ∂ₖf(p) ≤ (A / 2) η²` for `f = f₁, f₂`, and
`|f₁ - f₂| ≤ B` at `p` and at `p + η e_k`, then
`η |∂ₖf₁(p) - ∂ₖf₂(p)| ≤ 2 B + (A / 2) η²`, and hence
`|D f₁(p) - D f₂(p)| ≤ √d (2 B / η + (A / 2) η)`.

* `euclideanNorm_gradient_sub_le`: this comparison for abstract functions;
* `euclideanNorm_gradient_mu_sub_effLagrangian_le`: the comparison of `D_p μ(U, p)` with
  `D L̄(p)`, with `A = Λ³ + Λ²`, from the expansion (11.28) of `μ(U, ·)` and the quadratic
  bounds of `L̄`;
* `euclideanNorm_gradient_coarseLagrangian_sub_effLagrangian_le`: the comparison of
  `D L̄_{□ₙ}(p)` with `D L̄(p)`, with `A = Λ²`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

private lemma euclideanNorm_le_sqrt_mul_of_abs_le' {v : Vec d} {M : ℝ} (h : ∀ l, |v l| ≤ M) :
    euclideanNorm v ≤ Real.sqrt d * M := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    simp [euclideanNorm, euclideanSq, dot]
  have hM : 0 ≤ M := (abs_nonneg _).trans (h ⟨0, hd⟩)
  have hsq : euclideanSq v ≤ d * M ^ 2 := by
    unfold euclideanSq dot
    calc ∑ l, v l * v l ≤ ∑ _l : Fin d, M ^ 2 := Finset.sum_le_sum fun l _ => by
          have := h l
          nlinarith [abs_nonneg (v l), sq_abs (v l)]
      _ = d * M ^ 2 := by simp
  calc euclideanNorm v ≤ Real.sqrt (d * M ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt d * M := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hM]

private lemma euclideanSq_smul_unitVector (η : ℝ) (k : Fin d) :
    euclideanSq (η • unitVector k) = η ^ 2 := by
  simp [euclideanSq, dot, unitVector, Pi.single_apply, sq]

/-- **Gradients from values**: if `f₁` and `f₂` both satisfy
`0 ≤ f(p + η e_k) - f(p) - η ∂ₖf(p) ≤ (A / 2) η²` for every `k`, and `|f₁ - f₂| ≤ B` at `p` and
at every `p + η e_k`, then `|D f₁(p) - D f₂(p)| ≤ √d (2 B / η + (A / 2) η)`. -/
theorem euclideanNorm_gradient_sub_le {f₁ f₂ : Vec d → ℝ} {p : Vec d} {A η B : ℝ}
    (hη : 0 < η)
    (h₁ : ∀ k : Fin d, 0 ≤ f₁ (p + η • unitVector k) - f₁ p - η * gradient f₁ p k ∧
      f₁ (p + η • unitVector k) - f₁ p - η * gradient f₁ p k ≤ A / 2 * η ^ 2)
    (h₂ : ∀ k : Fin d, 0 ≤ f₂ (p + η • unitVector k) - f₂ p - η * gradient f₂ p k ∧
      f₂ (p + η • unitVector k) - f₂ p - η * gradient f₂ p k ≤ A / 2 * η ^ 2)
    (hp : |f₁ p - f₂ p| ≤ B) (hk : ∀ k : Fin d, |f₁ (p + η • unitVector k) -
      f₂ (p + η • unitVector k)| ≤ B) :
    euclideanNorm (gradient f₁ p - gradient f₂ p) ≤ Real.sqrt d * (2 * B / η + A / 2 * η) := by
  refine euclideanNorm_le_sqrt_mul_of_abs_le' fun k => ?_
  obtain ⟨a1, a2⟩ := h₁ k
  obtain ⟨b1, b2⟩ := h₂ k
  obtain ⟨c1, c2⟩ := abs_le.mp hp
  obtain ⟨e1, e2⟩ := abs_le.mp (hk k)
  have hM : η * (2 * B / η + A / 2 * η) = 2 * B + A / 2 * η ^ 2 := by
    field_simp
  have key : |η * (gradient f₁ p k - gradient f₂ p k)| ≤ η * (2 * B / η + A / 2 * η) := by
    rw [hM, abs_le]
    constructor <;> nlinarith
  rw [abs_mul, abs_of_pos hη] at key
  simpa using le_of_mul_le_mul_left key hη

/-- The quadratic bounds of `μ(U, ·)` at `p` in the direction `η e_k`, with `A = Λ³ + Λ²`. -/
private lemma mu_directional_bounds [NeZero d] (L : Lagrangian d Λ K) {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) (p : Vec d) (η : ℝ) (k : Fin d) :
    0 ≤ L.mu U (p + η • unitVector k) - L.mu U p - η * gradient (L.mu U) p k ∧
      L.mu U (p + η • unitVector k) - L.mu U p - η * gradient (L.mu U) p k ≤
        Λ ^ 3 / 2 * η ^ 2 := by
  obtain ⟨v, g, hv⟩ := Lagrangian.exists_isMinimizer L hUb hU0 p
  obtain ⟨b1, b2⟩ := hv.mu_sub_sub_dot_bounds hUb hU0 (p + η • unitVector k)
  rw [← hv.gradient_mu hUb hU0, add_sub_cancel_left, dot_smul_unitVector,
    euclideanSq_smul_unitVector] at b1 b2
  exact ⟨by nlinarith, b2⟩

/-- `Λ ≥ 0` as soon as `d ≥ 1`, by the lower midpoint bound of `L`. -/
private lemma zero_le_of_pos' (L : Lagrangian d Λ K) (hd : 0 < d) : 0 ≤ Λ := by
  have h1 := L.quarter_le_midpoint (unitVector ⟨0, hd⟩) 0 0
  have h2 := L.midpoint_le (unitVector ⟨0, hd⟩) 0 0
  have e : euclideanSq (unitVector (⟨0, hd⟩ : Fin d) - 0) = 1 := by
    simp [euclideanSq, dot, unitVector, Pi.single_apply]
  rw [e] at h1 h2
  linarith

/-- **Comparison of `D_p μ(U, p)` with `D L̄(p)`**: if `|μ(U, q) - L̄(q)| ≤ B` for `q = p` and
`q = p + η e_k` (all `k`), then
`|D_p μ(U, p) - D L̄(p)| ≤ √d (2 B / η + ((Λ³ + Λ²) / 2) η)`. -/
theorem euclideanNorm_gradient_mu_sub_effLagrangian_le (L : Lagrangian d Λ K)
    {U : Set (Vec d)} (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) (hK : 1 ≤ K)
    {P : Measure (Lagrangian d Λ K)} (hP : LagrangianLawHypotheses P) {p : Vec d} {η B : ℝ}
    (hη : 0 < η) (hp : |L.mu U p - effLagrangian P p| ≤ B)
    (hk : ∀ k : Fin d,
      |L.mu U (p + η • unitVector k) - effLagrangian P (p + η • unitVector k)| ≤ B) :
    euclideanNorm (gradient (L.mu U) p - gradient (effLagrangian P) p) ≤
      Real.sqrt d * (2 * B / η + (Λ ^ 3 + Λ ^ 2) / 2 * η) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [euclideanNorm, euclideanSq, dot]
  have : NeZero d := ⟨hd.ne'⟩
  have hΛ := zero_le_of_pos' L hd
  have h3 : 0 ≤ Λ ^ 3 := pow_nonneg hΛ 3
  have h2 : 0 ≤ Λ ^ 2 := sq_nonneg Λ
  refine euclideanNorm_gradient_sub_le hη (fun k => ?_) (fun k => ?_) hp hk
  · obtain ⟨a1, a2⟩ := mu_directional_bounds L hUb hU0 p η k
    refine ⟨a1, a2.trans ?_⟩
    nlinarith [sq_nonneg η]
  · obtain ⟨b1, b2⟩ := effLagrangian_quadratic_bounds hK hP p (p + η • unitVector k)
    rw [add_sub_cancel_left, dot_smul_unitVector, euclideanSq_smul_unitVector] at b1 b2
    refine ⟨by nlinarith [sq_nonneg η], b2.trans ?_⟩
    nlinarith [sq_nonneg η]

/-- **Comparison of `D L̄_{□ₙ}(p)` with `D L̄(p)`**: if `|L̄_{□ₙ}(q) - L̄(q)| ≤ B` for `q = p` and
`q = p + η e_k` (all `k`), then
`|D L̄_{□ₙ}(p) - D L̄(p)| ≤ √d (2 B / η + (Λ² / 2) η)`. -/
theorem euclideanNorm_gradient_coarseLagrangian_sub_effLagrangian_le
    {P : Measure (Lagrangian d Λ K)} (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (n : ℕ)
    {p : Vec d} {η B : ℝ} (hη : 0 < η)
    (hp : |coarseLagrangian P (triadicCube d n) p - effLagrangian P p| ≤ B)
    (hk : ∀ k : Fin d, |coarseLagrangian P (triadicCube d n) (p + η • unitVector k) -
      effLagrangian P (p + η • unitVector k)| ≤ B) :
    euclideanNorm (gradient (coarseLagrangian P (triadicCube d n)) p -
        gradient (effLagrangian P) p) ≤
      Real.sqrt d * (2 * B / η + Λ ^ 2 / 2 * η) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [euclideanNorm, euclideanSq, dot]
  have : NeZero d := ⟨hd.ne'⟩
  refine euclideanNorm_gradient_sub_le hη (fun k => ?_) (fun k => ?_) hp hk
  · obtain ⟨a1, a2⟩ := coarseLagrangian_quadratic_bounds hP n p (p + η • unitVector k)
    rw [add_sub_cancel_left, dot_smul_unitVector, euclideanSq_smul_unitVector] at a1 a2
    refine ⟨by nlinarith [sq_nonneg η], a2⟩
  · obtain ⟨b1, b2⟩ := effLagrangian_quadratic_bounds hK hP p (p + η • unitVector k)
    rw [add_sub_cancel_left, dot_smul_unitVector, euclideanSq_smul_unitVector] at b1 b2
    exact ⟨by nlinarith [sq_nonneg η], b2⟩

end QSH
