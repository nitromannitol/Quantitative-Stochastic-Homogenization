import QuantitativeStochasticHomogenization.Front.Assumptions

/-!
# A symmetric elliptic matrix linearizing a monotone map

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.4, Lemma 11.12, equation (11.74).

Let `Λ₀ ≥ 1` and let `ξ, b ∈ ℝ^d` satisfy `b·ξ ≥ |ξ|²` and `|b| ≤ Λ₀|ξ|`; in particular
`ξ = 0` forces `b = 0`. With `μ = 2Λ₀² + 1/2` and `(x ⊗ y)ᵢⱼ = xᵢ yⱼ`, put, for `ξ ≠ 0`,
```
A = 2 [ μ (I - ξ⊗ξ/|ξ|²) + (b⊗ξ + ξ⊗b)/|ξ|² - (b·ξ) ξ⊗ξ/|ξ|⁴ ],
```
and `A = I` for `ξ = 0`. Then `A` is symmetric, `A ξ = 2b`, and
`|η|² ≤ η·Aη ≤ (2Λ₀+1)² |η|²` for every `η`.

The lower bound is obtained by writing `η = w + uξ` with `w ⊥ ξ`: then
`η·Aη = 2 [ μ|w|² + (b·ξ) u² + 2u (b·w) ]`, with `(b·w)² ≤ |b|²|w|² ≤ Λ₀²|ξ|²|w|²`, and the
cross term is absorbed by the squares `|w|²` and `u²|ξ|²`. The upper bound is similar.

* `linearizationMatrix`: the matrix `A`.
* `linearizationMatrix_transpose`: `A` is symmetric.
* `linearizationMatrix_mulVec`: `A ξ = 2b`.
* `linearizationMatrix_elliptic`: the two-sided bound with constant `(2Λ₀+1)²`, in the form of
  `CoefficientField.elliptic`.
* `measurable_linearizationMatrix`: `A` is a measurable function of `(ξ, b)`.
* `abs_linearizationMatrix_apply_le`: the entries of `A` are bounded by `(2Λ₀+1)²`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The linearizing matrix** of (11.74): for `ξ ≠ 0`,
`2 [ μ (I - ξ⊗ξ/|ξ|²) + (b⊗ξ + ξ⊗b)/|ξ|² - (b·ξ) ξ⊗ξ/|ξ|⁴ ]` with `μ = 2Λ₀² + 1/2`, and the
identity matrix for `ξ = 0`. -/
def linearizationMatrix (Λ₀ : ℝ) (ξ b : Vec d) : Mat d :=
  if ξ = 0 then 1 else
    (2 : ℝ) • ((2 * Λ₀ ^ 2 + 1 / 2) • (1 - (euclideanSq ξ)⁻¹ • Matrix.vecMulVec ξ ξ) +
      (euclideanSq ξ)⁻¹ • (Matrix.vecMulVec b ξ + Matrix.vecMulVec ξ b) -
      (dot b ξ / euclideanSq ξ ^ 2) • Matrix.vecMulVec ξ ξ)

private theorem dot_eq_dotProduct' (x y : Vec d) : dot x y = x ⬝ᵥ y := rfl

private theorem euclideanSq_eq_dotProduct (x : Vec d) : euclideanSq x = x ⬝ᵥ x := rfl

private theorem euclideanSq_eq_zero_iff (x : Vec d) : euclideanSq x = 0 ↔ x = 0 := by
  rw [euclideanSq_eq_dotProduct]
  exact dotProduct_self_eq_zero

private theorem euclideanSq_pos {x : Vec d} (hx : x ≠ 0) : 0 < euclideanSq x := by
  rw [euclideanSq_eq_dotProduct]
  exact lt_of_le_of_ne (dotProduct_self_star_nonneg x)
    (fun h => hx (dotProduct_self_eq_zero.1 h.symm))

/-- The matrix `A` is symmetric. -/
theorem linearizationMatrix_transpose (Λ₀ : ℝ) (ξ b : Vec d) :
    (linearizationMatrix Λ₀ ξ b).transpose = linearizationMatrix Λ₀ ξ b := by
  unfold linearizationMatrix
  split_ifs with h
  · exact Matrix.transpose_one
  · simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_sub,
      Matrix.transpose_one, Matrix.transpose_vecMulVec]
    rw [add_comm (Matrix.vecMulVec ξ b)]


private theorem mulVec_linearizationMatrix_of_ne {Λ₀ : ℝ} {ξ : Vec d} (hξ : ξ ≠ 0) (b η : Vec d) :
    (linearizationMatrix Λ₀ ξ b).mulVec η =
      (2 : ℝ) • ((2 * Λ₀ ^ 2 + 1 / 2) • (η - (euclideanSq ξ)⁻¹ • (ξ ⬝ᵥ η) • ξ) +
      (euclideanSq ξ)⁻¹ • ((ξ ⬝ᵥ η) • b + (b ⬝ᵥ η) • ξ) -
      (dot b ξ / euclideanSq ξ ^ 2) • (ξ ⬝ᵥ η) • ξ) := by
  unfold linearizationMatrix
  simp only [hξ, ↓reduceIte]
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul, smul_add, smul_sub]

/-- The quadratic form of `A` for `ξ ≠ 0`, in terms of scalar products. -/
private theorem dot_linearizationMatrix_quad {Λ₀ : ℝ} {ξ : Vec d} (hξ : ξ ≠ 0) (b η : Vec d) :
    dot η ((linearizationMatrix Λ₀ ξ b).mulVec η) =
      2 * ((2 * Λ₀ ^ 2 + 1 / 2) * (euclideanSq η - dot η ξ ^ 2 / euclideanSq ξ) +
        2 * dot η ξ * dot η b / euclideanSq ξ - dot b ξ * dot η ξ ^ 2 / euclideanSq ξ ^ 2) := by
  have hs : euclideanSq ξ ≠ 0 := (euclideanSq_pos hξ).ne'
  rw [mulVec_linearizationMatrix_of_ne hξ, dot_eq_dotProduct']
  simp only [dotProduct_smul, dotProduct_add, dotProduct_sub, smul_eq_mul]
  rw [dotProduct_comm ξ η, dotProduct_comm b η]
  simp only [dot_eq_dotProduct', euclideanSq_eq_dotProduct] at *
  rw [dotProduct_comm b ξ, dotProduct_comm η b]
  field_simp
  ring

/-- `A ξ = 2 b` when `b·ξ ≥ |ξ|²` and `|b| ≤ Λ₀ |ξ|`. -/
theorem linearizationMatrix_mulVec {Λ₀ : ℝ} {ξ b : Vec d} (h1 : euclideanSq ξ ≤ dot b ξ)
    (h2 : euclideanNorm b ≤ Λ₀ * euclideanNorm ξ) :
    (linearizationMatrix Λ₀ ξ b).mulVec ξ = (2 : ℝ) • b := by
  by_cases hξ : ξ = 0
  · subst hξ
    have h0 : euclideanNorm (0 : Vec d) = 0 := by simp [euclideanNorm, euclideanSq, dot]
    have hb : b = 0 := by
      rw [h0, mul_zero] at h2
      have : euclideanSq b = 0 := by
        have h3 : 0 ≤ euclideanSq b := by
          rw [euclideanSq_eq_dotProduct]; exact dotProduct_self_star_nonneg b
        have h4 : Real.sqrt (euclideanSq b) ≤ 0 := h2
        exact le_antisymm (Real.sqrt_eq_zero'.1 (le_antisymm h4 (Real.sqrt_nonneg _))) h3
      exact (euclideanSq_eq_zero_iff b).1 this
    subst hb
    simp [linearizationMatrix]
  · have hs : euclideanSq ξ ≠ 0 := (euclideanSq_pos hξ).ne'
    rw [mulVec_linearizationMatrix_of_ne hξ]
    have hss : ξ ⬝ᵥ ξ = euclideanSq ξ := rfl
    rw [hss, dotProduct_comm b ξ]
    change _ = (2 : ℝ) • b
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    have : (dot b ξ) = ξ ⬝ᵥ b := by rw [dot_eq_dotProduct', dotProduct_comm]
    rw [← this]
    field_simp
    ring

private theorem dot_sq_le (x y : Vec d) : dot x y ^ 2 ≤ euclideanSq x * euclideanSq y := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  simpa [dot, euclideanSq, sq] using h

private theorem euclideanSq_nonneg' (x : Vec d) : 0 ≤ euclideanSq x := by
  rw [euclideanSq_eq_dotProduct]; exact dotProduct_self_star_nonneg x

private theorem euclideanSq_eq_norm_sq (x : Vec d) : euclideanSq x = euclideanNorm x ^ 2 :=
  (Real.sq_sqrt (euclideanSq_nonneg' x)).symm

/-- The scalar inequalities behind the ellipticity of `A`. -/
private theorem scalar_core {Λ₀ s c p q u : ℝ} (hΛ : 1 ≤ Λ₀) (hs : 0 < s) (hc : 0 ≤ c)
    (hq : q ^ 2 ≤ Λ₀ ^ 2 * s * c) (hp1 : s ≤ p) (hp2 : p ≤ Λ₀ * s) :
    (c + u ^ 2 * s) / 2 ≤ (2 * Λ₀ ^ 2 + 1 / 2) * c + p * u ^ 2 + 2 * u * q ∧
    (2 * Λ₀ ^ 2 + 1 / 2) * c + p * u ^ 2 + 2 * u * q ≤
      (2 * Λ₀ ^ 2 + 1 / 2 + 2 * Λ₀) * (c + u ^ 2 * s) := by
  have hΛ0 : 0 ≤ Λ₀ := by linarith
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  have hsq : (u * q) ^ 2 ≤ Λ₀ ^ 2 * s * c * u ^ 2 := by
    rw [mul_pow]; nlinarith
  constructor
  · have hM : 0 ≤ 2 * Λ₀ ^ 2 * c + u ^ 2 * s / 2 := by positivity
    have hM2 : (2 * (u * q)) ^ 2 ≤ (2 * Λ₀ ^ 2 * c + u ^ 2 * s / 2) ^ 2 := by
      nlinarith [sq_nonneg (2 * Λ₀ ^ 2 * c - u ^ 2 * s / 2)]
    have := abs_le_of_sq_le_sq' hM2 hM
    nlinarith [this.1, mul_le_mul_of_nonneg_right hp1 hu2]
  · have hM : 0 ≤ Λ₀ * (u ^ 2 * s + c) := by positivity
    have hM2 : (2 * (u * q)) ^ 2 ≤ (Λ₀ * (u ^ 2 * s + c)) ^ 2 := by
      nlinarith [sq_nonneg (u ^ 2 * s - c), sq_nonneg Λ₀]
    have := abs_le_of_sq_le_sq' hM2 hM
    have h3 := mul_le_mul_of_nonneg_right hp2 hu2
    have h4 : 0 ≤ (2 * Λ₀ ^ 2 + 1 / 2) * (u ^ 2 * s) := by positivity
    nlinarith [this.2, mul_nonneg hΛ0 hc]

private theorem euclideanSq_le_of_norm_le {b ξ : Vec d} {Λ₀ : ℝ}
    (h : euclideanNorm b ≤ Λ₀ * euclideanNorm ξ) :
    euclideanSq b ≤ Λ₀ ^ 2 * euclideanSq ξ := by
  rw [euclideanSq_eq_norm_sq, euclideanSq_eq_norm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

/-- **Ellipticity of `A`**: `|η|² ≤ η·Aη ≤ (2Λ₀+1)² |η|²` when `Λ₀ ≥ 1`, `b·ξ ≥ |ξ|²` and
`|b| ≤ Λ₀ |ξ|`. -/
theorem linearizationMatrix_elliptic {Λ₀ : ℝ} {ξ b : Vec d} (hΛ : 1 ≤ Λ₀)
    (h1 : euclideanSq ξ ≤ dot b ξ) (h2 : euclideanNorm b ≤ Λ₀ * euclideanNorm ξ) (η : Vec d) :
    euclideanSq η ≤ dot η ((linearizationMatrix Λ₀ ξ b).mulVec η) ∧
      dot η ((linearizationMatrix Λ₀ ξ b).mulVec η) ≤ (2 * Λ₀ + 1) ^ 2 * euclideanSq η := by
  have hn0 := euclideanSq_nonneg' η
  by_cases hξ : ξ = 0
  · subst hξ
    have : dot η ((linearizationMatrix Λ₀ (0 : Vec d) b).mulVec η) = euclideanSq η := by
      simp [linearizationMatrix, euclideanSq, dot]
    rw [this]
    refine ⟨le_rfl, ?_⟩
    have h1' : 1 ≤ (2 * Λ₀ + 1) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h1' hn0]
  · have hs := euclideanSq_pos hξ
    have hB := euclideanSq_le_of_norm_le h2
    have hp2 : dot b ξ ≤ Λ₀ * euclideanSq ξ := by
      have h3 : dot b ξ ^ 2 ≤ (Λ₀ * euclideanSq ξ) ^ 2 := by
        calc dot b ξ ^ 2 ≤ euclideanSq b * euclideanSq ξ := dot_sq_le b ξ
          _ ≤ Λ₀ ^ 2 * euclideanSq ξ * euclideanSq ξ := by gcongr
          _ = (Λ₀ * euclideanSq ξ) ^ 2 := by ring
      exact (abs_le_of_sq_le_sq' h3 (by positivity)).2
    obtain ⟨u, hu⟩ : ∃ u, dot η ξ = u * euclideanSq ξ := ⟨dot η ξ / euclideanSq ξ, by field_simp⟩
    set w : Vec d := η - u • ξ with hw
    have hwξ : w ⬝ᵥ ξ = 0 := by
      have : η ⬝ᵥ ξ = u * (ξ ⬝ᵥ ξ) := hu
      rw [hw, sub_dotProduct, smul_dotProduct, this]; simp
    have hηw : η = w + u • ξ := by rw [hw]; abel
    have hn : euclideanSq η = euclideanSq w + u ^ 2 * euclideanSq ξ := by
      have e1 : ξ ⬝ᵥ w = 0 := by rw [dotProduct_comm]; exact hwξ
      have e2 : euclideanSq η = η ⬝ᵥ η := rfl
      rw [e2]
      conv_lhs => rw [hηw]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hwξ, e1,
        smul_eq_mul, euclideanSq_eq_dotProduct]
      ring
    have hy : dot η b = dot b w + u * dot b ξ := by
      simp only [dot_eq_dotProduct']
      rw [dotProduct_comm η b]
      conv_lhs => rw [hηw]
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hq : dot b w ^ 2 ≤ Λ₀ ^ 2 * euclideanSq ξ * euclideanSq w := by
      calc dot b w ^ 2 ≤ euclideanSq b * euclideanSq w := dot_sq_le b w
        _ ≤ Λ₀ ^ 2 * euclideanSq ξ * euclideanSq w := by
          gcongr; exact euclideanSq_nonneg' w
    have hQ : dot η ((linearizationMatrix Λ₀ ξ b).mulVec η) =
        2 * ((2 * Λ₀ ^ 2 + 1 / 2) * euclideanSq w + dot b ξ * u ^ 2 + 2 * u * dot b w) := by
      rw [dot_linearizationMatrix_quad hξ, hu, hy, hn]
      field_simp
      ring
    have hcore := scalar_core (u := u) hΛ hs (euclideanSq_nonneg' w) hq h1 hp2
    have hK : (2 * Λ₀ + 1) ^ 2 = 2 * (2 * Λ₀ ^ 2 + 1 / 2 + 2 * Λ₀) := by ring
    rw [hQ, hn, hK]
    constructor <;> linarith [hcore.1, hcore.2]

/-- The matrix `A` is a measurable function of `(ξ, b)`. -/
theorem measurable_linearizationMatrix (Λ₀ : ℝ) :
    Measurable (fun q : Vec d × Vec d => linearizationMatrix Λ₀ q.1 q.2) := by
  have hs : Measurable (fun q : Vec d × Vec d => euclideanSq q.1) := by
    unfold euclideanSq dot; fun_prop
  have hp : Measurable (fun q : Vec d × Vec d => dot q.2 q.1) := by
    unfold dot; fun_prop
  have hset : MeasurableSet {q : Vec d × Vec d | q.1 = 0} :=
    measurableSet_eq_fun measurable_fst measurable_const
  unfold linearizationMatrix
  refine Measurable.ite hset measurable_const ?_
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  fun_prop

/-- Entrywise measurability of `A` as a function of `(ξ, b)`. -/
theorem measurable_linearizationMatrix_apply (Λ₀ : ℝ) (i j : Fin d) :
    Measurable (fun q : Vec d × Vec d => linearizationMatrix Λ₀ q.1 q.2 i j) :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_linearizationMatrix Λ₀))

private theorem dot_unitVector_mulVec' (M : Mat d) (i j : Fin d) :
    dot (unitVector i) (M.mulVec (unitVector j)) = M i j := by
  rw [dot_eq_dotProduct', unitVector, unitVector, Matrix.mulVec_single_one, single_dotProduct]
  simp

private theorem euclideanSq_unitVector' (i : Fin d) : euclideanSq (unitVector i) = 1 := by
  rw [euclideanSq_eq_dotProduct, unitVector, dotProduct_single_one]; simp

/-- The entries of a symmetric matrix with `|η|² ≤ η·Mη ≤ K|η|²` are bounded by `K`. -/
private theorem abs_apply_le_of_elliptic {M : Mat d} {K : ℝ} (hM : M.transpose = M)
    (hK : ∀ η, euclideanSq η ≤ dot η (M.mulVec η) ∧ dot η (M.mulVec η) ≤ K * euclideanSq η)
    (i j : Fin d) : |M i j| ≤ K := by
  have hdiag : ∀ k, 1 ≤ M k k ∧ M k k ≤ K := fun k => by
    have := hK (unitVector k)
    rwa [dot_unitVector_mulVec', euclideanSq_unitVector', mul_one] at this
  by_cases hij : i = j
  · subst hij
    exact abs_le.2 ⟨by linarith [hdiag i], (hdiag i).2⟩
  · have hsym : M j i = M i j := (congrFun (congrFun hM j) i).symm
    have hpair : ∀ σ : ℝ, σ ^ 2 = 1 → dot (unitVector i + σ • unitVector j)
        (M.mulVec (unitVector i + σ • unitVector j)) = M i i + M j j + 2 * σ * M i j := by
      intro σ hσ
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dot_eq_dotProduct', add_dotProduct,
        dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul] at *
      have e1 := dot_unitVector_mulVec' M i i
      have e2 := dot_unitVector_mulVec' M i j
      have e3 := dot_unitVector_mulVec' M j i
      have e4 := dot_unitVector_mulVec' M j j
      simp only [dot_eq_dotProduct'] at e1 e2 e3 e4
      rw [e1, e2, e3, e4, hsym]
      linear_combination (M j j) * hσ
    have hn : ∀ σ : ℝ, σ ^ 2 = 1 → euclideanSq (unitVector i + σ • unitVector j) = 2 := by
      intro σ hσ
      have e1 := euclideanSq_unitVector' i
      have e4 := euclideanSq_unitVector' j
      have e2 : dot (unitVector i) (unitVector j) = 0 := by
        rw [dot_eq_dotProduct', unitVector, unitVector, single_dotProduct]
        simp [hij]
      simp only [euclideanSq, dot_eq_dotProduct', add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul] at *
      rw [e2, dotProduct_comm (unitVector j) (unitVector i), e2, e1, e4]
      nlinarith
    have hp := hK (unitVector i + (1 : ℝ) • unitVector j)
    have hm := hK (unitVector i + (-1 : ℝ) • unitVector j)
    rw [hpair 1 (by norm_num), hn 1 (by norm_num)] at hp
    rw [hpair (-1) (by norm_num), hn (-1) (by norm_num)] at hm
    have := hdiag i
    have := hdiag j
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Entry bound**: `|A_ij| ≤ (2Λ₀+1)²`. -/
theorem abs_linearizationMatrix_apply_le {Λ₀ : ℝ} {ξ b : Vec d} (hΛ : 1 ≤ Λ₀)
    (h1 : euclideanSq ξ ≤ dot b ξ) (h2 : euclideanNorm b ≤ Λ₀ * euclideanNorm ξ) (i j : Fin d) :
    |linearizationMatrix Λ₀ ξ b i j| ≤ (2 * Λ₀ + 1) ^ 2 :=
  abs_apply_le_of_elliptic (linearizationMatrix_transpose Λ₀ ξ b)
    (linearizationMatrix_elliptic hΛ h1 h2) i j

private theorem locallyIntegrable_of_abs_le {f : Vec d → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) : LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  exact Measure.integrableOn_of_bounded hK.measure_lt_top.ne hf.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa using hM x)

/-- **The coefficient field** `x ↦ A(G(x), B(G(x)))`: for a measurable `G` and a measurable `B`
with `B(ξ)·ξ ≥ |ξ|²` and `|B(ξ)| ≤ Λ₀|ξ|`, it is symmetric, measurable, and uniformly elliptic
with constant `(2Λ₀+1)²`. -/
def linearizationField {Λ₀ : ℝ} (hΛ : 1 ≤ Λ₀) {G B : Vec d → Vec d} (hG : Measurable G)
    (hB : Measurable B) (h1 : ∀ ξ, euclideanSq ξ ≤ dot (B ξ) ξ)
    (h2 : ∀ ξ, euclideanNorm (B ξ) ≤ Λ₀ * euclideanNorm ξ) :
    CoefficientField d ((2 * Λ₀ + 1) ^ 2) where
  field x := linearizationMatrix Λ₀ (G x) (B (G x))
  locally_integrable i j :=
    locallyIntegrable_of_abs_le
      ((measurable_linearizationMatrix_apply Λ₀ i j).comp (hG.prodMk (hB.comp hG)))
      (fun _ => abs_linearizationMatrix_apply_le hΛ (h1 _) (h2 _) i j)
  symmetric _ := linearizationMatrix_transpose Λ₀ _ _
  elliptic _ ξ := linearizationMatrix_elliptic hΛ (h1 _) (h2 _) ξ

end QSH
