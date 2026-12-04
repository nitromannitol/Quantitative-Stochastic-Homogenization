import QuantitativeStochasticHomogenization.Ch11.Sec04.DeviationMeasurability
import QuantitativeStochasticHomogenization.Ch11.Sec04.ScaleDeviation
import QuantitativeStochasticHomogenization.Ch11.Sec04.GradientComparison
import QuantitativeStochasticHomogenization.Ch11.Sec04.FluxNegativeNorm
import QuantitativeStochasticHomogenization.Ch11.Sec04.MinimizerNegativeNorm
import QuantitativeStochasticHomogenization.Ch11.Sec03.MeanConvergence
import QuantitativeStochasticHomogenization.Ch11.Sec03.Stationarity

/-!
# The deterministic bound on the random variable of (11.70)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.4, proof of Lemma 11.11, Steps 1 and 2 (deterministic part).

Fix `p ∈ B_M` and a minimizer `(v, g)` of `μ(□ₘ, p)`.  The multiscale Poincaré inequality bounds
`‖g - p‖_{Ĥ⁻¹(□ₘ)}` and `‖D_pL(g, ·) - D L̄(p)‖_{Ĥ⁻¹(□ₘ)}` by the sum over the scales `3ⁿ`,
`n < m`, of `3ⁿ` times the square root of an average over the subcubes `z + □ₙ`: for the first
field it is `2 (avg_z μ(z + □ₙ, p) - μ(□ₘ, p))` (11.25), and for the second one
`4Λ² (avg_z μ(z + □ₙ, p) - μ(□ₘ, p)) + 2 avg_z |D_p μ(z + □ₙ, p) - D L̄(p)|²`.

Both averages are controlled by the deviation `sup_{q ∈ B_{M'}} |μ(U, q) - L̄(q)|` of the
form (11.71), with `M' = 2 (K + M)`.  For the first one, `avg_z μ(z + □ₙ, p) - μ(□ₘ, p)` splits into
`avg_z (μ(z + □ₙ, p) - L̄(p))` and `L̄(p) - μ(□ₘ, p)`, which is at most `muScaleDeviation`.  For the
second one, the gradient `D_p μ(z + □ₙ, p)` is compared with `D L̄(p)` through the values of
`μ(z + □ₙ, ·)` and `L̄` at `p` and at `p + η e_k` (both in `B_{M'}` when `η ≤ K + M`), which gives
`|D_p μ(z + □ₙ, p) - D L̄(p)| ≤ √d (2 S / η + (Λ³ + Λ²) η / 2)`, where `S` is the deviation on
`z + □ₙ`.  Since `S` is also at most `(Λ + 1) (K + M')²`, its square is at most that constant times
`S`, and the averaged square is bounded by `(K + M)²` times the average of `S` over `η²`, plus `η²`.

* `abs_mu_sub_effLagrangian_le_of_bounded`: the pointwise bound `|μ(U, p) - L̄(p)| ≤ (Λ+1)(K+|p|)²`;
* `muDeviation_nonneg`, `muDeviation_le`, `bddAbove_muDeviation`: bounds for `muDeviation`;
* `average_mu_partitionCube_sub_le`: the first average is at most `muScaleDeviation`;
* `average_euclideanSq_gradient_mu_sub_le`: the bound for the averaged gradient comparison;
* `exists_deviationSup_le_sum`: the bound on the random variable of (11.70) in terms of
  `muScaleDeviation` at the scales `3ⁿ` and of free parameters `ηₙ ∈ (0, K + M]`;
* `exists_toReal_deviationSup_le_sum`: the same bound for the real random variable.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

private lemma le_integral_of_forall_le_dev {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {c : ℝ} (hf : Integrable f P) (h : ∀ ω, c ≤ f ω) :
    c ≤ ∫ ω, f ω ∂P := by
  have := integral_mono (integrable_const c) hf h
  simpa using this

private lemma integral_le_of_forall_le_dev {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {c : ℝ} (hf : Integrable f P) (h : ∀ ω, f ω ≤ c) :
    ∫ ω, f ω ∂P ≤ c := by
  have := integral_mono hf (integrable_const c) h
  simpa using this

private lemma euclideanNorm_sq_dev (x : Vec d) : euclideanNorm x ^ 2 = euclideanSq x :=
  Real.sq_sqrt (euclideanSq_nonneg x)

/-- Bounds `-K²/2 ≤ L̄(p) ≤ (Λ/2)|p|² + K|p|`. -/
private lemma effLagrangian_bounds_dev [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (p : Vec d) :
    -(K ^ 2) / 2 ≤ effLagrangian P p ∧
      effLagrangian P p ≤ Λ / 2 * euclideanSq p + K * euclideanNorm p := by
  have := hP.1
  have hUb := isBounded_triadicCube (d := d) 0
  have hU0 := volume_triadicCube_ne_zero d 0
  constructor
  · refine ge_of_tendsto (tendsto_integral_mu_effLagrangian hP p)
      (Filter.Eventually.of_forall fun n => le_integral_of_forall_le_dev
        (integrable_mu_triadicCube hP n p) fun L => ?_)
    exact L.neg_sq_div_two_le_mu (isBounded_triadicCube (d := d) n).measure_lt_top.ne p
  · obtain ⟨_, _, _, _, _, h⟩ := exists_integral_mu_muStar_sub_effLagrangian_le (d := d) Λ
    have h1 := (h K hK P hP p 0).1.1
    have h2 : ∫ L, L.mu (triadicCube d 0) p ∂P ≤ Λ / 2 * euclideanSq p + K * euclideanNorm p :=
      integral_le_of_forall_le_dev (integrable_mu_triadicCube hP 0 p) fun L =>
        L.mu_le_growth hUb hU0 p
    linarith

/-- **The pointwise deviation bound**: `|μ(U, p) - L̄(p)| ≤ (Λ + 1) (K + |p|)²` for every bounded
set `U` of positive measure. -/
theorem abs_mu_sub_effLagrangian_le_of_bounded [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) (L : Lagrangian d Λ K) (p : Vec d) :
    |L.mu U p - effLagrangian P p| ≤ (Λ + 1) * (K + euclideanNorm p) ^ 2 := by
  have hΛ := L.one_le_of_pos (Nat.pos_of_neZero d)
  have h1 := L.neg_sq_div_two_le_mu hUb.measure_lt_top.ne p
  have h2 := L.mu_le_growth hUb hU0 p
  obtain ⟨h3, h4⟩ := effLagrangian_bounds_dev hK hP p
  rw [← euclideanNorm_sq_dev] at h2 h4
  have hr := euclideanNorm_nonneg p
  have hKp : 0 ≤ K * euclideanNorm p := by positivity
  have hΛr : 0 ≤ Λ * euclideanNorm p ^ 2 := by positivity
  have hΛK : 0 ≤ Λ * K ^ 2 := by positivity
  have hΛKr : 0 ≤ Λ * (K * euclideanNorm p) := by positivity
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg K, sq_nonneg (euclideanNorm p)]

/-- The deviation `sup_{q ∈ B_R} |μ(U, q) - L̄(q)|` is nonnegative. -/
theorem muDeviation_nonneg (P : Measure (Lagrangian d Λ K)) (R : ℝ) (U : Set (Vec d))
    (L : Lagrangian d Λ K) : 0 ≤ muDeviation P R U L :=
  Real.iSup_nonneg fun _ => abs_nonneg _

/-- **The deviation of `μ(U, ·)` from `L̄` on `B_R` is at most `(Λ + 1) (K + R)²`**, for every
bounded set `U` of positive measure. -/
theorem muDeviation_le [NeZero d] {P : Measure (Lagrangian d Λ K)} (hK : 1 ≤ K)
    (hP : LagrangianLawHypotheses P) {U : Set (Vec d)} (hUb : Bornology.IsBounded U)
    (hU0 : volume U ≠ 0) (R : ℝ) (L : Lagrangian d Λ K) :
    muDeviation P R U L ≤ (Λ + 1) * (K + R) ^ 2 := by
  have hΛ := L.one_le_of_pos (Nat.pos_of_neZero d)
  refine Real.iSup_le (fun q => ?_) (by positivity)
  have hq : euclideanNorm q.1 < R := q.2
  have h0 := euclideanNorm_nonneg q.1
  refine (abs_mu_sub_effLagrangian_le_of_bounded hK hP hUb hU0 L q.1).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by linarith)

/-- The family `q ↦ |μ(U, q) - L̄(q)|` is bounded above on `B_R`. -/
theorem bddAbove_muDeviation [NeZero d] {P : Measure (Lagrangian d Λ K)} (hK : 1 ≤ K)
    (hP : LagrangianLawHypotheses P) {U : Set (Vec d)} (hUb : Bornology.IsBounded U)
    (hU0 : volume U ≠ 0) (R : ℝ) (L : Lagrangian d Λ K) :
    BddAbove (Set.range fun q : originBall d R => |L.mu U q - effLagrangian P q|) := by
  have hΛ := L.one_le_of_pos (Nat.pos_of_neZero d)
  refine ⟨(Λ + 1) * (K + R) ^ 2, ?_⟩
  rintro _ ⟨q, rfl⟩
  have hq : euclideanNorm q.1 < R := q.2
  have h0 := euclideanNorm_nonneg q.1
  refine (abs_mu_sub_effLagrangian_le_of_bounded hK hP hUb hU0 L q.1).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by linarith)

/-- **The deviation at a point of `B_R` is at most the supremum over `B_R`.** -/
theorem abs_mu_sub_effLagrangian_le_muDeviation [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) {R : ℝ} (L : Lagrangian d Λ K)
    {q : Vec d} (hq : q ∈ originBall d R) :
    |L.mu U q - effLagrangian P q| ≤ muDeviation P R U L :=
  le_ciSup (f := fun q : originBall d R => |L.mu U q - effLagrangian P q|)
    (bddAbove_muDeviation hK hP hUb hU0 R L) ⟨q, hq⟩

/-- The scale deviation is nonnegative. -/
theorem muScaleDeviation_nonneg (P : Measure (Lagrangian d Λ K)) (R : ℝ) (m n : ℕ)
    (L : Lagrangian d Λ K) : 0 ≤ muScaleDeviation P R m n L :=
  add_nonneg (mul_nonneg (inv_nonneg.2 (by positivity))
    (Finset.sum_nonneg fun _ _ => muDeviation_nonneg _ _ _ _)) (muDeviation_nonneg _ _ _ _)

private lemma average_const_dev (r : ℕ) (c : ℝ) :
    (((3 : ℝ) ^ r) ^ d)⁻¹ * ∑ _z : Fin d → Fin (3 ^ r), c = c := by
  have hcard : (Finset.univ : Finset (Fin d → Fin (3 ^ r))).card = ((3 : ℕ) ^ r) ^ d := by simp
  rw [Finset.sum_const, hcard, nsmul_eq_mul]
  push_cast
  field_simp

private lemma average_affine_dev (r : ℕ) (c₁ c₂ : ℝ) (S : (Fin d → Fin (3 ^ r)) → ℝ) :
    (((3 : ℝ) ^ r) ^ d)⁻¹ * ∑ z, (c₁ * S z + c₂) =
      c₁ * ((((3 : ℝ) ^ r) ^ d)⁻¹ * ∑ z, S z) + c₂ := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, average_const_dev]
  ring

/-- **The first average in the multiscale inequality is at most `muScaleDeviation`**: for `p ∈ B_R`,
`avg_z μ(z + □ₙ, p) - μ(□ₘ, p) ≤ muScaleDeviation P R m n`. -/
theorem average_mu_partitionCube_sub_le [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) {R : ℝ} (m n : ℕ) {p : Vec d}
    (hp : p ∈ originBall d R) (L : Lagrangian d Λ K) :
    (((3 : ℝ) ^ (m - n)) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ (m - n)),
        L.mu (partitionCube n (m - n) z) p - L.mu (triadicCube d m) p ≤
      muScaleDeviation P R m n L := by
  have hsum : ∑ z : Fin d → Fin (3 ^ (m - n)), L.mu (partitionCube n (m - n) z) p ≤
      ∑ z : Fin d → Fin (3 ^ (m - n)),
        (1 * muDeviation P R (partitionCube n (m - n) z) L + effLagrangian P p) :=
    Finset.sum_le_sum fun z _ => by
      have := abs_mu_sub_effLagrangian_le_muDeviation hK hP (isBounded_partitionCube n (m - n) z)
        (volume_partitionCube_ne_zero n (m - n) z) L hp
      rw [one_mul]
      linarith [(abs_le.mp this).2]
  have h1 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (by positivity :
    (0 : ℝ) ≤ ((3 : ℝ) ^ (m - n)) ^ d))
  rw [average_affine_dev] at h1
  have h2 := abs_mu_sub_effLagrangian_le_muDeviation hK hP (isBounded_triadicCube m)
    (volume_triadicCube_ne_zero d m) L hp
  unfold muScaleDeviation
  linarith [(abs_le.mp h2).1, (abs_le.mp h2).2]

private lemma euclideanNorm_smul_unitVector_dev {η : ℝ} (hη : 0 < η) (k : Fin d) :
    euclideanNorm (η • unitVector k) = η := by
  have : euclideanSq (η • unitVector k) = η ^ 2 := by
    simp [euclideanSq, dot, unitVector, Pi.single_apply, sq]
  rw [euclideanNorm, this, Real.sqrt_sq hη.le]

/-- **The averaged gradient comparison**: if `p` and all `p + η e_k` lie in `B_R`, then
`avg_z |D_p μ(z + □ₙ, p) - D L̄(p)|²` is at most
`2 d (4 (Λ + 1) (K + R)² · (avg_z muDeviation P R (z + □ₙ)) / η² + ((Λ³ + Λ²) / 2)² η²)`. -/
theorem average_euclideanSq_gradient_mu_sub_le [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) {R : ℝ} (m n : ℕ) {p : Vec d} {η : ℝ}
    (hη : 0 < η) (hp : p ∈ originBall d R)
    (hpk : ∀ k : Fin d, p + η • unitVector k ∈ originBall d R) (L : Lagrangian d Λ K) :
    (((3 : ℝ) ^ (m - n)) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ (m - n)),
        euclideanSq (gradient (L.mu (partitionCube n (m - n) z)) p -
          gradient (effLagrangian P) p) ≤
      2 * d * (4 * ((Λ + 1) * (K + R) ^ 2) * ((((3 : ℝ) ^ (m - n)) ^ d)⁻¹ *
        ∑ z : Fin d → Fin (3 ^ (m - n)), muDeviation P R (partitionCube n (m - n) z) L) / η ^ 2 +
          ((Λ ^ 3 + Λ ^ 2) / 2) ^ 2 * η ^ 2) := by
  set a : ℝ := (Λ + 1) * (K + R) ^ 2 with ha
  set B : ℝ := (Λ ^ 3 + Λ ^ 2) / 2 with hB
  have hz : ∀ z : Fin d → Fin (3 ^ (m - n)),
      euclideanSq (gradient (L.mu (partitionCube n (m - n) z)) p - gradient (effLagrangian P) p) ≤
        2 * d * (4 * a / η ^ 2) * muDeviation P R (partitionCube n (m - n) z) L +
          2 * d * (B ^ 2 * η ^ 2) := by
    intro z
    have hUb := isBounded_partitionCube (d := d) n (m - n) z
    have hU0 := volume_partitionCube_ne_zero (d := d) n (m - n) z
    set S := muDeviation P R (partitionCube n (m - n) z) L with hS
    have hS0 : 0 ≤ S := muDeviation_nonneg _ _ _ _
    have hSa : S ≤ a := muDeviation_le hK hP hUb hU0 R L
    have hnorm := euclideanNorm_gradient_mu_sub_effLagrangian_le L hUb hU0 hK hP hη
      (B := S) (abs_mu_sub_effLagrangian_le_muDeviation hK hP hUb hU0 L hp)
      (fun k => abs_mu_sub_effLagrangian_le_muDeviation hK hP hUb hU0 L (hpk k))
    set v := gradient (L.mu (partitionCube n (m - n) z)) p - gradient (effLagrangian P) p
    have hv0 := euclideanNorm_nonneg v
    have h1 : euclideanSq v ≤ (Real.sqrt d * (2 * S / η + B * η)) ^ 2 := by
      rw [← euclideanNorm_sq_dev]
      exact pow_le_pow_left₀ hv0 hnorm 2
    have h2 : (Real.sqrt d * (2 * S / η + B * η)) ^ 2 = d * (2 * S / η + B * η) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    have h3 : (2 * S / η + B * η) ^ 2 ≤ 2 * ((2 * S / η) ^ 2 + (B * η) ^ 2) := by
      nlinarith [sq_nonneg (2 * S / η - B * η)]
    have h4 : (2 * S / η) ^ 2 ≤ 4 * a / η ^ 2 * S := by
      rw [div_pow, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    calc euclideanSq v ≤ d * (2 * S / η + B * η) ^ 2 := h2 ▸ h1
      _ ≤ d * (2 * ((2 * S / η) ^ 2 + (B * η) ^ 2)) := mul_le_mul_of_nonneg_left h3 hd0
      _ ≤ d * (2 * (4 * a / η ^ 2 * S + (B * η) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ hd0
          linarith
      _ = _ := by ring
  have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hz z)
    (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ ((3 : ℝ) ^ (m - n)) ^ d))
  rw [average_affine_dev] at hsum
  refine hsum.trans (le_of_eq ?_)
  ring

private lemma sqrt_le_sum_of_le_dev {X c₁ c₂ c₃ a u e : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hc₃ : 0 ≤ c₃) (ha : 0 ≤ a) (hu : 0 ≤ u) (he : 0 ≤ e)
    (hX : X ≤ c₁ ^ 2 * a ^ 2 + c₂ ^ 2 * u ^ 2 + c₃ ^ 2 * e ^ 2) :
    √X ≤ c₁ * a + c₂ * u + c₃ * e := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, hX.trans ?_⟩
  nlinarith [mul_nonneg (mul_nonneg hc₁ ha) (mul_nonneg hc₂ hu),
    mul_nonneg (mul_nonneg hc₁ ha) (mul_nonneg hc₃ he),
    mul_nonneg (mul_nonneg hc₂ hu) (mul_nonneg hc₃ he)]

/-- **The square root of the flux term at one scale**: for `p ∈ B_M`, `0 < η ≤ K + M` and
`T = muScaleDeviation P (2 (K + M)) m n L`, the quantity
`4Λ² (avg_z μ(z + □ₙ, p) - μ(□ₘ, p)) + 2 avg_z |D_p μ(z + □ₙ, p) - D L̄(p)|²` has square
root at most
`2Λ √T + a₂ (K + M) √T / η + a₃ η`, where `a₂² = 144 d (Λ + 1)` and `a₃² = d (Λ³ + Λ²)²`. -/
private lemma sqrt_flux_term_le [NeZero d] {P : Measure (Lagrangian d Λ K)} (hΛ : 0 ≤ Λ)
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) {M : ℝ} (hM : 1 ≤ M) (m n : ℕ) {p : Vec d}
    (hp : euclideanNorm p < M) {η : ℝ} (hη : 0 < η) (hηle : η ≤ K + M)
    (L : Lagrangian d Λ K) {a₂ a₃ : ℝ} (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (ha₂sq : a₂ ^ 2 = 144 * d * (Λ + 1)) (ha₃sq : a₃ ^ 2 = d * (Λ ^ 3 + Λ ^ 2) ^ 2) :
    √(4 * Λ ^ 2 * ((((3 : ℝ) ^ (m - n)) ^ d)⁻¹ *
          ∑ z : Fin d → Fin (3 ^ (m - n)), L.mu (partitionCube n (m - n) z) p -
            L.mu (triadicCube d m) p) +
        2 * ((((3 : ℝ) ^ (m - n)) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ (m - n)),
          euclideanSq (gradient (L.mu (partitionCube n (m - n) z)) p -
            gradient (effLagrangian P) p))) ≤
      2 * Λ * √(muScaleDeviation P (2 * (K + M)) m n L) +
        a₂ * ((K + M) * √(muScaleDeviation P (2 * (K + M)) m n L) / η) + a₃ * η := by
  set T := muScaleDeviation P (2 * (K + M)) m n L with hT
  have hT0 : 0 ≤ T := muScaleDeviation_nonneg _ _ _ _ _
  have hKM : 0 ≤ K + M := by linarith
  have hpR : p ∈ originBall d (2 * (K + M)) := by
    show euclideanNorm p < 2 * (K + M)
    linarith
  have hpk : ∀ k : Fin d, p + η • unitVector k ∈ originBall d (2 * (K + M)) := fun k => by
    show euclideanNorm (p + η • unitVector k) < 2 * (K + M)
    have := euclideanNorm_add_le p (η • unitVector k)
    rw [euclideanNorm_smul_unitVector_dev hη] at this
    linarith
  have hD := average_mu_partitionCube_sub_le hK hP m n hpR L
  have hG := average_euclideanSq_gradient_mu_sub_le hK hP m n hη hpR hpk L
  set avgS := (((3 : ℝ) ^ (m - n)) ^ d)⁻¹ *
    ∑ z : Fin d → Fin (3 ^ (m - n)), muDeviation P (2 * (K + M)) (partitionCube n (m - n) z) L
    with havgS
  have havgS0 : 0 ≤ avgS := mul_nonneg (inv_nonneg.2 (by positivity))
    (Finset.sum_nonneg fun _ _ => muDeviation_nonneg _ _ _ _)
  have havgST : avgS ≤ T := by
    have := muDeviation_nonneg P (2 * (K + M)) (triadicCube d m) L
    rw [hT]
    unfold muScaleDeviation
    linarith
  have hsq : (√T) ^ 2 = T := Real.sq_sqrt hT0
  have hua : ((K + M) * √T / η) ^ 2 = (K + M) ^ 2 * T / η ^ 2 := by
    rw [div_pow, mul_pow, hsq]
  have hcoef : (Λ + 1) * (K + 2 * (K + M)) ^ 2 ≤ 9 * (Λ + 1) * (K + M) ^ 2 := by
    have : (K + 2 * (K + M)) ^ 2 ≤ 9 * (K + M) ^ 2 := by nlinarith
    nlinarith
  have hcross : (Λ + 1) * (K + 2 * (K + M)) ^ 2 * avgS ≤ 9 * (Λ + 1) * (K + M) ^ 2 * T :=
    mul_le_mul hcoef havgST havgS0 (by positivity)
  have hdiv : 4 * ((Λ + 1) * (K + 2 * (K + M)) ^ 2) * avgS / η ^ 2 ≤
      36 * (Λ + 1) * (K + M) ^ 2 * T / η ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hG' : 2 * (((3 : ℝ) ^ (m - n)) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ (m - n)),
      euclideanSq (gradient (L.mu (partitionCube n (m - n) z)) p -
        gradient (effLagrangian P) p) ≤
      4 * d * (36 * (Λ + 1) * (K + M) ^ 2 * T / η ^ 2 + ((Λ ^ 3 + Λ ^ 2) / 2) ^ 2 * η ^ 2) := by
    have h2 : 4 * ((Λ + 1) * (K + 2 * (K + M)) ^ 2) * avgS / η ^ 2 +
        ((Λ ^ 3 + Λ ^ 2) / 2) ^ 2 * η ^ 2 ≤
        36 * (Λ + 1) * (K + M) ^ 2 * T / η ^ 2 + ((Λ ^ 3 + Λ ^ 2) / 2) ^ 2 * η ^ 2 := by
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hd0)
    linarith
  refine sqrt_le_sum_of_le_dev (by linarith) ha₂ ha₃ (Real.sqrt_nonneg _) (by positivity)
    hη.le ?_
  have e4 : (2 * Λ) ^ 2 = 4 * Λ ^ 2 := by ring
  rw [hua, ha₂sq, ha₃sq, hsq, e4]
  have hD' : 4 * Λ ^ 2 * ((((3 : ℝ) ^ (m - n)) ^ d)⁻¹ *
      ∑ z : Fin d → Fin (3 ^ (m - n)), L.mu (partitionCube n (m - n) z) p -
        L.mu (triadicCube d m) p) ≤ 4 * Λ ^ 2 * T :=
    mul_le_mul_of_nonneg_left hD (by positivity)
  have e1 : 144 * (d : ℝ) * (Λ + 1) * ((K + M) ^ 2 * T / η ^ 2) =
      4 * d * (36 * (Λ + 1) * (K + M) ^ 2 * T / η ^ 2) := by ring
  have e2 : (d : ℝ) * (Λ ^ 3 + Λ ^ 2) ^ 2 * η ^ 2 =
      4 * d * (((Λ ^ 3 + Λ ^ 2) / 2) ^ 2 * η ^ 2) := by
    ring
  linarith [hD', hG', e1, e2]

/-- The deterministic bound, for `0 ≤ Λ`. -/
private theorem exists_deviationSup_le_sum_aux [NeZero d] (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K : ℝ}, 1 ≤ K → ∀ {P : Measure (Lagrangian d Λ K)},
      LagrangianLawHypotheses P → ∀ {M : ℝ}, 1 ≤ M → ∀ (m : ℕ)
      {v : Lagrangian d Λ K → Vec d → Vec d → ℝ}
      {g : Lagrangian d Λ K → Vec d → Vec d → Vec d},
      (∀ L : Lagrangian d Λ K, ∀ p ∈ originBall d M,
        L.IsMinimizer (triadicCube d m) p (v L p) (g L p)) →
      ∀ η : ℕ → ℝ, (∀ n, 0 < η n) → (∀ n, η n ≤ K + M) → ∀ L : Lagrangian d Λ K,
      deviationSup P M m g L ≤ ENNReal.ofReal (C * (K + M) * ((3 : ℝ) ^ m)⁻¹ +
        C * ∑ n ∈ Finset.range m, (3 : ℝ) ^ n * ((3 : ℝ) ^ m)⁻¹ *
          (√(muScaleDeviation P (2 * (K + M)) m n L) + η n +
            (K + M) * √(muScaleDeviation P (2 * (K + M)) m n L) / η n)) := by
  obtain ⟨C₁, hC₁, h₁⟩ :=
    Lagrangian.IsMinimizer.vectorHatNegativeSobolevNorm_sub_le_of_growth (d := d) Λ
  obtain ⟨C₂, hC₂, h₂⟩ := Lagrangian.IsMinimizer.vectorRms_sub_le (d := d) Λ
  obtain ⟨C₃, hC₃, h₃⟩ := Lagrangian.IsMinimizer.vectorHatNegativeSobolevNorm_flux_sub_le (d := d)
  obtain ⟨a₀, ha₀, ha₀sq⟩ : ∃ a₀ : ℝ, 0 ≤ a₀ ∧ a₀ ^ 2 = 2 :=
    ⟨√2, Real.sqrt_nonneg _, Real.sq_sqrt (by norm_num)⟩
  obtain ⟨a₂, ha₂, ha₂sq⟩ : ∃ a₂ : ℝ, 0 ≤ a₂ ∧ a₂ ^ 2 = 144 * d * (Λ + 1) :=
    ⟨√(144 * d * (Λ + 1)), Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  obtain ⟨a₃, ha₃, ha₃sq⟩ : ∃ a₃ : ℝ, 0 ≤ a₃ ∧ a₃ ^ 2 = d * (Λ ^ 3 + Λ ^ 2) ^ 2 :=
    ⟨√(d * (Λ ^ 3 + Λ ^ 2) ^ 2), Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  obtain ⟨A, hA, hAdef⟩ : ∃ A : ℝ, 0 ≤ A ∧ A = 1 + Λ * (C₂ + 1) + 2 * Λ ^ 2 :=
    ⟨_, by positivity, rfl⟩
  refine ⟨C₁ + C₁ * a₀ + C₃ * A + C₃ * (2 * Λ + a₂ + a₃), by positivity, ?_⟩
  intro K hK P hP M hM m v g hv η hη0 hηle L
  have hK0 : 0 ≤ K := by linarith
  have hKM : 0 ≤ K + M := by linarith
  obtain ⟨G, hGdef⟩ : ∃ G : ℕ → ℝ, ∀ n, G n = √(muScaleDeviation P (2 * (K + M)) m n L) + η n +
      (K + M) * √(muScaleDeviation P (2 * (K + M)) m n L) / η n := ⟨_, fun _ => rfl⟩
  have hG0 : ∀ n, 0 ≤ G n := fun n => by
    have := hη0 n
    rw [hGdef]
    positivity
  have hGs : ∀ n, √(muScaleDeviation P (2 * (K + M)) m n L) ≤ G n := fun n => by
    have := hη0 n
    have h : 0 ≤ (K + M) * √(muScaleDeviation P (2 * (K + M)) m n L) / η n := by positivity
    rw [hGdef]
    linarith
  have hS0 : 0 ≤ ∑ n ∈ Finset.range m, (3 : ℝ) ^ n * G n :=
    Finset.sum_nonneg fun n _ => mul_nonneg (by positivity) (hG0 n)
  have hbound : ∀ p : originBall d M,
      vectorHatNegativeSobolevNorm (triadicCube d m) (fun x => g L p x - p) +
        vectorHatNegativeSobolevNorm (triadicCube d m)
          (fun x => L.flux (g L p x) x - effFlux P p) ≤
      ENNReal.ofReal ((C₁ + C₁ * a₀ + C₃ * A + C₃ * (2 * Λ + a₂ + a₃)) * (K + M) +
        (C₁ + C₁ * a₀ + C₃ * A + C₃ * (2 * Λ + a₂ + a₃)) *
          ∑ n ∈ Finset.range m, (3 : ℝ) ^ n * G n) := by
    intro p
    have hp : euclideanNorm p.1 < M := p.2
    have hp0 := euclideanNorm_nonneg p.1
    have hv' := hv L p.1 p.2
    have hpR : p.1 ∈ originBall d (2 * (K + M)) := by
      show euclideanNorm p.1 < 2 * (K + M)
      linarith
    have hsqrt₁ : ∀ n ∈ Finset.range m,
        √(2 * ((((3 : ℝ) ^ (m - n)) ^ d)⁻¹ *
          ∑ z : Fin d → Fin (3 ^ (m - n)), L.mu (partitionCube n (m - n) z) p.1 -
            L.mu (triadicCube d m) p.1)) ≤ a₀ * G n := by
      intro n _
      have hT0 := muScaleDeviation_nonneg P (2 * (K + M)) m n L
      have hD := average_mu_partitionCube_sub_le hK hP m n hpR L
      have h := sqrt_le_sum_of_le_dev (c₁ := a₀) (c₂ := 0) (c₃ := 0) (a := √(muScaleDeviation P
        (2 * (K + M)) m n L)) (u := 0) (e := 0) ha₀ le_rfl le_rfl (Real.sqrt_nonneg _) le_rfl
        le_rfl (X := 2 * ((((3 : ℝ) ^ (m - n)) ^ d)⁻¹ *
          ∑ z : Fin d → Fin (3 ^ (m - n)), L.mu (partitionCube n (m - n) z) p.1 -
            L.mu (triadicCube d m) p.1)) (by
          have := Real.sq_sqrt hT0
          rw [ha₀sq]
          nlinarith)
      have := mul_le_mul_of_nonneg_left (hGs n) ha₀
      linarith
    have hsqrt₂ : ∀ n ∈ Finset.range m,
        √(4 * Λ ^ 2 * ((((3 : ℝ) ^ (m - n)) ^ d)⁻¹ *
          ∑ z : Fin d → Fin (3 ^ (m - n)), L.mu (partitionCube n (m - n) z) p.1 -
            L.mu (triadicCube d m) p.1) +
          2 * ((((3 : ℝ) ^ (m - n)) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ (m - n)),
            euclideanSq (gradient (L.mu (partitionCube n (m - n) z)) p.1 -
              gradient (effLagrangian P) p.1))) ≤ (2 * Λ + a₂ + a₃) * G n := by
      intro n _
      have h := sqrt_flux_term_le hΛ hK hP hM m n hp (hη0 n) (hηle n) L ha₂ ha₃ ha₂sq ha₃sq
      have hs := Real.sqrt_nonneg (muScaleDeviation P (2 * (K + M)) m n L)
      have hu : 0 ≤ (K + M) * √(muScaleDeviation P (2 * (K + M)) m n L) / η n := by
        have := hη0 n
        positivity
      have he := (hη0 n).le
      rw [hGdef]
      nlinarith [mul_nonneg hΛ he, mul_nonneg hΛ hu, mul_nonneg ha₂ hs, mul_nonneg ha₂ he,
        mul_nonneg ha₃ hs, mul_nonneg ha₃ hu]
    have hY₁ : vectorHatNegativeSobolevNorm (triadicCube d m) (fun x => g L p x - p) ≤
        ENNReal.ofReal (C₁ * (K + M) + C₁ * a₀ * ∑ n ∈ Finset.range m, (3 : ℝ) ^ n * G n) := by
      refine (h₁ hK0 L m p.1 (v L p.1) (g L p.1) hv').trans (ENNReal.ofReal_le_ofReal ?_)
      have hs : ∑ n ∈ Finset.range m, (3 : ℝ) ^ n * √(2 * ((((3 : ℝ) ^ (m - n)) ^ d)⁻¹ *
          ∑ z : Fin d → Fin (3 ^ (m - n)), L.mu (partitionCube n (m - n) z) p.1 -
            L.mu (triadicCube d m) p.1)) ≤ a₀ * ∑ n ∈ Finset.range m, (3 : ℝ) ^ n * G n := by
        calc _ ≤ ∑ n ∈ Finset.range m, (3 : ℝ) ^ n * (a₀ * G n) :=
              Finset.sum_le_sum fun n hn =>
                mul_le_mul_of_nonneg_left (hsqrt₁ n hn) (by positivity)
          _ = _ := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun n _ => by ring
      have h1 := mul_le_mul_of_nonneg_left hs hC₁
      have h2 := mul_le_mul_of_nonneg_left (show K + euclideanNorm p.1 ≤ K + M by linarith) hC₁
      linarith
    have hY₂ : vectorHatNegativeSobolevNorm (triadicCube d m)
        (fun x => L.flux (g L p x) x - effFlux P p) ≤
        ENNReal.ofReal (C₃ * A * (K + M) +
          C₃ * (2 * Λ + a₂ + a₃) * ∑ n ∈ Finset.range m, (3 : ℝ) ^ n * G n) := by
      refine (h₃ L m p.1 (v L p.1) (g L p.1) hv' (effFlux P p.1)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hr := Lagrangian.IsMinimizer.vectorRms_flux_sub_le hΛ m hv' (effFlux P p.1)
      have hr2 := h₂ hK0 L m p.1 (v L p.1) (g L p.1) hv'
      have hc : euclideanNorm (effFlux P p.1) ≤ Λ ^ 2 * (euclideanNorm p.1 + 2 * K) :=
        euclideanNorm_gradient_effLagrangian_le hK hP p.1
      have h_a : vectorRms volume (triadicCube d m) (fun x => g L p.1 x - p.1) ≤
          C₂ * (K + M) := hr2.trans (mul_le_mul_of_nonneg_left (by linarith) hC₂)
      have h_b : Λ * (vectorRms volume (triadicCube d m) (fun x => g L p.1 x - p.1) +
          euclideanNorm p.1) ≤ Λ * (C₂ * (K + M) + (K + M)) :=
        mul_le_mul_of_nonneg_left (by linarith) hΛ
      have h_c : euclideanNorm (effFlux P p.1) ≤ Λ ^ 2 * (2 * (K + M)) :=
        hc.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg Λ))
      have hrms : vectorRms volume (triadicCube d m)
          (fun x => L.flux (g L p x) x - effFlux P p) ≤ A * (K + M) := by
        rw [hAdef]
        nlinarith
      have hs : ∑ n ∈ Finset.range m, (3 : ℝ) ^ n *
          √(4 * Λ ^ 2 * ((((3 : ℝ) ^ (m - n)) ^ d)⁻¹ *
            ∑ z : Fin d → Fin (3 ^ (m - n)), L.mu (partitionCube n (m - n) z) p.1 -
              L.mu (triadicCube d m) p.1) +
            2 * ((((3 : ℝ) ^ (m - n)) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ (m - n)),
              euclideanSq (gradient (L.mu (partitionCube n (m - n) z)) p.1 -
                effFlux P p.1))) ≤
          (2 * Λ + a₂ + a₃) * ∑ n ∈ Finset.range m, (3 : ℝ) ^ n * G n := by
        calc _ ≤ ∑ n ∈ Finset.range m, (3 : ℝ) ^ n * ((2 * Λ + a₂ + a₃) * G n) :=
              Finset.sum_le_sum fun n hn =>
                mul_le_mul_of_nonneg_left (hsqrt₂ n hn) (by positivity)
          _ = _ := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun n _ => by ring
      have h1 := mul_le_mul_of_nonneg_left hs hC₃
      have h2 := mul_le_mul_of_nonneg_left hrms hC₃
      linarith
    calc _ ≤ _ + _ := add_le_add hY₁ hY₂
      _ = ENNReal.ofReal ((C₁ * (K + M) + C₁ * a₀ * ∑ n ∈ Finset.range m, (3 : ℝ) ^ n * G n) +
          (C₃ * A * (K + M) +
            C₃ * (2 * Λ + a₂ + a₃) * ∑ n ∈ Finset.range m, (3 : ℝ) ^ n * G n)) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have d1 : 0 ≤ (C₁ * a₀ + C₃ * (2 * Λ + a₂ + a₃)) * (K + M) := by positivity
          have d2 : 0 ≤ (C₁ + C₃ * A) * ∑ n ∈ Finset.range m, (3 : ℝ) ^ n * G n :=
            mul_nonneg (by positivity) hS0
          linarith
  set C : ℝ := C₁ + C₁ * a₀ + C₃ * A + C₃ * (2 * Λ + a₂ + a₃) with hC
  have hC0 : 0 ≤ C := by positivity
  have hsum : ∑ n ∈ Finset.range m, (3 : ℝ) ^ n * ((3 : ℝ) ^ m)⁻¹ *
      (√(muScaleDeviation P (2 * (K + M)) m n L) + η n +
        (K + M) * √(muScaleDeviation P (2 * (K + M)) m n L) / η n) =
      ((3 : ℝ) ^ m)⁻¹ * ∑ n ∈ Finset.range m, (3 : ℝ) ^ n * G n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [hGdef]; ring
  have hmul : ENNReal.ofReal (((3 : ℝ) ^ m)⁻¹) *
      ENNReal.ofReal (C * (K + M) + C * ∑ n ∈ Finset.range m, (3 : ℝ) ^ n * G n) =
      ENNReal.ofReal (C * (K + M) * ((3 : ℝ) ^ m)⁻¹ +
        C * ∑ n ∈ Finset.range m, (3 : ℝ) ^ n * ((3 : ℝ) ^ m)⁻¹ *
          (√(muScaleDeviation P (2 * (K + M)) m n L) + η n +
            (K + M) * √(muScaleDeviation P (2 * (K + M)) m n L) / η n)) := by
    rw [← ENNReal.ofReal_mul (by positivity), hsum]
    congr 1
    ring
  unfold deviationSup
  rw [← hmul]
  exact mul_le_mul_right (iSup_le hbound) _

/-- **The deterministic bound on the random variable of (11.70)** (proof of Lemma 11.11, Steps 1
and 2).  There is `C(d, Λ) ≥ 0` such that, for every `K ≥ 1`, every law `P` satisfying the standing
assumptions, every `M ≥ 1`, every `m`, every family of minimizers `(v(·, □ₘ, p), ∇v(·, □ₘ, p))`
of `μ(□ₘ, p)`, `p ∈ B_M`, and all parameters `0 < ηₙ ≤ K + M`,
`3^{-m} sup_{p ∈ B_M} (‖∇v - p‖_{Ĥ⁻¹(□ₘ)} + ‖D_pL(∇v, ·) - D L̄(p)‖_{Ĥ⁻¹(□ₘ)})` is at most
`C (K + M) 3^{-m} + C Σ_{n<m} 3^{n-m} (√Aₙ + ηₙ + (K + M) √Aₙ / ηₙ)`,
where `Aₙ = muScaleDeviation P (2 (K + M)) m n L`. -/
theorem exists_deviationSup_le_sum [NeZero d] (Λ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K : ℝ}, 1 ≤ K → ∀ {P : Measure (Lagrangian d Λ K)},
      LagrangianLawHypotheses P → ∀ {M : ℝ}, 1 ≤ M → ∀ (m : ℕ)
      {v : Lagrangian d Λ K → Vec d → Vec d → ℝ}
      {g : Lagrangian d Λ K → Vec d → Vec d → Vec d},
      (∀ L : Lagrangian d Λ K, ∀ p ∈ originBall d M,
        L.IsMinimizer (triadicCube d m) p (v L p) (g L p)) →
      ∀ η : ℕ → ℝ, (∀ n, 0 < η n) → (∀ n, η n ≤ K + M) → ∀ L : Lagrangian d Λ K,
      deviationSup P M m g L ≤ ENNReal.ofReal (C * (K + M) * ((3 : ℝ) ^ m)⁻¹ +
        C * ∑ n ∈ Finset.range m, (3 : ℝ) ^ n * ((3 : ℝ) ^ m)⁻¹ *
          (√(muScaleDeviation P (2 * (K + M)) m n L) + η n +
            (K + M) * √(muScaleDeviation P (2 * (K + M)) m n L) / η n)) := by
  by_cases hΛ : 0 ≤ Λ
  · exact exists_deviationSup_le_sum_aux Λ hΛ
  · refine ⟨0, le_rfl, fun {K} _ {P} hP {M} _ m {v} {g} _ η _ _ L => ?_⟩
    exact absurd (zero_le_one.trans (L.one_le_of_pos (Nat.pos_of_neZero d))) hΛ

/-- **The deterministic bound on the real random variable of (11.70)**: the same bound for
`(deviationSup P M m g L).toReal`. -/
theorem exists_toReal_deviationSup_le_sum [NeZero d] (Λ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K : ℝ}, 1 ≤ K → ∀ {P : Measure (Lagrangian d Λ K)},
      LagrangianLawHypotheses P → ∀ {M : ℝ}, 1 ≤ M → ∀ (m : ℕ)
      {v : Lagrangian d Λ K → Vec d → Vec d → ℝ}
      {g : Lagrangian d Λ K → Vec d → Vec d → Vec d},
      (∀ L : Lagrangian d Λ K, ∀ p ∈ originBall d M,
        L.IsMinimizer (triadicCube d m) p (v L p) (g L p)) →
      ∀ η : ℕ → ℝ, (∀ n, 0 < η n) → (∀ n, η n ≤ K + M) → ∀ L : Lagrangian d Λ K,
      (deviationSup P M m g L).toReal ≤ C * (K + M) * ((3 : ℝ) ^ m)⁻¹ +
        C * ∑ n ∈ Finset.range m, (3 : ℝ) ^ n * ((3 : ℝ) ^ m)⁻¹ *
          (√(muScaleDeviation P (2 * (K + M)) m n L) + η n +
            (K + M) * √(muScaleDeviation P (2 * (K + M)) m n L) / η n) := by
  obtain ⟨C, hC, h⟩ := exists_deviationSup_le_sum (d := d) Λ
  refine ⟨C, hC, fun {K} hK {P} hP {M} hM m {v} {g} hv η hη0 hηle L => ?_⟩
  refine ENNReal.toReal_le_of_le_ofReal ?_ (h hK hP hM m hv η hη0 hηle L)
  refine add_nonneg (by positivity) (mul_nonneg hC (Finset.sum_nonneg fun n _ => ?_))
  have := hη0 n
  positivity

end QSH
