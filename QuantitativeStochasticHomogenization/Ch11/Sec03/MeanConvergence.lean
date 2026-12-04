import QuantitativeStochasticHomogenization.Ch11.Sec03.EffectiveLagrangianConvexity

/-!
# Convergence of the expected `μ` and `μ*` to the effective Lagrangians

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.3, proof of Theorem 11.4, Step 1. Write `L̄ₙ` for the coarse Lagrangian of
the triadic cube `□ₙ`, `L̄` for the effective Lagrangian and `L̄*` for its convex dual.

* `effLagrangianDual_le_integral_muStar`: `E μ*(□ₙ, q) ≥ L̄*(q)`, because `L̄ₙ ≤ L̄`;
* `exists_integral_mu_muStar_sub_effLagrangian_le`: (11.62) and (11.63), the quantities
  `E μ(□ₙ, p) - L̄(p)` and `E μ*(□ₙ, p) - L̄*(p)` lie between `0` and `C (K + |p|)² 3^{-nα}`;
* `tendsto_integral_muStar_effLagrangianDual`: Exercise 11.9, (11.61),
  `L̄*(q) = lim E μ*(□ₙ, q)`.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

/-- Every value `p · q - E μ*(□ₙ, q)` is at most `L̄ₙ(p)`. -/
private theorem dot_sub_integral_muStar_le_coarseLagrangian' [NeZero d]
    {P : Measure (Lagrangian d Λ K)} (hP : LagrangianLawHypotheses P) (n : ℕ) (p q : Vec d) :
    dot p q - ∫ L, L.muStar (triadicCube d n) q ∂P ≤ coarseLagrangian P (triadicCube d n) p := by
  have h := (integral_muStar_quadratic_bounds hP n
    (gradient (coarseLagrangian P (triadicCube d n)) p) q).1
  have hsub : ∀ a b c : Vec d, dot (a - b) c = dot a c - dot b c := fun a b c => by
    simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [integral_gradient_muStar_gradient_coarseLagrangian hP n p, hsub,
    dot_comm' q p, dot_comm' (gradient (coarseLagrangian P (triadicCube d n)) p) p] at h
  have := hP.1
  obtain ⟨L⟩ := nonempty_of_isProbabilityMeasure P
  have hΛ : 0 < Λ := by linarith [L.one_le_of_pos (Nat.pos_of_neZero d)]
  have h0 : 0 ≤ 1 / (2 * Λ ^ 2) * euclideanSq
      (q - gradient (coarseLagrangian P (triadicCube d n)) p) :=
    mul_nonneg (by positivity) (euclideanSq_nonneg _)
  have h1 := coarseLagrangian_triadicCube_eq hP n p
  linarith

/-- The coarse Lagrangians `L̄ₙ(p)` are nondecreasing in `n`, since `E μ*(□ₙ, ·)` is
nonincreasing. -/
private theorem coarseLagrangian_triadicCube_le_succ [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (n : ℕ) (p : Vec d) :
    coarseLagrangian P (triadicCube d n) p ≤ coarseLagrangian P (triadicCube d (n + 1)) p := by
  have h1 := coarseLagrangian_triadicCube_eq hP n p
  have h2 := dot_sub_integral_muStar_le_coarseLagrangian' hP (n + 1) p
    (gradient (coarseLagrangian P (triadicCube d n)) p)
  have h3 := tauStar_nonneg hP n (gradient (coarseLagrangian P (triadicCube d n)) p)
  unfold tauStar at h3
  linarith

/-- The coarse Lagrangians satisfy `L̄ₙ(p) ≤ L̄(p)`. -/
private theorem coarseLagrangian_triadicCube_le_effLagrangian [NeZero d]
    {P : Measure (Lagrangian d Λ K)} (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (n : ℕ)
    (p : Vec d) : coarseLagrangian P (triadicCube d n) p ≤ effLagrangian P p :=
  (monotone_nat_of_le_succ fun m => coarseLagrangian_triadicCube_le_succ hP m p).ge_of_tendsto
    (tendsto_coarseLagrangian_triadicCube_effLagrangian hK hP p) n

/-- `E μ*(□ₙ, q) ≥ L̄*(q)`. -/
theorem effLagrangianDual_le_integral_muStar [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (n : ℕ) (q : Vec d) :
    effLagrangianDual P q ≤ ∫ L, L.muStar (triadicCube d n) q ∂P := by
  refine ciSup_le fun p => ?_
  have h1 := dot_sub_integral_muStar_le_coarseLagrangian' hP n p q
  have h2 := coarseLagrangian_triadicCube_le_effLagrangian hK hP n p
  linarith

/-- `E μ(□ₙ, p) ≥ L̄(p)`. -/
private theorem effLagrangian_le_integral_mu [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (n : ℕ) (p : Vec d) :
    effLagrangian P p ≤ ∫ L, L.mu (triadicCube d n) p ∂P :=
  (antitone_nat_of_succ_le fun m => by
    linarith [tau_nonneg hP m p, show tau P m p =
      (∫ L, L.mu (triadicCube d m) p ∂P) - ∫ L, L.mu (triadicCube d (m + 1)) p ∂P from rfl]
    : Antitone fun n : ℕ => ∫ L, L.mu (triadicCube d n) p ∂P).le_of_tendsto
    (tendsto_integral_mu_effLagrangian hP p) n

/-- The expected duality defect at `q` equals `E μ(□ₙ, p) + E μ*(□ₙ, q) - p · q`. -/
private theorem integral_dualityDefect_triadicCube_eq [NeZero d]
    {P : Measure (Lagrangian d Λ K)} (hP : LagrangianLawHypotheses P) (n : ℕ) (p q : Vec d) :
    ∫ L, L.dualityDefect (triadicCube d n) p q ∂P =
      ∫ L, L.mu (triadicCube d n) p ∂P + ∫ L, L.muStar (triadicCube d n) q ∂P - dot p q := by
  have := hP.1
  have hI : Integrable (fun L : Lagrangian d Λ K => L.mu (triadicCube d n) p +
      L.muStar (triadicCube d n) q) P :=
    (integrable_mu_triadicCube hP n p).fun_add (integrable_muStar_triadicCube hP n q)
  unfold Lagrangian.dualityDefect
  rw [integral_sub hI (integrable_const _),
    integral_add (integrable_mu_triadicCube hP n p) (integrable_muStar_triadicCube hP n q)]
  simp

/-- `3^{-(k a)} = (3^{-a})^k`. -/
private theorem three_rpow_neg_mul_eq_pow (k : ℕ) (a : ℝ) :
    (3 : ℝ) ^ (-((k : ℝ) * a)) = ((3 : ℝ) ^ (-a)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

/-- `3^{-(k a)} → 0` for `a > 0`. -/
private theorem tendsto_three_rpow_neg_mul {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k : ℕ => (3 : ℝ) ^ (-((k : ℝ) * a))) atTop (𝓝 0) := by
  simp_rw [three_rpow_neg_mul_eq_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))

/-- **(11.62) and (11.63)**: there are `α(d, Λ) ∈ (0, ½]` and `C(d, Λ) < ∞` such that, for every
`K ≥ 1`, every law `P`, `p ∈ ℝᵈ` and `n ∈ ℕ`, both `E μ(□ₙ, p) - L̄(p)` and
`E μ*(□ₙ, p) - L̄*(p)` lie in `[0, C (K + |p|)² 3^{-nα}]`. -/
theorem exists_integral_mu_muStar_sub_effLagrangian_le [NeZero d] (Λ : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ 0 ≤ C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ (p : Vec d) (n : ℕ),
        (0 ≤ ∫ L, L.mu (triadicCube d n) p ∂P - effLagrangian P p ∧
          ∫ L, L.mu (triadicCube d n) p ∂P - effLagrangian P p ≤
            C * (K + euclideanNorm p) ^ 2 * (3 : ℝ) ^ (-((n : ℝ) * α))) ∧
        (0 ≤ ∫ L, L.muStar (triadicCube d n) p ∂P - effLagrangianDual P p ∧
          ∫ L, L.muStar (triadicCube d n) p ∂P - effLagrangianDual P p ≤
            C * (K + euclideanNorm p) ^ 2 * (3 : ℝ) ^ (-((n : ℝ) * α))) := by
  obtain ⟨α, C₈, hα, hα2, hC₈, h8⟩ := proposition_11_8 (Λ := Λ) (d := d)
  set M : ℝ := 3 + 4 * Λ ^ 2 with hM
  have hM1 : 1 ≤ M ^ 2 := by
    have : 1 ≤ M := by rw [hM]; nlinarith [sq_nonneg Λ]
    nlinarith
  refine ⟨α, C₈ * M ^ 2, hα, hα2, by positivity, fun K hK P hP p n => ?_⟩
  have hpos : 0 ≤ (3 : ℝ) ^ (-((n : ℝ) * α)) := Real.rpow_nonneg (by norm_num) _
  have hC : C₈ ≤ C₈ * M ^ 2 := le_mul_of_one_le_right hC₈ hM1
  have hnp := euclideanNorm_nonneg p
  have hJ := (h8 K hK P hP p n).2
  have hsq : 0 ≤ (K + euclideanNorm p) ^ 2 := sq_nonneg _
  have hmono : C₈ * (K + euclideanNorm p) ^ 2 * (3 : ℝ) ^ (-((n : ℝ) * α)) ≤
      C₈ * M ^ 2 * (K + euclideanNorm p) ^ 2 * (3 : ℝ) ^ (-((n : ℝ) * α)) := by
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC hsq) hpos
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · linarith [effLagrangian_le_integral_mu hP n p]
  · set q := gradient (effLagrangian P) p
    have h1 := integral_dualityDefect_triadicCube_eq hP n p q
    have h2 := effLagrangianDual_gradient_effLagrangian hK hP p
    have h3 := effLagrangianDual_le_integral_muStar hK hP n q
    linarith
  · linarith [effLagrangianDual_le_integral_muStar hK hP n p]
  · obtain ⟨p', hp', hnorm⟩ := exists_gradient_effLagrangian_eq hK hP p
    have hJ' := (h8 K hK P hP p' n).2
    rw [hp'] at hJ'
    have h1 := integral_dualityDefect_triadicCube_eq hP n p' p
    have h2 := effLagrangianDual_gradient_effLagrangian hK hP p'
    rw [hp'] at h2
    have h3 := effLagrangian_le_integral_mu hP n p'
    have hnp' := euclideanNorm_nonneg p'
    have hΛ2 := sq_nonneg Λ
    have hK0 : 0 ≤ K := by linarith
    have hb : K + euclideanNorm p' ≤ M * (K + euclideanNorm p) := by
      rw [hM]; nlinarith [mul_nonneg hΛ2 hK0, mul_nonneg hΛ2 hnp, mul_nonneg hK0 hnp]
    have hb2 : (K + euclideanNorm p') ^ 2 ≤ M ^ 2 * (K + euclideanNorm p) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) hb 2
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb2 hC₈) hpos
    nlinarith

/-- **Exercise 11.9**, (11.61): `L̄*(q) = lim E μ*(□ₙ, q)`. -/
theorem tendsto_integral_muStar_effLagrangianDual [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (q : Vec d) :
    Tendsto (fun n : ℕ => ∫ L, L.muStar (triadicCube d n) q ∂P) atTop
      (𝓝 (effLagrangianDual P q)) := by
  obtain ⟨α, C, hα, -, hC, h⟩ := exists_integral_mu_muStar_sub_effLagrangian_le (d := d) Λ
  have hup := (tendsto_three_rpow_neg_mul hα).const_mul (C * (K + euclideanNorm q) ^ 2)
  rw [mul_zero] at hup
  have hsub : Tendsto (fun n : ℕ => ∫ L, L.muStar (triadicCube d n) q ∂P -
      effLagrangianDual P q) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n => (h K hK P hP q n).2.1) fun n => (h K hK P hP q n).2.2
  simpa using hsub.add_const (effLagrangianDual P q)

end QSH
