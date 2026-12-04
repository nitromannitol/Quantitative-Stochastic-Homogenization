import QuantitativeStochasticHomogenization.Ch11.Sec03.DefectDecay
import QuantitativeStochasticHomogenization.Ch11.Sec03.CoarseLagrangianLimit
import QuantitativeStochasticHomogenization.Ch11.Sec03.GradientLimit

/-!
# Proposition 11.8: decay of the expected duality defect at the gradient of `L̄`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.3, Proposition 11.8: the expected duality defect
`E J(□ₙ, p, D L̄(p))` at the gradient of the effective Lagrangian is integrable and decays like
`(K + |p|)² 3^{-nα}`.

The proof follows Steps 1–3 of the book. Step 1 is the decay of
`Fₙ(p) = E J(□ₙ, p, D L̄ₙ(p))`, hence `L̄ₙ → L̄`. Step 2 is the Cauchy property of the gradients
`D L̄ₙ(p)`, hence `D L̄ₙ(p) → D L̄(p)` with the rate `(K + |p|) 3^{-nα/2}`. Step 3 is the quadratic
bound (11.60) in `q`, applied with `q = D L̄(p)`.
-/

open MeasureTheory Filter Topology

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

private lemma euclideanSq_eq_euclideanNorm_sq_aux (v : Vec d) :
    euclideanSq v = euclideanNorm v ^ 2 := by
  unfold euclideanNorm euclideanSq dot
  exact (Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))).symm

private lemma euclideanNorm_le_card_mul_norm_aux (v : Vec d) : euclideanNorm v ≤ d * ‖v‖ := by
  have hsq : euclideanSq v ≤ (d * ‖v‖) ^ 2 := by
    unfold euclideanSq dot
    calc ∑ i, v i * v i ≤ ∑ _i : Fin d, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          have h := norm_le_pi_norm v i
          rw [Real.norm_eq_abs] at h
          nlinarith [abs_nonneg (v i), sq_abs (v i)]
      _ = d * ‖v‖ ^ 2 := by simp
      _ ≤ d * d * ‖v‖ ^ 2 := by
          have hd : (d : ℝ) ≤ d * d := by exact_mod_cast Nat.le_mul_self d
          nlinarith [sq_nonneg ‖v‖]
      _ = (d * ‖v‖) ^ 2 := by ring
  exact Real.sqrt_le_iff.2 ⟨by positivity, hsq⟩

private lemma continuous_euclideanNorm_aux : Continuous (euclideanNorm (d := d)) := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

private lemma three_rpow_neg_mul_eq_pow_aux (k : ℕ) (a : ℝ) :
    (3 : ℝ) ^ (-((k : ℝ) * a)) = ((3 : ℝ) ^ (-a)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

private lemma three_rpow_neg_mul_sq_aux (k : ℕ) (α : ℝ) :
    ((3 : ℝ) ^ (-((k : ℝ) * α / 2))) ^ 2 = (3 : ℝ) ^ (-((k : ℝ) * α)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  push_cast
  ring

private lemma tendsto_three_rpow_neg_mul_aux {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k : ℕ => (3 : ℝ) ^ (-((k : ℝ) * a))) atTop (𝓝 0) := by
  simp_rw [three_rpow_neg_mul_eq_pow_aux]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))

/-- Steps 1 and 2 of the proof of Proposition 11.8, given the decay of `Fₙ` and the Cauchy bound
of the gradients with a common rate: `L̄ₙ → L̄`, `L̄` is differentiable, `D L̄ₙ → D L̄`, and the
Cauchy bound passes to the limit. -/
private theorem coarseLagrangian_limits [NeZero d] {α C₁ : ℝ} (hα : 0 < α) (hC₁ : 0 ≤ C₁)
    {P : Measure (Lagrangian d Λ K)} (hP : LagrangianLawHypotheses P)
    (hdecay : ∀ (p : Vec d) (n : ℕ), ∫ L, L.dualityDefect (triadicCube d n) p
        (gradient (coarseLagrangian P (triadicCube d n)) p) ∂P ≤
      C₁ * (K + euclideanNorm p) ^ 2 * (3 : ℝ) ^ (-((n : ℝ) * α)))
    (hcauchy : ∀ (p : Vec d) (n m : ℕ), n ≤ m →
      euclideanNorm (gradient (coarseLagrangian P (triadicCube d m)) p -
          gradient (coarseLagrangian P (triadicCube d n)) p) ≤
        C₁ * (K + euclideanNorm p) * (3 : ℝ) ^ (-((n : ℝ) * α / 2))) :
    (∀ p : Vec d, Tendsto (fun n : ℕ => coarseLagrangian P (triadicCube d n) p) atTop
      (𝓝 (effLagrangian P p))) ∧
    Differentiable ℝ (effLagrangian P) ∧
    (∀ p : Vec d, Tendsto (fun n : ℕ => gradient (coarseLagrangian P (triadicCube d n)) p)
      atTop (𝓝 (gradient (effLagrangian P) p))) ∧
    ∀ (p : Vec d) (n : ℕ), euclideanNorm (gradient (effLagrangian P) p -
        gradient (coarseLagrangian P (triadicCube d n)) p) ≤
      C₁ * (K + euclideanNorm p) * (3 : ℝ) ^ (-((n : ℝ) * α / 2)) := by
  have hα' : 0 < α / 2 := by linarith
  have hF0 : ∀ p : Vec d, Tendsto (fun n : ℕ => ∫ L, L.dualityDefect (triadicCube d n) p
      (gradient (coarseLagrangian P (triadicCube d n)) p) ∂P) atTop (𝓝 0) := fun p => by
    have hup := (tendsto_three_rpow_neg_mul_aux hα).const_mul
      (C₁ * (K + euclideanNorm p) ^ 2)
    rw [mul_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n => ?_) (hdecay p)
    exact integral_nonneg fun L => Lagrangian.dualityDefect_triadicCube_nonneg L n p _
  have hlim := fun p => tendsto_coarseLagrangian_effLagrangian hP p (hF0 p)
  have hhalf : ∀ k : ℕ, (3 : ℝ) ^ (-((k : ℝ) * α / 2)) = (3 : ℝ) ^ (-((k : ℝ) * (α / 2))) :=
    fun k => by rw [mul_div_assoc]
  have hG : ∀ R : ℝ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n m : ℕ, n ≤ m → ∀ p : Vec d, ‖p‖ ≤ R →
        euclideanNorm (gradient (coarseLagrangian P (triadicCube d m)) p -
          gradient (coarseLagrangian P (triadicCube d n)) p) ≤ ε n := fun R => by
    refine ⟨fun n => C₁ * (K + d * R) * (3 : ℝ) ^ (-((n : ℝ) * α / 2)), ?_, ?_⟩
    · have := (tendsto_three_rpow_neg_mul_aux hα').const_mul (C₁ * (K + d * R))
      simp only [mul_zero] at this
      simpa only [hhalf] using this
    · intro n m hnm q hq
      refine (hcauchy q n m hnm).trans ?_
      have h1 : euclideanNorm q ≤ d * R := (euclideanNorm_le_card_mul_norm_aux q).trans
        (by gcongr)
      have h2 : 0 ≤ (3 : ℝ) ^ (-((n : ℝ) * α / 2)) := Real.rpow_nonneg (by norm_num) _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC₁) h2
  obtain ⟨hdiff, hgrad⟩ := differentiable_and_tendsto_gradient_of_uniformCauchy
    (differentiable_coarseLagrangian hP) hlim hG
  refine ⟨hlim, hdiff, hgrad, fun p n => ?_⟩
  have hc : Tendsto (fun m : ℕ => euclideanNorm (gradient (coarseLagrangian P
      (triadicCube d m)) p - gradient (coarseLagrangian P (triadicCube d n)) p)) atTop
      (𝓝 (euclideanNorm (gradient (effLagrangian P) p -
        gradient (coarseLagrangian P (triadicCube d n)) p))) :=
    ((continuous_euclideanNorm_aux.comp (continuous_id.sub continuous_const)).tendsto _).comp
      (hgrad p)
  exact le_of_tendsto hc ((eventually_ge_atTop n).mono fun m hm => hcauchy p n m hm)

/-- The coarse Lagrangians `L̄ₙ(p)` converge to `L̄(p)`. -/
theorem tendsto_coarseLagrangian_triadicCube_effLagrangian [NeZero d]
    {P : Measure (Lagrangian d Λ K)} (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (p : Vec d) :
    Tendsto (fun n : ℕ => coarseLagrangian P (triadicCube d n) p) atTop
      (𝓝 (effLagrangian P p)) := by
  obtain ⟨α, C₁, hα, -, hC₁, h⟩ :=
    exists_integral_dualityDefect_le_and_euclideanNorm_gradient_sub_le (d := d) Λ
  exact (coarseLagrangian_limits hα hC₁ hP (fun p => (h K hK P hP p).1)
    (fun p => (h K hK P hP p).2)).1 p

/-- The effective Lagrangian `L̄` is differentiable. -/
theorem differentiable_effLagrangian [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) : Differentiable ℝ (effLagrangian P) := by
  obtain ⟨α, C₁, hα, -, hC₁, h⟩ :=
    exists_integral_dualityDefect_le_and_euclideanNorm_gradient_sub_le (d := d) Λ
  exact (coarseLagrangian_limits hα hC₁ hP (fun p => (h K hK P hP p).1)
    (fun p => (h K hK P hP p).2)).2.1

/-- The gradients `D L̄ₙ(p)` converge to `D L̄(p)`. -/
theorem tendsto_gradient_coarseLagrangian_triadicCube [NeZero d]
    {P : Measure (Lagrangian d Λ K)} (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (p : Vec d) :
    Tendsto (fun n : ℕ => gradient (coarseLagrangian P (triadicCube d n)) p) atTop
      (𝓝 (gradient (effLagrangian P) p)) := by
  obtain ⟨α, C₁, hα, -, hC₁, h⟩ :=
    exists_integral_dualityDefect_le_and_euclideanNorm_gradient_sub_le (d := d) Λ
  exact (coarseLagrangian_limits hα hC₁ hP (fun p => (h K hK P hP p).1)
    (fun p => (h K hK P hP p).2)).2.2.1 p

/-- The gradients `D L̄ₙ(p)` approach `D L̄(p)` at the rate `(K + |p|) 3^{-nα/2}`. -/
theorem exists_euclideanNorm_gradient_effLagrangian_sub_le [NeZero d] (Λ : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ 0 ≤ C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ (p : Vec d) (n : ℕ),
        euclideanNorm (gradient (effLagrangian P) p -
            gradient (coarseLagrangian P (triadicCube d n)) p) ≤
          C * (K + euclideanNorm p) * (3 : ℝ) ^ (-((n : ℝ) * α / 2)) := by
  obtain ⟨α, C₁, hα, hα2, hC₁, h⟩ :=
    exists_integral_dualityDefect_le_and_euclideanNorm_gradient_sub_le (d := d) Λ
  exact ⟨α, C₁, hα, hα2, hC₁, fun K hK P hP =>
    (coarseLagrangian_limits hα hC₁ hP (fun p => (h K hK P hP p).1)
      (fun p => (h K hK P hP p).2)).2.2.2⟩

/-- **Proposition 11.8**, (11.54): there are `α(d, Λ) ∈ (0, ½]` and `C(d, Λ) < ∞` such that, for
every `K ∈ [1, ∞)`, every law `P`, `p ∈ ℝᵈ` and `n ∈ ℕ`, `J(□_n, p, D L̄(p))` is integrable and
`E J(□_n, p, D L̄(p)) ≤ C (K+|p|)² 3^{-nα}`.
Departures: `[NeZero d]` (see `theorem_11_4`); no `1 < Λ` (see `theorem_11_4`);
`D L̄ = gradient (effLagrangian P)`, differentiability of `L̄` (the book's `L ∈ Ω`-type
regularity, (11.13)) is not an hypothesis; integrability added to the conclusion. -/
theorem proposition_11_8 {Λ : ℝ} [NeZero d] :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ 0 ≤ C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ (p : Vec d) (n : ℕ),
        Integrable (fun L => L.dualityDefect (triadicCube d n) p
          (gradient (effLagrangian P) p)) P ∧
        ∫ L, L.dualityDefect (triadicCube d n) p (gradient (effLagrangian P) p) ∂P ≤
          C * (K + euclideanNorm p) ^ 2 * (3 : ℝ) ^ (-((n : ℝ) * α)) := by
  obtain ⟨α, C₁, hα, hα2, hC₁, h⟩ :=
    exists_integral_dualityDefect_le_and_euclideanNorm_gradient_sub_le (d := d) Λ
  refine ⟨α, C₁ + C₁ ^ 2 / 2, hα, hα2, by positivity, fun K hK P hP p n => ?_⟩
  have hcau := (coarseLagrangian_limits hα hC₁ hP (fun p => (h K hK P hP p).1)
    (fun p => (h K hK P hP p).2)).2.2.2 p n
  obtain ⟨hint, hle⟩ := integral_dualityDefect_le_add_euclideanSq hP n p
    (gradient (effLagrangian P) p)
  refine ⟨hint, hle.trans ?_⟩
  have hsq : euclideanSq (gradient (effLagrangian P) p -
      gradient (coarseLagrangian P (triadicCube d n)) p) ≤
        C₁ ^ 2 * (K + euclideanNorm p) ^ 2 * (3 : ℝ) ^ (-((n : ℝ) * α)) := by
    rw [euclideanSq_eq_euclideanNorm_sq_aux, ← three_rpow_neg_mul_sq_aux n α]
    calc _ ≤ (C₁ * (K + euclideanNorm p) * (3 : ℝ) ^ (-((n : ℝ) * α / 2))) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hcau 2
      _ = _ := by ring
  have h0 := (h K hK P hP p).1 n
  nlinarith

end QSH
