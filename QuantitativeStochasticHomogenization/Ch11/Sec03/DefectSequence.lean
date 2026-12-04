import QuantitativeStochasticHomogenization.Ch11.Sec03.CoarseLagrangian
import QuantitativeStochasticHomogenization.Ch11.Sec03.MinimizerSubcubes
import QuantitativeStochasticHomogenization.Ch11.Sec02.MinimizerSolution
import QuantitativeStochasticHomogenization.Ch11.Sec03.MuExpectation

/-!
# The expected duality defect along the coarse Lagrangian gradients

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.3, proof of Proposition 11.8, Step 1. For `Fₙ(p) = E J(□ₙ, p, D L̄ₙ(p))`:

* `Lagrangian.dualityDefect_triadicCube_nonneg`: `J(□ₙ, p, q) ≥ 0`, (11.18);
* `coarseLagrangian_triadicCube_eq`: `L̄ₙ(p) = p · D L̄ₙ(p) - E μ*(□ₙ, D L̄ₙ(p))`, the supremum
  defining `L̄ₙ` is attained at `D L̄ₙ(p)`;
* `integral_dualityDefect_gradient_coarseLagrangian`: `Fₙ(p) = E μ(□ₙ, p) - L̄ₙ(p)`, with
  integrability;
* `tau_add_tauStar_le_integral_dualityDefect_sub`: (11.55),
  `Fₙ(p) - Fₙ₊₁(p) ≥ τₙ*(D L̄ₙ(p)) + τₙ(p)`;
* `integral_dualityDefect_zero_le`: (11.57), `F₀(p) ≤ (|Λ| + 1) (K + |p|)²`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

namespace Lagrangian

/-- **(11.18)**: `J(□ₙ, p, q) ≥ 0`.  The minimizer of `μ(□ₙ, p)` is a competitor for `μ*(□ₙ, q)`. -/
theorem dualityDefect_triadicCube_nonneg (L : Lagrangian d Λ K) (n : ℕ) (p q : Vec d) :
    0 ≤ L.dualityDefect (triadicCube d n) p q := by
  have hUb := isBounded_triadicCube (d := d) n
  have hU0 := volume_triadicCube_ne_zero d n
  obtain ⟨v, gv, hv⟩ := L.exists_isMinimizer hUb hU0 p
  have hUt : volume (triadicCube d n) ≠ ⊤ := hUb.measure_lt_top.ne
  have hfin : IsFiniteMeasure (volume.restrict (triadicCube d n)) :=
    isFiniteMeasure_restrict.mpr hUt
  have hH := hv.h1 hUb
  have hg : MemLp gv 2 (volume.restrict (triadicCube d n)) := hH.2.1
  have hmean : ∀ i, ⨍ x in triadicCube d n, gv x i = p i := fun i => by
    have := hv.setAverage_sub_eq hU0 hUt gv hg i
    simp only [sub_self, average_zero] at this
    linarith
  have hdot : ⨍ x in triadicCube d n, dot q (gv x) = dot q p := by
    simp only [dot, setAverage_eq, smul_eq_mul]
    rw [integral_finsetSum _ fun i _ =>
      ((MemLp.eval hg i).integrable one_le_two).const_mul (q i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hmean i
    rw [setAverage_eq, smul_eq_mul] at this
    rw [integral_const_mul, ← this]
    ring
  have hsplit : ⨍ x in triadicCube d n, (-L.toFun (gv x) x + dot q (gv x)) =
      -L.mu (triadicCube d n) p + dot q p := by
    have h := integral_add (L.integrable_toFun_comp hUt hg).neg (integrable_dot_comp hUt q hg)
    simp only [Pi.neg_apply, integral_neg] at h
    rw [← hdot, ← hv.2]
    simp only [setAverage_eq, smul_eq_mul]
    rw [h]
    ring
  have key := L.le_muStar_of_H1 hUt hH q
  rw [hsplit] at key
  unfold dualityDefect
  rw [dot_comm' p q]
  linarith

end Lagrangian

/-- The function `q ↦ p · q - E μ*(□ₙ, q)` is maximal at `q = D L̄ₙ(p)`, by the lower bound in
(11.29) and (11.35). -/
private theorem dot_sub_integral_muStar_le [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (n : ℕ) (p q : Vec d) :
    dot p q - ∫ L, L.muStar (triadicCube d n) q ∂P ≤
      dot p (gradient (coarseLagrangian P (triadicCube d n)) p) -
        ∫ L, L.muStar (triadicCube d n) (gradient (coarseLagrangian P (triadicCube d n)) p) ∂P := by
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
  linarith

/-- The supremum defining `L̄ₙ(p)` is attained at `D L̄ₙ(p)`:
`L̄ₙ(p) = p · D L̄ₙ(p) - E μ*(□ₙ, D L̄ₙ(p))`. -/
theorem coarseLagrangian_triadicCube_eq [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (n : ℕ) (p : Vec d) :
    coarseLagrangian P (triadicCube d n) p =
      dot p (gradient (coarseLagrangian P (triadicCube d n)) p) -
        ∫ L, L.muStar (triadicCube d n) (gradient (coarseLagrangian P (triadicCube d n)) p) ∂P :=
  IsGreatest.csSup_eq ⟨⟨_, rfl⟩, by
    rintro _ ⟨q, rfl⟩
    exact dot_sub_integral_muStar_le hP n p q⟩

/-- Every value `p · q - E μ*(□ₙ, q)` is at most `L̄ₙ(p)`. -/
private theorem dot_sub_integral_muStar_le_coarseLagrangian [NeZero d]
    {P : Measure (Lagrangian d Λ K)} (hP : LagrangianLawHypotheses P) (n : ℕ) (p q : Vec d) :
    dot p q - ∫ L, L.muStar (triadicCube d n) q ∂P ≤ coarseLagrangian P (triadicCube d n) p :=
  le_ciSup (f := fun q : Vec d => dot p q - ∫ L, L.muStar (triadicCube d n) q ∂P)
    ⟨_, by
      rintro _ ⟨q', rfl⟩
      exact dot_sub_integral_muStar_le hP n p q'⟩ q

/-- `Fₙ(p) = E J(□ₙ, p, D L̄ₙ(p)) = E μ(□ₙ, p) - L̄ₙ(p)`, together with the integrability of
`L ↦ J(□ₙ, p, D L̄ₙ(p))`. -/
theorem integral_dualityDefect_gradient_coarseLagrangian [NeZero d]
    {P : Measure (Lagrangian d Λ K)} (hP : LagrangianLawHypotheses P) (n : ℕ) (p : Vec d) :
    Integrable (fun L : Lagrangian d Λ K => L.dualityDefect (triadicCube d n) p
      (gradient (coarseLagrangian P (triadicCube d n)) p)) P ∧
    ∫ L, L.dualityDefect (triadicCube d n) p
        (gradient (coarseLagrangian P (triadicCube d n)) p) ∂P =
      ∫ L, L.mu (triadicCube d n) p ∂P - coarseLagrangian P (triadicCube d n) p := by
  have := hP.1
  have hI : Integrable (fun L : Lagrangian d Λ K => L.mu (triadicCube d n) p +
      L.muStar (triadicCube d n) (gradient (coarseLagrangian P (triadicCube d n)) p)) P :=
    (integrable_mu_triadicCube hP n p).fun_add (integrable_muStar_triadicCube hP n _)
  refine ⟨hI.sub (integrable_const _), ?_⟩
  unfold Lagrangian.dualityDefect
  rw [integral_sub hI (integrable_const _),
    integral_add (integrable_mu_triadicCube hP n p) (integrable_muStar_triadicCube hP n _),
    coarseLagrangian_triadicCube_eq hP n p]
  simp
  ring

/-- **(11.55)**: `Fₙ(p) - Fₙ₊₁(p) ≥ τₙ*(D L̄ₙ(p)) + τₙ(p)`, where
`Fₙ(p) = E J(□ₙ, p, D L̄ₙ(p))`. -/
theorem tau_add_tauStar_le_integral_dualityDefect_sub [NeZero d]
    {P : Measure (Lagrangian d Λ K)} (hP : LagrangianLawHypotheses P) (n : ℕ) (p : Vec d) :
    tau P n p + tauStar P n (gradient (coarseLagrangian P (triadicCube d n)) p) ≤
      ∫ L, L.dualityDefect (triadicCube d n) p
          (gradient (coarseLagrangian P (triadicCube d n)) p) ∂P -
        ∫ L, L.dualityDefect (triadicCube d (n + 1)) p
          (gradient (coarseLagrangian P (triadicCube d (n + 1))) p) ∂P := by
  rw [(integral_dualityDefect_gradient_coarseLagrangian hP n p).2,
    (integral_dualityDefect_gradient_coarseLagrangian hP (n + 1) p).2, tau, tauStar]
  have h1 := dot_sub_integral_muStar_le_coarseLagrangian hP (n + 1) p
    (gradient (coarseLagrangian P (triadicCube d n)) p)
  have h2 := coarseLagrangian_triadicCube_eq hP n p
  linarith

/-- **(11.57)**: `F₀(p) = E J(□₀, p, D L̄₀(p)) ≤ (|Λ| + 1) (K + |p|)²`. -/
theorem integral_dualityDefect_zero_le [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (hK : 0 ≤ K) (p : Vec d) :
    ∫ L, L.dualityDefect (triadicCube d 0) p
        (gradient (coarseLagrangian P (triadicCube d 0)) p) ∂P ≤
      (|Λ| + 1) * (K + euclideanNorm p) ^ 2 := by
  have := hP.1
  rw [(integral_dualityDefect_gradient_coarseLagrangian hP 0 p).2]
  have hμ : ∫ L, L.mu (triadicCube d 0) p ∂P ≤ Λ / 2 * euclideanSq p + K * euclideanNorm p := by
    have := integral_mono (integrable_mu_triadicCube hP 0 p)
      (integrable_const (Λ / 2 * euclideanSq p + K * euclideanNorm p))
      fun L => L.mu_le_growth (isBounded_triadicCube 0) (volume_triadicCube_ne_zero d 0) p
    simpa using this
  have hσ : ∫ L, L.muStar (triadicCube d 0) (0 : Vec d) ∂P ≤ K ^ 2 / 2 := by
    have := integral_mono (integrable_muStar_triadicCube hP 0 (0 : Vec d))
      (integrable_const ((|K| + euclideanNorm (0 : Vec d)) ^ 2 / 2))
      fun L => L.muStar_le_sq_div_two (isBounded_triadicCube 0 |>.measure_lt_top.ne) 0
    simpa [euclideanNorm, euclideanSq, dot, abs_of_nonneg hK] using this
  have hL := dot_sub_integral_muStar_le_coarseLagrangian hP 0 p 0
  have hdot : dot p (0 : Vec d) = 0 := by simp [dot]
  have hn := euclideanNorm_nonneg p
  have hsq : euclideanNorm p ^ 2 = euclideanSq p := Real.sq_sqrt (euclideanSq_nonneg p)
  have hΛ := le_abs_self Λ
  have hΛ0 := abs_nonneg Λ
  nlinarith [mul_nonneg hΛ0 (sq_nonneg (euclideanNorm p)), mul_nonneg hK hn, sq_nonneg K]

end QSH
