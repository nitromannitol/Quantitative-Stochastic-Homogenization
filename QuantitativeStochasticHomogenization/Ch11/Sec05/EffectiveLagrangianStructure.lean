import QuantitativeStochasticHomogenization.Ch11.Sec01.Lagrangian
import QuantitativeStochasticHomogenization.Ch11.Sec03.EffectiveLagrangianConvexity
import QuantitativeStochasticHomogenization.Ch11.Sec04.EffectiveFlux

/-!
# The effective Lagrangian satisfies the structural assumptions

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Proposition 11.14: the effective Lagrangian `L̄` satisfies the structural assumptions
(11.8), (11.10) and (11.11), up to the normalization `L̄(0) = 0` and a change of the constants.

* `exists_lagrangian_toFun_flux`: the function `p ↦ L̄(p) - L̄(0)`, constant in `x`, is a
  `Lagrangian d (Λ ^ 2) (2 * K * Λ ^ 2)`, whose flux is `D L̄`;
* `exists_lagrangian_effFlux`: the flux of this Lagrangian is `effFlux P`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

private lemma dot_smul_left_aux (c : ℝ) (x y : Vec d) : dot (c • x) y = c * dot x y := by
  simp [dot, Finset.mul_sum, mul_assoc]

private lemma dot_neg_left_aux (x y : Vec d) : dot (-x) y = -dot x y := by
  simp [dot, Finset.sum_neg_distrib]

private lemma euclideanSq_smul_aux (c : ℝ) (x : Vec d) :
    euclideanSq (c • x) = c ^ 2 * euclideanSq x := by
  simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma euclideanSq_neg_aux (x : Vec d) : euclideanSq (-x) = euclideanSq x := by
  simp [euclideanSq, dot]

private lemma euclideanSq_eq_sum_sq_aux (x : Vec d) : euclideanSq x = ∑ i, x i ^ 2 := by
  simp [euclideanSq, dot, sq]

private lemma euclideanNorm_zero_aux : euclideanNorm (0 : Vec d) = 0 := by
  simp [euclideanNorm, euclideanSq, dot]

private lemma abs_dot_le_aux (x y : Vec d) : |dot x y| ≤ euclideanNorm x * euclideanNorm y := by
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |x i|) (fun i => |y i|)
  have h2 : |dot x y| ≤ ∑ i, |x i| * |y i| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => abs_mul _ _
  refine h2.trans (h1.trans (le_of_eq ?_))
  simp only [euclideanNorm, euclideanSq_eq_sum_sq_aux, sq_abs]

variable {Λ K : ℝ}

/-- The midpoint bounds (11.10) for `L̄`, from the quadratic bounds at the midpoint. -/
private lemma effLagrangian_midpoint_aux [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (p₁ p₂ : Vec d) :
    (1 / 4 : ℝ) * euclideanSq (p₁ - p₂) ≤ effLagrangian P p₁ + effLagrangian P p₂ -
        2 * effLagrangian P ((1 / 2 : ℝ) • (p₁ + p₂)) ∧
      effLagrangian P p₁ + effLagrangian P p₂ -
        2 * effLagrangian P ((1 / 2 : ℝ) • (p₁ + p₂)) ≤ Λ ^ 2 / 4 * euclideanSq (p₁ - p₂) := by
  set m : Vec d := (1 / 2 : ℝ) • (p₁ + p₂) with hm
  have h1 : p₁ - m = (1 / 2 : ℝ) • (p₁ - p₂) := by
    ext i; simp only [hm, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  have h2 : p₂ - m = -((1 / 2 : ℝ) • (p₁ - p₂)) := by
    ext i; simp only [hm, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.neg_apply]
    ring
  obtain ⟨a1, b1⟩ := effLagrangian_quadratic_bounds hK hP m p₁
  obtain ⟨a2, b2⟩ := effLagrangian_quadratic_bounds hK hP m p₂
  rw [h1, euclideanSq_smul_aux, dot_smul_left_aux] at a1 b1
  rw [h2, euclideanSq_neg_aux, euclideanSq_smul_aux, dot_neg_left_aux, dot_smul_left_aux] at a2 b2
  constructor <;> nlinarith

/-- The quadratic bounds of `L̄` at the origin give the growth bounds (11.11) for
`L̄ - L̄(0)`. -/
private lemma effLagrangian_growth_aux [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (p : Vec d) :
    (1 / 2 : ℝ) * euclideanSq p - 2 * K * Λ ^ 2 * euclideanNorm p ≤
        effLagrangian P p - effLagrangian P 0 ∧
      effLagrangian P p - effLagrangian P 0 ≤
        Λ ^ 2 / 2 * euclideanSq p + 2 * K * Λ ^ 2 * euclideanNorm p := by
  obtain ⟨a, b⟩ := effLagrangian_quadratic_bounds hK hP 0 p
  rw [sub_zero] at a b
  have hg := euclideanNorm_gradient_effLagrangian_le hK hP 0
  rw [euclideanNorm_zero_aux, zero_add] at hg
  have hd := abs_dot_le_aux p (gradient (effLagrangian P) 0)
  have hp : 0 ≤ euclideanNorm p := Real.sqrt_nonneg _
  have hc : euclideanNorm p * euclideanNorm (gradient (effLagrangian P) 0) ≤
      euclideanNorm p * (Λ ^ 2 * (2 * K)) := mul_le_mul_of_nonneg_left hg hp
  have hl := abs_le.1 (hd.trans hc)
  constructor <;> nlinarith [hl.1, hl.2]

/-- The gradient of `p ↦ L̄(p) - L̄(0)` is `D L̄`. -/
private lemma gradient_effLagrangian_sub_const (P : Measure (Lagrangian d Λ K)) (p : Vec d) :
    gradient (fun q => effLagrangian P q - effLagrangian P 0) p = gradient (effLagrangian P) p := by
  funext i
  simp only [gradient, coordinateDerivative]
  rw [fderiv_sub_const]

/-- The structure of a Lagrangian on `p ↦ L̄(p) - L̄(0)`. -/
private def effLagrangianOf [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) : Lagrangian d (Λ ^ 2) (2 * K * Λ ^ 2) where
  toFun p _ := effLagrangian P p - effLagrangian P 0
  measurable := by
    have hc : Continuous (effLagrangian P) := (differentiable_effLagrangian hK hP).continuous
    exact ((hc.sub continuous_const).comp continuous_fst).measurable
  flux_le p := Filter.Eventually.of_forall fun x => by
    rw [gradient_effLagrangian_sub_const]
    exact (euclideanNorm_gradient_effLagrangian_le hK hP p).trans (le_of_eq (by ring))
  quarter_le_midpoint p₁ p₂ _ := by
    have := (effLagrangian_midpoint_aux hK hP p₁ p₂).1
    linarith
  midpoint_le p₁ p₂ _ := by
    have := (effLagrangian_midpoint_aux hK hP p₁ p₂).2
    linarith
  growth_lower p _ := (effLagrangian_growth_aux hK hP p).1
  growth_upper p _ := (effLagrangian_growth_aux hK hP p).2

/-- **The effective Lagrangian is a Lagrangian**: `p ↦ L̄(p) - L̄(0)` satisfies (11.8), (11.10)
and (11.11) with the constants `Λ ^ 2` and `2 * K * Λ ^ 2`, and its flux is `D L̄`. -/
theorem exists_lagrangian_toFun_flux [NeZero d] (hK : 1 ≤ K)
    {P : Measure (Lagrangian d Λ K)} (hP : LagrangianLawHypotheses P) :
    ∃ L' : Lagrangian d (Λ ^ 2) (2 * K * Λ ^ 2),
      (∀ p x, L'.toFun p x = effLagrangian P p - effLagrangian P 0) ∧
        ∀ p x, L'.flux p x = effFlux P p :=
  ⟨effLagrangianOf hK hP, fun _ _ => rfl,
    fun p _ => gradient_effLagrangian_sub_const P p⟩

/-- **The effective Lagrangian is a Lagrangian**: `p ↦ L̄(p) - L̄(0)` satisfies (11.8), (11.10)
and (11.11) with constants `Λ ^ 2` and `2 * K * Λ ^ 2` depending only on `Λ` and `K`, and its
flux is `D L̄`. -/
theorem exists_lagrangian_effFlux [NeZero d] (hK : 1 ≤ K)
    {P : Measure (Lagrangian d Λ K)} (hP : LagrangianLawHypotheses P) :
    ∃ L' : Lagrangian d (Λ ^ 2) (2 * K * Λ ^ 2), ∀ p x, L'.flux p x = effFlux P p :=
  let ⟨L', _, h⟩ := exists_lagrangian_toFun_flux hK hP
  ⟨L', h⟩

end QSH
