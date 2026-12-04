import QuantitativeStochasticHomogenization.Ch11.Sec03.MuStarExpectation
import QuantitativeStochasticHomogenization.Ch11.Sec03.LegendreTransform
import QuantitativeStochasticHomogenization.Ch11.Sec03.EffectiveLagrangian

/-!
# Properties of the coarse Lagrangian

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.3, (11.32)–(11.35). For `U = □ₙ`, the coarse Lagrangian `L̄_{□ₙ}` is the
Legendre–Fenchel transform of `q ↦ E[μ*(□ₙ, q)]`, which is uniformly convex with a uniformly
Lipschitz gradient by (11.29) and (11.33). Hence:

* `differentiable_coarseLagrangian`: `L̄_{□ₙ}` is differentiable;
* `integral_gradient_muStar_gradient_coarseLagrangian`: (11.35),
  `E ⨍_{□ₙ} ∇u(·, □ₙ, D L̄_{□ₙ}(p)) = p`;
* `coarseLagrangian_quadratic_bounds`: the quadratic expansion (11.34) of `L̄_{□ₙ}`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

namespace Lagrangian

/-- `Λ ≥ 1` as soon as `d ≥ 1`, by (11.10). -/
theorem one_le_of_pos (L : Lagrangian d Λ K) (hd : 0 < d) : 1 ≤ Λ := by
  have h1 := L.quarter_le_midpoint (unitVector ⟨0, hd⟩) 0 0
  have h2 := L.midpoint_le (unitVector ⟨0, hd⟩) 0 0
  have e : euclideanSq (unitVector (⟨0, hd⟩ : Fin d) - 0) = 1 := by
    simp [euclideanSq, dot, unitVector, Pi.single_apply]
  rw [e] at h1 h2
  linarith

end Lagrangian

/-- Under the law hypotheses and `d ≥ 1`, `0 < 1 / (2 * Λ ^ 2)`. -/
private theorem one_div_two_mul_sq_pos [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) : 0 < 1 / (2 * Λ ^ 2) := by
  have := hP.1
  obtain ⟨L⟩ := nonempty_of_isProbabilityMeasure P
  have : 0 < Λ := by linarith [L.one_le_of_pos (Nat.pos_of_neZero d)]
  positivity

/-- The expected dual energy `q ↦ E[μ*(□ₙ, q)]` satisfies the hypotheses of the Legendre
transform results, with the constant `1 / (2 * Λ ^ 2)`. -/
private theorem integral_muStar_gradient_bounds {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (n : ℕ) (q q' : Vec d) :
    let f := fun q : Vec d => ∫ L, L.muStar (triadicCube d n) q ∂P
    1 / (2 * Λ ^ 2) * euclideanSq (q' - q) ≤ f q' - f q - dot (q' - q) (gradient f q) ∧
      f q' - f q - dot (q' - q) (gradient f q) ≤ (1 / 2 : ℝ) * euclideanSq (q' - q) := by
  intro f
  rw [(gradient_integral_muStar hP n q).2]
  exact integral_muStar_quadratic_bounds hP n q q'

/-- Differentiability, a preimage of the gradient, and the gradient of `L̄_{□ₙ}` there. -/
private theorem exists_gradient_coarseLagrangian [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (n : ℕ) (p : Vec d) :
    ∃ q₀ : Vec d,
      gradient (fun q : Vec d => ∫ L, L.muStar (triadicCube d n) q ∂P) q₀ = p ∧
      Differentiable ℝ (coarseLagrangian P (triadicCube d n)) ∧
      gradient (coarseLagrangian P (triadicCube d n)) p = q₀ := by
  have hc := one_div_two_mul_sq_pos hP
  have hfd := (gradient_integral_muStar hP n 0).1
  obtain ⟨q₀, hq₀⟩ := (bijective_gradient_of_quadratic_bounds hc hfd
    (fun q q' => integral_muStar_gradient_bounds hP n q q')).2 p
  exact ⟨q₀, hq₀, gradient_iSup_dot_sub hc hfd
    (fun q q' => integral_muStar_gradient_bounds hP n q q') hq₀⟩

/-- `L̄_{□ₙ}` is differentiable. -/
theorem differentiable_coarseLagrangian [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (n : ℕ) :
    Differentiable ℝ (coarseLagrangian P (triadicCube d n)) := by
  obtain ⟨q₀, -, h, -⟩ := exists_gradient_coarseLagrangian hP n 0
  exact h

/-- (11.35): `E ⨍_{□ₙ} ∇u(·, □ₙ, D L̄_{□ₙ}(p)) = p`. -/
theorem integral_gradient_muStar_gradient_coarseLagrangian [NeZero d]
    {P : Measure (Lagrangian d Λ K)} (hP : LagrangianLawHypotheses P) (n : ℕ) (p : Vec d) :
    (fun i => ∫ L, gradient (L.muStar (triadicCube d n))
      (gradient (coarseLagrangian P (triadicCube d n)) p) i ∂P) = p := by
  obtain ⟨q₀, hq₀, -, hg⟩ := exists_gradient_coarseLagrangian hP n p
  rw [hg, ← (gradient_integral_muStar hP n q₀).2]
  exact hq₀

/-- Quadratic expansion of `L̄_{□ₙ}`:
`½|p' - p|² ≤ L̄(p') - L̄(p) - D L̄(p)·(p' - p) ≤ (Λ²/2)|p' - p|²`. -/
theorem coarseLagrangian_quadratic_bounds [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (n : ℕ) (p p' : Vec d) :
    (1 / 2 : ℝ) * euclideanSq (p' - p) ≤
        coarseLagrangian P (triadicCube d n) p' - coarseLagrangian P (triadicCube d n) p -
          dot (p' - p) (gradient (coarseLagrangian P (triadicCube d n)) p) ∧
      coarseLagrangian P (triadicCube d n) p' - coarseLagrangian P (triadicCube d n) p -
          dot (p' - p) (gradient (coarseLagrangian P (triadicCube d n)) p) ≤
        Λ ^ 2 / 2 * euclideanSq (p' - p) := by
  have hc := one_div_two_mul_sq_pos hP
  have hfd := (gradient_integral_muStar hP n 0).1
  obtain ⟨q₀, hq₀, -, hg⟩ := exists_gradient_coarseLagrangian hP n p
  have hb := iSup_dot_sub_quadratic_bounds hc hfd
    (fun q q' => integral_muStar_gradient_bounds hP n q q') hq₀ p'
  have e : 1 / (4 * (1 / (2 * Λ ^ 2))) = Λ ^ 2 / 2 := by
    have : Λ ≠ 0 := by
      intro h
      simp [h] at hc
    field_simp
    ring
  rw [e] at hb
  rw [hg]
  exact hb

end QSH
