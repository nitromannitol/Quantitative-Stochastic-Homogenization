import QuantitativeStochasticHomogenization.Ch11.Sec03.DefectSequence
import QuantitativeStochasticHomogenization.Ch11.Sec03.MuStarExpectation
import QuantitativeStochasticHomogenization.Ch11.Sec03.CoarseLagrangian
import QuantitativeStochasticHomogenization.Ch11.Sec03.MuExpectation
import QuantitativeStochasticHomogenization.Ch11.Sec03.EffectiveLagrangian

/-!
# The coarse Lagrangian converges when the defect at its gradient vanishes

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.3, proof of Proposition 11.8.  Write `Fₙ(p) = E J(□ₙ, p, D L̄ₙ(p))`.

* `integral_dualityDefect_le_add_euclideanSq`: (11.60), the expected duality defect at an
  arbitrary `q` is at most `Fₙ(p) + ½ |q - D L̄ₙ(p)|²`, with integrability;
* `tendsto_coarseLagrangian_effLagrangian`: if `Fₙ(p) → 0` then `L̄ₙ(p) → L̄(p)`.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

/-- The expected duality defect at `q` equals `E μ(□ₙ, p) + E μ*(□ₙ, q) - p · q`, together with
its integrability. -/
private theorem integral_dualityDefect_triadicCube [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (n : ℕ) (p q : Vec d) :
    Integrable (fun L : Lagrangian d Λ K => L.dualityDefect (triadicCube d n) p q) P ∧
    ∫ L, L.dualityDefect (triadicCube d n) p q ∂P =
      ∫ L, L.mu (triadicCube d n) p ∂P + ∫ L, L.muStar (triadicCube d n) q ∂P - dot p q := by
  have := hP.1
  have hI : Integrable (fun L : Lagrangian d Λ K => L.mu (triadicCube d n) p +
      L.muStar (triadicCube d n) q) P :=
    (integrable_mu_triadicCube hP n p).fun_add (integrable_muStar_triadicCube hP n q)
  refine ⟨hI.sub (integrable_const _), ?_⟩
  unfold Lagrangian.dualityDefect
  rw [integral_sub hI (integrable_const _),
    integral_add (integrable_mu_triadicCube hP n p) (integrable_muStar_triadicCube hP n q)]
  simp

/-- **(11.60)**: `E J(□ₙ, p, q) ≤ E J(□ₙ, p, D L̄ₙ(p)) + ½ |q - D L̄ₙ(p)|²`. -/
theorem integral_dualityDefect_le_add_euclideanSq [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (n : ℕ) (p q : Vec d) :
    Integrable (fun L : Lagrangian d Λ K => L.dualityDefect (triadicCube d n) p q) P ∧
    ∫ L, L.dualityDefect (triadicCube d n) p q ∂P ≤
      ∫ L, L.dualityDefect (triadicCube d n) p
          (gradient (coarseLagrangian P (triadicCube d n)) p) ∂P +
        1 / 2 * euclideanSq (q - gradient (coarseLagrangian P (triadicCube d n)) p) := by
  refine ⟨(integral_dualityDefect_triadicCube hP n p q).1, ?_⟩
  set q₀ := gradient (coarseLagrangian P (triadicCube d n)) p with hq₀
  rw [(integral_dualityDefect_triadicCube hP n p q).2,
    (integral_dualityDefect_triadicCube hP n p q₀).2]
  have h := (integral_muStar_quadratic_bounds hP n q₀ q).2
  rw [hq₀, integral_gradient_muStar_gradient_coarseLagrangian hP n p] at h
  have hdot : dot (q - q₀) p = dot p q - dot p q₀ := by
    unfold dot
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
  rw [hdot] at h
  linarith

/-- If `E J(□ₙ, p, D L̄ₙ(p)) → 0`, then `L̄ₙ(p) → L̄(p)`. -/
theorem tendsto_coarseLagrangian_effLagrangian [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (p : Vec d)
    (h : Tendsto (fun n : ℕ => ∫ L, L.dualityDefect (triadicCube d n) p
      (gradient (coarseLagrangian P (triadicCube d n)) p) ∂P) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => coarseLagrangian P (triadicCube d n) p) atTop
      (𝓝 (effLagrangian P p)) := by
  have h2 := (tendsto_integral_mu_effLagrangian hP p).sub h
  rw [sub_zero] at h2
  refine h2.congr fun n => ?_
  rw [(integral_dualityDefect_gradient_coarseLagrangian hP n p).2]
  ring

end QSH
