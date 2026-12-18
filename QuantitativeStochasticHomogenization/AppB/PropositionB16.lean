import QuantitativeStochasticHomogenization.AppB.DirichletAffine
import QuantitativeStochasticHomogenization.AppB.DirichletVector
import QuantitativeStochasticHomogenization.AppB.TraceDirichletLift

/-!
# Proposition B.16. The Poisson Dirichlet problem on a bounded Lipschitz domain

Solutions are Sobolev graph elements, so equality is equality almost
everywhere of functions and weak gradients. The boundary condition is the
trace in the sense of B.15. The estimate uses (B.1), (B.4) and Definition B.7.
-/

open MeasureTheory Set
open scoped ENNReal

namespace QSH

private theorem dirichlet_data_bound {M A B : ℝ} (hM : 0 ≤ M) (hA : 0 < A) (hB : 0 ≤ B)
    {x y : ℝ≥0∞} {u v : ℝ} (hv : v ≤ M * x.toReal) (hu : u ≤ A * (v + B * y.toReal)) :
    u ≤ A * (M+B+1) * (x.toReal + y.toReal) := by
  have hx := ENNReal.toReal_nonneg (a := x)
  have hy := ENNReal.toReal_nonneg (a := y)
  rw [mul_assoc]
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ hA.le)
  nlinarith [mul_nonneg hM hy, mul_nonneg hB hx]

/-- **Proposition B.16** (B.11), pp. 470–471. The constant is chosen
before both data. Every solution with the prescribed trace and weak equation
coincides with the constructed solution. -/
theorem proposition_B_16 {n : ℕ} {U : Set (Vec (n+1))}
    (hU : IsLipschitzDomain U) (hb : Bornology.IsBounded U)
    {p : ℝ} (hp : 3 / 2 < p) (hp3 : p < 3) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Vec (n+1) → ℝ) (f : PDE.WeakTestFunction U →ₗ[ℝ] ℝ),
      IsBesov (1-1/p) (ENNReal.ofReal p) (frontier U) g →
      IsWnegαp U (ENNReal.ofReal p) 1 f →
      ∃ u : PDE.W1pGraph U (ENNReal.ofReal p), IsTraceGraphOf U p u g ∧
        Dirichlet.WeakEquation u f ∧
        w1pNorm U (ENNReal.ofReal p) (⇑u.1.1) (Dirichlet.fieldRep u.1.2) ≤
          ENNReal.ofReal C * (besovNorm (1-1/p) (ENNReal.ofReal p) (frontier U) g +
            negativeSobolevNormOn 1 (ENNReal.ofReal p) U f) ∧
        ∀ v : PDE.W1pGraph U (ENNReal.ofReal p), IsTraceGraphOf U p v g →
          Dirichlet.WeakEquation v f → v = u := by
  have hp1 : 1 < p := by linarith
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1.le⟩
  have h0 := (hU.1.measure_pos volume hU.2.1.nonempty).ne'
  obtain ⟨M,hlift⟩ := exists_trace_dirichletGraphLift hU hb hp1
  obtain ⟨A,B,hA,hB,hsolve⟩ := Dirichlet.solve_with_lift (Nat.succ_pos n) hU.1 h0 hb hp1
    (Dirichlet.vectorEstimate hU hb hp hp3)
  let C := (1 + ((n+1 : ℕ) : ℝ)) * (A * ((M : ℝ)+B+1))
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,fun g f hg hf => ?_⟩
  obtain ⟨G,_,hG,ht⟩ := hlift g hg
  obtain ⟨u,hu,he,hn,huq⟩ := hsolve G f hf
  refine ⟨u,(ht u).mpr hu,he,?_,fun v hv => huq v ((ht v).mp hv)⟩
  have h := dirichlet_data_bound M.coe_nonneg hA hB hG hn
  refine (Dirichlet.graph_w1pNorm_le u).trans
    ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h (by positivity))).trans ?_)
  rw [← mul_assoc, ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg]
  exact mul_le_mul_right (add_le_add ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le) _

end QSH
