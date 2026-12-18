import QuantitativeStochasticHomogenization.AppB.DirichletFunctional
import QuantitativeStochasticHomogenization.AppB.DirichletDual

/-!
# The graph Dirichlet problem with a prescribed lift

The unknown correction belongs to the closed zero-boundary graph.
Its data are the field representing the distribution minus the gradient
of the lift. Uniqueness holds without any bound on the competing solution.
-/

open MeasureTheory Set
open scoped ENNReal

namespace QSH.Dirichlet

variable {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The positive weak formulation of −Δu = f on the graph of W¹ᵖ. -/
def WeakEquation (u : PDE.W1pGraph U p) (f : PDE.WeakTestFunction U →ₗ[ℝ] ℝ) : Prop :=
  ∀ φ : PDE.WeakTestFunction U, (∫ x in U, dot (fieldRep u.1.2 x) (gradient φ.toFun x)) = f φ

private theorem affine_equation {q : ℝ≥0∞} [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (hU : IsOpen U) {f : PDE.WeakTestFunction U →ₗ[ℝ] ℝ} {F : PDE.HilbertVectorLp U p}
    (hF : ∀ φ : PDE.WeakTestFunction U, pairing F (PDE.w10pGradientCLM q hU
      (PDE.smoothCompactlySupportedW1pGraphToW10pGraph (p := q) hU φ)) = f φ)
    (G : PDE.W1pGraph U p) (z : PDE.W10pGraph (p := p) hU) :
    WeakEquation (z.1 + G) f ↔ GraphSolution (q := q) hU (F - G.1.2) z := by
  unfold WeakEquation GraphSolution
  apply forall_congr'
  intro φ
  let b := PDE.w10pGradientCLM q hU
    (PDE.smoothCompactlySupportedW1pGraphToW10pGraph (p := q) hU φ)
  have he := pairing_test (q := q) hU (fieldRep_memLp (z.1 + G).1.2) φ
  rw [fieldLp_fieldRep] at he
  rw [← he, ← hF φ]
  change pairing (PDE.w10pGradientCLM p hU z + G.1.2) b = pairing F b ↔
    pairing (PDE.w10pGradientCLM p hU z) b = pairing (F - G.1.2) b
  rw [map_add, map_sub]
  rw [add_apply, sub_apply]
  exact eq_sub_iff_add_eq.symm

private theorem affine_norm {hU : IsOpen U} {K C : ℝ} (hK : 0 < K) (hC : 0 < C)
    (G : PDE.W1pGraph U p) (F : PDE.HilbertVectorLp U p)
    (z : PDE.W10pGraph (p := p) hU)
    (hz : ‖z‖ ≤ K * ‖PDE.w10pGradientCLM p hU z‖)
    (h : ‖PDE.w10pGradientCLM p hU z‖ ≤ C * ‖F - G.1.2‖) :
    ‖z.1 + G‖ ≤ (K*C+1) * (‖G‖ + ‖F‖) := by
  have hv : ‖G.1.2‖ ≤ ‖G‖ := le_max_right _ _
  have hx : ‖F - G.1.2‖ ≤ ‖G‖ + ‖F‖ := by
    rw [add_comm]
    exact (norm_sub_le _ _).trans (add_le_add_right hv _)
  have hw := hz.trans (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left hx hC.le)) hK.le)
  rw [add_mul, one_mul, mul_assoc]
  exact (norm_add_le _ _).trans (add_le_add hw (le_add_of_nonneg_right (norm_nonneg _)))

theorem solve_with_lift (hd : 0 < d) (hU : IsOpen U) (h0 : volume U ≠ 0)
    (hb : Bornology.IsBounded U) {r : ℝ} (hr : 1 < r) [Fact (1 ≤ ENNReal.ofReal r)]
    (hv : VectorEstimate U r) :
    ∃ A B : ℝ, 0 < A ∧ 0 ≤ B ∧ ∀ (G : PDE.W1pGraph U (ENNReal.ofReal r))
      (f : PDE.WeakTestFunction U →ₗ[ℝ] ℝ), IsWnegαp U (ENNReal.ofReal r) 1 f →
      ∃ u : PDE.W1pGraph U (ENNReal.ofReal r),
        u - G ∈ (PDE.w10pGraphClosedSubmodule (p := ENNReal.ofReal r) hU).toSubmodule ∧
        WeakEquation u f ∧ ‖u‖ ≤ A * (‖G‖ + B * (negativeSobolevNormOn 1 (ENNReal.ofReal r) U f).toReal) ∧
        ∀ v : PDE.W1pGraph U (ENNReal.ofReal r),
          v - G ∈ (PDE.w10pGraphClosedSubmodule (p := ENNReal.ofReal r) hU).toSubmodule →
          WeakEquation v f → v = u := by
  let q := ENNReal.ofReal (r/(r-1))
  have hs : 1 < r/(r-1) := (one_lt_div (sub_pos.mpr hr)).mpr (by linarith)
  let : Fact (1 ≤ q) := ⟨ENNReal.one_le_ofReal.mpr hs.le⟩
  let : ENNReal.HolderConjugate (ENNReal.ofReal r) q :=
    (Real.HolderConjugate.conjExponent hr).ennrealOfReal
  obtain ⟨B,hB,hfield⟩ := exists_pairing_field (q := q) hd hU h0 hb hr
  obtain ⟨K,hK,hk⟩ := graph_poincare hd hU hb hr
  obtain ⟨C,hC,h⟩ := graphSolution_of_VectorEstimate (q := q) hU hb hv
  refine ⟨K*C+1,B,by positivity,hB,fun G f hf => ?_⟩
  obtain ⟨F,hFn,hF⟩ := hfield f hf
  obtain ⟨z,hz,hn,hu⟩ := h (F - G.1.2)
  refine ⟨z.1 + G,by rw [add_sub_cancel_right]; exact z.property,
    (affine_equation hU hF G z).mpr hz,?_,?_⟩
  · exact (affine_norm hK hC G F z (hk z) hn).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hFn _) (by positivity))
  intro v hv' he
  let w : PDE.W10pGraph (p := ENNReal.ofReal r) hU := ⟨v-G,hv'⟩
  have e : w.1 + G = v := sub_add_cancel _ _
  have hw := hu w ((affine_equation hU hF G w).mp (e.symm ▸ he))
  rw [← hw,e]

end QSH.Dirichlet
