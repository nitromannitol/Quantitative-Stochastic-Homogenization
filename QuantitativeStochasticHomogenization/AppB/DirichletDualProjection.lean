import QuantitativeStochasticHomogenization.AppB.DirichletDualPairing

/-!
# The bounded Dirichlet projection at the known exponent

When the zero-boundary vector-data problem is solvable and unique, taking its
gradient gives a bounded linear projection on the vector Lp space. Its weak
identity extends to the conjugate zero-boundary graph.
-/

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace

noncomputable section
namespace QSH.Dirichlet

variable {d : ℕ} {U : Set (Vec d)} {p q : ℝ≥0∞}
variable [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The graph gradient of a zero-boundary representative is its Euclidean
vector class. -/
theorem gradient_zeroGraph {hU : IsOpen U} {u : Vec d → ℝ} {g : Vec d → Vec d}
    (h : IsW01p U p u g) :
    PDE.w10pGradientCLM p hU (zeroGraph hU h) = fieldLp h.1.2.1 := rfl

theorem graphSolution_of_VectorEstimate {r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r)] [ENNReal.HolderConjugate (ENNReal.ofReal r) q]
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (h : VectorEstimate U r) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : PDE.HilbertVectorLp U (ENNReal.ofReal r),
      ∃ z : PDE.W10pGraph (p := ENNReal.ofReal r) hU,
        GraphSolution (q := q) hU f z ∧
        ‖PDE.w10pGradientCLM (ENNReal.ofReal r) hU z‖ ≤ C * ‖f‖ ∧
        ∀ v : PDE.W10pGraph (p := ENNReal.ofReal r) hU,
          GraphSolution (q := q) hU f v → v = z := by
  let rE := ENNReal.ofReal r
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun f => ?_⟩
  let F := fieldRep f
  have hF : MemLp F rE (volume.restrict U) := fieldRep_memLp f
  obtain ⟨u, g, hu, htest, hbound, huniq⟩ := h F hF
  let z := zeroGraph hU hu
  have hf : fieldLp hF = f := fieldLp_fieldRep f
  have hsol : GraphSolution (q := q) hU f z := by
    rw [← hf]
    refine (graphSolution_iff hb hF z).2 fun φ => ?_
    refine (integral_congr_ae ?_).trans (htest φ)
    filter_upwards [zeroGraph_gradient_ae hu] with x hx
    rw [hx]
  refine ⟨z, hsol, ?_, ?_⟩
  · have hest := (hu.1.eLpNorm_euclideanNorm_le_w1pNorm Fact.out).trans hbound
    have hfinite := (fieldLp_memLp_norm hF).eLpNorm_ne_top
    have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite) hest
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le, ← fieldLp_norm hF, hf] at he
    rw [gradient_zeroGraph, fieldLp_norm]
    exact he
  · intro v hv
    have hv' : GraphSolution (q := q) hU (fieldLp hF) v := by
      simpa only [hf] using hv
    have hv1 := (graphSolution_iff hb hF v).1 hv'
    have hfields := huniq _ _ (graph_isW01p hb v) hv1
    have he := (zeroGraph_eq_iff (hU := hU) (graph_isW01p hb v) hu).2 hfields
    exact (zeroGraph_graphRep hb v).symm.trans he

/-- A uniquely solvable bounded linear equation on a gradient range gives
a bounded linear projection. Work with abstract spaces so the algebra is
independent of the concrete graph and pairing types. -/
private theorem projection_of_unique
    {X Y V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [AddCommGroup V] [Module ℝ V]
    (T : X →L[ℝ] Y) (B : Y →ₗ[ℝ] V) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f : Y, ∃ z : X, B (T z) = B f ∧ ‖T z‖ ≤ C * ‖f‖ ∧
      ∀ v : X, B (T v) = B f → v = z) :
    ∃ P : Y →L[ℝ] Y, ‖P‖ ≤ C ∧
      (∀ f, P f ∈ Set.range T) ∧ (∀ z, P (T z) = T z) ∧
      (∀ f, B (P f) = B f) ∧ ∀ f, B f = 0 → P f = 0 := by
  choose Z hZ hZnorm hZuniq using h
  let A : Y →ₗ[ℝ] Y :=
    { toFun := fun f => T (Z f)
      map_add' := fun f g => by
        have he : Z f + Z g = Z (f + g) := hZuniq _ _ (by rw [map_add, map_add, hZ, hZ, map_add])
        change T (Z (f + g)) = T (Z f) + T (Z g)
        rw [← he, map_add]
      map_smul' := fun c f => by
        have he : c • Z f = Z (c • f) := hZuniq _ _ (by rw [map_smul, map_smul, hZ, map_smul])
        change T (Z (c • f)) = c • T (Z f)
        rw [← he, map_smul] }
  let P := A.mkContinuous C hZnorm
  refine ⟨P, A.mkContinuous_norm_le hC hZnorm, fun f => ⟨Z f, rfl⟩, ?_, hZ, ?_⟩
  · intro z
    have he : z = Z (T z) := hZuniq _ z rfl
    change T (Z (T z)) = T z
    rw [← he]
  · intro f hf
    have he : 0 = Z f := hZuniq f 0 (by rw [map_zero, map_zero, hf])
    change T (Z f) = 0
    rw [← he, map_zero]

/-- The gradient of the unique Dirichlet solution is a bounded linear
projection. Its range lies in the zero-boundary gradient range, it is
the identity on that range, and it vanishes whenever the forcing pairs
to zero with every smooth test gradient. -/
theorem exists_gradient_projection {r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r)] [ENNReal.HolderConjugate (ENNReal.ofReal r) q]
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (h : VectorEstimate U r) :
    ∃ C : ℝ, 0 < C ∧
    ∃ P : PDE.HilbertVectorLp U (ENNReal.ofReal r) →L[ℝ]
        PDE.HilbertVectorLp U (ENNReal.ofReal r),
      ‖P‖ ≤ C ∧
      (∀ f : PDE.HilbertVectorLp U (ENNReal.ofReal r),
        P f ∈ Set.range (PDE.w10pGradientCLM (ENNReal.ofReal r) hU)) ∧
      (∀ z : PDE.W10pGraph (p := ENNReal.ofReal r) hU,
        P (PDE.w10pGradientCLM (ENNReal.ofReal r) hU z) =
          PDE.w10pGradientCLM (ENNReal.ofReal r) hU z) ∧
      (∀ (f : PDE.HilbertVectorLp U (ENNReal.ofReal r))
        (v : PDE.W10pGraph (p := q) hU),
        pairing (P f) (PDE.w10pGradientCLM q hU v) =
          pairing f (PDE.w10pGradientCLM q hU v)) ∧
      ∀ f : PDE.HilbertVectorLp U (ENNReal.ofReal r),
        (∀ φ : PDE.WeakTestFunction U,
          pairing f (PDE.w10pGradientCLM q hU
            (PDE.smoothCompactlySupportedW1pGraphToW10pGraph (p := q) hU φ)) = 0) →
        P f = 0 := by
  let rE := ENNReal.ofReal r
  let X := PDE.W10pGraph (p := rE) hU
  let Y := PDE.HilbertVectorLp U rE
  let V := PDE.W10pGraph (p := q) hU
  let : NormedAddCommGroup X := inferInstance
  let : NormedSpace ℝ X := inferInstance
  let : NormedAddCommGroup Y := inferInstance
  let : NormedSpace ℝ Y := inferInstance
  let T : X →L[ℝ] Y := PDE.w10pGradientCLM rE hU
  let S := PDE.w10pGradientCLM q hU
  let B : Y →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun f v => pairing f (S v)
      map_add' := fun f g => by
        funext v
        change pairing (f + g) (S v) = pairing f (S v) + pairing g (S v)
        rw [map_add, add_apply]
      map_smul' := fun c f => by
        funext v
        change pairing (c • f) (S v) = c • pairing f (S v)
        rw [map_smul, smul_apply] }
  have heq (f : Y) (z : X) : B (T z) = B f ↔ GraphSolution (q := q) hU f z := by
    constructor
    · intro e φ
      exact congrFun e (PDE.smoothCompactlySupportedW1pGraphToW10pGraph hU φ)
    · intro e
      funext v
      exact e.all_tests v
  obtain ⟨C, hC, h⟩ := graphSolution_of_VectorEstimate (q := q) hU hb h
  have h' (f : Y) : ∃ z : X, B (T z) = B f ∧ ‖T z‖ ≤ C * ‖f‖ ∧
      ∀ v : X, B (T v) = B f → v = z := by
    obtain ⟨z, hz, hnorm, huniq⟩ := h f
    exact ⟨z, (heq f z).2 hz, hnorm, fun v hv => huniq v ((heq f v).1 hv)⟩
  obtain ⟨P, hPnorm, hPrange, hPfixed, hPtest, hPzero⟩ :=
    projection_of_unique (X := X) (Y := Y) (V := V → ℝ) T B hC.le h'
  refine ⟨C, hC, P, hPnorm, hPrange, hPfixed, fun f v => congrFun (hPtest f) v, ?_⟩
  intro f hf
  apply hPzero
  have hz : GraphSolution (q := q) hU f 0 := by
    intro φ
    change pairing (T 0) _ = pairing f _
    rw [map_zero, map_zero, zero_apply, hf]
  have he := (heq f 0).2 hz
  simpa only [map_zero] using he.symm

end QSH.Dirichlet
