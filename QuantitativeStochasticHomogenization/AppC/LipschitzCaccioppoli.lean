import QuantitativeStochasticHomogenization.AppC.LipschitzBoundaryDensity

/-!
# Global Caccioppoli estimate on bounded Lipschitz domains

Lemma C.8 of Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale
Regularity*, Appendix C, gives (C.17) and (C.18) for a bounded Lipschitz domain. The domain here
has the one-sided charts of Definition B.1. The source is represented by `h = f + ∇·F` with
`f` and `F` in `L²(U)`, rather than by an arbitrary element of `H^{-1}(U)`. The same representation
is restricted to `B_r(z) ∩ U` in (C.18). The divergence representation theorem for bounded open sets
in `AppB.DivergenceRepresentation` replaces an already represented source with finite negative
Sobolev norm by a divergence of an `L^p` field; it does not construct a representation for an
arbitrary dual element.

The proof uses boundary density up to twice a radius containing the domain and the global
Caccioppoli estimate for domains with boundary density.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

namespace LipschitzChart

private theorem volume_ne_zero {U : Set (Vec d)} (hU : IsLipschitzDomain U) : volume U ≠ 0 :=
  (hU.1.measure_pos volume hU.2.1.nonempty).ne'

/-- A bounded set lies in a ball `B_R` centered at the origin. -/
private theorem exists_subset_ball_zero {U : Set (Vec d)} (hUb : Bornology.IsBounded U) :
    ∃ R : ℝ, 0 < R ∧ U ⊆ ball 0 R := by
  obtain ⟨R, hR⟩ := hUb.subset_closedBall 0
  refine ⟨d * max R 0 + 1, by positivity, fun x hx => ?_⟩
  have hx' : ‖x‖ ≤ max R 0 := (by simpa using hR hx : ‖x‖ ≤ R).trans (le_max_left _ _)
  change euclideanNorm (x - 0) < _
  rw [sub_zero]
  have := euclideanNorm_le_mul_norm x
  have : (d : ℝ) * ‖x‖ ≤ d * max R 0 := mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg d)
  linarith

/-- For `U ⊆ B_R`, `U ⊆ B_{2R}(z)` for every `z ∈ ∂U`. -/
private theorem subset_ball_of_mem_frontier {U : Set (Vec d)} {R : ℝ} (hUR : U ⊆ ball 0 R) {z : Vec d}
    (hz : z ∈ frontier U) : U ⊆ ball z (2 * R) := by
  have hcl : closure U ⊆ {y : Vec d | euclideanNorm y ≤ R} :=
    closure_minimal (fun y hy => by
      have : euclideanNorm (y - 0) < R := hUR hy
      rw [sub_zero] at this
      exact this.le) (isClosed_le euclideanNorm_continuous continuous_const)
  have hzR : euclideanNorm z ≤ R := hcl (frontier_subset_closure hz)
  intro x hx
  have hxR : euclideanNorm (x - 0) < R := hUR hx
  rw [sub_zero] at hxR
  change euclideanNorm (x - z) < 2 * R
  have h := euclideanNorm_add_le x (-z)
  have hneg : euclideanNorm (-z) = euclideanNorm z := by
    simp [euclideanNorm, euclideanSq, dot]
  rw [← sub_eq_add_neg, hneg] at h
  linarith

end LipschitzChart

open LipschitzChart

/-- ROUTE DEVIATION (rework pending, lc-coord 2026-12-08 route-sweep ruling): in the proof of Lemma
C.8, the printed route ((C.18): the H¹₀ Poincaré inequality on V = B_r(z) ∩ U, the volume ratio
|V|/|W| controlled by κ_U (C.13)) is replaced by: the term |V|^{-1/d}||φ² u|| is kept and
bounded with the interior density |V| ≥ c|B_r|, which also controls |V|/|W|; the printed step is
correct.

**Lemma C.8 (global Caccioppoli estimate)** on a bounded Lipschitz domain. There is
`C(U, d, Λ)` such that for `h = f + ∇·F ∈ H^{-1}(U)` with `f ∈ L²(U)`, `F ∈ L²(U; ℝ^d)` and
`u ∈ H¹₀(U)` solving `-∇·(a∇u) = h` in `U`, `‖∇u‖_{L̲²(U)} ≤ C ‖h‖_{H̲^{-1}(U)}` (C.17) and, for
every `z ∈ ∂U` and `r > 0`,
`‖∇u‖_{L̲²(B_{r/2}(z) ∩ U)} ≤ C (r^{-1} ‖u‖_{L̲²(B_r(z) ∩ U)} + ‖h‖_{H̲^{-1}(B_r(z) ∩ U)})` (C.18). -/
theorem lemma_C_8 {Λ : ℝ} (hΛ : 1 ≤ Λ) {U : Set (Vec d)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (u : Vec d → ℝ) (g : Vec d → Vec d)
      (f : Vec d → ℝ) (F : Vec d → Vec d), H01 U u g →
      MemLp f 2 (volume.restrict U) →
      (∀ i, MemLp (fun x => F x i) 2 (volume.restrict U)) →
      HasWeakDivergence U (fun x => (a x).mulVec (g x) + F x) (fun x => -f x) →
      ENNReal.ofReal (vectorRms volume U g) ≤
          ENNReal.ofReal C * negativeSobolevOneNorm 2 U f F ∧
        ∀ z ∈ frontier U, ∀ r : ℝ, 0 < r →
          ENNReal.ofReal (vectorRms volume (ball z (r / 2) ∩ U) g) ≤
            ENNReal.ofReal C * (ENNReal.ofReal (r⁻¹ * scalarRms volume (ball z r ∩ U) u) +
              negativeSobolevOneNorm 2 (ball z r ∩ U) f F) := by
  obtain ⟨R, hR, hUR⟩ := exists_subset_ball_zero hUb
  obtain ⟨c, hc, -, hden⟩ := hasBoundaryDensity_of_isLipschitzDomain hU hUb (2 * R)
  exact lemma_C_8_of_boundaryDensity hΛ hU.1 hUb (volume_ne_zero hU) hc hden
    fun z hz => subset_ball_of_mem_frontier hUR hz

end QSH
