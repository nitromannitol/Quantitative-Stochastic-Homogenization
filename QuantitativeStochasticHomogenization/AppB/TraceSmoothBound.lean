import QuantitativeStochasticHomogenization.AppB.TraceAssemblyOne
import QuantitativeStochasticHomogenization.AppB.TraceSurfaceNormComparison
import QuantitativeStochasticHomogenization.AppB.W2pBasic
import PDEFoundation.Sobolev.ClassicalOnOpenWeakGradient
import PDEFoundation.Sobolev.Trace.Assembly.Props
import PDEFoundation.Sobolev.Trace.Assembly.Basic
import Mathlib.Topology.TietzeExtension

/-!
# The smooth trace bound on bounded Lipschitz domains

Proposition B.15 at order one provides the bound in the native Hausdorff
measure convention. A continuous extension of a function on the closure,
and the two surface measure comparisons, supply the hypotheses of the
pinned trace completion argument without assuming a C¹ boundary.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace QSH
open PDE.TraceLane

variable {n : ℕ}

/-- The actual smooth trace bound needed for trace completion in the
Euclidean surface measure convention. -/
theorem smoothTraceBound_of_proposition_B_15_one {U : Set (Vec (n+1))}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {p : ℝ} (hp : 1 < p) :
    SmoothTraceBound U p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < ENNReal.ofReal p := by simpa using (ENNReal.ofReal_lt_ofReal_iff hp0).2 hp
  obtain ⟨A,B,hA,hB,hAB⟩ := traceSurfaceMeasure_comparable n
  let σ := (μH[(n : ℝ)] : Measure (Vec (n+1))).restrict (frontier U)
  let σE := PDE.boundarySurfaceMeasure U
  obtain ⟨C,hC,hTr⟩ := proposition_B_15_one (n+1) U hU hUb (ENNReal.ofReal p) hp1 ENNReal.ofReal_ne_top
  let D₀ : ℝ≥0∞ := (A : ℝ≥0∞) ^ (1/p)
  let D₁ : ℝ≥0∞ := ((A : ℝ≥0∞) * A * ENNReal.ofReal p) ^ (1/p)
  have hD₀ : D₀ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top
  have hD₁ : D₁ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (by finiteness)
  let D := (D₀+D₁)*ENNReal.ofReal C
  have hD : D ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨hD₀,hD₁⟩) ENNReal.ofReal_ne_top
  refine ⟨D.toNNReal, fun φ hφ => ?_⟩
  rw [ENNReal.coe_toNNReal hD]
  let φc : C(closure U, ℝ) := ⟨fun x => φ x, hφ.continuousOn.domRestrict⟩
  obtain ⟨ψ,hψ⟩ := ContinuousMap.exists_restrict_eq isClosed_closure φc
  have hψφ (x : Vec (n+1)) (hx : x ∈ closure U) : ψ x = φ x :=
    congrArg (fun f : C(closure U, ℝ) => f ⟨x,hx⟩) hψ
  have hφcont : ContDiffOn ℝ 1 φ U := hφ.mono subset_closure
  have hw := PDE.HasWeakGradientOn.of_contDiffOn hU.1 hφcont
  have hgrad (i : Fin (n+1)) : ContinuousOn (fun x => gradient φ x i) U :=
    (hφcont.continuousOn_fderiv_of_isOpen hU.1 le_rfl).clm_apply continuousOn_const
  have hφweak : HasWeakGradient U φ (gradient φ) := fun i =>
    ⟨hφcont.continuousOn.locallyIntegrableOn hU.1.measurableSet,
      (hgrad i).locallyIntegrableOn hU.1.measurableSet, fun f hf =>
        hw i f hf.1 hf.2.1 hf.2.2⟩
  have hφψ : φ =ᵐ[volume.restrict U] ψ :=
    (ae_restrict_iff' hU.1.measurableSet).2 (Eventually.of_forall fun x hx => (hψφ x (subset_closure hx)).symm)
  have hψweak := hφweak.congr_ae hφψ (ae_eq_refl _)
  have hψbound := hTr ψ (gradient φ) ψ.continuous hψweak
  rw [ENNReal.toReal_ofReal hp0.le, sobolevSeminorm, ite_eq_right one_ne_zero, ite_eq_right (lt_irrefl _),
    eLpNorm_congr_ae hφψ.symm] at hψbound
  let W := PDE.w1pPairNorm U p φ (PDE.classicalGradient φ)
  have hψbound' : besovNorm (1-1/p) (ENNReal.ofReal p) (frontier U) ψ ≤
      ENNReal.ofReal C * W := hψbound
  have hσle : σE ≤ (A : ℝ≥0∞) • σ := (hAB U).1
  have hψφE : ψ =ᵐ[σE] φ := by
    rw [show σE = σE.restrict (frontier U) from (boundarySurfaceMeasure_restrict_frontier (Ω := U)).symm]
    exact (ae_restrict_iff' isClosed_frontier.measurableSet).2
      (Eventually.of_forall fun x hx => hψφ x (frontier_subset_closure hx))
  have hn : ((n+1 : ℕ) : ℝ)-1 = n := by push_cast; ring
  have hsum : eLpNorm ψ (ENNReal.ofReal p) σ +
      besovSeminorm (1-1/p) (ENNReal.ofReal p) (frontier U) ψ ≤ ENNReal.ofReal C * W := by
    simpa only [besovNorm,hn,σ] using hψbound'
  have hLpψ : eLpNorm ψ (ENNReal.ofReal p) σ ≤ ENNReal.ofReal C * W :=
    le_self_add.trans hsum
  have hGψ : besovSeminorm (1-1/p) (ENNReal.ofReal p) (frontier U) ψ ≤
      ENNReal.ofReal C * W := le_add_self.trans hsum
  have hLp : eLpNorm φ (ENNReal.ofReal p) σE ≤ D₀*(ENNReal.ofReal C*W) :=
    (surfaceLp_le_of_domination hp0 hA hσle hψφE).trans (mul_le_mul' le_rfl hLpψ)
  have hG : PDE.gagliardoSeminorm U (1-1/p) p φ ≤ D₁*(ENNReal.ofReal C*W) :=
    (surfaceGagliardo_le_of_domination hp0 hσle hψφE).trans
      (mul_le_mul' le_rfl hGψ)
  change eLpNorm φ (ENNReal.ofReal p) σE ≤ D*W ∧ PDE.gagliardoSeminorm U (1-1/p) p φ ≤ D*W
  rw [show D*W = (D₀+D₁)*(ENNReal.ofReal C*W) by dsimp only [D]; ring]
  exact ⟨hLp.trans (mul_le_mul' le_self_add le_rfl), hG.trans (mul_le_mul' le_add_self le_rfl)⟩

end QSH
