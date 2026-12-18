import QuantitativeStochasticHomogenization.AppB.TraceSmoothBound
import QuantitativeStochasticHomogenization.AppB.TraceDensityLipschitz
import PDEFoundation.Sobolev.Trace.Assembly.TraceInequality
import QuantitativeStochasticHomogenization.Ch03.Sec04.WeakGradientSub

/-!
# Trace completion on bounded Lipschitz domains

The trace completion is the pinned general argument from a smooth trace
bound and a Sobolev density theorem. The prerequisites above are proved for
bounded Lipschitz domains by the Appendix B estimates and inward translations.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace QSH
open PDE.TraceLane

variable {n : ℕ}

theorem finite_boundarySurfaceMeasure_of_lipschitzDomain {U : Set (Vec (n+1))}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    IsFiniteMeasure (PDE.boundarySurfaceMeasure U) := by
  obtain ⟨A,B,hA,hB,hAB⟩ := traceSurfaceMeasure_comparable n
  refine ⟨lt_of_le_of_lt ((hAB U).1 Set.univ) ?_⟩
  rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (by
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using hausdorff_frontier_lt_top hU hUb)

/-- Existence, uniqueness and the bounded trace of every Sobolev function,
in the pinned trace class but on a bounded Lipschitz domain. -/
theorem trace_inequality_of_isLipschitzDomain {U : Set (Vec (n+1))}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ u : PDE.W1pFunction U (ENNReal.ofReal p),
      (∃ g, PDE.IsTraceOf U p u g) ∧
      (∀ g g', PDE.IsTraceOf U p u g → PDE.IsTraceOf U p u g' →
        g =ᵐ[PDE.boundarySurfaceMeasure U] g') ∧
      ∀ g, PDE.IsTraceOf U p u g →
        PDE.besovNorm U (1-1/p) p g ≤ (C : ℝ≥0∞) * PDE.w1pNorm U p u := by
  have := finite_boundarySurfaceMeasure_of_lipschitzDomain hU hUb
  exact trace_inequality_of_props hU.1 hp (smoothTraceBound_of_proposition_B_15_one hU hUb hp)
    (densityProp_of_isLipschitzDomain hU hUb hp)

/-- Convert a native Sobolev function in the pinned library to the Appendix B
vocabulary. -/
theorem isW1p_of_nativeW1pFunction {U : Set (Vec (n+1))} (_hU : IsOpen U)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (u : PDE.W1pFunction U p) :
    IsW1p U p u.toFun u.grad := by
  refine ⟨u.memLp, memLp_pi_iff.2 u.gradMemLp, fun i => ⟨
    locallyIntegrableOn_of_locallyIntegrable_restrict (u.memLp.locallyIntegrable hp),
    locallyIntegrableOn_of_locallyIntegrable_restrict ((u.gradMemLp i).locallyIntegrable hp),
    fun φ hφ => u.hasWeakGradient i φ hφ.1 hφ.2.1 hφ.2.2⟩⟩

/-- The trace bound for continuous representatives in the Euclidean surface
measure convention, without a classical differentiability premise. -/
theorem exists_continuousTraceLpBound_of_isLipschitzDomain {U : Set (Vec (n+1))}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ (f : Vec (n+1) → ℝ) (g : Vec (n+1) → Vec (n+1)),
      Continuous f → HasWeakGradient U f g →
      eLpNorm f (ENNReal.ofReal p) (PDE.boundarySurfaceMeasure U) ≤
        (C : ℝ≥0∞) * PDE.w1pPairNorm U p f g := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < ENNReal.ofReal p := by simpa using (ENNReal.ofReal_lt_ofReal_iff hp0).2 hp
  obtain ⟨A,B,hA,hB,hAB⟩ := traceSurfaceMeasure_comparable n
  obtain ⟨D,hD,hTr⟩ := proposition_B_15_one (n+1) U hU hUb (ENNReal.ofReal p) hp1 ENNReal.ofReal_ne_top
  let C : ℝ≥0∞ := (A : ℝ≥0∞)^(1/p)*ENNReal.ofReal D
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top) ENNReal.ofReal_ne_top
  refine ⟨C.toNNReal, fun f g hf hg => ?_⟩
  rw [ENNReal.coe_toNNReal hC]
  have hb := hTr f g hf hg
  rw [ENNReal.toReal_ofReal hp0.le, sobolevSeminorm, ite_eq_right one_ne_zero, ite_eq_right (lt_irrefl _)] at hb
  let σ := (μH[(n : ℝ)] : Measure (Vec (n+1))).restrict (frontier U)
  have hn : ((n+1 : ℕ) : ℝ)-1 = n := by push_cast; ring
  have hsum : eLpNorm f (ENNReal.ofReal p) σ +
      QSH.besovSeminorm (1-1/p) (ENNReal.ofReal p) (frontier U) f ≤
      ENNReal.ofReal D * PDE.w1pPairNorm U p f g := by
    simpa only [QSH.besovNorm,hn,σ,PDE.w1pPairNorm,PDE.volumeOn,euclideanNorm_eq_vecEuclideanNorm] using hb
  have hb' : eLpNorm f (ENNReal.ofReal p) σ ≤ ENNReal.ofReal D * PDE.w1pPairNorm U p f g :=
    le_self_add.trans hsum
  have hLp := surfaceLp_le_of_domination hp0 hA (hAB U).1 (ae_eq_refl f)
  exact hLp.trans ((mul_le_mul' le_rfl hb').trans_eq (by dsimp [C]; ring))

/-- The trace of an ambient continuous first-order Sobolev representative
is its actual boundary restriction. -/
theorem isTraceOf_of_continuous_lipschitzDomain {U : Set (Vec (n+1))}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {p : ℝ} (hp : 1 < p)
    (u : PDE.W1pFunction U (ENNReal.ofReal p)) (hu : Continuous u.toFun) :
    PDE.IsTraceOf U p u u.toFun := by
  obtain ⟨C,hC⟩ := exists_continuousTraceLpBound_of_isLipschitzDomain hU hUb hp
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp.le
  have hu1 := isW1p_of_nativeW1pFunction hU.1 hp1 u
  have hmem : MemLp u.toFun (ENNReal.ofReal p) (PDE.boundarySurfaceMeasure U) :=
    (hC u.toFun u.grad hu hu1.2.2).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (w1pNorm_lt_top u))
  obtain ⟨φ,hφ,hlim⟩ := densityProp_of_isLipschitzDomain hU hUb hp u
  refine ⟨hmem,φ,fun j => (hφ j).contDiffOn,hlim,?_⟩
  have hφweak (j : ℕ) : HasWeakGradient U (φ j) (gradient (φ j)) := by
    have hw := PDE.HasWeakGradientOn.of_contDiffOn hU.1 (hφ j).contDiffOn
    refine fun i => ⟨(hφ j).continuous.locallyIntegrable.locallyIntegrableOn _,
      ?_,fun ψ hψ => hw i ψ hψ.1 hψ.2.1 hψ.2.2⟩
    exact ((hφ j).continuous_fderiv (by norm_num)).clm_apply continuous_const |>.locallyIntegrable.locallyIntegrableOn _
  have hbd (j : ℕ) : eLpNorm (φ j - u.toFun) (ENNReal.ofReal p) (PDE.boundarySurfaceMeasure U) ≤
      (C : ℝ≥0∞) * PDE.w1pPairNorm U p (φ j - u.toFun) (PDE.classicalGradient (φ j) - u.grad) :=
    hC _ _ ((hφ j).continuous.sub hu) (hasWeakGradient_sub (hφweak j) hu1.2.2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.coe_ne_top)) (fun _ => bot_le) hbd

end QSH
