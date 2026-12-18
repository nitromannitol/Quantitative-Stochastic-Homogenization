import QuantitativeStochasticHomogenization.AppB.TraceZeroBoundaryCutoff

/-!
# The kernel of the Lipschitz trace

Subtract the bounded lift of the trace of each smooth Sobolev approximant
to a zero-trace function. The resulting approximants have Lipschitz
representatives with zero actual boundary values, hence lie in the
closed zero-boundary Sobolev graph. The reverse implication follows
from the trace estimate and the defining graph closure.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace QSH
open PDE.TraceLane
variable {n : ℕ}

/-- The trace-zero criterion for membership of the canonical zero-boundary
Sobolev graph on bounded Lipschitz domains. -/
theorem mem_w10pGraph_iff_isTraceOf_zero {U : Set (Vec (n+1))}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (u : PDE.W1pFunction U (ENNReal.ofReal p)) :
    u.toW1pGraph ∈ (PDE.w10pGraphClosedSubmodule (p := ENNReal.ofReal p) hU.1).toSubmodule ↔
      PDE.IsTraceOf U p u 0 := by
  classical
  have := finite_boundarySurfaceMeasure_of_lipschitzDomain hU hUb
  constructor
  · intro hu
    change u.toW1pGraph ∈ closure (PDE.smoothCompactlySupportedW1pGraphSubmodule (p := ENNReal.ofReal p) hU.1 :
      Set (PDE.W1pGraph U (ENNReal.ofReal p))) at hu
    obtain ⟨z,hz,hlim⟩ := mem_closure_iff_seq_limit.1 hu
    choose φ hφ using fun k => (show z k ∈ LinearMap.range
      (PDE.smoothCompactlySupportedW1pGraphLinearMap (p := ENNReal.ofReal p) hU.1) from hz k)
    let v := fun k : ℕ => PDE.W1pFunction.ofContDiff hU.1
      ((φ k).contDiff.of_le (by simp)) (φ k).hasCompactSupport (ENNReal.ofReal p)
    have hG : Tendsto (fun k => (v k).toW1pGraph) atTop (𝓝 u.toW1pGraph) := by
      have hEq (k : ℕ) : (v k).toW1pGraph = z k := hφ k
      simpa only [hEq] using hlim
    have hW := (tendsto_w1pGraph_iff_pairNorm hp u v).1 hG
    have hT (k : ℕ) : PDE.IsTraceOf U p (v k) 0 := by
      have h := isTraceOf_of_continuous_lipschitzDomain hU hUb hp (v k) (φ k).contDiff.continuous
      refine isTraceOf_congr_boundary h ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (boundarySurfaceMeasure_compl_frontier (Ω := U))] with x hx
      have hxF : x ∈ frontier U := by simpa using hx
      have hxU : x ∉ U := by
        rw [hU.1.frontier_eq] at hxF
        exact hxF.2
      exact image_eq_zero_of_notMem_tsupport (fun ht => hxU ((φ k).tsupport_subset ht))
    exact isTraceOf_of_tendsto_lipschitzDomain hU hUb hp (memLp_const 0)
      v (fun _ => 0) (Eventually.of_forall hT) hW (by simp)
  · intro hu
    obtain ⟨C,hC⟩ := trace_inequality_of_isLipschitzDomain hU hUb hp
    obtain ⟨D,E,hAdd,hSmul,hE⟩ := trace_right_inverse_of_isLipschitzDomain_with_lipschitz hU hUb hp
    obtain ⟨φ,hφ,hφlim⟩ := densityProp_of_isLipschitzDomain hU hUb hp u
    let v := fun k => (isW1p_of_contDiff_bounded hU.1 hUb hp (hφ k)).toW1pFunction
    have hvlim : Tendsto (fun k => PDE.w1pPairNorm U p ((v k).toFun-u.toFun) ((v k).grad-u.grad)) atTop (𝓝 0) :=
      hφlim
    have hT (k : ℕ) : PDE.IsTraceOf U p (v k) (φ k) :=
      isTraceOf_of_continuous_lipschitzDomain hU hUb hp (v k) (hφ k).continuous
    have hB (k : ℕ) : PDE.besovNorm U (1-1/p) p (φ k) ≤
        (C : ℝ≥0∞) * PDE.w1pPairNorm U p ((v k).toFun-u.toFun) ((v k).grad-u.grad) := by
      have ht := IsTraceOf.add hU.1 hp (hT k) (IsTraceOf.smul hU.1 hu (-1))
      have htr : PDE.IsTraceOf U p (v k-u) (φ k) := by
        simpa only [sub_eq_add_neg,neg_one_smul,neg_zero,add_zero] using ht
      have hb := (hC (v k-u)).2.2 _ htr
      change PDE.besovNorm U (1-1/p) p (φ k) ≤
        (C : ℝ≥0∞) * PDE.w1pPairNorm U p ((v k).toFun-u.toFun) ((v k).grad-u.grad) at hb
      exact hb
    have hBesov (k : ℕ) : PDE.IsBesov U (1-1/p) p (φ k) :=
      ⟨(hφ k).continuous.measurable.aemeasurable, (hB k).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top (show PDE.w1pNorm U p (v k-u) < ⊤ from w1pNorm_lt_top (v k-u)))⟩
    have hElim : Tendsto (fun k => PDE.w1pNorm U p (E (φ k))) atTop (𝓝 0) := by
      have hlim := ENNReal.Tendsto.const_mul (a := (D : ℝ≥0∞)*(C : ℝ≥0∞)) hvlim
        (Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top))
      rw [mul_zero] at hlim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) ?_
      intro k
      change PDE.w1pNorm U p (E (φ k)) ≤ (D : ℝ≥0∞)*(C : ℝ≥0∞)*
        PDE.w1pPairNorm U p ((v k).toFun-u.toFun) ((v k).grad-u.grad)
      rw [mul_assoc]
      exact ((hE (φ k) (hBesov k)).2.1).trans (mul_le_mul' le_rfl (hB k))
    obtain ⟨θ,hθ,hθK,_,_,hθ1⟩ := exists_cutoff_of_isCompact isOpen_univ hUb.isCompact_closure (subset_univ _)
    let w := fun k => v k-E (φ k)
    have hzero (k : ℕ) : (w k).toW1pGraph ∈
        (PDE.w10pGraphClosedSubmodule (p := ENNReal.ofReal p) hU.1).toSubmodule := by
      obtain ⟨K,e,he,heU,heF⟩ := (hE (φ k) (hBesov k)).2.2 (hφ k)
      let a := fun x => θ x*φ k x
      obtain ⟨L,hL⟩ := ((hθ.of_le (by exact_mod_cast le_top)).mul (hφ k)).lipschitzWith_of_hasCompactSupport
        (hθK.mul_right) one_ne_zero
      have hLip : LipschitzWith (L+K) (a-e) := hL.sub he
      refine mem_w10pGraph_of_lipschitz_zero_frontier hU.1 hUb hp (w k) hLip ?_ ?_
      · intro x hx
        change θ x*φ k x-e x = φ k x-(E (φ k)).toFun x
        rw [(hθ1 x (subset_closure hx)).self_of_nhds,one_mul,heU hx]
      · intro x hx
        change θ x*φ k x-e x = 0
        rw [(hθ1 x (frontier_subset_closure hx)).self_of_nhds,one_mul,heF hx,sub_self]
    have hWlim : Tendsto (fun k => PDE.w1pPairNorm U p ((w k).toFun-u.toFun) ((w k).grad-u.grad)) atTop (𝓝 0) := by
      have hlim := hvlim.add hElim
      rw [add_zero] at hlim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) ?_
      intro k
      have hval : (w k).toFun-u.toFun = ((v k).toFun-u.toFun)-(E (φ k)).toFun := by
        funext x
        change (v k).toFun x - (E (φ k)).toFun x-u.toFun x =
          (v k).toFun x-u.toFun x-(E (φ k)).toFun x
        abel
      have hgrad : (w k).grad-u.grad = ((v k).grad-u.grad)-(E (φ k)).grad := by
        funext x
        change (v k).grad x - (E (φ k)).grad x-u.grad x =
          (v k).grad x-u.grad x-(E (φ k)).grad x
        abel
      change PDE.w1pPairNorm U p ((w k).toFun-u.toFun) ((w k).grad-u.grad) ≤
        PDE.w1pPairNorm U p ((v k).toFun-u.toFun) ((v k).grad-u.grad) + PDE.w1pNorm U p (E (φ k))
      rw [hval,hgrad]
      exact w1pPairNorm_sub_le hp.le _ _ ((aestronglyMeasurable_w1p_grad (v k)).sub
        (aestronglyMeasurable_w1p_grad u)) (aestronglyMeasurable_w1p_grad (E (φ k)))
    exact (PDE.w10pGraphClosedSubmodule (p := ENNReal.ofReal p) hU.1).isClosed.mem_of_tendsto
      ((tendsto_w1pGraph_iff_pairNorm hp u w).2 hWlim) (Eventually.of_forall hzero)

end QSH
