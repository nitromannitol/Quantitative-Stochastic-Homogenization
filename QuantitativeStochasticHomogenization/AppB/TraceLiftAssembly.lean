import QuantitativeStochasticHomogenization.AppB.TraceLiftChartRightInverse

/-!
# Finite assembly of the Lipschitz trace right inverse

The localized boundary functions sum to the original datum. Each chart
lift uses the same linear flat convolution. The representative gradient
is extended by zero outside the domain so that the operator is linear
as a map of native Sobolev representatives.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace QSH
open PDE.TraceLane
variable {n : ℕ}

/-- Finite sums respect the trace relation and its Sobolev norm bound. -/
theorem trace_sum_and_norm_le {U : Set (Vec (n+1))}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {ι : Type*} (s : Finset ι)
    (u : ι → PDE.W1pFunction U (ENNReal.ofReal p)) (g : ι → Vec (n+1) → ℝ)
    (h : ∀ j ∈ s, PDE.IsTraceOf U p (u j) (g j)) :
    PDE.IsTraceOf U p (∑ j ∈ s, u j) (∑ j ∈ s, g j) ∧
      PDE.w1pNorm U p (∑ j ∈ s, u j) ≤ ∑ j ∈ s, PDE.w1pNorm U p (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨isTraceOf_of_continuous_lipschitzDomain hU hUb hp _ continuous_zero, ?_⟩
    simp [PDE.w1pNorm,PDE.w1pPairNorm,PDE.vecEuclideanNorm,PDE.vecNormSq]
  | @insert j s hj ih =>
    obtain ⟨hs,hns⟩ := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
    rw [Finset.sum_insert hj,Finset.sum_insert hj,Finset.sum_insert hj]
    refine ⟨IsTraceOf.add hU.1 hp (h j (Finset.mem_insert_self _ _)) hs,?_⟩
    exact (w1pPairNorm_add_le hp.le _ _ (aestronglyMeasurable_w1p_grad (u j))
      (aestronglyMeasurable_w1p_grad (∑ k ∈ s, u k))).trans (add_le_add le_rfl hns)

/-- The trace admits a bounded linear right inverse on every bounded
Lipschitz domain for every finite p>1. -/
theorem trace_right_inverse_of_isLipschitzDomain_with_lipschitz {U : Set (Vec (n+1))}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    ∃ (C : ℝ≥0) (E : (Vec (n+1) → ℝ) → PDE.W1pFunction U (ENNReal.ofReal p)),
      (∀ g h, PDE.IsBesov U (1-1/p) p g → PDE.IsBesov U (1-1/p) p h → E (g + h) = E g + E h) ∧
      (∀ (a : ℝ) g, PDE.IsBesov U (1-1/p) p g → E (a • g) = a • E g) ∧
      ∀ g, PDE.IsBesov U (1-1/p) p g →
        PDE.IsTraceOf U p (E g) g ∧
        PDE.w1pNorm U p (E g) ≤ (C : ℝ≥0∞) * PDE.besovNorm U (1-1/p) p g ∧
        (ContDiff ℝ 1 g → ∃ (K : ℝ≥0) (v : Vec (n+1) → ℝ), LipschitzWith K v ∧
          EqOn v (E g).toFun U ∧ EqOn v g (frontier U)) := by
  classical
  obtain ⟨J,L,N,Q,i,γ,ζ,δ,hδ,hNo,hQ,hγ,hUN,hζ,hζc,hζU,hζN,hζ01,hζsum⟩ :=
    exists_lipschitzTracePartition hU hUb
  choose θ hθ hθK hθN hθ01 hθ1 using fun j : Fin J =>
    exists_cutoff_of_isCompact (hNo j) (hζc (some j)) (hζN j)
  have hUN' (j : Fin J) : U ∩ N j = chartRegion (Q j) (i j) (γ j) ∩ N j := by
    rw [hUN j]
    ext x
    exact and_comm
  choose C E hAdd hSmul hTrace using fun j : Fin J =>
    exists_traceChartRightInverse hU hUb (hNo j) (hQ j) (hγ j) (hUN' j)
      (hζ (some j)) (hζc (some j)) (hζN j) (hθ j) (hθK j) (hθN j)
      (fun x hx => (hθ1 j x hx).self_of_nhds) hp
  let Ext := fun g => ∑ j, E j g
  refine ⟨∑ j, C j, Ext, ?_, ?_, ?_⟩
  · intro g h hg hh
    dsimp [Ext]
    simp_rw [hAdd _ _ _ hg hh,Finset.sum_add_distrib]
  · intro a g hg
    dsimp [Ext]
    simp_rw [hSmul _ _ _ hg,Finset.smul_sum]
  · intro g hg
    obtain ⟨hTr,hB⟩ := trace_sum_and_norm_le hU hUb hp Finset.univ (fun j => E j g)
      (fun j x => ζ (some j) x*g x) (fun j _ => (hTrace j g hg).1)
    have he : (∑ j : Fin J, fun x => ζ (some j) x*g x) =ᵐ[PDE.boundarySurfaceMeasure U] g := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (boundarySurfaceMeasure_compl_frontier (Ω := U))] with x hx
      have hxF : x ∈ frontier U := by simpa using hx
      have hxU : x ∉ U := by
        rw [hU.1.frontier_eq] at hxF
        exact hxF.2
      have hnone : ζ none x = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hxU (hζU ht))
      have hsum := hζsum x (Metric.self_subset_thickening hδ (closure U) (frontier_subset_closure hxF))
      rw [Fintype.sum_option,hnone,zero_add] at hsum
      rw [Finset.sum_apply, ← Finset.sum_mul, hsum, one_mul]
    refine ⟨isTraceOf_congr_boundary hTr he,?_,?_⟩
    · exact hB.trans (by
        refine (Finset.sum_le_sum fun j _ => (hTrace j g hg).2.1).trans_eq ?_
        rw [← Finset.sum_mul,ENNReal.ofNNReal_finsetSum])
    · intro hgc
      choose K v hv hvU hvF using fun j : Fin J => (hTrace j g hg).2.2 hgc
      have hlip (s : Finset (Fin J)) : LipschitzWith (∑ j ∈ s,K j) (∑ j ∈ s,v j) := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih =>
          rw [Finset.sum_insert hj,Finset.sum_insert hj]
          exact (hv j).add ih
      refine ⟨∑ j,K j,∑ j,v j,hlip Finset.univ,?_,?_⟩
      · intro x hx
        rw [Finset.sum_apply, show (Ext g).toFun x = ∑ j, (E j g).toFun x from
          w1pFunction_sum_toFun_apply Finset.univ (fun j => E j g) x]
        exact Finset.sum_congr rfl fun j _ => hvU j hx
      · intro x hxF
        have hxU : x ∉ U := by
          rw [hU.1.frontier_eq] at hxF
          exact hxF.2
        have hnone : ζ none x = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hxU (hζU ht))
        have hsum := hζsum x (Metric.self_subset_thickening hδ (closure U) (frontier_subset_closure hxF))
        rw [Fintype.sum_option,hnone,zero_add] at hsum
        rw [Finset.sum_apply]
        calc _ = ∑ j, ζ (some j) x*g x := Finset.sum_congr rfl fun j _ => hvF j hxF
          _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Bounded trace lifting, in the interface of the pinned trace
characterization theorem. -/
theorem trace_right_inverse_of_isLipschitzDomain {U : Set (Vec (n+1))}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    ∃ (C : ℝ≥0) (E : (Vec (n+1) → ℝ) → PDE.W1pFunction U (ENNReal.ofReal p)),
      (∀ g h, PDE.IsBesov U (1-1/p) p g → PDE.IsBesov U (1-1/p) p h → E (g + h) = E g + E h) ∧
      (∀ (a : ℝ) g, PDE.IsBesov U (1-1/p) p g → E (a • g) = a • E g) ∧
      ∀ g, PDE.IsBesov U (1-1/p) p g →
        PDE.IsTraceOf U p (E g) g ∧
        PDE.w1pNorm U p (E g) ≤ (C : ℝ≥0∞) * PDE.besovNorm U (1-1/p) p g := by
  obtain ⟨C,E,hAdd,hSmul,hE⟩ := trace_right_inverse_of_isLipschitzDomain_with_lipschitz hU hUb hp
  exact ⟨C,E,hAdd,hSmul,fun g hg => ⟨(hE g hg).1,(hE g hg).2.1⟩⟩


end QSH
