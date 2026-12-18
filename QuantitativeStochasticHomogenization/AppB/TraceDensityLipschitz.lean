import QuantitativeStochasticHomogenization.AppB.TraceConeCubes
import QuantitativeStochasticHomogenization.AppB.TheoremB8
import QuantitativeStochasticHomogenization.AppB.C11ChartCover
import QuantitativeStochasticHomogenization.AppC.LipschitzBoundaryDensity
import QuantitativeStochasticHomogenization.AppB.TraceSurfaceComparison
import PDEFoundation.Sobolev.Trace.Density.Atlas

/-!
# Density on bounded Lipschitz domains by inward translations

The local density theorem for a compactly supported piece requires an
inward translation of its support, together with the weak gradient
identity. For a Lipschitz graph, translation in the normal coordinate
preserves the graphical height difference up to addition of the positive
translation. A finite smooth partition of unity reduces every Sobolev
function to these pieces and one supported in the interior.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal Matrix
noncomputable section
namespace QSH
open PDE.TraceLane

variable {n : ℕ}

/-- A compact neighborhood of a Lipschitz chart has an inward translation
direction that moves the relevant points of the closure into the domain. -/
theorem lipschitzChart_translate_cover
    {U N K : Set (Vec (n+1))} (hU : IsOpen U) (hN : IsOpen N)
    (hK : IsCompact K) (hKN : K ⊆ N)
    {Q : Mat (n+1)} (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n+1)) ℝ)
    {i : Fin (n+1)} {γ : ({j : Fin (n+1) // j ≠ i} → ℝ) → ℝ}
    (hγ : Continuous γ)
    (hUN : U ∩ N = {x ∈ N | γ (coordsExcept i (Q *ᵥ x)) < (Q *ᵥ x) i}) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ < τ₀ → ∀ x ∈ closure U,
      x + τ • (Qᵀ *ᵥ unitVector i) ∈ U ∪ Kᶜ := by
  obtain ⟨δ,hδ,hδN⟩ := hK.exists_cthickening_subset_open hN hKN
  let e := Qᵀ *ᵥ unitVector i
  have hQt : Qᵀ ∈ Matrix.orthogonalGroup (Fin (n+1)) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' _ _).1 hQ
  have he : ‖e‖ ≤ 1 := by
    calc ‖e‖ ≤ PDE.vecEuclideanNorm e := PDE.norm_le_vecEuclideanNorm _
      _ = euclideanNorm (unitVector i) := by
        rw [← euclideanNorm_eq_vecEuclideanNorm, LipschitzChart.euclideanNorm_mulVec_of_mem_orthogonalGroup hQt]
      _ = 1 := by simp [euclideanNorm, euclideanSq, dot, unitVector, Pi.single_apply]
  refine ⟨δ,hδ,fun τ hτ hτδ x hx => ?_⟩
  by_cases hnew : x + τ • e ∈ K
  · left
    have hd : dist x (x+τ • e) ≤ δ := by
      rw [dist_eq_norm, show x-(x+τ • e) = -(τ • e) by abel, norm_neg, norm_smul,
        Real.norm_of_nonneg hτ.le]
      exact (mul_le_mul_of_nonneg_left he hτ.le).trans (by simpa using hτδ.le)
    have hxN := hδN (Metric.mem_cthickening_of_dist_le _ _ _ _ hnew hd)
    have hxheight : γ (coordsExcept i (Q *ᵥ x)) ≤ (Q *ᵥ x) i := by
      by_cases hxU : x ∈ U
      · have hh : x ∈ {x ∈ N | γ (coordsExcept i (Q *ᵥ x)) < (Q *ᵥ x) i} := by
          rw [← hUN]
          exact ⟨hxU,hxN⟩
        exact hh.2.le
      · have hxfr : x ∈ frontier U := by rw [hU.frontier_eq]; exact ⟨hx,hxU⟩
        have hfr := frontier_inter_eq_graph_of_continuousOn hU hN hQ
          (W := univ) hγ.continuousOn (mapsTo_univ _ _) hUN
        have hxfrN : x ∈ frontier U ∩ N := ⟨hxfr,hxN⟩
        rw [hfr] at hxfrN
        exact hxfrN.2.ge
    have hrotation : Q *ᵥ (x + τ • e) = Q *ᵥ x + τ • unitVector i := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
      rw [show Q *ᵥ e = unitVector i from mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ _]
    have hxnew : x+τ • e ∈ N := hKN hnew
    have hyheight : γ (coordsExcept i (Q *ᵥ (x+τ • e))) < (Q *ᵥ (x+τ • e)) i := by
      rw [hrotation]
      simp only [unitVector, coordsExcept_add_smul_single, Pi.add_apply, Pi.smul_apply,
        Pi.single_eq_same, smul_eq_mul, mul_one]
      linarith
    exact (show x+τ • e ∈ U ∩ N from hUN.symm ▸ ⟨hxnew,hyheight⟩).1
  · exact Or.inr hnew

/-- A finite smooth partition on the closure adapted to the graph charts,
with an inward-translation direction for every boundary piece. -/
theorem exists_lipschitzTracePartition {U : Set (Vec (n+1))}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    ∃ (J : ℕ) (L : ℝ≥0) (N : Fin J → Set (Vec (n+1))) (Q : Fin J → Mat (n+1))
      (i : Fin J → Fin (n+1)) (γ : (j : Fin J) → ({k : Fin (n+1) // k ≠ i j} → ℝ) → ℝ)
      (ζ : Option (Fin J) → Vec (n+1) → ℝ) (δ : ℝ),
      0 < δ ∧ (∀ j, IsOpen (N j)) ∧
      (∀ j, Q j ∈ Matrix.orthogonalGroup (Fin (n+1)) ℝ) ∧
      (∀ j, LipschitzWith L (γ j)) ∧
      (∀ j, U ∩ N j = {x ∈ N j | γ j (coordsExcept (i j) (Q j *ᵥ x)) < (Q j *ᵥ x) (i j)}) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ζ j)) ∧ (∀ j, HasCompactSupport (ζ j)) ∧
      tsupport (ζ none) ⊆ U ∧ (∀ j, tsupport (ζ (some j)) ⊆ N j) ∧
      (∀ j x, ζ j x ∈ Icc (0 : ℝ) 1) ∧
      ∀ x ∈ Metric.thickening δ (closure U), ∑ j, ζ j x = 1 := by
  obtain ⟨J,L,x,ρ,Q,i,γ,hρ,hQ,hγ,hch,hcover⟩ := exists_lipschitzChartBalls hU hUb
  let N := fun j => Metric.ball (x j) (ρ j)
  let V : Option (Fin J) → Set (Vec (n+1)) := fun j => j.elim U N
  have hVo (j : Option (Fin J)) : IsOpen (V j) := by
    cases j with
    | none => exact hU.1
    | some j => exact Metric.isOpen_ball
  have hVb (j : Option (Fin J)) : Bornology.IsBounded (V j) := by
    cases j with
    | none => exact hUb
    | some j => exact Metric.isBounded_ball
  have hcov : closure U ⊆ ⋃ j, V j := by
    intro y hy
    by_cases hyU : y ∈ U
    · exact mem_iUnion.2 ⟨none,hyU⟩
    · have hyfr : y ∈ frontier U := by rw [hU.1.frontier_eq]; exact ⟨hy,hyU⟩
      obtain ⟨j,hj⟩ := mem_iUnion.1 (hcover hyfr)
      exact mem_iUnion.2 ⟨some j, Metric.ball_subset_ball (by linarith [hρ j]) hj⟩
  obtain ⟨ζ,δ,hδ,hζ,hζV,hζ01,hζsum⟩ :=
    exists_smooth_partition_of_isCompact hUb.isCompact_closure V hVo hcov
  have hζc (j : Option (Fin J)) : HasCompactSupport (ζ j) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) ((hVb j).subset (hζV j))
  exact ⟨J,L,N,Q,i,γ,ζ,δ,hδ,fun _ => Metric.isOpen_ball,hQ,hγ,hch,hζ,hζc,
    hζV none,fun j => hζV (some j),hζ01,hζsum⟩

/-- Density of smooth functions on a bounded Lipschitz domain, by the
pinned local approximation theorem and the smooth partition of unity. -/
theorem densityProp_of_isLipschitzDomain {U : Set (Vec (n+1))}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {p : ℝ} (hp : 1 < p) :
    DensityProp U p := by
  intro u
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp.le⟩
  obtain ⟨J,L,N,Q,i,γ,ζ,δ,hδ,hNo,hQ,hγ,hUN,hζ,hζc,hζU,hζN,hζ01,hζsum⟩ :=
    exists_lipschitzTracePartition hU hUb
  let v : Option (Fin J) → PDE.W1pFunction U (ENNReal.ofReal p) := fun j =>
    u.mulContDiffHasCompactSupport (hζ j) (hζc j)
  have happrox (j : Option (Fin J)) : ApproxW1p U p (v j) := by
    have hu0 (x : Vec (n+1)) (_ : x ∈ U) (hx : x ∉ tsupport (ζ j)) : (v j).toFun x = 0 := by
      simp [v, image_eq_zero_of_notMem_tsupport hx]
    have hg0 (x : Vec (n+1)) (_ : x ∈ U) (hx : x ∉ tsupport (ζ j)) : (v j).grad x = 0 := by
      funext l
      have h0 : fderiv ℝ (ζ j) x (PDE.basisVec l) = 0 := fderiv_eq_zero_of_notMem_tsupport hx l
      simp [v, image_eq_zero_of_notMem_tsupport hx, h0]
    cases j with
    | none =>
      intro ε hε
      refine exists_smooth_approx_of_vanishing hU.1 hUb hp.le (v none)
        (isClosed_tsupport _) hu0 hg0 0 one_pos (fun τ _ _ x hx => ?_) hε
      simp only [smul_zero, add_zero]
      by_cases hxU : x ∈ U
      · exact Or.inl hxU
      · exact Or.inr (fun h => hxU (hζU h))
    | some j =>
      obtain ⟨τ₀,hτ₀,hcov⟩ := lipschitzChart_translate_cover hU.1 (hNo j)
        (hζc (some j)) (hζN j) (hQ j) (hγ j).continuous (hUN j)
      exact fun ε hε => exists_smooth_approx_of_vanishing hU.1 hUb hp.le (v (some j))
        (isClosed_tsupport _) hu0 hg0 _ hτ₀ hcov hε
  have hsum := ApproxW1p.sum (Ω := U) hp.le (Finset.univ : Finset (Option (Fin J))) v
    (fun j _ => happrox j)
  let w := ∑ j, v j
  have huw (x : Vec (n+1)) (hx : x ∈ U) : w.toFun x = u.toFun x := by
    have h1 := hζsum x (Metric.self_subset_thickening hδ (closure U) (subset_closure hx))
    rw [show w.toFun x = ∑ j, ζ j x * u.toFun x by
      dsimp [w]; rw [w1pFunction_sum_toFun_apply]; simp [v], ← Finset.sum_mul, h1, one_mul]
  have hgw (x : Vec (n+1)) (hx : x ∈ U) : w.grad x = u.grad x := by
    have hx' := Metric.self_subset_thickening hδ (closure U) (subset_closure hx)
    have h1 := hζsum x hx'
    have hloc : (fun y => ∑ j, ζ j y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [Metric.isOpen_thickening.mem_nhds hx'] with y hy
      exact hζsum y hy
    have hD := hloc.fderiv_eq (𝕜 := ℝ)
    have hdiff : ∀ j ∈ (Finset.univ : Finset (Option (Fin J))), DifferentiableAt ℝ (ζ j) x :=
      fun j _ => (hζ j).differentiable (by simp) x
    rw [fderiv_fun_sum hdiff] at hD
    have hgrad : ∑ j, PDE.classicalGradient (ζ j) x = 0 := by
      funext l
      have h := congrArg (fun D => D (PDE.basisVec l)) hD
      simpa [PDE.classicalGradient] using h
    rw [show w.grad x = ∑ j, (ζ j x • u.grad x + u.toFun x • PDE.classicalGradient (ζ j) x) by
      dsimp [w]; rw [w1pFunction_sum_grad_apply]; simp [v],
      Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.smul_sum, h1,hgrad]
    simp
  have haw : w.toFun =ᵐ[volume.restrict U] u.toFun :=
    (ae_restrict_iff' hU.1.measurableSet).2 (Eventually.of_forall huw)
  have hgw' : w.grad =ᵐ[volume.restrict U] u.grad :=
    (ae_restrict_iff' hU.1.measurableSet).2 (Eventually.of_forall hgw)
  have hεpos (k : ℕ) : 0 < ((k : ℝ≥0∞))⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top k)
  choose φ hφ hlt using fun k : ℕ => hsum _ (hεpos k)
  refine ⟨φ, fun k => (hφ k).of_le (by exact_mod_cast le_top), ?_⟩
  have he (k : ℕ) : PDE.w1pPairNorm U p (φ k - w.toFun) (PDE.classicalGradient (φ k) - w.grad) =
      PDE.w1pPairNorm U p (φ k - u.toFun) (PDE.classicalGradient (φ k) - u.grad) :=
    w1pPairNorm_congr_ae (haw.mono fun x h => by simp [h]) (hgw'.mono fun x h => by simp [h])
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ENNReal.tendsto_inv_nat_nhds_zero (fun _ => bot_le) fun k => by
      have hlt' : PDE.w1pPairNorm U p (φ k - w.toFun)
          (PDE.classicalGradient (φ k) - w.grad) < (k : ℝ≥0∞)⁻¹ := hlt k
      rw [← he k]
      exact hlt'.le

end QSH
