import QuantitativeStochasticHomogenization.AppB.TraceLiftLocalBoundary
import QuantitativeStochasticHomogenization.AppB.SobolevSpaces

/-!
# The local trace right inverse

On each graph chart the original model extension is the Sobolev limit
of positively shifted lifts. Its trace is the localized datum, obtained
from closedness of the trace relation.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace QSH
open PDE.TraceLane
variable {n : ℕ}

def traceLocalLift (Q : Mat (n+1)) (i : Fin (n+1))
    (γ : ({j : Fin (n+1) // j ≠ i} → ℝ) → ℝ)
    (θ : Vec (n+1) → ℝ) (f : Vec (n+1) → ℝ) (x : Vec (n+1)) : ℝ :=
  θ x * f (chartFlatten Q i γ x)

def traceLocalLiftGrad (Q : Mat (n+1)) (i : Fin (n+1))
    (γ : ({j : Fin (n+1) // j ≠ i} → ℝ) → ℝ)
    (θ : Vec (n+1) → ℝ) (f : Vec (n+1) → ℝ) (G : Vec (n+1) → Vec (n+1))
    (x : Vec (n+1)) : Vec (n+1) :=
  θ x • traceChartTransportGrad Q i γ G x + f (chartFlatten Q i γ x) • gradient θ x

theorem traceLocalLift_sub (Q : Mat (n+1)) (i : Fin (n+1))
    (γ : ({j : Fin (n+1) // j ≠ i} → ℝ) → ℝ) (θ : Vec (n+1) → ℝ)
    (f h : Vec (n+1) → ℝ) :
    traceLocalLift Q i γ θ (f-h) = traceLocalLift Q i γ θ f-traceLocalLift Q i γ θ h := by
  funext x
  simp [traceLocalLift, mul_sub]

theorem traceLocalLiftGrad_sub (Q : Mat (n+1)) (i : Fin (n+1))
    (γ : ({j : Fin (n+1) // j ≠ i} → ℝ) → ℝ) (θ : Vec (n+1) → ℝ)
    (f h : Vec (n+1) → ℝ) (G H : Vec (n+1) → Vec (n+1)) :
    traceLocalLiftGrad Q i γ θ (f-h) (G-H) =
      traceLocalLiftGrad Q i γ θ f G-traceLocalLiftGrad Q i γ θ h H := by
  funext x
  simp only [traceLocalLiftGrad, traceChartTransportGrad_sub, Pi.sub_apply, smul_sub, sub_smul]
  abel

/-- The cutoff-chart lift is bounded on all Sobolev pairs on the half-space. -/
theorem exists_traceLocalLift_bound {U N : Set (Vec (n+1))} (hU : IsOpen U)
    (hN : IsOpen N) {Q : Mat (n+1)}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n+1)) ℝ)
    {i : Fin (n+1)} {γ : ({j : Fin (n+1) // j ≠ i} → ℝ) → ℝ}
    {L : ℝ≥0} (hγ : LipschitzWith L γ) (hUN : U ∩ N = chartRegion Q i γ ∩ N)
    {θ : Vec (n+1) → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hθK : HasCompactSupport θ) (hθN : tsupport θ ⊆ N)
    {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ {f : Vec (n+1) → ℝ} {G : Vec (n+1) → Vec (n+1)},
      IsW1p (traceFlatHalf i) (ENNReal.ofReal p) f G →
        IsW1p U (ENNReal.ofReal p) (traceLocalLift Q i γ θ f) (traceLocalLiftGrad Q i γ θ f G) ∧
        PDE.w1pPairNorm U p (traceLocalLift Q i γ θ f) (traceLocalLiftGrad Q i γ θ f G) ≤
          C * PDE.w1pPairNorm (traceFlatHalf i) p f G := by
  obtain ⟨D,hD⟩ := w1pPairNorm_cutoff_chart_le hU (isOpen_chartRegion hγ.continuous)
    hN hUN hθ hθK hθN hp
  let S := Real.sqrt (2*(1+(n+1 : ℕ)*(L : ℝ)^2))
  refine ⟨D*S.toNNReal, fun {f G} h => ?_⟩
  have hchart := h.comp_chartFlatten_all hQ hγ
  obtain ⟨hlocal,hbound⟩ := hD hchart
  refine ⟨hlocal,hbound.trans ?_⟩
  have ht := w1pPairNorm_comp_chartFlatten_le hQ hγ p h.1.aestronglyMeasurable h.2.1.aestronglyMeasurable
  have hS : (S.toNNReal : ℝ≥0∞) = ENNReal.ofReal S := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  rw [ENNReal.coe_mul, hS, mul_assoc]
  exact mul_le_mul' le_rfl ht

/-- A cutoff-chart model extension has the desired localized boundary trace
on a bounded Lipschitz domain. -/
theorem isTraceOf_traceLocalModel {U N : Set (Vec (n+1))}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) (hN : IsOpen N)
    {Q : Mat (n+1)} (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n+1)) ℝ)
    {i : Fin (n+1)} {γ : ({j : Fin (n+1) // j ≠ i} → ℝ) → ℝ}
    {L : ℝ≥0} (hγ : LipschitzWith L γ) (hUN : U ∩ N = chartRegion Q i γ ∩ N)
    {ζ θ : Vec (n+1) → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζN : tsupport ζ ⊆ N)
    (hζK : HasCompactSupport ζ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hθK : HasCompactSupport θ) (hθN : tsupport θ ⊆ N)
    (hθ1 : ∀ x ∈ tsupport ζ, θ x = 1)
    {p : ℝ} (hp : 1 < p) {g : Vec (n+1) → ℝ} (hgm : Measurable g)
    (hg : MemLp g (ENNReal.ofReal p) (PDE.boundarySurfaceMeasure U)) :
    let w := localizedTracePullback (levelGraph Q i γ 0)
      ((levelGraph Q i γ 0) ⁻¹' (frontier U ∩ N)) (ζ ∘ levelGraph Q i γ 0) g
    MemLp w (ENNReal.ofReal p) volume → flatGagliardo n ((n : ℝ)+p-1) p w ≠ ⊤ →
    ∃ h : IsW1p U (ENNReal.ofReal p) (traceLocalLift Q i γ θ (traceFlatModel i w))
      (traceLocalLiftGrad Q i γ θ (traceFlatModel i w) (gradient (traceFlatModel i w))),
      PDE.IsTraceOf U p h.toW1pFunction (fun x => ζ x*g x) := by
  let w := localizedTracePullback (levelGraph Q i γ 0)
      ((levelGraph Q i γ 0) ⁻¹' (frontier U ∩ N)) (ζ ∘ levelGraph Q i γ 0) g
  dsimp only
  intro hw hfin
  change MemLp w (ENNReal.ofReal p) volume at hw
  change flatGagliardo n ((n : ℝ)+p-1) p w ≠ ⊤ at hfin
  obtain ⟨C,hC⟩ := exists_traceLocalLift_bound hU.1 hN hQ hγ hUN hθ hθK hθN hp
  obtain ⟨_,hmodel⟩ := exists_traceFlatModel_energy_le n hp
  have hf := (hmodel i w hw hfin).1
  have hbase := (hC hf).1
  refine ⟨hbase,?_⟩
  let u := hbase.toW1pFunction
  have hShift (τ : ℝ) (hτ : 0 < τ) := (hC (isW1p_traceFlatShift i hp hw hfin hτ)).1
  let v : ℝ → PDE.W1pFunction U (ENNReal.ofReal p) :=
    fun τ => if hτ : 0 < τ then (hShift τ hτ).toW1pFunction else u
  let b : ℝ → Vec (n+1) → ℝ := fun τ => traceLocalLift Q i γ θ (traceFlatShift i w τ)
  have htrace : ∀ᶠ τ : ℝ in 𝓝[>] 0, PDE.IsTraceOf U p (v τ) (b τ) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτ0 : 0 < τ := hτ
    have hcChart : Continuous (chartFlatten Q i γ) :=
      (continuous_chartShear hγ.continuous.neg).comp (continuous_const.matrix_mulVec continuous_id)
    have hc : Continuous (b τ) := hθ.continuous.mul ((continuous_traceFlatShift i hp hw hτ0).comp hcChart)
    change PDE.IsTraceOf U p (v τ) (b τ)
    simp only [v, hτ0, ↓reduceDIte]
    exact isTraceOf_of_continuous_lipschitzDomain hU hUb hp _ hc
  have hvlim : Tendsto (fun τ => PDE.w1pPairNorm U p ((v τ).toFun-u.toFun) ((v τ).grad-u.grad))
      (𝓝[>] 0) (𝓝 0) := by
    have hs := traceFlatShift_tendsto_w1p i hp hw hfin
    have hlim := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) hs (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτ0 : 0 < τ := hτ
    have hdiff : IsW1p (traceFlatHalf i) (ENNReal.ofReal p) (traceFlatShift i w τ - traceFlatModel i w)
        (traceFlatShiftGrad i w τ - gradient (traceFlatModel i w)) := by
      refine ((isW1p_traceFlatShift i hp hw hfin hτ0).linearCombination hf 1 (-1)).congr_ae ?_ ?_ <;>
        exact Eventually.of_forall fun x => by simp only [Pi.sub_apply, one_mul, neg_one_mul, one_smul, neg_one_smul, sub_eq_add_neg]
    simpa only [v, hτ0, ↓reduceDIte, u, IsW1p.toW1pFunction_toFun, IsW1p.toW1pFunction_grad,
      traceLocalLift_sub, traceLocalLiftGrad_sub] using (hC hdiff).2
  have hblim := traceChartShift_tendsto_boundary hU hN hQ hγ hUN hζ.continuous hζN hθ.continuous hθK
    hθN hθ1 hp hgm hw
  obtain ⟨M,hM,hMζ⟩ := exists_abs_le_of_hasCompactSupport hζ.continuous hζK
  have hmem : MemLp (fun x => ζ x*g x) (ENNReal.ofReal p) (PDE.boundarySurfaceMeasure U) := by
    refine hg.of_le_mul (c := M) (hζ.continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hMζ x) (abs_nonneg _)
  exact isTraceOf_of_tendsto_lipschitzDomain hU hUb hp hmem v b htrace hvlim hblim

end QSH
