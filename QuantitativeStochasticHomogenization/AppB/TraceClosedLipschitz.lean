import QuantitativeStochasticHomogenization.AppB.TraceCompletionLipschitz
import PDEFoundation.Sobolev.Trace.Assembly.Characterization

/-!
# Closedness of the trace relation

The existing trace estimate controls the difference of any two traces.
This allows passage to the limit from continuous representatives of the
shifted graph-chart extensions.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace QSH
open PDE.TraceLane
variable {n : ℕ}

/-- The trace relation is unchanged by an almost-everywhere change of the
boundary representative. -/
theorem isTraceOf_congr_boundary {U : Set (Vec (n+1))} {p : ℝ}
    {u : PDE.W1pFunction U (ENNReal.ofReal p)} {g h : Vec (n+1) → ℝ}
    (hg : PDE.IsTraceOf U p u g) (he : g =ᵐ[PDE.boundarySurfaceMeasure U] h) :
    PDE.IsTraceOf U p u h := by
  obtain ⟨hm,φ,hφ,hu,hlim⟩ := hg
  refine ⟨hm.ae_eq he,φ,hφ,hu,?_⟩
  have hEq (k : ℕ) : eLpNorm (φ k-g) (ENNReal.ofReal p) (PDE.boundarySurfaceMeasure U) =
      eLpNorm (φ k-h) (ENNReal.ofReal p) (PDE.boundarySurfaceMeasure U) :=
    eLpNorm_congr_ae (he.mono fun x hx => by simp [hx])
  simpa only [hEq] using hlim

/-- Changing the interior representatives on a volume-null set preserves
the trace relation. -/
theorem isTraceOf_congr_interior {U : Set (Vec (n+1))} {p : ℝ}
    {u v : PDE.W1pFunction U (ENNReal.ofReal p)} {g : Vec (n+1) → ℝ}
    (hg : PDE.IsTraceOf U p u g)
    (he : u.toFun =ᵐ[volume.restrict U] v.toFun)
    (hG : u.grad =ᵐ[volume.restrict U] v.grad) :
    PDE.IsTraceOf U p v g := by
  obtain ⟨hm,φ,hφ,hu,hlim⟩ := hg
  refine ⟨hm,φ,hφ,?_,hlim⟩
  have hEq (k : ℕ) : PDE.w1pPairNorm U p (φ k-u.toFun) (PDE.classicalGradient (φ k)-u.grad) =
      PDE.w1pPairNorm U p (φ k-v.toFun) (PDE.classicalGradient (φ k)-v.grad) :=
    w1pPairNorm_congr_ae (he.mono fun x hx => by simp [hx]) (hG.mono fun x hx => by simp [hx])
  simpa only [hEq] using hu

/-- The trace relation is closed under simultaneous convergence in the
Sobolev norm and the boundary Lp norm. -/
theorem isTraceOf_of_tendsto_lipschitzDomain {U : Set (Vec (n+1))}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {p : ℝ} (hp : 1 < p)
    {ι : Type*} {F : Filter ι} [NeBot F]
    {u : PDE.W1pFunction U (ENNReal.ofReal p)} {g : Vec (n+1) → ℝ}
    (_hg : MemLp g (ENNReal.ofReal p) (PDE.boundarySurfaceMeasure U))
    (v : ι → PDE.W1pFunction U (ENNReal.ofReal p)) (b : ι → Vec (n+1) → ℝ)
    (hT : ∀ᶠ k in F, PDE.IsTraceOf U p (v k) (b k))
    (hv : Tendsto (fun k => PDE.w1pPairNorm U p ((v k).toFun-u.toFun) ((v k).grad-u.grad)) F (𝓝 0))
    (hb : Tendsto (fun k => eLpNorm (b k-g) (ENNReal.ofReal p) (PDE.boundarySurfaceMeasure U)) F (𝓝 0)) :
    PDE.IsTraceOf U p u g := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp.le⟩
  obtain ⟨C,hC⟩ := trace_inequality_of_isLipschitzDomain hU hUb hp
  obtain ⟨h,hh⟩ := (hC u).1
  have hlim : Tendsto (fun k => eLpNorm (b k-g) (ENNReal.ofReal p) (PDE.boundarySurfaceMeasure U) +
      (C : ℝ≥0∞) * PDE.w1pPairNorm U p ((v k).toFun-u.toFun) ((v k).grad-u.grad)) F (𝓝 0) := by
    simpa using hb.add (ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) hv (Or.inr ENNReal.coe_ne_top))
  have hbound : ∀ᶠ k in F, eLpNorm (g-h) (ENNReal.ofReal p) (PDE.boundarySurfaceMeasure U) ≤
      eLpNorm (b k-g) (ENNReal.ofReal p) (PDE.boundarySurfaceMeasure U) +
      (C : ℝ≥0∞) * PDE.w1pPairNorm U p ((v k).toFun-u.toFun) ((v k).grad-u.grad) := by
    filter_upwards [hT] with k hk
    have hx := IsTraceOf.add hU.1 hp hk (IsTraceOf.smul hU.1 hh (-1))
    have hbd := (hC (v k + (-1 : ℝ) • u)).2.2 _ hx
    have hbd' : eLpNorm (b k-h) (ENNReal.ofReal p) (PDE.boundarySurfaceMeasure U) ≤
        (C : ℝ≥0∞) * PDE.w1pPairNorm U p ((v k).toFun-u.toFun) ((v k).grad-u.grad) := by
      have hnorm : PDE.w1pNorm U p (v k + (-1 : ℝ) • u) =
          PDE.w1pPairNorm U p ((v k).toFun-u.toFun) ((v k).grad-u.grad) := by
        unfold PDE.w1pNorm
        congr 1 <;> simp [sub_eq_add_neg]
        all_goals funext x; rfl
      rw [hnorm] at hbd
      have he : eLpNorm (b k + (-1 : ℝ) • h) (ENNReal.ofReal p)
          (PDE.boundarySurfaceMeasure U) ≤ PDE.besovNorm U (1-1/p) p (b k + (-1 : ℝ) • h) :=
        le_self_add
      simpa [sub_eq_add_neg] using he.trans hbd
    calc
      _ = eLpNorm (-(b k-g)+(b k-h)) (ENNReal.ofReal p) (PDE.boundarySurfaceMeasure U) := by
        congr 1
        abel
      _ ≤ _ := by
        refine (eLpNorm_add_le (ENNReal.one_le_ofReal.2 hp.le)).trans ?_
        rw [eLpNorm_neg]
        exact add_le_add le_rfl hbd'
  have hz : eLpNorm (g-h) (ENNReal.ofReal p) (PDE.boundarySurfaceMeasure U) = 0 :=
    le_antisymm (ge_of_tendsto hlim hbound) bot_le
  have ha := (eLpNorm_eq_zero_iff (ENNReal.ofReal_ne_zero_iff.2 (by linarith : 0 < p))).1 hz
  refine isTraceOf_congr_boundary hh ?_
  filter_upwards [ha] with x hx
  exact ((sub_eq_zero.1 hx).symm)

end QSH
