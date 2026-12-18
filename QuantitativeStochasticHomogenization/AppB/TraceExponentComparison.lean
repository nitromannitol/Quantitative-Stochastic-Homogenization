import QuantitativeStochasticHomogenization.AppB.TraceClosedLipschitz

/-!
# Consistency of traces at different integrability exponents

On a bounded Lipschitz domain the same smooth approximating sequence
defines the trace at every smaller positive exponent.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace QSH
open PDE.TraceLane

private theorem traceExponentFactor_ne_top {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {q p : ℝ}
    (hq : 0 < q) (hqp : q ≤ p) :
    μ univ ^ (1/q-1/p) ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg
    (sub_nonneg.2 (one_div_le_one_div_of_le hq hqp)) (measure_ne_top μ univ)

private theorem trace_eLpNorm_le_of_exponent {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {q p : ℝ} (hq : 0 < q) (hqp : q ≤ p)
    (f : X → ℝ) :
    eLpNorm f (ENNReal.ofReal q) μ ≤
      eLpNorm f (ENNReal.ofReal p) μ * μ univ ^ (1/q-1/p) := by
  have hp : 0 < p := hq.trans_le hqp
  simpa only [ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal hp.le] using
    (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := μ) (f := f)
      (ENNReal.ofReal_le_ofReal hqp) (ENNReal.ofReal_pos.2 hq))

/-- An interior Sobolev value/gradient error tending to zero at exponent
`p` also tends to zero at any positive smaller exponent. -/
theorem tendsto_w1pPairNorm_of_exponent_le {d : ℕ} {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) {q p : ℝ} (hq : 0 < q) (hqp : q ≤ p)
    {ι : Type*} {F : Filter ι} {v : ι → Vec d → ℝ} {G : ι → Vec d → Vec d}
    (h : Tendsto (fun k => PDE.w1pPairNorm U p (v k) (G k)) F (𝓝 0)) :
    Tendsto (fun k => PDE.w1pPairNorm U q (v k) (G k)) F (𝓝 0) := by
  let μ := volume.restrict U
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  let C := μ univ ^ (1/q-1/p)
  have hC : C ≠ ⊤ := traceExponentFactor_ne_top μ hq hqp
  have hlim := ENNReal.Tendsto.mul_const (b := C) h (Or.inr hC)
  rw [zero_mul] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) ?_
  intro k
  change PDE.w1pPairNorm U q (v k) (G k) ≤ PDE.w1pPairNorm U p (v k) (G k) * C
  unfold PDE.w1pPairNorm
  rw [add_mul]
  exact add_le_add (trace_eLpNorm_le_of_exponent μ hq hqp (v k))
    (trace_eLpNorm_le_of_exponent μ hq hqp (fun x => PDE.vecEuclideanNorm (G k x)))

/-- Native Sobolev functions whose interior representatives agree have
consistent traces as the integrability exponent decreases. -/
theorem isTraceOf_of_exponent_le {n : ℕ} {U : Set (Vec (n+1))}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U)
    {q p : ℝ} (hq : 0 < q) (hqp : q ≤ p)
    {u : PDE.W1pFunction U (ENNReal.ofReal p)}
    {v : PDE.W1pFunction U (ENNReal.ofReal q)} {g : Vec (n+1) → ℝ}
    (hg : PDE.IsTraceOf U p u g)
    (he : u.toFun =ᵐ[volume.restrict U] v.toFun)
    (hG : u.grad =ᵐ[volume.restrict U] v.grad) :
    PDE.IsTraceOf U q v g := by
  have : IsFiniteMeasure (PDE.boundarySurfaceMeasure U) :=
    finite_boundarySurfaceMeasure_of_lipschitzDomain hU hUb
  obtain ⟨hm,φ,hφ,hu,hlim⟩ := hg
  refine ⟨hm.mono_exponent (ENNReal.ofReal_le_ofReal hqp),φ,hφ,?_,?_⟩
  · have h := tendsto_w1pPairNorm_of_exponent_le hUb hq hqp hu
    have hEq (k : ℕ) : PDE.w1pPairNorm U q (φ k-u.toFun) (PDE.classicalGradient (φ k)-u.grad) =
        PDE.w1pPairNorm U q (φ k-v.toFun) (PDE.classicalGradient (φ k)-v.grad) :=
      w1pPairNorm_congr_ae (he.mono fun x hx => by simp [hx])
        (hG.mono fun x hx => by simp [hx])
    simpa only [hEq] using h
  · let μ := PDE.boundarySurfaceMeasure U
    let C := μ univ ^ (1/q-1/p)
    have hC : C ≠ ⊤ := traceExponentFactor_ne_top μ hq hqp
    have h := ENNReal.Tendsto.mul_const (b := C) hlim (Or.inr hC)
    rw [zero_mul] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => bot_le) (fun k => trace_eLpNorm_le_of_exponent μ hq hqp (φ k-g))

end QSH
