import QuantitativeStochasticHomogenization.AppB.SteinLipschitzLinear
import PDEFoundation.Sobolev.Trace.Density.Approx

/-!
# Density on the special Lipschitz domain

Translate the zero-extended datum a distance τ in the inward direction
and mollify at scale at most τ/(2(L+1)). Each convolution ball at the
translated evaluation point lies strictly inside the domain. The pinned
local commutation lemma therefore identifies every derivative with
mollification of the corresponding weak derivative. Translation and
mollification converge in Lᵖ independently.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Convolution ContDiff
noncomputable section
namespace QSH.SteinLipschitz

variable {d : ℕ}

/-- The closed sampling ball after an inward translation stays inside. -/
theorem inward_ball_subset (H : Depth d) {x : Vec d} (hx : x ∈ H.interior)
    {τ a : ℝ} (hτ : 0 < τ) (ha : a ≤ τ/(2*((H.L:ℝ)+1))) :
    Metric.closedBall (x+τ • H.n) a ⊆ H.interior := by
  intro z hz
  have h := H.lip.dist_le_mul z (x+τ • H.n)
  rw [Real.dist_eq,H.along] at h
  have hL : 0 ≤ (H.L:ℝ) := NNReal.zero_le_coe
  have hbound := mul_le_mul_of_nonneg_left ((show dist z (x+τ • H.n) ≤ a from hz).trans ha) hL
  have hhalf : (H.L:ℝ)*(τ/(2*((H.L:ℝ)+1))) ≤ τ/2 := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have h1 := (abs_le.mp (h.trans (hbound.trans hhalf))).2
  change H.h x < 0 at hx
  change H.h z < 0
  linarith

/-- Every weak derivative through order k commutes with the shifted mollifier
on the interior, at any positive inward shift and admissible positive scale. -/
theorem shiftedMollifier_derivative (H : Depth d) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {k : ℕ} {u : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ} (hu : IsWkp H.interior p k u g)
    {τ a : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hsmall : a ≤ τ/(2*((H.L:ℝ)+1))) :
    ∀ l : List (Fin d), l.length ≤ k →
      EqOn (listDerivative l (fun x => PDE.wholeSpaceMollify a (H.interior.indicator (g [])) (x+τ • H.n)))
        (fun x => PDE.wholeSpaceMollify a (H.interior.indicator (g l)) (x+τ • H.n)) H.interior := by
  let F := fun l => H.interior.indicator (g l)
  have hF (l : List (Fin d)) (hl : l.length ≤ k) : MemLp (F l) p volume :=
    (memLp_indicator_iff_restrict H.interior_open.measurableSet).2 (hu.memLp l hl)
  have hw (l : List (Fin d)) (hl : l.length < k) (i : Fin d) :
      PDE.HasWeakPartialDerivOn H.interior i (F l) (F (i::l)) := by
    have h1 := hu.weak l i hl
    have hcon (l : List (Fin d)) : g l =ᵐ[volume.restrict H.interior] F l :=
      (ae_restrict_mem H.interior_open.measurableSet).mono fun x hx => (indicator_of_mem hx _).symm
    have h2 := h1.congr_ae (hcon l) (hcon (i::l))
    exact fun ψ hs hc hsub => h2.2.2 ψ ⟨hs,hc,hsub⟩
  have hρ := PDE.isConvexApproxKernel_unitConvexApproxKernel (d := d)
  intro l
  induction l with
  | nil => exact fun _ _ _ => rfl
  | cons i l ih =>
    intro hl x hx
    have hlt : l.length < k := by simp only [List.length_cons] at hl; omega
    have he := Filter.eventuallyEq_of_mem (H.interior_open.mem_nhds hx) (ih hlt.le)
    rw [listDerivative_cons,coordinateDerivative,he.fderiv_eq,fderiv_comp_add_right]
    exact PDE.TraceLane.euclideanCoordDeriv_convolution_eq_of_hasWeakPartialDerivOn_local
      (PDE.hasCompactSupport_scaledConvexApproxKernel hρ.compactSupport ha)
      (PDE.contDiff_scaledConvexApproxKernel hρ _) ((hF l hlt.le).locallyIntegrable hp)
      (fun z hz => PDE.scaledUnitKernel_eq_zero_of_lt_norm ha hz)
      (inward_ball_subset H hx hτ hsmall) (hw l hlt i)

/-- Approximation by smooth compactly supported functions in every derivative
norm, for data supported on a compact set of the special Lipschitz domain. -/
theorem exists_smoothApprox_special (H : Depth d) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpTop : p ≠ ⊤)
    {k : ℕ} {u : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ} (hu : IsWkp H.interior p k u g)
    {K : Set (Vec d)} (hK : IsCompact K) (huK : ∀ x ∉ K, u x = 0) :
    ∃ φ : ℕ → Vec d → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
      (∀ n, HasCompactSupport (φ n)) ∧
      ∀ l : List (Fin d), l.length ≤ k →
        Tendsto (fun n => eLpNorm (fun x => listDerivative l (φ n) x-g l x) p
          (volume.restrict H.interior)) atTop (𝓝 0) := by
  let τ := PDE.unitConvexApproxScale
  let a := fun n => τ n / (2*((H.L:ℝ)+1))
  let v : ℕ → Vec d := fun n => τ n • H.n
  have hτ := PDE.unitConvexApproxScale_pos
  have ha (n : ℕ) : 0 < a n := div_pos (hτ n) (by positivity)
  have ha1 (n : ℕ) : a n ≤ 1 := (div_le_self (hτ n).le (by nlinarith [show 0 ≤ (H.L:ℝ) from NNReal.zero_le_coe])).trans
    (PDE.unitConvexApproxScale_le_one n)
  have ha0 : Tendsto a atTop (𝓝 0) := by
    simpa [a,div_eq_mul_inv] using PDE.tendsto_unitConvexApproxScale_zero.mul_const (2*((H.L:ℝ)+1))⁻¹
  have hv0 : Tendsto v atTop (𝓝 0) := by
    simpa [v] using PDE.tendsto_unitConvexApproxScale_zero.smul
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => H.n) atTop (𝓝 H.n))
  let F := fun l => H.interior.indicator (g l)
  have hF (l : List (Fin d)) (hl : l.length ≤ k) : MemLp (F l) p volume :=
    (memLp_indicator_iff_restrict H.interior_open.measurableSet).2 (hu.memLp l hl)
  let φ := fun n x => PDE.wholeSpaceMollify (a n) (F []) (x+v n)
  have hρ := PDE.isConvexApproxKernel_unitConvexApproxKernel (d := d)
  have hM (n : ℕ) (l : List (Fin d)) (hl : l.length ≤ k) :=
    PDE.contDiff_memLp_convolution_scaledConvexApproxKernel hρ (ha n) hp hpTop (hF l hl)
  have hφ (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (φ n) := (hM n [] (by simp)).1.comp (contDiff_id.add contDiff_const)
  have hφc (n : ℕ) : HasCompactSupport (φ n) := by
    have hFc : HasCompactSupport (F []) := IsCompact.of_isClosed_subset hK (isClosed_tsupport (F []))
      (closure_minimal (fun x hx => by by_contra hn; exact hx (by simp [F,hu.nil,huK x hn])) hK.isClosed)
    have hMc : HasCompactSupport (PDE.wholeSpaceMollify (a n) (F [])) :=
      HasCompactSupport.convolution (ContinuousLinearMap.lsmul ℝ ℝ)
        (PDE.hasCompactSupport_scaledConvexApproxKernel hρ.compactSupport (ha n)) hFc
    exact hMc.comp_homeomorph (Homeomorph.addRight (v n))
  have hder (n : ℕ) : ∀ l : List (Fin d), l.length ≤ k → EqOn (listDerivative l (φ n))
      (fun x => PDE.wholeSpaceMollify (a n) (F l) (x+v n)) H.interior :=
    shiftedMollifier_derivative H hp hu (hτ n) (ha n) le_rfl
  refine ⟨φ,hφ,hφc,fun l hl => ?_⟩
  let A := fun n => PDE.wholeSpaceMollify (a n) (F l)-F l
  let B := fun n x => F l (x+v n)-F l x
  have hA := PDE.tendsto_eLpNorm_wholeSpaceMollify_sub hp hpTop (hF l hl) ha ha1 ha0
  have hB := (PDE.TraceLane.tendsto_eLpNorm_comp_add_sub hp hpTop (hF l hl)).comp hv0
  have hAB : Tendsto (fun n => eLpNorm (A n) p volume + eLpNorm (B n) p volume) atTop (𝓝 0) := by
    simpa [A,B] using hA.add hB
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hAB
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun n => ?_)
  refine PDE.TraceLane.eLpNorm_restrict_le_of_decomp H.interior_open.measurableSet hp (v n)
    (A := A n) (B := B n) (fun x hx => ?_)
    ((hM n l hl).1.continuous.aestronglyMeasurable.sub (hF l hl).aestronglyMeasurable)
  rw [hder n l hl hx]
  simp [A,B,F,hx]

end QSH.SteinLipschitz
