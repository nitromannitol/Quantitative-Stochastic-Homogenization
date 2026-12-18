import QuantitativeStochasticHomogenization.AppB.SteinLipschitzScale
import QuantitativeStochasticHomogenization.AppB.SteinLipschitzParametric

/-!
# Derivative bounds of dilated kernels

The joint kernel is homogeneous in the pair (scale, spatial difference).
All derivatives therefore have the same compact normalized support and
gain one inverse length factor per derivative, including scale derivatives.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Convolution ContDiff

noncomputable section
namespace QSH.SteinLipschitz

variable {d : ℕ}

theorem jointKernel_zero {ρ : Vec d → ℝ} {R : ℝ}
    (hρR : tsupport ρ ⊆ Metric.closedBall 0 R)
    {q : ℝ × Vec d} (ht : 0 < q.1) (hq : q.1 * R < ‖q.2‖) :
    jointKernel ρ q = 0 := by
  have h0 : ρ (q.1⁻¹ • q.2) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    have hh := hρR hs
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ht)] at hh
    exact (not_le_of_gt hq) ((inv_mul_le_iff₀ ht).mp hh)
  simp [jointKernel, PDE.scaledConvexApproxKernel, h0]

theorem jointKernel_deriv_zero {ρ : Vec d → ℝ} {R : ℝ}
    (hρR : tsupport ρ ⊆ Metric.closedBall 0 R) (j : ℕ)
    {q : ℝ × Vec d} (ht : 0 < q.1) (hq : q.1 * R < ‖q.2‖) :
    iteratedFDeriv ℝ j (jointKernel ρ) q = 0 := by
  let S : Set (ℝ × Vec d) := {q | 0 < q.1 ∧ q.1 * R < ‖q.2‖}
  have hS : IsOpen S := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt (continuous_fst.mul continuous_const) continuous_snd.norm)
  have he : jointKernel ρ =ᶠ[𝓝 q] fun _ => 0 :=
    Filter.eventuallyEq_of_mem (hS.mem_nhds ⟨ht, hq⟩) fun x hx => jointKernel_zero hρR hx.1 hx.2
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
  simp

private theorem jointKernel_scale {ρ : Vec d → ℝ} {a : ℝ} (ha : 0 < a)
    {q : ℝ × Vec d} (hq : q ∈ positiveScales d) :
    jointKernel ρ q = (a ^ d)⁻¹ * jointKernel ρ (a⁻¹ • q) := by
  have ht : 0 < q.1 := hq.1
  change (q.1 ^ d)⁻¹ * ρ (q.1⁻¹ • q.2) =
    (a ^ d)⁻¹ * (((a⁻¹ * q.1) ^ d)⁻¹ *
      ρ ((a⁻¹ * q.1)⁻¹ • (a⁻¹ • q.2)))
  have he : (a⁻¹ * q.1)⁻¹ • (a⁻¹ • q.2) = q.1⁻¹ • q.2 := by
    rw [smul_smul]
    congr 1
    field_simp [ha.ne', ht.ne']
  rw [he, mul_pow]
  field_simp [ha.ne', ht.ne']
  have ha' : a ^ d * (1 / a ^ d) = 1 := by
    rw [one_div, mul_inv_cancel₀ (pow_ne_zero d ha.ne')]
  rw [one_div_pow, mul_assoc, ha', mul_one]

/-- The derivative at positive scale t reduces to the derivative at scale
one, with a factor t^{-d-j}. This includes all mixed derivatives. -/
theorem norm_jointKernel_deriv_le {ρ : Vec d → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    {R : ℝ} (_hR : 0 < R) (hρR : tsupport ρ ⊆ Metric.closedBall 0 R) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ × Vec d, 0 < q.1 →
      ‖iteratedFDeriv ℝ j (jointKernel ρ) q‖ ≤ C * (q.1⁻¹) ^ (d+j) := by
  let Ω := positiveScales d
  have ho : IsOpen Ω := positiveScales_open d
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (jointKernel ρ) Ω := jointKernel_smooth hρ
  let K : Set (ℝ × Vec d) := ({1} : Set ℝ) ×ˢ Metric.closedBall 0 R
  have hK : IsCompact K := isCompact_singleton.prod (isCompact_closedBall _ _)
  have hKΩ : K ⊆ Ω := by
    intro x hx
    have hx1 : x.1 = 1 := mem_singleton_iff.mp hx.1
    refine ⟨?_, mem_univ _⟩
    change 0 < x.1
    rw [hx1]
    exact zero_lt_one
  have hc : ContinuousOn (iteratedFDeriv ℝ j (jointKernel ρ)) Ω :=
    ContinuousOn.continuousOn_iteratedFDeriv hs ho (k := j) (by exact_mod_cast le_top)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hKΩ)
  refine ⟨max C 0, le_max_right _ _, fun q ht => ?_⟩
  by_cases hq : q.1 * R < ‖q.2‖
  · rw [jointKernel_deriv_zero hρR j ht hq, norm_zero]
    positivity
  let a := q.1
  have ha : 0 < a := ht
  let e : (ℝ × Vec d) →L[ℝ] (ℝ × Vec d) :=
    a⁻¹ • ContinuousLinearMap.id ℝ (ℝ × Vec d)
  have hpre : e ⁻¹' Ω = Ω := by
    ext x
    change (0 < a⁻¹ * x.1 ∧ e x ∈ univ) ↔ (0 < x.1 ∧ x ∈ univ)
    simp only [mem_univ, and_true, mul_pos_iff_of_pos_left (inv_pos.mpr ha)]
  have hqΩ : q ∈ Ω := ⟨ht, mem_univ _⟩
  have heqΩ : e q ∈ Ω := by
    change q ∈ e ⁻¹' Ω
    rwa [hpre]
  have heqK : e q ∈ K := by
    change (a⁻¹ * q.1 ∈ ({1} : Set ℝ)) ∧ a⁻¹ • q.2 ∈ Metric.closedBall 0 R
    refine ⟨?_, ?_⟩
    · change a⁻¹ * a = 1
      exact inv_mul_cancel₀ ha.ne'
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ha)]
      exact (inv_mul_le_iff₀ ha).mpr (le_of_not_gt hq)
  have he : EqOn (jointKernel ρ) (fun x => (a ^ d)⁻¹ • jointKernel ρ (e x)) Ω :=
    fun x hx => jointKernel_scale ha hx
  have hs' := hs.comp_continuousLinearMap e
  have hd := e.iteratedFDerivWithin_comp_right hs ho.uniqueDiffOn
    (by rw [hpre]; exact ho.uniqueDiffOn) heqΩ (i := j) (by exact_mod_cast le_top)
  rw [hpre, iteratedFDerivWithin_of_isOpen _ ho hqΩ,
    iteratedFDerivWithin_of_isOpen _ ho heqΩ] at hd
  rw [hpre] at hs'
  have heq : jointKernel ρ =ᶠ[𝓝 q] fun x => (a ^ d)⁻¹ • (jointKernel ρ ∘ e) x :=
    Filter.eventuallyEq_of_mem (ho.mem_nhds hqΩ) he
  have hnorme : ‖e‖ ≤ a⁻¹ := by
    unfold e
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr ha.le) ContinuousLinearMap.norm_id_le
  rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds,
    iteratedFDeriv_const_smul_apply' ((hs'.contDiffAt (ho.mem_nhds hqΩ)).of_le
      (by exact_mod_cast le_top)), hd, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  calc _ ≤ (a ^ d)⁻¹ * (‖iteratedFDeriv ℝ j (jointKernel ρ) (e q)‖ *
        ∏ _i : Fin j, ‖e‖) :=
      mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
        (by positivity)
    _ ≤ (a ^ d)⁻¹ * (max C 0 * (a⁻¹) ^ j) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul ((hC _ heqK).trans (le_max_left _ _)) ?_
        (by positivity) (le_max_right _ _)) (by positivity)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg _) hnorme _
    _ = _ := by rw [pow_add, ← inv_pow]; ring

end QSH.SteinLipschitz
