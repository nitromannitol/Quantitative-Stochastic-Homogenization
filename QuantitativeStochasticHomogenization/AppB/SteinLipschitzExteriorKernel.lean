import QuantitativeStochasticHomogenization.AppB.SteinLipschitzSampling
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Interior-supported exterior extension kernel

The kernel is a finite extrapolation sum multiplied by the scale weight.
All spatial derivatives satisfy the expected homogeneity bound and have
the same strict interior support as the original kernel.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ContDiff
noncomputable section
namespace QSH.SteinLipschitz

variable {d : ℕ}

/-- The contribution at one scale and one extrapolation node, in the
convolution convention y−z for the kernel argument. -/
def exteriorKernelTerm (H : Depth d) (s t : ℝ) (y z : Vec d) : ℝ :=
  scaleWeight H (sampleA H) (sampleB H) (t,y) * jointKernel (samplingKernel H) (s*t,y-z)

def exteriorKernel (H : Depth d) (k : ℕ) (t : ℝ) (y z : Vec d) : ℝ :=
  ∑ i : Fin k, weight (sampleEpsilon H) i *
    exteriorKernelTerm H (node (sampleEpsilon H) i) t y z

private theorem spatialSection_deriv {F : ℝ × Vec d → ℝ} {t : ℝ} (ht : 0 < t) (y z : Vec d)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (positiveScales d)) (j : ℕ) :
    iteratedFDeriv ℝ j (fun x : Vec d => F (t,x-z)) y =
      (iteratedFDeriv ℝ j F (t,y-z)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℝ (Vec d)) := by
  let e := ContinuousLinearMap.inr ℝ ℝ (Vec d)
  let G := fun p : ℝ × Vec d => F (p + (t,-z))
  let S := (fun p : ℝ × Vec d => p + (t,-z)) ⁻¹' positiveScales d
  have ho : IsOpen S := (positiveScales_open d).preimage (continuous_id.add continuous_const)
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) G S :=
    hF.comp (contDiff_id.add contDiff_const).contDiffOn (fun _ h => h)
  have heS : e ⁻¹' S = univ := by
    ext x
    simp [S,e,positiveScales,ht]
  have hy : e y ∈ S := by change y ∈ e ⁻¹' S; rw [heS]; trivial
  have h := e.iteratedFDerivWithin_comp_right hG ho.uniqueDiffOn
    (by rw [heS]; exact uniqueDiffOn_univ) hy (i := j) (by exact_mod_cast le_top)
  rw [heS, iteratedFDerivWithin_univ, iteratedFDerivWithin_of_isOpen j ho hy] at h
  have hfun : G ∘ e = fun x : Vec d => F (t,x-z) := by
    funext x
    simp [G, e, sub_eq_add_neg]
  have hpoint : e y + (t,-z) = (t,y-z) := by simp [e, sub_eq_add_neg]
  rw [hfun] at h
  rw [h]
  change (iteratedFDeriv ℝ j (fun p => F (p + (t,-z))) (e y)).compContinuousLinearMap _ = _
  rw [iteratedFDeriv_comp_add_right, hpoint]

theorem spatialSection_deriv_bound {F : ℝ × Vec d → ℝ} {t : ℝ} (ht : 0 < t)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (positiveScales d)) (j : ℕ) (y z : Vec d) :
    ‖iteratedFDeriv ℝ j (fun x : Vec d => F (t,x-z)) y‖ ≤ ‖iteratedFDeriv ℝ j F (t,y-z)‖ := by
  rw [spatialSection_deriv ht y z hF]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h : ‖ContinuousLinearMap.inr ℝ ℝ (Vec d)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp [Prod.norm_def])
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h)

private theorem weight_spatial_smooth (H : Depth d) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => scaleWeight H (sampleA H) (sampleB H) (t,y)) := by
  rw [← contDiffOn_univ]
  exact (scaleWeight_smooth H _ _).comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ _ => ⟨ht,mem_univ _⟩)

theorem kernel_spatial_smooth (H : Depth d) {t : ℝ} (ht : 0 < t) (z : Vec d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => jointKernel (samplingKernel H) (t,y-z)) := by
  rw [← contDiffOn_univ]
  exact (jointKernel_smooth (samplingKernel_smooth H)).comp
    (contDiff_const.prodMk (contDiff_id.sub contDiff_const)).contDiffOn
    (fun _ _ => ⟨ht,mem_univ _⟩)

theorem exteriorKernelTerm_smooth (H : Depth d) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (z : Vec d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => exteriorKernelTerm H s t y z) :=
  (weight_spatial_smooth H ht).mul (kernel_spatial_smooth H (mul_pos hs ht) z)

theorem exteriorKernel_smooth (H : Depth d) (k : ℕ) {t : ℝ} (ht : 0 < t) (z : Vec d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => exteriorKernel H k t y z) :=
  ContDiff.sum fun i _ => contDiff_const.mul <| exteriorKernelTerm_smooth H
    (zero_lt_one.trans_le (node_bounds (sampleEpsilon_pos H).le i).1) ht z

/-- The uniform kernel derivative bound before integration over scale. -/
theorem exteriorKernelTerm_deriv_bound (H : Depth d) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 1 ≤ s → ∀ t : ℝ, 0 < t → ∀ y z : Vec d,
      ‖iteratedFDeriv ℝ j (fun x => exteriorKernelTerm H s t x z) y‖ ≤
        C * t⁻¹ ^ (d+j+1) := by
  have hR : 0 < 2 * sampleA H + 1 := by have := sampleA_pos H; positivity
  choose Cw hCw hw using scaleWeight_deriv_bound H (sampleA_pos H).le (sampleAB H)
  choose Ck hCk hk using norm_jointKernel_deriv_le (samplingKernel_smooth H) hR
    (samplingKernel_support H)
  refine ⟨∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * Cw i * Ck (j-i),
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity) (hCw i)) (hCk (j-i)),
    fun s hs t ht y z => ?_⟩
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hw' (i : ℕ) : ‖iteratedFDeriv ℝ i (fun x => scaleWeight H (sampleA H) (sampleB H) (t,x)) y‖ ≤
      Cw i * t⁻¹ ^ (i+1) := by
    have he := spatialSection_deriv_bound ht (scaleWeight_smooth H (sampleA H) (sampleB H)) i y 0
    simp only [sub_zero] at he
    exact he.trans (hw i (t,y) ht)
  have hk' (i : ℕ) : ‖iteratedFDeriv ℝ i (fun x => jointKernel (samplingKernel H) (s*t,x-z)) y‖ ≤
      Ck i * t⁻¹ ^ (d+i) := by
    refine (spatialSection_deriv_bound (mul_pos hs0 ht) (jointKernel_smooth (samplingKernel_smooth H))
      i y z).trans ((hk i (s*t,y-z) (mul_pos hs0 ht)).trans ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (inv_anti₀ ht (le_mul_of_one_le_left ht.le hs)) _) (hCk i)
  refine (norm_iteratedFDeriv_mul_le (weight_spatial_smooth H ht)
    (kernel_spatial_smooth H (mul_pos hs0 ht) z) y (n := j) (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hil : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc _ ≤ (j.choose i : ℝ) * (Cw i * t⁻¹ ^ (i+1)) * (Ck (j-i) * t⁻¹ ^ (d+(j-i))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hw' i) (by positivity)) (hk' (j-i)) (norm_nonneg _)
        (mul_nonneg (by positivity) (mul_nonneg (hCw i) (by positivity)))
    _ = _ := by
      have he : i+1 + (d+(j-i)) = d+j+1 := by omega
      rw [← he, pow_add]
      ring

theorem exteriorKernel_deriv_bound (H : Depth d) (k j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ y z : Vec d,
      ‖iteratedFDeriv ℝ j (fun x => exteriorKernel H k t x z) y‖ ≤ C * t⁻¹ ^ (d+j+1) := by
  classical
  obtain ⟨C,hC,hb⟩ := exteriorKernelTerm_deriv_bound H j
  refine ⟨∑ i : Fin k, |weight (sampleEpsilon H) i| * C,
    Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) hC, fun t ht y z => ?_⟩
  have hs (i : Fin k) := exteriorKernelTerm_smooth H
    (zero_lt_one.trans_le (node_bounds (sampleEpsilon_pos H).le i).1) ht z
  change ‖iteratedFDeriv ℝ j (fun x => ∑ i : Fin k, weight (sampleEpsilon H) i *
    exteriorKernelTerm H (node (sampleEpsilon H) i) t x z) y‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply (f := fun i : Fin k => fun x => weight (sampleEpsilon H) i *
    exteriorKernelTerm H (node (sampleEpsilon H) i) t x z) (fun i _ =>
      (contDiff_const.mul (hs i)).contDiffAt.of_le (by exact_mod_cast le_top))]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [show (fun x => weight (sampleEpsilon H) i *
    exteriorKernelTerm H (node (sampleEpsilon H) i) t x z) =
      fun x => weight (sampleEpsilon H) i • exteriorKernelTerm H (node (sampleEpsilon H) i) t x z from rfl,
    iteratedFDeriv_const_smul_apply' ((hs i).contDiffAt.of_le (by exact_mod_cast le_top)), norm_smul,
    Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb _ (node_bounds (sampleEpsilon_pos H).le i).1 t ht y z)
    (abs_nonneg _)

/-- All derivatives vanish when the scale is outside the closed allowed
interval, or the sample lies outside the interior cube. -/
theorem exteriorKernel_deriv_zero (H : Depth d) (k j : ℕ) {t : ℝ} (ht : 0 < t)
    {y : Vec d} (hy : y ∈ H.exterior) (z : Vec d)
    (hout : t ∉ Icc (lowerScale H (sampleB H) y) (upperScale H (sampleA H) y) ∨ z ∉ H.sampleCube y) :
    iteratedFDeriv ℝ j (fun x => exteriorKernel H k t x z) y = 0 := by
  classical
  have hstep : ∀ i : Fin k, (fun x => exteriorKernelTerm H (node (sampleEpsilon H) i) t x z)
      =ᶠ[𝓝 y] fun _ => 0 := by
    intro i
    rcases hout with hto | hzo
    · have hcont1 : Continuous (lowerScale H (sampleB H)) := H.lip.continuous.div_const _
      have hcont2 : Continuous (upperScale H (sampleA H)) := H.lip.continuous.div_const _
      have ho : IsOpen {x : Vec d | t ∉ Icc (lowerScale H (sampleB H) x) (upperScale H (sampleA H) x)} :=
        ((isClosed_le hcont1 continuous_const).inter (isClosed_le continuous_const hcont2)).isOpen_compl
      have hnear : ∀ᶠ x in 𝓝 y, t ∉ Icc (lowerScale H (sampleB H) x) (upperScale H (sampleA H) x) :=
        ho.mem_nhds hto
      exact hnear.mono fun x hx => by
        simp [exteriorKernelTerm, weight_support H (sampleA_gt_L H) (sampleAB H) ht x hx]
    · let s := node (sampleEpsilon H) i
      have hs := node_bounds (sampleEpsilon_pos H).le i
      have hst : 0 < s*t := mul_pos (zero_lt_one.trans_le hs.1) ht
      by_cases hto : t ∈ Icc (lowerScale H (sampleB H) y) (upperScale H (sampleA H) y)
      · have hnot : (s*t)⁻¹ • (y-z) ∉ tsupport (samplingKernel H) := by
          intro hk
          have h := samplingKernel_tsupport H hk
          have h' : ‖(s*t)⁻¹ • (z-y) - (2*sampleA H) • H.n‖ ≤ 1 := by
            rw [Metric.mem_closedBall, dist_eq_norm] at h
            rw [← norm_neg, neg_sub, smul_sub] at h
            simpa [neg_smul, smul_sub, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h
          apply hzo
          have hmem := sample_point_inside H (s := s) hy hto hs h'
          rw [smul_smul, mul_inv_cancel₀ hst.ne', one_smul] at hmem
          have he : y + (z-y) = z := by abel
          rwa [he] at hmem
        have ho : IsOpen {x : Vec d | (s*t)⁻¹ • (x-z) ∉ tsupport (samplingKernel H)} :=
          ((isClosed_tsupport (samplingKernel H)).isOpen_compl).preimage
            (show Continuous (fun x : Vec d => (s*t)⁻¹ • (x-z)) from
              (continuous_const : Continuous (fun _ : Vec d => (s*t)⁻¹)).smul
                (continuous_id.sub (continuous_const : Continuous (fun _ : Vec d => z))))
        have hnear : ∀ᶠ x in 𝓝 y, (s*t)⁻¹ • (x-z) ∉ tsupport (samplingKernel H) :=
          ho.mem_nhds hnot
        exact hnear.mono fun x hx => by
          have hz : samplingKernel H ((s*t)⁻¹ • (x-z)) = 0 := image_eq_zero_of_notMem_tsupport hx
          change scaleWeight H (sampleA H) (sampleB H) (t,x) *
            (((s*t)^d)⁻¹ * samplingKernel H ((s*t)⁻¹ • (x-z))) = 0
          rw [hz, mul_zero, mul_zero]
      · have hcont1 : Continuous (lowerScale H (sampleB H)) := H.lip.continuous.div_const _
        have hcont2 : Continuous (upperScale H (sampleA H)) := H.lip.continuous.div_const _
        have ho : IsOpen {x : Vec d | t ∉ Icc (lowerScale H (sampleB H) x) (upperScale H (sampleA H) x)} :=
          ((isClosed_le hcont1 continuous_const).inter (isClosed_le continuous_const hcont2)).isOpen_compl
        have hnear : ∀ᶠ x in 𝓝 y, t ∉ Icc (lowerScale H (sampleB H) x) (upperScale H (sampleA H) x) :=
          ho.mem_nhds hto
        exact hnear.mono fun x hx => by
          simp [exteriorKernelTerm, weight_support H (sampleA_gt_L H) (sampleAB H) ht x hx]
  have he : (fun x => exteriorKernel H k t x z) =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [Filter.eventually_all.mpr hstep] with x hx
    simp [exteriorKernel, hx]
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
  simp

end QSH.SteinLipschitz
