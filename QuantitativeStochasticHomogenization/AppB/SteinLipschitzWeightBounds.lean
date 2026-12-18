import QuantitativeStochasticHomogenization.AppB.SteinLipschitzWeight
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Derivatives of the scale weight

The depth divided by scale has bounded dimensionless derivatives on the
transition region. The cutoff is locally constant elsewhere. One further
derivative in the scale coordinate gives the derivative bounds for the
weight.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ContDiff Nat

noncomputable section
namespace QSH.SteinLipschitz

variable {d : ℕ}

private theorem reciprocal_deriv_bound (j : ℕ) {q : ℝ × Vec d} (ht : 0 < q.1) :
    ‖iteratedFDeriv ℝ j (fun q : ℝ × Vec d => 1 / q.1) q‖ ≤
      (j.factorial : ℝ) * q.1⁻¹ ^ (j + 1) := by
  let e := ContinuousLinearMap.fst ℝ ℝ (Vec d)
  let f := fun t : ℝ => 1 / t
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) f (Ioi 0) :=
    contDiffOn_const.div contDiff_id.contDiffOn fun t ht => (mem_Ioi.mp ht).ne'
  have hpre : e ⁻¹' Ioi (0 : ℝ) = positiveScales d := by
    ext x
    simp [e, positiveScales]
  have he := e.iteratedFDerivWithin_comp_right hs isOpen_Ioi.uniqueDiffOn
    (by rw [hpre]; exact (positiveScales_open d).uniqueDiffOn)
    (x := q) (show e q ∈ Ioi 0 from ht) (i := j) (by exact_mod_cast le_top)
  rw [hpre, iteratedFDerivWithin_of_isOpen _ (positiveScales_open d) ⟨ht, mem_univ _⟩] at he
  change ‖iteratedFDeriv ℝ j (f ∘ e) q‖ ≤ _
  rw [he]
  calc _ ≤ ‖iteratedFDerivWithin ℝ j f (Ioi 0) (e q)‖ * ∏ _i : Fin j, ‖e‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDerivWithin ℝ j f (Ioi 0) (e q)‖ := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
        (ContinuousLinearMap.norm_fst_le ℝ ℝ (Vec d)))
    _ = _ := by
      rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
        iteratedDerivWithin_one_div j isOpen_Ioi ht]
      change ‖(-1 : ℝ) ^ j * j.factorial * q.1 ^ (-1 - (j : ℤ))‖ = _
      rw [show (-1 - (j : ℤ)) = -(↑(j+1) : ℤ) by omega, zpow_neg, zpow_natCast,
        norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_pow,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]

private theorem depthRatio_deriv_bound (H : Depth d) {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B)
    (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ × Vec d, 0 < q.1 →
      depthRatio H q ∈ Icc A B → ‖iteratedFDeriv ℝ j (depthRatio H) q‖ ≤ C * q.1⁻¹ ^ j := by
  have hdepth (i : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ × Vec d, 0 < q.1 →
      depthRatio H q ∈ Icc A B →
      ‖iteratedFDeriv ℝ i (fun q : ℝ × Vec d => smoothDepth H q.1 q.2) q‖ ≤
        C * q.1 * q.1⁻¹ ^ i := by
    rcases i with _ | i
    · refine ⟨B, hA.trans hAB, fun q ht hq => ?_⟩
      rw [norm_iteratedFDeriv_zero, pow_zero, mul_one, Real.norm_eq_abs]
      change A ≤ smoothDepth H q.1 q.2 / q.1 ∧ smoothDepth H q.1 q.2 / q.1 ≤ B at hq
      rw [abs_of_nonneg (by exact (mul_nonneg hA ht.le).trans ((le_div_iff₀ ht).mp hq.1))]
      exact (div_le_iff₀ ht).mp hq.2
    · obtain ⟨C, hC, hder⟩ := smoothDepth_deriv_bound H (i+1) (Nat.succ_pos _)
      exact ⟨C,hC,fun q ht _ => hder q.1 ht q.2⟩
  choose C hC hbound using hdepth
  refine ⟨∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * C i * ((j-i).factorial : ℝ),
    Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC i))
      (Nat.cast_nonneg _)), fun q ht hq => ?_⟩
  let Ω := positiveScales d
  have ho := positiveScales_open d
  have hqΩ : q ∈ Ω := ⟨ht, mem_univ _⟩
  have hi : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × Vec d => 1 / q.1) Ω :=
    contDiffOn_const.div contDiff_fst.contDiffOn fun _ hp => hp.1.ne'
  have hb := norm_iteratedFDerivWithin_mul_le (s := Ω) (smoothDepth_smooth H) hi ho.uniqueDiffOn
    hqΩ (n := j) (by exact_mod_cast le_top)
  have hmul : depthRatio H = fun x : ℝ × Vec d => smoothDepth H x.1 x.2 * (1 / x.1) := by
    funext x
    simp [depthRatio, div_eq_mul_inv]
  have hleft : iteratedFDeriv ℝ j (depthRatio H) q =
      iteratedFDerivWithin ℝ j (fun x : ℝ × Vec d => smoothDepth H x.1 x.2 * (1 / x.1)) Ω q := by
    rw [hmul, iteratedFDerivWithin_of_isOpen j ho hqΩ]
  rw [hleft]
  refine hb.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hil : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [iteratedFDerivWithin_of_isOpen i ho hqΩ,
    iteratedFDerivWithin_of_isOpen (j-i) ho hqΩ]
  calc _ ≤ (j.choose i : ℝ) * (C i * q.1 * q.1⁻¹ ^ i) *
        (((j-i).factorial : ℝ) * q.1⁻¹ ^ (j-i+1)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hbound i q ht hq) (by positivity))
        (reciprocal_deriv_bound (j-i) (q := q) ht) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (hC i) ht.le)
          (pow_nonneg (inv_nonneg.mpr ht.le) _)))
    _ = _ := by
      rw [show j-i+1 = (j-i)+1 by omega, pow_succ]
      have he : q.1⁻¹ ^ i * q.1⁻¹ ^ (j-i) = q.1⁻¹ ^ j := by
        rw [← pow_add, Nat.add_sub_of_le hil]
      calc _ = (j.choose i : ℝ) * C i * ((j-i).factorial : ℝ) *
          (q.1 * q.1⁻¹) * (q.1⁻¹ ^ i * q.1⁻¹ ^ (j-i)) := by ring
        _ = _ := by rw [mul_inv_cancel₀ ht.ne', mul_one, he]

/-- Positive-order derivative of the cutoff, with no restriction on the
ratio, since all derivatives vanish in the two constant regions. -/
theorem depthCutoff_deriv_bound (H : Depth d) {A B : ℝ} (hA : 0 ≤ A) (hAB : A < B)
    (j : ℕ) (hj : 0 < j) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ × Vec d, 0 < q.1 →
      ‖iteratedFDeriv ℝ j (depthCutoff H A B) q‖ ≤ C * q.1⁻¹ ^ j := by
  choose Cr hCr hr using depthRatio_deriv_bound H hA hAB.le
  have hb (i : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc A B,
      ‖iteratedFDeriv ℝ i (depthStep A B) r‖ ≤ C := by
    obtain ⟨C,hC⟩ := (isCompact_Icc (α := ℝ)).exists_bound_of_continuousOn
      ((contDiff_infty.1 (depthStep_smooth A B) i).continuous_iteratedFDeriv le_rfl).continuousOn
    exact ⟨max C 0, le_max_right _ _, fun r hr => (hC r hr).trans (le_max_left _ _)⟩
  choose Cs hCs hs using hb
  let M := 1 + ∑ i ∈ Finset.range (j+1), Cr i
  let K := ∑ i ∈ Finset.range (j+1), Cs i
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hCr _)
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => hCs _
  refine ⟨j.factorial * K * M ^ j, by positivity, fun q ht => ?_⟩
  have hq : q ∈ positiveScales d := ⟨ht,mem_univ _⟩
  by_cases hlow : depthRatio H q < A
  · have hl := cutoff_low H hAB hq hlow
    rw [(hl.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_const_of_ne hj.ne']
    simp only [Pi.zero_apply, norm_zero]
    positivity
  by_cases hhigh : B < depthRatio H q
  · have hh := cutoff_high H hAB hq hhigh
    rw [(hh.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_const_of_ne hj.ne']
    simp only [Pi.zero_apply, norm_zero]
    positivity
  have hI : depthRatio H q ∈ Icc A B := ⟨le_of_not_gt hlow,le_of_not_gt hhigh⟩
  have hbound := norm_iteratedFDerivWithin_comp_le (depthStep_smooth A B).contDiffOn
    (depthRatio_smooth H) (n := j) (by exact_mod_cast le_top) uniqueDiffOn_univ
    (positiveScales_open d).uniqueDiffOn (mapsTo_univ _ _) hq
    (C := K) (D := M * q.1⁻¹) (fun i hi => ?_) (fun i hi hij => ?_)
  · simp only [iteratedFDerivWithin_of_isOpen _ (positiveScales_open d) hq] at hbound
    exact hbound.trans_eq (by rw [mul_pow]; ring)
  · rw [iteratedFDerivWithin_univ]
    exact (hs i _ hI).trans (Finset.single_le_sum (f := Cs) (fun _ _ => hCs _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  · rw [iteratedFDerivWithin_of_isOpen _ (positiveScales_open d) hq, mul_pow]
    refine (hr i q ht hI).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    refine (Finset.single_le_sum (f := Cr) (fun _ _ => hCr _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hij))).trans ?_
    exact (le_add_of_nonneg_left (zero_le_one : (0:ℝ) ≤ 1)).trans
      (le_self_pow₀ hM (by omega : i ≠ 0))

/-- Full joint derivative bound for the signed scale weight. -/
theorem scaleWeight_deriv_bound (H : Depth d) {A B : ℝ} (hA : 0 ≤ A) (hAB : A < B)
    (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ × Vec d, 0 < q.1 →
      ‖iteratedFDeriv ℝ j (scaleWeight H A B) q‖ ≤ C * q.1⁻¹ ^ (j+1) := by
  obtain ⟨C,hC,hb⟩ := depthCutoff_deriv_bound H hA hAB (j+1) (Nat.succ_pos _)
  refine ⟨C,hC,fun q ht => ?_⟩
  let Ω := positiveScales d
  have ho := positiveScales_open d
  have hq : q ∈ Ω := ⟨ht,mem_univ _⟩
  have hd := (depthCutoff_smooth H A B).fderiv_of_isOpen ho (m := (⊤ : ℕ∞)) (by simp)
  have he := norm_iteratedFDerivWithin_clm_apply_const (hd q hq) ho.uniqueDiffOn hq
    (n := j) (by exact_mod_cast le_top) (c := ((1,0) : ℝ × Vec d))
  simp only [iteratedFDerivWithin_of_isOpen _ ho hq] at he
  have hv : ‖((1,0) : ℝ × Vec d)‖ = 1 := by simp [Prod.norm_def]
  rw [hv, one_mul, norm_iteratedFDeriv_fderiv] at he
  change ‖iteratedFDeriv ℝ j (-(fun x => fderiv ℝ (depthCutoff H A B) x (1,0))) q‖ ≤ _
  rw [iteratedFDeriv_neg_apply, norm_neg]
  exact he.trans (hb q ht)

end QSH.SteinLipschitz
