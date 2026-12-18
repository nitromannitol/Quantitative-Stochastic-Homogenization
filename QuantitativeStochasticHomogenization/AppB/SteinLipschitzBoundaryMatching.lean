import QuantitativeStochasticHomogenization.AppB.SteinLipschitzTaylor
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Matching the smooth extension across the graph

A positive exterior depth is a length scale. Taylor's formula and
polynomial reproduction bound the j-th derivative of the exterior
error by that depth to the power k−j. Cut off this error at a decreasing
smooth depth threshold. The derivative of the cutoff costs one inverse
length and is supported in the shrinking strip, where the lower-order
error vanishes to the required order. Dominated convergence in the weak
formulation then proves gluing through order k.
-/

open MeasureTheory Filter Set MvPolynomial
open scoped NNReal ENNReal Topology ContDiff
noncomputable section
namespace QSH.SteinLipschitz

variable {d : ℕ}

/-- Local version of the coordinate-list evaluation formula. -/
theorem listDerivative_ofFn_on {V : Set (Vec d)} (hV : IsOpen V) {f : Vec d → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f V) : ∀ j : ℕ, ∀ w : Fin j → Fin d, ∀ x ∈ V,
      listDerivative (List.ofFn w) f x = iteratedFDeriv ℝ j f x (fun i => unitVector (w i)) := by
  intro j
  induction j with
  | zero => intro w x hx; simp [listDerivative]
  | succ j ih =>
    intro w x hx
    have h := ih (fun i => w i.succ)
    have he : listDerivative (List.ofFn fun i => w i.succ) f =ᶠ[𝓝 x]
        fun z => iteratedFDeriv ℝ j f z (fun i => unitVector (w i.succ)) :=
      Filter.eventually_of_mem (hV.mem_nhds hx) (fun y hy => h y hy)
    rw [List.ofFn_succ]
    change fderiv ℝ (listDerivative (List.ofFn fun i => w i.succ) f) x (unitVector (w 0)) = _
    rw [he.fderiv_eq,fderiv_continuousMultilinear_apply_const_apply
      ((hf.contDiffAt (hV.mem_nhds hx)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast ENat.natCast_lt_top j)), iteratedFDeriv_succ_apply_left]
    rfl

private theorem norm_unitVector_le_one (i : Fin d) : ‖(unitVector i : Vec d)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  by_cases h : j = i <;> simp [unitVector,h]

theorem norm_listDerivative_le_on {V : Set (Vec d)} (hV : IsOpen V) {f : Vec d → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f V) (l : List (Fin d)) {x : Vec d} (hx : x ∈ V) :
    ‖listDerivative l f x‖ ≤ ‖iteratedFDeriv ℝ l.length f x‖ := by
  let w : Fin l.length → Fin d := l.get
  have h : List.ofFn w = l := List.ofFn_get l
  conv_lhs => rw [← h]
  rw [listDerivative_ofFn_on hV hf _ _ _ hx]
  exact ((iteratedFDeriv ℝ l.length f x).le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => norm_unitVector_le_one (w i)))

theorem listDerivative_contDiffOn {V : Set (Vec d)} (hV : IsOpen V) {f : Vec d → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f V) (l : List (Fin d)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (listDerivative l f) V := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    rw [listDerivative_cons]
    exact (ih.fderiv_of_isOpen hV (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffOn_const

/-- The Taylor bound for every lower-order exterior error. -/
theorem exteriorError_deriv_decay (H : Depth d) {k : ℕ} (hk : 0 < k) {j : ℕ} (hj : j < k)
    {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ H.exterior,
      ‖iteratedFDeriv ℝ j (fun x => exteriorIntegral H k f x-f x) y‖ ≤ C * (H.h y)^(k-j) := by
  obtain ⟨M,hM,hT⟩ := exists_taylor_remainder hf hfc hk
  obtain ⟨C,hC,hb⟩ := exteriorIntegral_deriv_bound H k j
  refine ⟨C*M*3^k,by positivity,fun y hy => ?_⟩
  let b := H.h y
  have hb0 : 0 < b := hy
  obtain ⟨P,hP,hmatch,hrem⟩ := hT y
  let p := fun x => eval x P
  have hp := contDiff_eval_mvPolynomial P (n := (⊤ : ℕ∞))
  have hloc : exteriorIntegral H k (fun x => f x-p x) =ᶠ[𝓝 y]
      fun x => exteriorIntegral H k f x-p x := by
    filter_upwards [H.exterior_open.mem_nhds hy] with x hx
    rw [exteriorIntegral_sub H k hf.continuous.locallyIntegrable hp.continuous.locallyIntegrable hx,
      exteriorIntegral_polynomial H P hP x hx]
  have hS := (exteriorIntegral_smooth_deriv H k hf.continuous.locallyIntegrable).1.contDiffAt
    (H.exterior_open.mem_nhds hy)
  have hEq := hloc.iteratedFDeriv ℝ j |>.eq_of_nhds
  rw [fun_iteratedFDeriv_sub_apply (hS.of_le (by exact_mod_cast le_top))
    (hp.contDiffAt.of_le (by exact_mod_cast le_top))] at hEq
  have hm := hmatch j hj
  rw [fun_iteratedFDeriv_sub_apply (hf.contDiffAt.of_le (by exact_mod_cast le_top))
    (hp.contDiffAt.of_le (by exact_mod_cast le_top)),sub_eq_zero] at hm
  rw [fun_iteratedFDeriv_sub_apply (hS.of_le (by exact_mod_cast le_top))
    (hf.contDiffAt.of_le (by exact_mod_cast le_top)),hm,← hEq]
  have hI : IntegrableOn (fun z => |f z-p z|) (H.sampleCube y) :=
    (memLp_one_iff_integrable.mp (memLp_restrict_of_continuous_of_isBounded (hf.continuous.sub hp.continuous) Metric.isBounded_ball 1)).norm
  have hvol : volume.real (H.sampleCube y) ≤ b^d := by
    calc _ ≤ volume.real (Metric.closedBall (H.sampleCenter y) (H.sampleRadius y)) :=
          ENNReal.toReal_mono measure_closedBall_lt_top.ne (measure_mono Metric.ball_subset_closedBall)
      _ = _ := volume_real_metric_closedBall _ (H.sampleRadius_pos hy).le
      _ ≤ _ := by
        refine pow_le_pow_left₀ (by have := H.sampleRadius_pos hy; positivity) ?_ _
        unfold Depth.sampleRadius
        rw [← mul_div_assoc]
        have hL : 0 ≤ (H.L : ℝ) := NNReal.zero_le_coe
        have hy0 : 0 ≤ H.h y := hb0.le
        exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [mul_nonneg hy0 hL])
  have hbound : (∫ z in H.sampleCube y, |f z-p z|) ≤ b^d * (M*(3*b)^k) := by
    have hc : IntegrableOn (fun _ : Vec d => M*(3*b)^k) (H.sampleCube y) :=
      integrableOn_const measure_ball_lt_top.ne
    refine (setIntegral_mono_on hI hc Metric.isOpen_ball.measurableSet (fun z hz => ?_)).trans ?_
    · exact (hrem z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (by rw [← dist_eq_norm,dist_comm]; exact H.sample_distance hy hz) _) hM)
    · rw [setIntegral_const,smul_eq_mul]
      exact mul_le_mul_of_nonneg_right hvol (by positivity)
  have hcancelD : b⁻¹^d * b^d = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hb0.ne', one_pow]
  have hcancelJ : b⁻¹^j * b^j = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hb0.ne', one_pow]
  have he : C * b⁻¹ ^ (d+j) * (b^d * (M*(3*b)^k)) = C*M*3^k*b^(k-j) := by
    rw [pow_add,mul_pow]
    have hkj : b^k = b^j*b^(k-j) := by
      rw [← pow_add,show j+(k-j)=k by omega]
    rw [hkj]
    calc
      C * (b⁻¹^d*b⁻¹^j) * (b^d*(M*(3^k*(b^j*b^(k-j))))) =
        C*M*3^k*b^(k-j)*(b⁻¹^d*b^d)*(b⁻¹^j*b^j) := by ring
      _ = _ := by rw [hcancelD,hcancelJ,mul_one,mul_one]
  exact (hb (hf.continuous.sub hp.continuous).locallyIntegrable y hy).trans
    ((mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq he)

/-- The exterior error extended by zero to the rest of the space. -/
def exteriorDifference (H : Depth d) (k : ℕ) (f : Vec d → ℝ) (l : List (Fin d)) : Vec d → ℝ :=
  H.exterior.indicator (listDerivative l (fun x => exteriorIntegral H k f x-f x))

theorem exteriorDifference_decay (H : Depth d) {k : ℕ} (hk : 0 < k) (l : List (Fin d))
    (hl : l.length < k) {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ H.exterior, |exteriorDifference H k f l y| ≤ C * (H.h y)^(k-l.length) := by
  obtain ⟨C,hC,hb⟩ := exteriorError_deriv_decay H hk hl hf hfc
  refine ⟨C,hC,fun y hy => ?_⟩
  rw [exteriorDifference,indicator_of_mem hy,← Real.norm_eq_abs]
  exact (norm_listDerivative_le_on H.exterior_open
    ((exteriorIntegral_smooth_deriv H k hf.continuous.locallyIntegrable).1.sub hf.contDiffOn) l hy).trans (hb y hy)

/-- The exterior derivative of the extension, set to zero elsewhere. -/
def exteriorDerivative (H : Depth d) (k : ℕ) (f : Vec d → ℝ) (l : List (Fin d)) : Vec d → ℝ :=
  H.exterior.indicator (listDerivative l (exteriorIntegral H k f))

theorem exteriorDerivative_memLp_bound (H : Depth d) (k j : ℕ) (hj : j ≤ k) {p : ℝ} (hp : 1 < p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {f : Vec d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ∀ l : List (Fin d), l.length = j → MemLp (exteriorDerivative H k f l) (ENNReal.ofReal p) volume ∧
      eLpNorm (exteriorDerivative H k f l) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal K *
        ∑ w : Fin j → Fin d, eLpNorm (listDerivative (List.ofFn w) f) (ENNReal.ofReal p) (volume.restrict H.interior) := by
  obtain ⟨C,hC,hb⟩ := exteriorIntegral_deriv_bound_smooth H k j hj
  let K := C * (18^d : ℝ) ^ (1/p)
  have hp0 : 0 < p := by linarith
  refine ⟨K,by positivity,fun {f} hf hfc l hl => ?_⟩
  let q := ENNReal.ofReal p
  let G := fun z => ∑ w : Fin j → Fin d, |listDerivative (List.ofFn w) f z|
  let a := H.interior.indicator G
  let F := exteriorDerivative H k f l
  have hF : Measurable F := by
    classical
    exact ContinuousOn.measurable_piecewise
      (listDerivative_contDiffOn H.exterior_open
        (exteriorIntegral_smooth_deriv H k hf.continuous.locallyIntegrable).1 l).continuousOn
      continuousOn_const H.exterior_open.measurableSet
  have hG : Continuous G := continuous_finsetSum _ (fun w _ => (contDiff_listDerivative hf _).continuous.abs)
  have ha : Measurable a := hG.measurable.indicator H.interior_open.measurableSet
  have hG0 : ∀ z, 0 ≤ G z := fun z => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ha0 : ∀ z, 0 ≤ a z := fun z => indicator_nonneg (fun _ _ => hG0 _) _
  have haM : MemLp a q volume := (memLp_indicator_iff_restrict H.interior_open.measurableSet).2
    (by exact memLp_finsetSum _ (fun w _ => ((contDiff_listDerivative hf _).continuous.memLp_of_hasCompactSupport
      (listDerivative_smooth hf hfc _).2.1).norm.restrict _))
  have hpt (y : Vec d) : ‖F y‖ₑ ≤ ENNReal.ofReal C * ∫⁻ z, cubeKernel H y z * ENNReal.ofReal (a z) := by
    by_cases hy : y ∈ H.exterior
    · have h : ‖listDerivative l (exteriorIntegral H k f) y‖ ≤
          C * (H.h y)⁻¹ ^ d * (∫ z in H.sampleCube y, G z) := by
        refine (norm_listDerivative_le_on H.exterior_open
          (exteriorIntegral_smooth_deriv H k hf.continuous.locallyIntegrable).1 l hy).trans ?_
        rw [hl]
        exact hb hf hfc y hy
      rw [show F y = listDerivative l (exteriorIntegral H k f) y from indicator_of_mem hy _]
      rw [← ofReal_norm]
      have hI : IntegrableOn G (H.sampleCube y) :=
        memLp_one_iff_integrable.mp (memLp_restrict_of_continuous_of_isBounded hG Metric.isBounded_ball 1)
      have hKen : ∫⁻ z, cubeKernel H y z * ENNReal.ofReal (a z) =
          ENNReal.ofReal ((H.h y)⁻¹ ^ d * ∫ z in H.sampleCube y, G z) := by
        have hpos : 0 < H.h y := hy
        have he : (fun z => cubeKernel H y z * ENNReal.ofReal (a z)) =
            (H.sampleCube y).indicator (fun z => ENNReal.ofReal ((H.h y)⁻¹^d) * ENNReal.ofReal (G z)) := by
          funext z
          by_cases hz : z ∈ H.sampleCube y
          · simp [cubeKernel,hy,hz,a,H.sample_inside hy hz]
          · simp [cubeKernel,hy,hz]
        rw [he]
        have hMeas : MeasurableSet (H.sampleCube y) := Metric.isOpen_ball.measurableSet
        rw [lintegral_indicator hMeas,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hG0),← ENNReal.ofReal_mul (by positivity)]
      rw [hKen,← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal (h.trans_eq (by ring))
    · simp [F,exteriorDerivative,hy]
  have hL : eLpNorm F q volume ≤ ENNReal.ofReal K * eLpNorm a q volume := by
    rw [← ENNReal.rpow_le_rpow_iff hp0,ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ← lintegral_enorm_rpow_eq_eLpNorm_rpow hF.aestronglyMeasurable hp0,
      ← lintegral_enorm_rpow_eq_eLpNorm_rpow ha.aestronglyMeasurable hp0]
    calc _ ≤ (∫⁻ y, (ENNReal.ofReal C * ∫⁻ z, cubeKernel H y z * ENNReal.ofReal (a z))^p) :=
        lintegral_mono fun y => ENNReal.rpow_le_rpow (hpt y) hp0.le
      _ ≤ _ := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)]
        have hS := cubeKernel_schur H hp (ENNReal.measurable_ofReal.comp ha)
        have hS' : (∫⁻ z, ENNReal.ofReal (a z)^p) = ∫⁻ z, ‖a z‖ₑ ^ p := by
          refine lintegral_congr fun z => ?_
          rw [← ofReal_norm,Real.norm_of_nonneg (ha0 z)]
        change (∫⁻ y, (∫⁻ z, cubeKernel H y z * ENNReal.ofReal (a z))^p) ≤
          ENNReal.ofReal (18^d) * (∫⁻ z, ENNReal.ofReal (a z)^p) at hS
        rw [hS'] at hS
        refine (mul_le_mul_right hS _).trans_eq ?_
        rw [show ENNReal.ofReal K ^ p = ENNReal.ofReal C ^ p * ENNReal.ofReal (18^d) by
          dsimp [K]
          rw [ENNReal.ofReal_mul hC,ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
            ← ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ (18^d:ℝ)) (by positivity : 0 ≤ 1/p),
            ← ENNReal.rpow_mul,one_div_mul_cancel hp0.ne',ENNReal.rpow_one]]
        ring
  have hFM : MemLp F q volume :=
    hL.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top haM.eLpNorm_lt_top)
  refine ⟨hFM, hL.trans (mul_le_mul_right ?_ _)⟩
  rw [eLpNorm_indicator_eq_eLpNorm_restrict H.interior_open.measurableSet]
  have hGsum : G = ∑ w : Fin j → Fin d, fun z => ‖listDerivative (List.ofFn w) f z‖ := by
    funext z
    simp [G,Finset.sum_apply,Real.norm_eq_abs]
  rw [hGsum]
  exact (eLpNorm_sum_le (by exact ENNReal.one_le_ofReal.mpr hp.le)).trans_eq
    (Finset.sum_congr rfl fun w _ => eLpNorm_norm _ (contDiff_listDerivative hf _).continuous.aestronglyMeasurable)

end QSH.SteinLipschitz
