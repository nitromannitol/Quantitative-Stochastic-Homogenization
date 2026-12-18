import QuantitativeStochasticHomogenization.AppB.SteinLipschitzExteriorKernel
import QuantitativeStochasticHomogenization.AppB.SteinLipschitzLocalIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The exterior integral operator

Integrate the extrapolation kernel on the product of the scale and
spatial variables. The local support bounds ensure integrability and
allow differentiation with the parameter domain held fixed. The exact
support at the evaluation point then gives the derivative bound with
one average over the interior sampling cube.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff
noncomputable section
namespace QSH.SteinLipschitz

variable {d : ℕ}

def kernelPair (H : Depth d) (k : ℕ) (q : Vec d × (ℝ × Vec d)) : ℝ :=
  if 0 < q.2.1 then exteriorKernel H k q.2.1 q.1 q.2.2 else 0

private theorem kernelPair_smooth (H : Depth d) (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (kernelPair H k)
      ((univ : Set (Vec d)) ×ˢ positiveScales d) := by
  refine (ContDiffOn.sum (s := Finset.univ) (f := fun (i : Fin k) (q : Vec d × (ℝ × Vec d)) =>
    weight (sampleEpsilon H) i * exteriorKernelTerm H (node (sampleEpsilon H) i) q.2.1 q.1 q.2.2)
    (fun i _ => ?_)).congr ?_
  · have ht (q : Vec d × (ℝ × Vec d)) (hq : q ∈ (univ : Set (Vec d)) ×ˢ positiveScales d) :
        0 < q.2.1 := hq.2.1
    have hw : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec d × (ℝ × Vec d) =>
        scaleWeight H (sampleA H) (sampleB H) (q.2.1,q.1)) (univ ×ˢ positiveScales d) :=
      (scaleWeight_smooth H (sampleA H) (sampleB H)).comp
        ((contDiff_fst.comp contDiff_snd).prodMk contDiff_fst).contDiffOn
        (fun q hq => ⟨ht q hq,mem_univ _⟩)
    have hi : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec d × (ℝ × Vec d) =>
        jointKernel (samplingKernel H) (node (sampleEpsilon H) i * q.2.1,q.1-q.2.2))
        (univ ×ˢ positiveScales d) :=
      (jointKernel_smooth (samplingKernel_smooth H)).comp
        ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).prodMk
          (contDiff_fst.sub (contDiff_snd.comp contDiff_snd))).contDiffOn
        (fun q hq => ⟨mul_pos (zero_lt_one.trans_le (node_bounds (sampleEpsilon_pos H).le i).1) (ht q hq),mem_univ _⟩)
    exact contDiffOn_const.mul (hw.mul hi)
  · intro q hq
    have hpos : 0 < q.2.1 := hq.2.1
    simp [kernelPair, hpos, exteriorKernel, exteriorKernelTerm]

/-- The product parameter region at a fixed exterior point. -/
def samplingRegion (H : Depth d) (y : Vec d) : Set (ℝ × Vec d) :=
  Icc (lowerScale H (sampleB H) y) (upperScale H (sampleA H) y) ×ˢ H.sampleCube y

theorem kernelPair_deriv_zero (H : Depth d) (k j : ℕ) {y : Vec d} (hy : y ∈ H.exterior)
    {p : ℝ × Vec d} (hp : p ∉ samplingRegion H y) :
    iteratedFDeriv ℝ j (fun x => kernelPair H k (x,p)) y = 0 := by
  by_cases ht : 0 < p.1
  · simp only [kernelPair, ite_eq_left ht]
    exact exteriorKernel_deriv_zero H k j ht hy _ (not_and_or.mp hp)
  · simp [kernelPair,ht]

private theorem samplingRegion_local (H : Depth d) {y : Vec d} (hy : y ∈ H.exterior) :
    ∃ N : Set (Vec d), IsOpen N ∧ y ∈ N ∧ N ⊆ H.exterior ∧
      ∃ a b R : ℝ, 0 < a ∧ a ≤ b ∧ 0 < R ∧
        ∀ x ∈ N, samplingRegion H x ⊆ Icc a b ×ˢ Metric.closedBall y R := by
  let h := H.h y
  have hh : 0 < h := hy
  let N := H.h ⁻¹' Ioo (h/2) (2*h) ∩ Metric.ball y 1
  have hN : IsOpen N := (isOpen_Ioo.preimage H.lip.continuous).inter Metric.isOpen_ball
  have hyN : y ∈ N := ⟨⟨half_lt_self hh, by linarith⟩,Metric.mem_ball_self one_pos⟩
  have hNe : N ⊆ H.exterior := fun x hx => (half_pos hh).trans hx.1.1
  let a := (h/2)/(sampleB H + H.L)
  let b := (2*h)/(sampleA H - H.L)
  have ha : 0 < a := div_pos (half_pos hh) (by unfold sampleB; have := sampleA_pos H; positivity)
  have hb : 0 < b := div_pos (by positivity) (sub_pos.mpr (sampleA_gt_L H))
  have hab : a ≤ b := by
    dsimp [a,b]
    refine (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr (sampleA_gt_L H)) ?_).trans ?_
    · unfold sampleB; linarith [show 0 ≤ (H.L : ℝ) from NNReal.zero_le_coe]
    · exact div_le_div_of_nonneg_right (by linarith) (by linarith [sampleA_gt_L H])
  refine ⟨N,hN,hyN,hNe,a,b,6*h+1,ha,hab,by positivity,fun x hx p hp => ?_⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact (div_le_div_of_nonneg_right hx.1.1.le (by unfold sampleB; have := sampleA_pos H; positivity)).trans hp.1.1
  · exact hp.1.2.trans (div_le_div_of_nonneg_right hx.1.2.le (sub_nonneg.mpr (sampleA_gt_L H).le))
  · have hd := H.sample_distance (hNe hx) hp.2
    have hxy : dist x y < 1 := hx.2
    have ht := dist_triangle p.2 x y
    rw [dist_comm p.2 x] at ht
    exact (ht.trans (by linarith [hx.1.2]) : dist p.2 y ≤ 6*h+1)

/-- Unrestricted product integral. On the exterior its integrand is
supported in the interior sampling region. -/
def exteriorIntegral (H : Depth d) (k : ℕ) (f : Vec d → ℝ) (y : Vec d) : ℝ :=
  ∫ p : ℝ × Vec d, f p.2 * kernelPair H k (y,p) ∂((volume : Measure ℝ).prod volume)

private theorem weight_integrable_rectangle {f : Vec d → ℝ} (hf : LocallyIntegrable f volume)
    (a b R : ℝ) (y : Vec d) : IntegrableOn (fun p : ℝ × Vec d => f p.2)
      (Icc a b ×ˢ Metric.closedBall y R) ((volume : Measure ℝ).prod volume) := by
  rw [IntegrableOn, ← Measure.prod_restrict]
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc a b)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  exact (hf.integrableOn_isCompact (isCompact_closedBall y R)).comp_snd _

/-- All exterior derivatives exist and can be computed on the exact
sampling region. -/
theorem exteriorIntegral_smooth_deriv (H : Depth d) (k : ℕ) {f : Vec d → ℝ}
    (hf : LocallyIntegrable f volume) :
    ContDiffOn ℝ (⊤ : ℕ∞) (exteriorIntegral H k f) H.exterior ∧
    ∀ j : ℕ, ∀ y ∈ H.exterior,
      iteratedFDeriv ℝ j (exteriorIntegral H k f) y =
        ∫ p in samplingRegion H y, f p.2 • iteratedFDeriv ℝ j
          (fun x => exteriorKernel H k p.1 x p.2) y ∂((volume : Measure ℝ).prod volume) := by
  have hlocal (y : Vec d) (hy : y ∈ H.exterior) : ∃ N : Set (Vec d), IsOpen N ∧ y ∈ N ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (exteriorIntegral H k f) N ∧
      ∀ j : ℕ, iteratedFDeriv ℝ j (exteriorIntegral H k f) y =
        ∫ p in samplingRegion H y, f p.2 • iteratedFDeriv ℝ j
          (fun x => exteriorKernel H k p.1 x p.2) y ∂((volume : Measure ℝ).prod volume) := by
    obtain ⟨N,hN,hyN,hNe,a,b,R,ha,hab,hR,hK⟩ := samplingRegion_local H hy
    let K := Icc a b ×ˢ Metric.closedBall y R
    let μ := (volume : Measure ℝ).prod (volume : Measure (Vec d))
    have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
    have hKV : K ⊆ positiveScales d := fun p hp => ⟨ha.trans_le hp.1.1,mem_univ _⟩
    have hw := weight_integrable_rectangle hf a b R y
    have hs := compactIntegral_smooth_deriv (U := (univ : Set (Vec d))) isOpen_univ
      (positiveScales_open d) (kernelPair_smooth H k) hKc hKV hw
    have he : EqOn (exteriorIntegral H k f) (fun x => ∫ p in K, f p.2 * kernelPair H k (x,p) ∂μ) N := by
      intro x hx
      unfold exteriorIntegral
      rw [← setIntegral_univ]
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _) ?_
      intro p hp
      have h := kernelPair_deriv_zero H k 0 (hNe hx) (p := p) (fun hu => hp.2 (hK x hx hu))
      have hz := congrArg (fun L => L (fun i : Fin 0 => Fin.elim0 i)) h
      simpa only [iteratedFDeriv_zero_apply, zero_apply, mul_zero] using congrArg (f p.2 * ·) hz
    refine ⟨N,hN,hyN,(hs.1.mono (subset_univ _)).congr he,fun j => ?_⟩
    rw [((Filter.eventuallyEq_of_mem (hN.mem_nhds hyN) he).iteratedFDeriv ℝ j).eq_of_nhds,
      hs.2 j y (mem_univ _)]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hKc.measurableSet (hK y hyN) (fun p hp =>
      by rw [kernelPair_deriv_zero H k j hy hp.2, smul_zero])]
    have hreg : MeasurableSet (samplingRegion H y) := measurableSet_Icc.prod Metric.isOpen_ball.measurableSet
    refine integral_congr_ae ((ae_restrict_mem hreg).mono fun p hp => ?_)
    have hpos : 0 < p.1 := (hKV (hK y hyN hp)).1
    simp only [kernelPair, ite_eq_left hpos]
  refine ⟨?_,fun j y hy => ?_⟩
  · intro y hy
    obtain ⟨N,hN,hyN,hs,_⟩ := hlocal y hy
    exact (hs.contDiffAt (hN.mem_nhds hyN)).contDiffWithinAt
  · exact (hlocal y hy).choose_spec.2.2.2 j

/-- The pointwise derivative estimate after integrating over the short
scale interval. The constant is independent of the exterior depth. -/
theorem exteriorIntegral_deriv_bound (H : Depth d) (k j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : Vec d → ℝ}, LocallyIntegrable f volume →
      ∀ y ∈ H.exterior, ‖iteratedFDeriv ℝ j (exteriorIntegral H k f) y‖ ≤
        C * (H.h y)⁻¹ ^ (d+j) * (∫ z in H.sampleCube y, |f z|) := by
  obtain ⟨C,hC,hb⟩ := exteriorKernel_deriv_bound H k j
  let A := sampleA H - (H.L : ℝ)
  let B := sampleB H + (H.L : ℝ)
  have hA : 0 < A := sub_pos.mpr (sampleA_gt_L H)
  have hB : 0 < B := by dsimp [B,sampleB]; have := sampleA_pos H; positivity
  refine ⟨C * B^(d+j+1) / A, by positivity, fun {f} hf y hy => ?_⟩
  let b := H.h y
  have hb0 : 0 < b := hy
  let a := b / B
  let c := b / A
  have ha : 0 < a := div_pos hb0 hB
  have hc : 0 < c := div_pos hb0 hA
  let K := samplingRegion H y
  let μ := (volume : Measure ℝ).prod (volume : Measure (Vec d))
  have hKm : MeasurableSet K := measurableSet_Icc.prod Metric.isOpen_ball.measurableSet
  have hI : IntegrableOn (fun z => |f z|) (H.sampleCube y) := by
    have hIc : IntegrableOn (fun z => |f z|) (Metric.closedBall (H.sampleCenter y) (H.sampleRadius y)) :=
      (hf.integrableOn_isCompact (isCompact_closedBall (H.sampleCenter y) (H.sampleRadius y))).norm
    exact hIc.mono_set Metric.ball_subset_closedBall
  have hW : Integrable (fun p : ℝ × Vec d => C * a⁻¹ ^ (d+j+1) * |f p.2|) (μ.restrict K) := by
    rw [show μ.restrict K = ((volume : Measure ℝ).restrict (Icc a c)).prod
      (volume.restrict (H.sampleCube y)) by exact (Measure.prod_restrict _ _).symm]
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc a c)) :=
      isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
    exact (hI.comp_snd _).const_mul _
  rw [(exteriorIntegral_smooth_deriv H k hf).2 j y hy]
  have hnorm : ‖∫ p in K, f p.2 • iteratedFDeriv ℝ j
        (fun x => exteriorKernel H k p.1 x p.2) y ∂μ‖ ≤
      (∫ p in K, C * a⁻¹ ^ (d+j+1) * |f p.2| ∂μ) := by
    refine norm_integral_le_of_norm_le hW ?_
    filter_upwards [ae_restrict_mem hKm] with p hp
    have hpa : a ≤ p.1 := hp.1.1
    have hp0 := ha.trans_le hpa
    rw [norm_smul, Real.norm_eq_abs, mul_comm (|f p.2|)]
    exact mul_le_mul_of_nonneg_right ((hb p.1 hp0 y p.2).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hp0.le)
        (inv_anti₀ ha hpa) _) hC)) (abs_nonneg _)
  have hprod : (∫ p in K, C * a⁻¹ ^ (d+j+1) * |f p.2| ∂μ) =
      (volume (Icc a c)).toReal * (C * a⁻¹ ^ (d+j+1)) * (∫ z in H.sampleCube y, |f z|) := by
    rw [show K = Icc a c ×ˢ H.sampleCube y from rfl]
    have he := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Vec d)))
      (fun _ : ℝ => C * a⁻¹ ^ (d+j+1))
      (fun z : Vec d => |f z|) (Icc a c) (H.sampleCube y)
    rw [setIntegral_const,smul_eq_mul,measureReal_def] at he
    exact he
  have hac : a ≤ c := div_le_div_of_nonneg_left hb0.le hA (by
    dsimp [A,B,sampleB]
    linarith [show 0 ≤ (H.L:ℝ) from NNReal.zero_le_coe])
  have hlen : (volume (Icc a c)).toReal ≤ c := by
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hac)]
    exact sub_le_self _ ha.le
  have hpow : c * (C * a⁻¹ ^ (d+j+1)) =
      (C * B^(d+j+1) / A) * b⁻¹ ^ (d+j) := by
    have he : a⁻¹ = B * b⁻¹ := by dsimp [a]; field_simp [hB.ne',hb0.ne']
    rw [he,mul_pow,pow_succ (b⁻¹)]
    dsimp [c]
    field_simp [hb0.ne',hA.ne']
  refine hnorm.trans (hprod.le.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hlen (by positivity))
    (integral_nonneg fun _ => abs_nonneg _)).trans_eq ?_))
  rw [hpow]

/-- The integrand is genuinely integrable for every exterior point and
locally integrable input. This justifies linearity on the submodule of
admissible inputs and Fubini's theorem. -/
theorem exteriorIntegral_integrable (H : Depth d) (k : ℕ) {f : Vec d → ℝ}
    (hf : LocallyIntegrable f volume) {y : Vec d} (hy : y ∈ H.exterior) :
    Integrable (fun p : ℝ × Vec d => f p.2 * kernelPair H k (y,p)) ((volume : Measure ℝ).prod volume) := by
  obtain ⟨N,hN,hyN,hNe,a,b,R,ha,hab,hR,hK⟩ := samplingRegion_local H hy
  let K := Icc a b ×ˢ Metric.closedBall y R
  let μ := (volume : Measure ℝ).prod (volume : Measure (Vec d))
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKV : K ⊆ positiveScales d := fun p hp => ⟨ha.trans_le hp.1.1,mem_univ _⟩
  have hw := weight_integrable_rectangle hf a b R y
  have hc : ContinuousOn (fun p => kernelPair H k (y,p)) K :=
    (kernelPair_smooth H k).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun p hp => ⟨mem_univ _,hKV hp⟩)
  obtain ⟨M,hM⟩ := hKc.exists_bound_of_continuousOn hc
  refine (integrableOn_iff_integrable_of_support_subset (s := K) ?_).mp ?_
  · intro p hp
    by_contra hn
    have he := kernelPair_deriv_zero H k 0 hy (p := p) (fun h => hn (hK y hyN h))
    have hz := congrArg (fun L => L (fun i : Fin 0 => Fin.elim0 i)) he
    simp only [iteratedFDeriv_zero_apply, zero_apply] at hz
    exact hp (by simp [hz])
  · refine (hw.norm.const_mul M).mono' (hw.aestronglyMeasurable.mul
      (hc.aestronglyMeasurable_of_isCompact hKc hKc.measurableSet)) ?_
    filter_upwards [ae_restrict_mem hKc.measurableSet] with p hp
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM p hp) (norm_nonneg _)

/-- Change to the dimensionless sampling variable in one kernel integral. -/
theorem integral_jointKernel_sample (ρ f : Vec d → ℝ) {t : ℝ} (ht : 0 < t) (y : Vec d) :
    (∫ z, f z * jointKernel ρ (t,y-z)) = ∫ v, f (y-t • v) * ρ v := by
  let G := fun w : Vec d => f (y-w) * ρ (t⁻¹ • w)
  have h := Measure.integral_comp_smul (volume : Measure (Vec d)) G t
  rw [Module.finrank_fin_fun, abs_of_pos (inv_pos.mpr (pow_pos ht d)),smul_eq_mul] at h
  let F := fun w : Vec d => f (y-w) * jointKernel ρ (t,w)
  calc
    (∫ z, f z * jointKernel ρ (t,y-z)) = ∫ z, F (y-z) := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp [F]
    _ = ∫ w, F w := integral_sub_left_eq_self F volume y
    _ = (t^d)⁻¹ * ∫ w, G w := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp [F,G,jointKernel,PDE.scaledConvexApproxKernel]
      ring
    _ = ∫ v, G (t • v) := h.symm
    _ = ∫ v, f (y-t • v) * ρ v := by
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp [G, smul_smul, inv_mul_cancel₀ ht.ne']

private theorem sample_kernel_integrable {f : Vec d → ℝ} (hf : Continuous f)
    (H : Depth d) {t : ℝ} (ht : 0 < t) (y : Vec d) :
    Integrable (fun z => f z * jointKernel (samplingKernel H) (t,y-z)) := by
  have hk : Continuous (fun z : Vec d => jointKernel (samplingKernel H) (t,y-z)) := by
    have ht' : Continuous (fun z : Vec d => y-z) :=
      (continuous_const : Continuous (fun _ : Vec d => y)).sub continuous_id
    have h := (kernel_spatial_smooth H ht (0 : Vec d)).continuous.comp ht'
    have he : (fun z => jointKernel (samplingKernel H) (t,z - (0 : Vec d))) ∘ (fun z => y-z) =
        (fun z => jointKernel (samplingKernel H) (t,y-z)) := by
      funext z
      simp
    rw [he] at h
    exact h
  have hcomp : HasCompactSupport (fun z : Vec d => jointKernel (samplingKernel H) (t,y-z)) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall y (t*(2 * sampleA H + 1)))
      (isClosed_tsupport _) ?_
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro z hz
    by_contra hzo
    have hlt : t*(2 * sampleA H + 1) < ‖y-z‖ := by
      rw [← dist_eq_norm,dist_comm]
      exact lt_of_not_ge hzo
    exact hz (jointKernel_zero (samplingKernel_support H) ht hlt)
  exact (hf.mul hk).integrable_of_hasCompactSupport (hcomp.mul_left (f := f))

/-- The sampled values reproduce every polynomial of degree strictly below
the number of extrapolation nodes, at every exterior point. -/
theorem exteriorIntegral_polynomial (H : Depth d) {k : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (hP : P.totalDegree < k) (y : Vec d) (hy : y ∈ H.exterior) :
    exteriorIntegral H k (fun x => MvPolynomial.eval x P) y = MvPolynomial.eval y P := by
  let f := fun x => MvPolynomial.eval x P
  have hf : Continuous f := MvPolynomial.continuous_eval P
  let μ := (volume : Measure ℝ).prod (volume : Measure (Vec d))
  have hI := exteriorIntegral_integrable H k hf.locallyIntegrable hy
  unfold exteriorIntegral
  rw [integral_prod _ hI]
  have hinner (t : ℝ) (ht : 0 < t) :
      (∫ z, f z * kernelPair H k (y,(t,z))) =
        scaleWeight H (sampleA H) (sampleB H) (t,y) * f y := by
    simp only [kernelPair,ite_eq_left ht,exteriorKernel,exteriorKernelTerm]
    simp_rw [Finset.mul_sum]
    have hs (i : Fin k) : 0 < node (sampleEpsilon H) i * t :=
      mul_pos (zero_lt_one.trans_le (node_bounds (sampleEpsilon_pos H).le i).1) ht
    let J := fun (i : Fin k) (z : Vec d) =>
      weight (sampleEpsilon H) i * (f z * jointKernel (samplingKernel H) (node (sampleEpsilon H) i*t,y-z))
    have hInt (i : Fin k) : Integrable (J i) :=
      (sample_kernel_integrable hf H (hs i) y).const_mul _
    have hfun : (fun z => ∑ i : Fin k, f z * (weight (sampleEpsilon H) i *
        (scaleWeight H (sampleA H) (sampleB H) (t,y) *
          jointKernel (samplingKernel H) (node (sampleEpsilon H) i*t,y-z)))) =
        fun z => scaleWeight H (sampleA H) (sampleB H) (t,y) * ∑ i : Fin k, J i z := by
      funext z
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by dsimp [J]; ring)
    rw [hfun, integral_const_mul]
    congr 1
    rw [integral_finsetSum _ (fun i _ => hInt i)]
    have hterm (i : Fin k) : (∫ z, J i z) =
        ∫ v, weight (sampleEpsilon H) i * (f (y-(node (sampleEpsilon H) i*t) • v) * samplingKernel H v) := by
      change (∫ z, weight (sampleEpsilon H) i *
        (f z * jointKernel (samplingKernel H) (node (sampleEpsilon H) i*t,y-z))) = _
      rw [integral_const_mul, integral_jointKernel_sample _ _ (hs i), ← integral_const_mul]
    simp_rw [hterm]
    have hcont (i : Fin k) : Continuous (fun v : Vec d => weight (sampleEpsilon H) i *
        (f (y-(node (sampleEpsilon H) i*t) • v) * samplingKernel H v)) := by
      have hmap : Continuous (fun v : Vec d => y-(node (sampleEpsilon H) i*t) • v) :=
        (continuous_const : Continuous (fun _ : Vec d => y)).sub
          ((continuous_const : Continuous (fun _ : Vec d => node (sampleEpsilon H) i*t)).smul continuous_id)
      have hfk : Continuous (fun v => f (y-(node (sampleEpsilon H) i*t) • v) * samplingKernel H v) :=
        (hf.comp hmap).mul (samplingKernel_smooth H).continuous
      exact continuous_const.mul hfk
    have hcompact : HasCompactSupport (samplingKernel H) := IsCompact.of_isClosed_subset
      (isCompact_closedBall _ _) (isClosed_tsupport _) (samplingKernel_support H)
    rw [← integral_finsetSum _ (fun i _ => (hcont i).integrable_of_hasCompactSupport
      ((hcompact.mul_left (f := fun v => f (y-(node (sampleEpsilon H) i*t) • v))).mul_left
        (f := fun _ => weight (sampleEpsilon H) i)))]
    have hpoly (v : Vec d) :
        (∑ i : Fin k, weight (sampleEpsilon H) i *
          (f (y-(node (sampleEpsilon H) i*t) • v) * samplingKernel H v)) =
        f y * samplingKernel H v := by
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      congr 1
      simpa only [f,sub_eq_add_neg, ← neg_smul, smul_smul, mul_neg] using
        polynomial_reproduction (sampleEpsilon_pos H) P hP y ((-t) • v)
    rw [integral_congr_ae (Eventually.of_forall hpoly), integral_const_mul, samplingKernel_integral, mul_one]
  have he : (fun t : ℝ => ∫ z, f z * kernelPair H k (y,(t,z))) =
      (Ioi (0:ℝ)).indicator (fun t => scaleWeight H (sampleA H) (sampleB H) (t,y) * f y) := by
    funext t
    by_cases ht : 0 < t
    · rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht)]
      exact hinner t ht
    · simp [kernelPair,ht]
  change (∫ t : ℝ, ∫ z, f z * kernelPair H k (y,(t,z))) = f y
  rw [he,integral_indicator measurableSet_Ioi,integral_mul_const,
    integral_weight_eq_one H (sampleA_gt_L H) (sampleAB H) y hy,one_mul]

end QSH.SteinLipschitz
