import PDEFoundation.Sobolev.Inequalities.ConvexRiesz
import QuantitativeStochasticHomogenization.Front.Notation

/-!
# The Riesz potential bound on domains star-shaped with respect to a ball

A step of Proposition B.11 (Sobolev–Poincaré–Wirtinger inequality) on bounded Lipschitz domains:
Gilbarg–Trudinger, Lemma 7.16, for a bounded open set `V` and an open convex set `S ⊆ V` such
that every segment from a point of `V` to a point of `S` lies in `V` (for instance `V` star-shaped
with respect to the ball `S`). For `u ∈ W^{1,1}(V)` and almost every `x ∈ V`,
`|u(x) - (u)_S| ≤ D^d / (d |S|) ∫_V |x - y|^{1-d} |∇u(y)| dy`,
where `D` bounds the Euclidean diameter of `V`.

The bound for convex domains (`PDE.ofReal_abs_sub_integralAverage_ae_le_lintegralRieszOn`) is
applied to the convex open sets `conv (B_ρ(x) ∪ S) ⊆ V`, `B_ρ(x) ⊆ V`, which cover `V`. Countably
many of them cover `V`, and the exceptional null sets are collected. No smoothing of `u` is needed.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The Riesz potential bound on a domain star-shaped with respect to an open convex set.**
Let `V` be bounded and open of Euclidean diameter at most `D`, let `S ⊆ V` be open, convex and
nonempty, and suppose that the segment from every `x ∈ V` to every `y ∈ S` lies in `V`. For
`u ∈ W^{1,1}(V)` and almost every `x ∈ V`,
`|u(x) - (u)_S| ≤ D^d / (d |S|) ∫_V |x - y|^{1-d} |∇u(y)| dy`,
in `ℝ≥0∞`. -/
theorem ae_ofReal_abs_sub_integralAverage_le_lintegralRieszOn_of_starShaped (hd : 0 < d)
    {V S : Set (Vec d)} {D : ℝ} (hVo : IsOpen V) (hVb : Bornology.IsBounded V)
    (hVD : PDE.HasEuclideanDiameterLE V D) (hSo : IsOpen S) (hSc : Convex ℝ S) (hSne : S.Nonempty)
    (hstar : ∀ x ∈ V, ∀ y ∈ S, segment ℝ x y ⊆ V) (u : PDE.W1pFunction V 1) :
    ∀ᵐ x ∂PDE.volumeOn V, ENNReal.ofReal |u.toFun x - PDE.integralAverage S u.toFun| ≤
      ENNReal.ofReal (D ^ d / (d * (volume S).toReal)) *
        PDE.lintegralRieszOn V (fun y => ENNReal.ofReal (PDE.vecEuclideanNorm (u.grad y))) x := by
  have hSpos : 0 < volume S := hSo.measure_pos volume hSne
  have hloc : ∀ x ∈ V, ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball x ρ ⊆ V := fun x hx => by
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hVo x hx
    exact ⟨ε, hε, h⟩
  choose! ρ hρ hρV using hloc
  set C : Vec d → Set (Vec d) := fun x => convexHull ℝ (Metric.ball x (ρ x) ∪ S) with hC
  have hCo : ∀ x, IsOpen (C x) := fun x => (Metric.isOpen_ball.union hSo).convexHull
  have hCconv : ∀ x, Convex ℝ (C x) := fun x => convex_convexHull ℝ _
  have hCV : ∀ x ∈ V, C x ⊆ V := fun x hx z hz => by
    have hz' : z ∈ convexJoin ℝ (Metric.ball x (ρ x)) S := by
      change z ∈ convexHull ℝ (Metric.ball x (ρ x) ∪ S) at hz
      rwa [Convex.convexHull_union (convex_ball x (ρ x)) hSc ⟨x, Metric.mem_ball_self (hρ x hx)⟩
        hSne] at hz
    obtain ⟨a, ha, b, hb, hzab⟩ := mem_convexJoin.1 hz'
    exact hstar a (hρV x hx ha) b hb hzab
  have hxC : ∀ x ∈ V, x ∈ C x := fun x hx =>
    subset_convexHull ℝ _ (Or.inl (Metric.mem_ball_self (hρ x hx)))
  have hSC : ∀ x, S ⊆ C x := fun x => (subset_union_right).trans (subset_convexHull ℝ _)
  obtain ⟨t, htV, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := V) (f := C)
    fun x hx => mem_nhdsWithin_of_mem_nhds ((hCo x).mem_nhds (hxC x hx))
  have hpiece : ∀ x ∈ t, ∀ᵐ y ∂PDE.volumeOn (C x),
      ENNReal.ofReal |u.toFun y - PDE.integralAverage S u.toFun| ≤
        ENNReal.ofReal (D ^ d / (d * (volume S).toReal)) *
          PDE.lintegralRieszOn V (fun z => ENNReal.ofReal (PDE.vecEuclideanNorm (u.grad z))) y := by
    intro x hxt
    have hxV : x ∈ V := htV hxt
    have hCb : Bornology.IsBounded (C x) := hVb.subset (hCV x hxV)
    obtain ⟨R, hR⟩ := hCb.subset_closedBall 0
    have hCdom : PDE.IsOpenBoundedConvexDomain (C x) := by
      refine ⟨hCo x, ⟨max R 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun y hy i => ?_⟩,
        hCconv x⟩
      have hy' : ‖y‖ ≤ R := by simpa using hR hy
      exact ((norm_le_pi_norm y i).trans hy').trans (le_max_left _ _)
    have h := PDE.ofReal_abs_sub_integralAverage_ae_le_lintegralRieszOn hd hCdom
      (fun a ha b hb => hVD (hCV x hxV ha) (hCV x hxV hb))
      (u.restrict (hCo x) (hCV x hxV)) hSo.measurableSet (hSC x) hSpos
    filter_upwards [h] with y hy
    refine hy.trans (mul_le_mul' le_rfl ?_)
    exact lintegral_mono_set (hCV x hxV)
  have hall : ∀ᵐ y ∂PDE.volumeOn (⋃ x ∈ t, C x),
      ENNReal.ofReal |u.toFun y - PDE.integralAverage S u.toFun| ≤
        ENNReal.ofReal (D ^ d / (d * (volume S).toReal)) *
          PDE.lintegralRieszOn V (fun z => ENNReal.ofReal (PDE.vecEuclideanNorm (u.grad z))) y :=
    (ae_restrict_biUnion_iff C htc _).2 hpiece
  exact ae_restrict_of_ae_restrict_of_subset hcov hall

/-- The Riesz potential on a measurable set of Euclidean diameter at most `D` is bounded on `L¹`. -/
private theorem lintegral_lintegralRieszOn_le_of_measurable {V : Set (Vec d)} {D : ℝ}
    (hVm : MeasurableSet V) (hVD : PDE.HasEuclideanDiameterLE V D) {h : Vec d → ℝ≥0∞}
    (hh : AEMeasurable h (volume.restrict V)) :
    ∫⁻ x in V, PDE.lintegralRieszOn V h x ≤
      (∫⁻ z in PDE.euclideanBall (0 : Vec d) (D + 1),
          ENNReal.ofReal (PDE.vecEuclideanNorm z ^ ((1 : ℝ) - d))) * ∫⁻ y in V, h y := by
  have h1 : PDE.lintegralRieszOn V h = PDE.lintegralRieszOn V (hh.mk h) :=
    funext (PDE.lintegralRieszOn_congr_ae hh.ae_eq_mk)
  rw [h1, lintegral_congr_ae hh.ae_eq_mk]
  have hmk := hh.measurable_mk
  unfold PDE.lintegralRieszOn
  rw [lintegral_lintegral_swap]
  swap
  · exact (((PDE.measurable_rieszKernelPair d).mul (hmk.comp measurable_snd))).aemeasurable
  calc _ ≤ ∫⁻ y in V, (∫⁻ z in PDE.euclideanBall (0 : Vec d) (D + 1),
          ENNReal.ofReal (PDE.vecEuclideanNorm z ^ ((1 : ℝ) - d))) * hh.mk h y := by
        refine setLIntegral_mono' hVm fun y hy => ?_
        have hk : Measurable fun x : Vec d =>
            ENNReal.ofReal (PDE.vecEuclideanNorm (x - y) ^ ((1 : ℝ) - d)) :=
          ENNReal.measurable_ofReal.comp
            ((PDE.continuous_vecEuclideanNorm.comp
              (continuous_id.sub continuous_const)).measurable.pow_const _)
        rw [lintegral_mul_const _ hk]
        refine mul_le_mul' ?_ le_rfl
        have hsub : V ⊆ {x | PDE.vecEuclideanNorm (y - x) < D + 1} := by
          intro x hx
          have := hVD hy hx
          show PDE.vecEuclideanNorm (y - x) < D + 1
          linarith
        rw [← PDE.lintegral_riesz_kernel_ball y (by
          have := PDE.vecEuclideanNorm_nonneg (y - y)
          have h0 := hVD hy hy
          linarith)]
        calc _ = ∫⁻ x in V, ENNReal.ofReal (PDE.vecEuclideanNorm (y - x) ^ ((1 : ℝ) - d)) := by
              refine lintegral_congr fun x => ?_
              rw [PDE.vecEuclideanNorm_sub_comm]
          _ ≤ _ := lintegral_mono_set hsub
    _ = _ := lintegral_const_mul _ hmk

/-- **The Riesz potential bound on a domain star-shaped with respect to an open convex set**, in
real form. Under the hypotheses of
`ae_ofReal_abs_sub_integralAverage_le_lintegralRieszOn_of_starShaped`, for almost every `x ∈ V`,
`|u(x) - (u)_S| ≤ D^d / (d |S|) ∫_V |x - y|^{1-d} |∇u(y)| dy`. -/
theorem ae_abs_sub_integralAverage_le_riesz_of_starShaped (hd : 0 < d)
    {V S : Set (Vec d)} {D : ℝ} (hVo : IsOpen V) (hVb : Bornology.IsBounded V)
    (hVD : PDE.HasEuclideanDiameterLE V D) (hSo : IsOpen S) (hSc : Convex ℝ S) (hSne : S.Nonempty)
    (hstar : ∀ x ∈ V, ∀ y ∈ S, segment ℝ x y ⊆ V) (u : PDE.W1pFunction V 1) :
    ∀ᵐ x ∂PDE.volumeOn V, |u.toFun x - PDE.integralAverage S u.toFun| ≤
      D ^ d / (d * (volume S).toReal) *
        ∫ y in V, PDE.vecEuclideanNorm (x - y) ^ ((1 : ℝ) - d) *
          PDE.vecEuclideanNorm (u.grad y) := by
  have hmain := ae_ofReal_abs_sub_integralAverage_le_lintegralRieszOn_of_starShaped hd hVo hVb
    hVD hSo hSc hSne hstar u
  have hSpos : 0 < volume S := hSo.measure_pos volume hSne
  rcases V.eq_empty_or_nonempty with rfl | ⟨x1, hx1⟩
  · simp [PDE.volumeOn]
  have hSV : S ⊆ V := fun y hy => hstar x1 hx1 y hy (right_mem_segment ℝ x1 y)
  have hD : 0 ≤ D := le_trans (PDE.vecEuclideanNorm_nonneg _) (hVD hx1 hx1)
  have hVfin : volume V < ⊤ := hVb.measure_lt_top
  have : IsFiniteMeasure (PDE.volumeOn V) := isFiniteMeasure_restrict.mpr hVfin.ne
  have hSfin : volume S < ⊤ := hVfin.trans_le' (measure_mono hSV)
  have hSreal : 0 < (volume S).toReal := ENNReal.toReal_pos hSpos.ne' hSfin.ne
  have hC : 0 ≤ D ^ d / (d * (volume S).toReal) := by positivity
  have hgm' : AEMeasurable (fun y => PDE.vecEuclideanNorm (u.grad y)) (PDE.volumeOn V) :=
    PDE.continuous_vecEuclideanNorm.measurable.comp_aemeasurable
      (aemeasurable_pi_iff.2 fun i => (u.grad_memLp i).aestronglyMeasurable.aemeasurable)
  have hgint : Integrable (fun y => PDE.vecEuclideanNorm (u.grad y)) (PDE.volumeOn V) :=
    PDE.integrable_vecEuclideanNorm_of_coord u.grad fun i => (u.grad_memLp i).integrable le_rfl
  have hgm : AEMeasurable (fun y => ENNReal.ofReal (PDE.vecEuclideanNorm (u.grad y)))
      (PDE.volumeOn V) := ENNReal.measurable_ofReal.comp_aemeasurable hgm'
  have hCtop := PDE.lintegral_riesz_kernel_euclideanBall_lt_top hd (R := D + 1) (by linarith)
  have hfin : ∀ᵐ x ∂PDE.volumeOn V, PDE.lintegralRieszOn V
      (fun y => ENNReal.ofReal (PDE.vecEuclideanNorm (u.grad y))) x < ⊤ := by
    refine ae_lt_top' (PDE.measurable_lintegralRieszOn V hgm).aemeasurable ?_
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hCtop.ne hgint.lintegral_lt_top.ne) ?_
    exact lintegral_lintegralRieszOn_le_of_measurable hVo.measurableSet hVD hgm
  filter_upwards [hmain, hfin] with x hx hxfin
  have hnn : 0 ≤ᵐ[volume.restrict V] fun y => PDE.vecEuclideanNorm (x - y) ^ ((1 : ℝ) - d) *
      PDE.vecEuclideanNorm (u.grad y) :=
    Filter.Eventually.of_forall fun y => mul_nonneg
      (Real.rpow_nonneg (PDE.vecEuclideanNorm_nonneg _) _) (PDE.vecEuclideanNorm_nonneg _)
  have hmeas : AEStronglyMeasurable (fun y => PDE.vecEuclideanNorm (x - y) ^ ((1 : ℝ) - d) *
      PDE.vecEuclideanNorm (u.grad y)) (volume.restrict V) :=
    (((PDE.continuous_vecEuclideanNorm.comp
      (continuous_const.sub continuous_id)).measurable.pow_const _).aemeasurable.mul
      hgm').aestronglyMeasurable
  have hint := integral_eq_lintegral_of_nonneg_ae hnn hmeas
  simp only [ENNReal.ofReal_mul (Real.rpow_nonneg (PDE.vecEuclideanNorm_nonneg _) _)] at hint
  change ∫ y in V, _ = (PDE.lintegralRieszOn V _ x).toReal at hint
  rw [hint, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul hC,
    ENNReal.ofReal_toReal hxfin.ne]
  exact hx

end QSH
