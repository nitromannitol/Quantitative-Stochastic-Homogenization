import QuantitativeStochasticHomogenization.AppB.TraceLiftChart
import QuantitativeStochasticHomogenization.AppB.TraceCompletionLipschitz

/-!
# Upward-shifted flat lifts

A positive normal shift removes the boundary singularity of the flat
extension. Clamping the height away from zero outside the upper half-space
makes the representative continuous on the entire ambient space. On the
upper half-space the shifted lift and its gradient are simply translations
of the original lift.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace QSH
open PDE.TraceLane
variable {n : ℕ}

def traceFlatShift (i : Fin (n+1)) (g : Vec n → ℝ) (τ : ℝ) (x : Vec (n+1)) : ℝ :=
  modelExt n g ((traceSplit i x).1, max (τ/2) (x i+τ))

def traceFlatShiftGrad (i : Fin (n+1)) (g : Vec n → ℝ) (τ : ℝ) (x : Vec (n+1)) : Vec (n+1) :=
  gradient (traceFlatModel i g) (x+τ • unitVector i)

theorem traceSplit_translate_normal (i : Fin (n+1)) (x : Vec (n+1)) (τ : ℝ) :
    traceSplit i (x+τ • unitVector i) = ((traceSplit i x).1, x i+τ) := by
  apply Prod.ext
  · funext j
    simp [traceSplit_apply, unitVector, Fin.succAbove_ne]
  · simp [traceSplit_apply, unitVector]

theorem traceFlatShift_eq_translate (i : Fin (n+1)) (g : Vec n → ℝ)
    {τ : ℝ} (hτ : 0 < τ) {x : Vec (n+1)} (hx : 0 ≤ x i) :
    traceFlatShift i g τ x = traceFlatModel i g (x+τ • unitVector i) := by
  rw [traceFlatShift, traceFlatModel, traceSplit_translate_normal, max_eq_right (by linarith)]

theorem continuous_traceFlatShift (i : Fin (n+1)) {p : ℝ} (hp : 1 < p)
    {g : Vec n → ℝ} (hg : MemLp g (ENNReal.ofReal p) volume) {τ : ℝ} (hτ : 0 < τ) :
    Continuous (traceFlatShift i g τ) := by
  refine (modelExt_contDiffOn hp g hg).continuousOn.comp_continuous ?_ ?_
  · exact ((traceSplitCLM i).continuous.fst).prodMk
      (continuous_const.max ((continuous_apply i).add continuous_const))
  · intro x
    exact mem_upperHalf.2 ((by linarith : 0 < τ/2).trans_le (le_max_left _ _))

/-- The derivative of the shifted lift is the translated derivative on
the upper half-space. -/
theorem traceFlatShift_gradient (i : Fin (n+1)) {p : ℝ} (hp : 1 < p)
    {g : Vec n → ℝ} (hg : MemLp g (ENNReal.ofReal p) volume) {τ : ℝ} (hτ : 0 < τ)
    {x : Vec (n+1)} (hx : x ∈ traceFlatHalf i) :
    gradient (traceFlatShift i g τ) x = traceFlatShiftGrad i g τ x := by
  have hx' : x+τ • unitVector i ∈ traceFlatHalf i := by
    have hx0 : 0 < x i := hx
    simp only [traceFlatHalf, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, unitVector,
      Pi.single_eq_same, smul_eq_mul, mul_one]
    linarith
  have hfd := ((traceFlatModel_contDiffOn i hp hg).differentiableOn one_ne_zero
    (x+τ • unitVector i) hx').differentiableAt ((isOpen_traceFlatHalf i).mem_nhds hx')
  have hd := hfd.hasFDerivAt.comp x ((hasFDerivAt_id x).add_const (τ • unitVector i))
  have heq : traceFlatShift i g τ =ᶠ[𝓝 x] fun y => traceFlatModel i g (y+τ • unitVector i) := by
    filter_upwards [(isOpen_traceFlatHalf i).mem_nhds hx] with y hy
    exact traceFlatShift_eq_translate i g hτ (show 0 < y i from hy).le
  have hd' : HasFDerivAt (fun y => traceFlatModel i g (y+τ • unitVector i))
      (fderiv ℝ (traceFlatModel i g) (x+τ • unitVector i)) x := by
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using hd
  funext j
  simp only [gradient, traceFlatShiftGrad, coordinateDerivative, heq.fderiv_eq, hd'.fderiv]

/-- The shift has a Sobolev gradient on the upper half-space. Both value
and gradient are integrable by translation and restriction. -/
theorem isW1p_traceFlatShift (i : Fin (n+1)) {p : ℝ} (hp : 1 < p)
    {g : Vec n → ℝ} (hg : MemLp g (ENNReal.ofReal p) volume)
    (hfin : flatGagliardo n ((n : ℝ)+p-1) p g ≠ ⊤) {τ : ℝ} (hτ : 0 < τ) :
    IsW1p (traceFlatHalf i) (ENNReal.ofReal p) (traceFlatShift i g τ) (traceFlatShiftGrad i g τ) := by
  obtain ⟨_, hflat⟩ := exists_traceFlatModel_energy_le n hp
  have h := (hflat i g hg hfin).1
  have hU := isOpen_traceFlatHalf i
  have hT := (measurePreserving_add_right volume (τ • unitVector i)).restrict_preimage hU.measurableSet
  have hsub : traceFlatHalf i ⊆ (fun x : Vec (n+1) => x+τ • unitVector i) ⁻¹' traceFlatHalf i := by
    intro x hx
    have hx0 : 0 < x i := hx
    simp only [mem_preimage, traceFlatHalf, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply,
      unitVector, Pi.single_eq_same, smul_eq_mul, mul_one]
    linarith
  have hval := (h.1.comp_measurePreserving hT).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hgrad := (h.2.1.comp_measurePreserving hT).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hval' : MemLp (traceFlatShift i g τ) (ENNReal.ofReal p) (volume.restrict (traceFlatHalf i)) := by
    refine hval.ae_eq ?_
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    exact (traceFlatShift_eq_translate i g hτ (show 0 < x i from hx).le).symm
  refine ⟨hval',hgrad,?_⟩
  have hc : ContDiffOn ℝ 1 (traceFlatShift i g τ) (traceFlatHalf i) := by
    refine ((traceFlatModel_contDiffOn i hp hg).comp
      (contDiff_id.add contDiff_const).contDiffOn hsub).congr ?_
    intro x hx
    exact traceFlatShift_eq_translate i g hτ (show 0 < x i from hx).le
  have hw := PDE.HasWeakGradientOn.of_contDiffOn hU hc
  have hq : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp.le
  refine fun j => ⟨locallyIntegrableOn_of_locallyIntegrable_restrict (hval'.locallyIntegrable hq),
    locallyIntegrableOn_of_locallyIntegrable_restrict ((hgrad.eval j).locallyIntegrable hq), fun φ hφ => ?_⟩
  have he : (fun x => gradient (traceFlatShift i g τ) x j * φ x) =ᵐ[volume.restrict (traceFlatHalf i)]
      fun x => traceFlatShiftGrad i g τ x j * φ x := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    rw [traceFlatShift_gradient i hp hg hτ hx]
  rw [← integral_congr_ae he]
  exact hw j φ hφ.1 hφ.2.1 hφ.2.2

/-- The shifted values on the graph converge back to the localized datum
in the flat boundary Lp norm. -/
theorem traceFlatShift_tendsto_boundary (i : Fin (n+1)) {p : ℝ}
    (hp : 1 < p) {g : Vec n → ℝ} (hg : MemLp g (ENNReal.ofReal p) volume) :
    Tendsto (fun τ : ℝ => ∫⁻ v, ENNReal.ofReal
      (|traceFlatShift i g τ (Fin.insertNth i 0 v) - g v|^p)) (𝓝[>] 0) (𝓝 0) := by
  refine (modelExt_tendsto_boundary hp hg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hτ0 : 0 < τ := hτ
  apply lintegral_congr
  intro v
  have hv : traceSplit i (Fin.insertNth i 0 v) = (v,0) := by
    apply Prod.ext
    · funext j; simp [traceSplit_apply]
    · simp [traceSplit_apply]
  simp only [traceFlatShift,hv,Fin.insertNth_apply_same,zero_add,max_eq_right (by linarith : τ/2 ≤ τ)]


/-- The gradient and value of the shifted representative converge in the
native first-order Sobolev norm, by the three terms of the pinned shift
estimate. -/
theorem traceFlatShift_tendsto_w1p (i : Fin (n+1)) {p : ℝ} (hp : 1 < p)
    {g : Vec n → ℝ} (hg : MemLp g (ENNReal.ofReal p) volume)
    (hfin : flatGagliardo n ((n : ℝ)+p-1) p g ≠ ⊤) :
    Tendsto (fun τ : ℝ => PDE.w1pPairNorm (traceFlatHalf i) p
      (traceFlatShift i g τ - traceFlatModel i g)
      (traceFlatShiftGrad i g τ - gradient (traceFlatModel i g))) (𝓝[>] 0) (𝓝 0) := by
  let E (τ : ℝ) (z : Vec n × ℝ) :=
    ENNReal.ofReal (|modelExt n g (z.1,z.2+τ) - modelExt n g z|^p) +
    ENNReal.ofReal (|normDeriv (modelExt n g) (z.1,z.2+τ) - normDeriv (modelExt n g) z|^p) +
    ENNReal.ofReal (PDE.vecEuclideanNorm
      (tanGrad (modelExt n g) (z.1,z.2+τ) - tanGrad (modelExt n g) z)^p)
  let A (τ : ℝ) := ∫⁻ z in upperHalf n, E τ z
  have hA : Tendsto A (𝓝[>] 0) (𝓝 0) := modelExt_tendsto_shift hp hg hfin
  have hp0 : 0 < p := by linarith
  have hq0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hp0
  have hq1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp.le
  have hU := isOpen_traceFlatHalf i
  obtain ⟨_, hmodel⟩ := exists_traceFlatModel_energy_le n hp
  have hflat := (hmodel i g hg hfin).1
  have hbd (τ : ℝ) (hτ : 0 < τ) : PDE.w1pPairNorm (traceFlatHalf i) p
      (traceFlatShift i g τ - traceFlatModel i g)
      (traceFlatShiftGrad i g τ - gradient (traceFlatModel i g)) ≤
        (n+2 : ℕ) * (A τ)^(1/p) := by
    have hs := isW1p_traceFlatShift i hp hg hfin hτ
    have hvalm := (hs.1.sub hflat.1).aestronglyMeasurable
    have hgradm := (hs.2.1.sub hflat.2.1).aestronglyMeasurable
    have he (x : Vec (n+1)) (hx : x ∈ traceFlatHalf i) : traceFlatShift i g τ x =
        modelExt n g ((traceSplit i x).1, (traceSplit i x).2+τ) := by
      have hx0 : 0 < x i := hx
      simp [traceFlatShift, traceSplit_apply, max_eq_right (by linarith : τ/2 ≤ x i+τ)]
    have hval : eLpNorm (traceFlatShift i g τ - traceFlatModel i g) (ENNReal.ofReal p)
        (volume.restrict (traceFlatHalf i)) ≤ (A τ)^(1/p) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 ENNReal.ofReal_ne_top hvalm,
        ENNReal.toReal_ofReal hp0.le]
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      dsimp [A]
      rw [← (measurePreserving_traceSplit i).setLIntegral_comp_preimage_emb
        (traceSplit i).measurableEmbedding, traceSplit_preimage_upperHalf]
      refine setLIntegral_mono' hU.measurableSet fun x hx => ?_
      rw [he x hx, traceFlatModel, Real.enorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
      exact (le_self_add.trans le_self_add)
    have hj (j : Fin (n+1)) : eLpNorm
        (fun x => traceFlatShiftGrad i g τ x j - gradient (traceFlatModel i g) x j)
        (ENNReal.ofReal p) (volume.restrict (traceFlatHalf i)) ≤ (A τ)^(1/p) := by
      have hm : AEStronglyMeasurable
          (fun x => traceFlatShiftGrad i g τ x j - gradient (traceFlatModel i g) x j)
          (volume.restrict (traceFlatHalf i)) :=
        ((hs.2.1.eval j).sub (hflat.2.1.eval j)).aestronglyMeasurable
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 ENNReal.ofReal_ne_top hm,
        ENNReal.toReal_ofReal hp0.le]
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      dsimp [A]
      rw [← (measurePreserving_traceSplit i).setLIntegral_comp_preimage_emb
        (traceSplit i).measurableEmbedding, traceSplit_preimage_upperHalf]
      refine setLIntegral_mono' hU.measurableSet fun x hx => ?_
      have hx' : x + τ • unitVector i ∈ traceFlatHalf i := by
        have hx0 : 0 < x i := hx
        simp only [traceFlatHalf, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, unitVector,
          Pi.single_eq_same, smul_eq_mul, mul_one]
        linarith
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le,
        traceFlatShiftGrad]
      rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k,rfl⟩
      · rw [traceFlatModel_gradient_normal _ hp hg hx', traceFlatModel_gradient_normal _ hp hg hx,
          traceSplit_translate_normal]
        exact le_trans le_add_self le_self_add
      · rw [traceFlatModel_gradient_tangent i k hp hg hx', traceFlatModel_gradient_tangent i k hp hg hx,
          traceSplit_translate_normal]
        refine (ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le)).trans le_add_self
        simpa only [Pi.sub_apply,traceSplit_apply] using
          (PDE.abs_apply_le_vecEuclideanNorm
            (tanGrad (modelExt n g) ((traceSplit i x).1,(traceSplit i x).2+τ) -
              tanGrad (modelExt n g) (traceSplit i x)) k)
    have hsum := eLpNorm_euclideanNorm_le_sum hq1 hgradm
    have hgrad : eLpNorm (fun x => PDE.vecEuclideanNorm
        ((traceFlatShiftGrad i g τ - gradient (traceFlatModel i g)) x))
        (ENNReal.ofReal p) (volume.restrict (traceFlatHalf i)) ≤
        (n+1 : ℕ)*(A τ)^(1/p) := by
      have h := hsum.trans (Finset.sum_le_sum fun j _ => hj j)
      simpa only [← euclideanNorm_eq_vecEuclideanNorm, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] using h
    unfold PDE.w1pPairNorm
    calc _ ≤ (A τ)^(1/p) + (n+1 : ℕ)*(A τ)^(1/p) := add_le_add hval hgrad
      _ = _ := by push_cast; ring
  have hlim : Tendsto (fun τ => (n+2 : ℕ)*(A τ)^(1/p)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun τ : ℝ => (A τ)^(1/p)) (𝓝[>] 0) (𝓝 ((0 : ℝ≥0∞)^(1/p))) :=
      ((ENNReal.continuous_rpow_const (y := 1/p)).tendsto (0 : ℝ≥0∞)).comp hA
    rw [ENNReal.zero_rpow_of_pos (one_div_pos.2 hp0)] at h
    simpa using ENNReal.Tendsto.const_mul (a := (n+2 : ℕ)) h (Or.inr (ENNReal.natCast_ne_top (n+2)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact hbd τ hτ

end QSH
