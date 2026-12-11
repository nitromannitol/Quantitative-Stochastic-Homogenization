import QuantitativeStochasticHomogenization.Ch08.Sec01.TimeMollificationEnergy
import QuantitativeStochasticHomogenization.Ch08.Sec01.TimeMollificationSolution
import QuantitativeStochasticHomogenization.Ch08.Sec01.TimeMollificationDerivative
import QuantitativeStochasticHomogenization.Ch08.Sec01.TimeMollificationLimit
import QuantitativeStochasticHomogenization.Ch08.Sec01.SliceGradientEstimate

/-!
# Lemma 8.2: the `L²` gradient estimate in time slices

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.1, Lemma 8.2. For `u ∈ H¹_par(Q_{2R})` with `∂ₜu - ∇·(a∇u) = 0` in `Q_{2R}`, where the
coefficient field `a` does not depend on time,
`sup_{t ∈ (-R², 0)} ‖∇u(t, ·)‖_{L̲²(B_R)} ≤ C ‖∇u‖_{L̲²(Q_{2R})}` (8.10), `C = C(d, Λ)`.

The supremum over `t` is an essential supremum, written as an estimate for almost every
`t ∈ (-R², 0]`. The proof assembles:

* the backward time mollification `u_ε` of `u` by `ε = 1 / (n + 1)` on `Q_{r_ε}`,
  `r_ε² = 4R² - ε`, which is an energy function, a solution, and has a weak time derivative that is
  an energy function (`exists_mollify_pair`);
* the estimate for solutions whose time derivative is an energy function solving the same equation,
  with the time derivative of `κ_ε ⋆ₜ ∇u` given by `κ_ε' ⋆ₜ ∇u` (`timeMollify_hasDerivAt_ae`), by
  the
  printed proof of Lemma 8.2 (`lemma_8_2_of_weakTimeDerivative`), on the ball of radius
  `3 r_ε / 4 ≥ R`;
* the contraction of the time mollification in `L²` (Jensen), which bounds the gradient energy of
  `u_ε` on `Q_{r_ε}` by that of `u` on `Q_{2R}` (`integral_euclideanSq_grad_mollify_le`);
* the passage to the limit `ε → 0` in time slices (`timeMollify_slice_limit`).

The main result is `lemma_8_2`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal Convolution

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ### Elementary facts on balls, kernels and the norms -/

private theorem measurableSet_ball_zero_asm (R : ℝ) : MeasurableSet (ball (0 : Vec d) R) :=
  (isOpen_lt (by unfold euclideanNorm euclideanSq dot; fun_prop) continuous_const).measurableSet

private theorem ball_zero_mono {ρ σ : ℝ} (h : ρ ≤ σ) : ball (0 : Vec d) ρ ⊆ ball 0 σ :=
  fun _ hx => lt_of_lt_of_le hx h

private theorem euclideanSq_nonneg_asm (v : Vec d) : 0 ≤ euclideanSq v := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

private theorem enorm_sq_eq_asm (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg x), sq_abs]

private theorem ofReal_euclideanSq_asm (v : Vec d) :
    ENNReal.ofReal (euclideanSq v) = ∑ i, ‖v i‖ₑ ^ 2 := by
  unfold euclideanSq dot
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_self_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [enorm_sq_eq_asm, sq]

private theorem vectorRms_eq_sqrt {X : Type*} [MeasurableSpace X] (ν : Measure X) (U : Set X)
    (G : X → Vec d) :
    vectorRms ν U G = Real.sqrt ((ν.real U)⁻¹ * ∫ x in U, euclideanSq (G x) ∂ν) := by
  unfold vectorRms
  rw [setAverage_eq, smul_eq_mul]

private theorem tsupport_subset_Icc_of_isSupportedTimeKernel {κ : ℝ → ℝ} {ε : ℝ}
    (hk : IsSupportedTimeKernel κ ε) : tsupport κ ⊆ Icc 0 ε := by
  refine closure_minimal (fun s hs => ?_) isClosed_Icc
  by_contra h
  exact (Function.mem_support.1 hs) (hk.2.2.2 s h)

private theorem contDiff_timeMollifierScale {ρ₀ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ₀) (ε : ℝ) :
    ContDiff ℝ 2 (timeMollifierScale ρ₀ ε) := by
  unfold timeMollifierScale
  exact contDiff_const.mul (hρ.comp (contDiff_id.div_const ε))

private theorem volume_real_ball_eq {ρ : ℝ} (hρ : 0 < ρ) :
    volume.real (ball (0 : Vec d) ρ) =
      ρ ^ d * (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal := by
  rw [measureReal_def, ball_eq_euclideanBall 0 hρ]
  exact PDE.volume_euclideanBall_toReal_eq_unit_mul_of_pos 0 hρ

private theorem restrict_prod_eq_asm (B : Set (Vec d)) (I : Set ℝ) :
    (volume.restrict B).prod (volume.restrict I) =
      (volume : Measure (Vec d × ℝ)).restrict (B ×ˢ I) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

private theorem ae_ae_slice {B : Set (Vec d)} {I : Set ℝ} {P : Vec d × ℝ → Prop}
    (h : ∀ᵐ z ∂(volume : Measure (Vec d × ℝ)).restrict (B ×ˢ I), P z) :
    ∀ᵐ t ∂(volume.restrict I), ∀ᵐ x ∂(volume.restrict B), P (x, t) := by
  rw [← restrict_prod_eq_asm] at h
  have h' := (Measure.measurePreserving_swap (μ := volume.restrict I)
    (ν := volume.restrict B)).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod h'

/-! ### The gradient energy of an energy function -/

private theorem integrable_euclideanSq_grad {U : Set (Vec d)} {I : Set ℝ}
    (w : PDE.ParH1Function U I) :
    Integrable (fun z => euclideanSq (w.grad z)) (volume.restrict (U ×ˢ I)) := by
  have h : (fun z => euclideanSq (w.grad z)) = fun z => ∑ i, (w.grad z i) ^ 2 := by
    funext z
    simp [euclideanSq, dot, sq]
  rw [h]
  exact integrable_finsetSum _ fun i _ => (w.gradMemL2 i).integrable_sq

private theorem ofReal_integral_euclideanSq_grad {U : Set (Vec d)} {I : Set ℝ}
    (w : PDE.ParH1Function U I) :
    ENNReal.ofReal (∫ z in U ×ˢ I, euclideanSq (w.grad z)) =
      ∑ i, ∫⁻ z in U ×ˢ I, ‖w.grad z i‖ₑ ^ 2 := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_euclideanSq_grad w)
    (Eventually.of_forall fun z => euclideanSq_nonneg_asm _)]
  simp_rw [ofReal_euclideanSq_asm]
  exact lintegral_finsetSum' Finset.univ fun i _ =>
    ((w.gradMemL2 i).aestronglyMeasurable.enorm).pow_const 2

private theorem ae_integrable_slice_euclideanSq {U : Set (Vec d)} {I : Set ℝ}
    (w : PDE.ParH1Function U I) :
    ∀ᵐ t ∂(volume.restrict I),
      Integrable (fun x => euclideanSq (w.grad (x, t))) (volume.restrict U) := by
  have h := integrable_euclideanSq_grad w
  rw [← restrict_prod_eq_asm] at h
  exact h.prod_left_ae

/-! ### Jensen's inequality for the time mollification -/

private theorem quasiMeasurePreserving_timeShift_asm :
    Measure.QuasiMeasurePreserving (fun p : (Vec d × ℝ) × ℝ => (p.1.1, p.1.2 - p.2))
      (volume : Measure ((Vec d × ℝ) × ℝ)) (volume : Measure (Vec d × ℝ)) := by
  have hA := measurePreserving_prodAssoc (volume : Measure (Vec d)) (volume : Measure ℝ)
    (volume : Measure ℝ)
  have hB := (MeasurePreserving.id (volume : Measure (Vec d))).prod
    (measurePreserving_sub_prod (volume : Measure ℝ) (volume : Measure ℝ))
  have hC := MeasurePreserving.symm _ hA
  have h1 := hC.comp (hB.comp hA)
  exact (Measure.quasiMeasurePreserving_fst).comp h1.quasiMeasurePreserving

private theorem sq_lintegral_weight_le_asm {κ : ℝ → ℝ} (hκ : Continuous κ)
    (hκ1 : ∫⁻ s, ENNReal.ofReal (κ s) = 1) {a : ℝ → ℝ≥0∞} (ha : AEMeasurable a volume) :
    (∫⁻ s, ENNReal.ofReal (κ s) * a s) ^ 2 ≤ ∫⁻ s, ENNReal.ofReal (κ s) * a s ^ 2 := by
  have hf : Measurable fun s => ENNReal.ofReal (κ s) ^ (1 / 2 : ℝ) :=
    (ENNReal.measurable_ofReal.comp hκ.measurable).pow_const _
  have key : ∀ x : ℝ≥0∞, x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := fun x => by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  have key2 : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := fun x => by
    rw [← ENNReal.rpow_mul]; norm_num
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    hf.aemeasurable (hf.aemeasurable.mul ha)
  have e1 : ∀ s, ENNReal.ofReal (κ s) ^ (1 / 2 : ℝ) *
      (ENNReal.ofReal (κ s) ^ (1 / 2 : ℝ) * a s) = ENNReal.ofReal (κ s) * a s := fun s => by
    rw [← mul_assoc, key]
  have e2 : ∀ s, (ENNReal.ofReal (κ s) ^ (1 / 2 : ℝ) * a s) ^ (2 : ℝ) =
      ENNReal.ofReal (κ s) * a s ^ 2 := fun s => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), key2, ENNReal.rpow_two]
  simp only [Pi.mul_apply, e1, key2, e2, hκ1, ENNReal.one_rpow, one_mul] at hH
  calc (∫⁻ s, ENNReal.ofReal (κ s) * a s) ^ 2
      ≤ ((∫⁻ s, ENNReal.ofReal (κ s) * a s ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = ∫⁻ s, ENNReal.ofReal (κ s) * a s ^ 2 := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

private theorem aemeasurable_weight_shift_asm {κ : ℝ → ℝ} (hκ : Continuous κ)
    {f : Vec d × ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) :
    AEMeasurable (fun p : (Vec d × ℝ) × ℝ =>
      ENNReal.ofReal (κ p.2) * f (p.1.1, p.1.2 - p.2)) (volume.prod volume) :=
  ((ENNReal.measurable_ofReal.comp (hκ.measurable.comp measurable_snd)).aemeasurable).mul
    (hf.comp_quasiMeasurePreserving quasiMeasurePreserving_timeShift_asm)

private theorem lintegral_weight_shift_asm {κ : ℝ → ℝ} (hκ : Continuous κ)
    (hκ1 : ∫⁻ s, ENNReal.ofReal (κ s) = 1) {f : Vec d × ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) :
    ∫⁻ z : Vec d × ℝ, ∫⁻ s, ENNReal.ofReal (κ s) * f (z.1, z.2 - s) = ∫⁻ z, f z := by
  rw [lintegral_lintegral_swap (aemeasurable_weight_shift_asm hκ hf)]
  have h : ∀ s, ∫⁻ z : Vec d × ℝ, ENNReal.ofReal (κ s) * f (z.1, z.2 - s) =
      ENNReal.ofReal (κ s) * ∫⁻ z, f z := fun s => by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    have hmp : MeasurePreserving (Prod.map (id : Vec d → Vec d) (fun t : ℝ => t - s))
        (volume : Measure (Vec d × ℝ)) (volume : Measure (Vec d × ℝ)) :=
      (MeasurePreserving.id (volume : Measure (Vec d))).prod
        (measurePreserving_sub_right (volume : Measure ℝ) s)
    have hemb : MeasurableEmbedding (Prod.map (id : Vec d → Vec d) (fun t : ℝ => t - s)) :=
      ((MeasurableEquiv.refl (Vec d)).prodCongr (MeasurableEquiv.subRight s)).measurableEmbedding
    exact hmp.lintegral_comp_emb hemb f
  simp_rw [h]
  have hm : AEMeasurable (fun y => ENNReal.ofReal (κ y)) volume :=
    (ENNReal.measurable_ofReal.comp hκ.measurable).aemeasurable
  rw [lintegral_mul_const'' _ hm, hκ1, one_mul]

private theorem enorm_timeMollify_le_asm {κ : ℝ → ℝ} (hκ0 : ∀ s, 0 ≤ κ s) (f : Vec d × ℝ → ℝ)
    (z : Vec d × ℝ) :
    ‖timeMollify κ f z‖ₑ ≤ ∫⁻ s, ENNReal.ofReal (κ s) * ‖f (z.1, z.2 - s)‖ₑ := by
  unfold timeMollify
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun s => ?_))
  rw [enorm_mul, Real.enorm_of_nonneg (hκ0 s)]

private theorem ae_sq_lintegral_enorm_le_asm {κ : ℝ → ℝ} (hκ : Continuous κ)
    (hκ1 : ∫⁻ s, ENNReal.ofReal (κ s) = 1) {f : Vec d × ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) :
    ∀ᵐ z : Vec d × ℝ, (∫⁻ s, ENNReal.ofReal (κ s) * ‖f (z.1, z.2 - s)‖ₑ) ^ 2 ≤
      ∫⁻ s, ENNReal.ofReal (κ s) * ‖f (z.1, z.2 - s)‖ₑ ^ 2 := by
  have hfs := hf.comp_quasiMeasurePreserving
    (quasiMeasurePreserving_timeShift_asm (d := d))
  filter_upwards [hfs.prodMk_left] with z hz
  exact sq_lintegral_weight_le_asm hκ hκ1 hz.enorm

private theorem lintegral_enorm_sq_timeMollify_le_asm {κ : ℝ → ℝ} (hκ : Continuous κ)
    (hκ0 : ∀ s, 0 ≤ κ s) (hκ1 : ∫⁻ s, ENNReal.ofReal (κ s) = 1) {f : Vec d × ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) :
    ∫⁻ z : Vec d × ℝ, ‖timeMollify κ f z‖ₑ ^ 2 ≤ ∫⁻ z, ‖f z‖ₑ ^ 2 := by
  calc ∫⁻ z : Vec d × ℝ, ‖timeMollify κ f z‖ₑ ^ 2
      ≤ ∫⁻ z : Vec d × ℝ, ∫⁻ s, ENNReal.ofReal (κ s) * ‖f (z.1, z.2 - s)‖ₑ ^ 2 := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_sq_lintegral_enorm_le_asm hκ hκ1 hf] with z hz
        exact (pow_le_pow_left' (enorm_timeMollify_le_asm hκ0 f z) 2).trans hz
    _ = ∫⁻ z, ‖f z‖ₑ ^ 2 := lintegral_weight_shift_asm hκ hκ1 (hf.enorm.pow_const 2)

private theorem lintegral_ofReal_kernel_asm {κ : ℝ → ℝ} {ε : ℝ} (hk : IsSupportedTimeKernel κ ε) :
    ∫⁻ s, ENNReal.ofReal (κ s) = 1 := by
  obtain ⟨_, hnn, hint, _⟩ := hk
  have hi : Integrable κ := Integrable.of_integral_ne_zero (by rw [hint]; exact one_ne_zero)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnn), hint]
  simp

/-- **The time mollification does not increase the gradient energy.** If `w` is an energy function
on `Q_{r'}` with gradient `κ ⋆ₜ ∇u` for an energy function `u` on `Q_r`, where `κ` is a probability
kernel supported in `[0, ε]` and `-r² + ε = -r'²`, then `∫_{Q_{r'}} |∇w|² ≤ ∫_{Q_r} |∇u|²`. -/
theorem integral_euclideanSq_grad_mollify_le {r r' ε : ℝ} {κ : ℝ → ℝ}
    (hk : IsSupportedTimeKernel κ ε) (hε : -r ^ 2 + ε = -r' ^ 2) (hr'r : r' ≤ r)
    (u : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc (-r ^ 2) 0))
    (w : PDE.ParH1Function (ball (0 : Vec d) r') (Ioc (-r' ^ 2) 0))
    (hwg : ∀ᵐ z ∂(volume.restrict (ball (0 : Vec d) r' ×ˢ Ioc (-r' ^ 2) 0)),
      w.grad z = timeMollifyVec κ u.grad z) :
    ∫ z in ball (0 : Vec d) r' ×ˢ Ioc (-r' ^ 2) 0, euclideanSq (w.grad z) ≤
      ∫ z in ball (0 : Vec d) r ×ˢ Ioc (-r ^ 2) 0, euclideanSq (u.grad z) := by
  have hS : MeasurableSet (ball (0 : Vec d) r ×ˢ Ioc (-r ^ 2) 0) :=
    (measurableSet_ball_zero_asm r).prod measurableSet_Ioc
  have hS' : MeasurableSet (ball (0 : Vec d) r' ×ˢ Ioc (-r' ^ 2) 0) :=
    (measurableSet_ball_zero_asm r').prod measurableSet_Ioc
  set g : Fin d → Vec d × ℝ → ℝ := fun i =>
    (ball (0 : Vec d) r ×ˢ Ioc (-r ^ 2) 0).indicator (fun z => u.grad z i) with hgdef
  have hg : ∀ i, MemLp (g i) 2 volume := fun i =>
    (memLp_indicator_iff_restrict hS).2 (u.gradMemL2 i)
  have hpt : ∀ z ∈ ball (0 : Vec d) r' ×ˢ Ioc (-r' ^ 2) 0, ∀ i,
      timeMollify κ (fun w => u.grad w i) z = timeMollify κ (g i) z := by
    intro z hz i
    unfold timeMollify
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    by_cases hs : s ∈ Icc 0 ε
    · have hmem : (z.1, z.2 - s) ∈ ball (0 : Vec d) r ×ˢ Ioc (-r ^ 2) 0 :=
        ⟨ball_zero_mono hr'r hz.1, by linarith [hz.2.1, hs.2], by linarith [hz.2.2, hs.1]⟩
      simp only [hgdef, Set.indicator_of_mem hmem]
    · simp only [hk.2.2.2 s hs, zero_mul]
  have hae : ∀ᵐ z ∂(volume.restrict (ball (0 : Vec d) r' ×ˢ Ioc (-r' ^ 2) 0)),
      ∀ i, w.grad z i = timeMollify κ (g i) z := by
    filter_upwards [hwg, (ae_restrict_iff' hS').2
      (Eventually.of_forall fun z hz i => hpt z hz i)] with z h1 h2 i
    exact (congrFun h1 i).trans (h2 i)
  have hstep : ∀ i, ∫⁻ z in ball (0 : Vec d) r' ×ˢ Ioc (-r' ^ 2) 0, ‖w.grad z i‖ₑ ^ 2 ≤
      ∫⁻ z in ball (0 : Vec d) r ×ˢ Ioc (-r ^ 2) 0, ‖u.grad z i‖ₑ ^ 2 := by
    intro i
    calc ∫⁻ z in ball (0 : Vec d) r' ×ˢ Ioc (-r' ^ 2) 0, ‖w.grad z i‖ₑ ^ 2
        = ∫⁻ z in ball (0 : Vec d) r' ×ˢ Ioc (-r' ^ 2) 0, ‖timeMollify κ (g i) z‖ₑ ^ 2 :=
          lintegral_congr_ae (by filter_upwards [hae] with z hz; rw [hz i])
      _ ≤ ∫⁻ z, ‖timeMollify κ (g i) z‖ₑ ^ 2 := setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ z, ‖g i z‖ₑ ^ 2 :=
          lintegral_enorm_sq_timeMollify_le_asm hk.1 hk.2.1 (lintegral_ofReal_kernel_asm hk)
            (hg i).aestronglyMeasurable
      _ = ∫⁻ z in ball (0 : Vec d) r ×ˢ Ioc (-r ^ 2) 0, ‖u.grad z i‖ₑ ^ 2 := by
          rw [← lintegral_indicator hS]
          refine lintegral_congr fun z => ?_
          by_cases hz : z ∈ ball (0 : Vec d) r ×ˢ Ioc (-r ^ 2) 0 <;> simp [hgdef, hz]
  refine (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun z => euclideanSq_nonneg_asm _)).1 ?_
  rw [ofReal_integral_euclideanSq_grad w, ofReal_integral_euclideanSq_grad u]
  exact Finset.sum_le_sum fun i _ => hstep i

/-! ### Passing from the energy to the slice bound -/

private theorem chain_algebra {C₂ IR IB W A bR b q' q2 K1 K2 : ℝ} (hbR : 0 < bR) (hb : 0 < b)
    (hq' : 0 < q') (hq2 : 0 < q2) (hIR : IR ≤ IB) (hIB : 0 ≤ IB) (hW : W ≤ A) (hW0 : 0 ≤ W)
    (hK1pos : 0 ≤ K1) (hK2pos : 0 ≤ K2) (hK1 : b ≤ K1 * bR) (hK2 : q2 ≤ K2 * q')
    (hslice : b⁻¹ * IB ≤ C₂ ^ 2 * (q'⁻¹ * W)) :
    bR⁻¹ * IR ≤ C₂ ^ 2 * (K1 * K2) * (q2⁻¹ * A) := by
  have hX : bR⁻¹ * b ≤ K1 := by
    rw [inv_mul_le_iff₀ hbR]
    linarith
  have hY : q'⁻¹ ≤ K2 * q2⁻¹ := by
    have h0 : q2 ≠ 0 := hq2.ne'
    have h1 : q' ≠ 0 := hq'.ne'
    calc q'⁻¹ = q2⁻¹ * (q2 * q'⁻¹) := by field_simp
      _ ≤ q2⁻¹ * K2 :=
          mul_le_mul_of_nonneg_left ((mul_inv_le_iff₀ hq').2 hK2) (inv_nonneg.2 hq2.le)
      _ = K2 * q2⁻¹ := mul_comm _ _
  have h1 : q'⁻¹ * W ≤ (K2 * q2⁻¹) * A :=
    mul_le_mul hY hW hW0 (mul_nonneg hK2pos (inv_nonneg.2 hq2.le))
  have h0 : b ≠ 0 := hb.ne'
  calc bR⁻¹ * IR ≤ bR⁻¹ * IB := mul_le_mul_of_nonneg_left hIR (inv_nonneg.2 hbR.le)
    _ = (bR⁻¹ * b) * (b⁻¹ * IB) := by field_simp
    _ ≤ K1 * (C₂ ^ 2 * (q'⁻¹ * W)) :=
        mul_le_mul hX hslice (mul_nonneg (inv_nonneg.2 hb.le) hIB) hK1pos
    _ ≤ K1 * (C₂ ^ 2 * ((K2 * q2⁻¹) * A)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (sq_nonneg C₂)) hK1pos
    _ = C₂ ^ 2 * (K1 * K2) * (q2⁻¹ * A) := by ring


private theorem slice_bound_from_energy {C₂ R r' : ℝ} (hC₂ : 0 ≤ C₂) (hR : 0 < R)
    (hlo : 4 * R / 3 ≤ r') (hhi : r' ≤ 2 * R)
    (w : PDE.ParH1Function (ball (0 : Vec d) r') (Ioc (-r' ^ 2) 0)) (G : Vec d × ℝ → Vec d)
    (hslice : ∀ᵐ t ∂(volume.restrict (Ioc (-(3 * r' / 4) ^ 2) (0 : ℝ))),
      vectorRms volume (ball (0 : Vec d) (3 * r' / 4)) (fun x => w.grad (x, t)) ≤
        C₂ * vectorRms volume (parabolicCylinder d r') w.grad)
    (hint : ∀ᵐ t ∂(volume.restrict (Ioc (-R ^ 2) (0 : ℝ))),
      Integrable (fun x => euclideanSq (w.grad (x, t))) (volume.restrict (ball (0 : Vec d) r')))
    (hW : ∫ z in parabolicCylinder d r', euclideanSq (w.grad z) ≤
      ∫ z in parabolicCylinder d (2 * R), euclideanSq (G z)) :
    ∀ᵐ t ∂(volume.restrict (Ioc (-R ^ 2) (0 : ℝ))),
      vectorRms volume (ball (0 : Vec d) R) (fun x => w.grad (x, t)) ≤
        C₂ * Real.sqrt (((3 : ℝ) / 2) ^ d * ((3 : ℝ) / 2) ^ (d + 2)) *
          vectorRms volume (parabolicCylinder d (2 * R)) G := by
  have hr' : 0 < r' := by linarith
  have h34 : 0 < 3 * r' / 4 := by positivity
  have hR34 : R ≤ 3 * r' / 4 := by linarith
  have hsub : Ioc (-R ^ 2) (0 : ℝ) ⊆ Ioc (-(3 * r' / 4) ^ 2) 0 :=
    Ioc_subset_Ioc_left (by nlinarith [mul_nonneg (sub_nonneg.2 hR34) (by positivity :
      (0 : ℝ) ≤ 3 * r' / 4 + R)])
  have hballsub : ball (0 : Vec d) R ⊆ ball 0 (3 * r' / 4) := ball_zero_mono hR34
  have hballsub' : ball (0 : Vec d) (3 * r' / 4) ⊆ ball 0 r' := ball_zero_mono (by linarith)
  obtain ⟨ω, hωdef⟩ : ∃ ω, ω = (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal := ⟨_, rfl⟩
  have hω : 0 < ω := hωdef ▸ PDE.volume_euclideanBall_toReal_pos 0 one_pos
  have hBR : volume.real (ball (0 : Vec d) R) = R ^ d * ω := by
    rw [volume_real_ball_eq hR, hωdef]
  have hB' : volume.real (ball (0 : Vec d) (3 * r' / 4)) = (3 * r' / 4) ^ d * ω := by
    rw [volume_real_ball_eq h34, hωdef]
  have hQ' : volume.real (parabolicCylinder d r') = r' ^ d * ω * r' ^ 2 := by
    rw [volume_real_parabolicCylinder, volume_real_ball_eq hr', hωdef]
  have hQ2 : volume.real (parabolicCylinder d (2 * R)) = (2 * R) ^ d * ω * (2 * R) ^ 2 := by
    rw [volume_real_parabolicCylinder, volume_real_ball_eq (by positivity : 0 < 2 * R), hωdef]
  have hbR : 0 < R ^ d * ω := by positivity
  have hb' : 0 < (3 * r' / 4) ^ d * ω := by positivity
  have hq' : 0 < r' ^ d * ω * r' ^ 2 := by positivity
  have hq2 : 0 < (2 * R) ^ d * ω * (2 * R) ^ 2 := by positivity
  have h34' : 3 * r' / 4 ≤ ((3 : ℝ) / 2) * R := by linarith
  have h2R : 2 * R ≤ ((3 : ℝ) / 2) * r' := by linarith
  have hK1 : (3 * r' / 4) ^ d * ω ≤ ((3 : ℝ) / 2) ^ d * (R ^ d * ω) := by
    calc (3 * r' / 4) ^ d * ω ≤ (((3 : ℝ) / 2) * R) ^ d * ω := by gcongr
      _ = ((3 : ℝ) / 2) ^ d * (R ^ d * ω) := by ring
  have hK2 : (2 * R) ^ d * ω * (2 * R) ^ 2 ≤
      ((3 : ℝ) / 2) ^ (d + 2) * (r' ^ d * ω * r' ^ 2) := by
    calc (2 * R) ^ d * ω * (2 * R) ^ 2
        ≤ (((3 : ℝ) / 2) * r') ^ d * ω * (((3 : ℝ) / 2) * r') ^ 2 := by gcongr
      _ = ((3 : ℝ) / 2) ^ (d + 2) * (r' ^ d * ω * r' ^ 2) := by ring
  have hW0 : 0 ≤ ∫ z in parabolicCylinder d r', euclideanSq (w.grad z) :=
    integral_nonneg fun z => euclideanSq_nonneg_asm _
  have hA0 : 0 ≤ ∫ z in parabolicCylinder d (2 * R), euclideanSq (G z) :=
    integral_nonneg fun z => euclideanSq_nonneg_asm _
  have hK0 : 0 ≤ ((3 : ℝ) / 2) ^ d * ((3 : ℝ) / 2) ^ (d + 2) := by positivity
  have e1 : ∀ c q : ℝ, 0 ≤ q → (c * Real.sqrt q) ^ 2 = c ^ 2 * q := fun c q hq => by
    rw [mul_pow, Real.sq_sqrt hq]
  have e2 : ∀ c K q : ℝ, 0 ≤ K → 0 ≤ q →
      (c * Real.sqrt K * Real.sqrt q) ^ 2 = c ^ 2 * K * q := fun c K q hK hq => by
    rw [mul_pow, mul_pow, Real.sq_sqrt hK, Real.sq_sqrt hq]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hslice, hint] with t h1 h2
  simp only [vectorRms_eq_sqrt] at h1 ⊢
  rw [hB', hQ'] at h1
  rw [hBR, hQ2]
  have hIB0 : 0 ≤ ∫ x in ball (0 : Vec d) (3 * r' / 4), euclideanSq (w.grad (x, t)) :=
    integral_nonneg fun x => euclideanSq_nonneg_asm _
  have hIR : (∫ x in ball (0 : Vec d) R, euclideanSq (w.grad (x, t))) ≤
      ∫ x in ball (0 : Vec d) (3 * r' / 4), euclideanSq (w.grad (x, t)) :=
    setIntegral_mono_set (h2.mono_measure (Measure.restrict_mono hballsub' le_rfl))
      (Eventually.of_forall fun x => euclideanSq_nonneg_asm _) hballsub.eventuallyLE
  have hsq := (Real.sqrt_le_iff.1 h1).2
  rw [e1 _ _ (mul_nonneg (inv_nonneg.2 hq'.le) hW0)] at hsq
  have key := chain_algebra (C₂ := C₂) hbR hb' hq' hq2 hIR hIB0 hW hW0 (by positivity)
    (by positivity) hK1 hK2 hsq
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (mul_nonneg hC₂ (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _), ?_⟩
  rw [e2 _ _ _ hK0 (mul_nonneg (inv_nonneg.2 hq2.le) hA0)]
  exact key.trans (le_of_eq (by ring))

/-! ### The mollified solution and its time derivative -/

private theorem norm_le_euclideanNorm_chain (x : Vec d) : ‖x‖ ≤ euclideanNorm x := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  unfold euclideanSq dot
  apply Real.abs_le_sqrt
  calc x i ^ 2 = x i * x i := sq _
    _ ≤ ∑ j, x j * x j :=
      Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)

private theorem volume_ball_zero_lt_top_chain (R : ℝ) : volume (ball (0 : Vec d) R) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono fun x hx => ?_)
    (measure_closedBall_lt_top (x := (0 : Vec d)) (r := R))
  have hx' : euclideanNorm (x - 0) < R := hx
  rw [sub_zero] at hx'
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_euclideanNorm_chain x).trans hx'.le

/-- For almost every `x`, the time mollification `κ ⋆ₜ ∇u(x, ·)` is differentiable in time with
derivative `κ' ⋆ₜ ∇u(x, ·)`, which is continuous, at every time of the shortened interval. -/
private theorem timeMollify_hasDerivAt_ae (r r' α β ε : ℝ) (κ : ℝ → ℝ) (hr'r : r' ≤ r)
    (hκ : ContDiff ℝ 2 κ) (hκs : tsupport κ ⊆ Icc 0 ε)
    (u : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc α β)) :
    ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) r')), ∀ τ ∈ Ioo (α + ε) β, ∀ i,
      HasDerivAt (fun σ => timeMollifyVec κ u.grad (x, σ) i)
          (timeMollifyVec (deriv κ) u.grad (x, τ) i) τ ∧
        ContinuousAt (fun σ => timeMollifyVec (deriv κ) u.grad (x, σ) i) τ := by
  have hκ1 : ContDiff ℝ 1 κ := hκ.of_le (by norm_num)
  have hκc : HasCompactSupport κ :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) hκs
  have hκ's : tsupport (deriv κ) ⊆ Icc 0 ε := (tsupport_deriv_subset).trans hκs
  have hκ'c : Continuous (deriv κ) := hκ.continuous_deriv (by norm_num)
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) r ×ˢ Ioc α β)) :=
    ⟨by
      rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top (volume_ball_zero_lt_top_chain r) (by simp)⟩
  have hae : ∀ i, ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) r)),
      Integrable (fun τ => u.grad (x, τ) i) (volume.restrict (Ioc α β)) := by
    intro i
    have h : Integrable (fun z => u.grad z i)
        ((volume.restrict (ball (0 : Vec d) r)).prod (volume.restrict (Ioc α β))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (u.gradMemL2 i).integrable one_le_two
    exact h.prod_right_ae
  have hball : ball (0 : Vec d) r' ⊆ ball (0 : Vec d) r := fun _ hx => lt_of_lt_of_le hx hr'r
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hball (ae_all_iff.2 hae)] with x hx τ hτ i
  have hf : Integrable ((Ioc α β).indicator (fun σ => u.grad (x, σ) i)) :=
    (integrable_indicator_iff measurableSet_Ioc).2 (hx i)
  have hopen : Ioo (α + ε) β ∈ 𝓝 τ := isOpen_Ioo.mem_nhds hτ
  have e0 : (fun σ => timeMollifyVec κ u.grad (x, σ) i) =ᶠ[𝓝 τ]
      (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (Ioc α β).indicator (fun σ => u.grad (x, σ) i)) := by
    filter_upwards [hopen] with σ hσ
    exact timeMollify_eq_convolution κ (fun w => u.grad w i) α β ε hκs x hσ
  have e1 : (fun σ => timeMollifyVec (deriv κ) u.grad (x, σ) i) =ᶠ[𝓝 τ]
      (deriv κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
        (Ioc α β).indicator (fun σ => u.grad (x, σ) i)) := by
    filter_upwards [hopen] with σ hσ
    exact timeMollify_eq_convolution (deriv κ) (fun w => u.grad w i) α β ε hκ's x hσ
  have hd := HasCompactSupport.hasDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hκc hκ1
    hf.locallyIntegrable τ
  have hcont : Continuous (deriv κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
      (Ioc α β).indicator (fun σ => u.grad (x, σ) i)) :=
    hκc.deriv.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hκ'c
      hf.locallyIntegrable
  refine ⟨?_, ?_⟩
  · rw [e1.eq_of_nhds]
    exact hd.congr_of_eventuallyEq e0
  · exact hcont.continuousAt.congr e1.symm

private theorem exists_mollify_pair {Λ : ℝ} (a : CoefficientField d Λ) (r r' ε : ℝ) (κ : ℝ → ℝ)
    (hr'r : r' ≤ r) (hκ : ContDiff ℝ 2 κ) (hκs : tsupport κ ⊆ Icc 0 ε)
    (hε : -r ^ 2 + ε = -r' ^ 2)
    (u : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc (-r ^ 2) 0))
    (hu : IsParabolicSolution a (ball 0 r) (Ioc (-r ^ 2) 0) u (fun _ => 0)) :
    ∃ w v : PDE.ParH1Function (ball (0 : Vec d) r') (Ioc (-r' ^ 2) 0),
      (∀ᵐ z ∂(volume.restrict (ball (0 : Vec d) r' ×ˢ Ioc (-r' ^ 2) 0)),
        w.grad z = timeMollifyVec κ u.grad z) ∧
      IsParabolicSolution a (ball 0 r') (Ioc (-r' ^ 2) 0) w (fun _ => 0) ∧
      IsWeakTimeDerivative (ball (0 : Vec d) r') (Ioc (-r' ^ 2) 0) w v ∧
      IsParabolicSolution a (ball 0 r') (Ioc (-r' ^ 2) 0) v (fun _ => 0) ∧
      (∀ᵐ z ∂(volume.restrict (ball (0 : Vec d) r' ×ˢ Ioc (-r' ^ 2) 0)),
        v.grad z = timeMollifyVec (deriv κ) u.grad z) ∧
      (∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) r')), ∀ τ ∈ Ioo (-r' ^ 2) 0, ∀ i,
        HasDerivAt (fun σ => timeMollifyVec κ u.grad (x, σ) i)
            (timeMollifyVec (deriv κ) u.grad (x, τ) i) τ ∧
          ContinuousAt (fun σ => timeMollifyVec (deriv κ) u.grad (x, σ) i) τ) := by
  suffices h : ∀ J : ℝ, -r ^ 2 + ε = J →
      ∃ w v : PDE.ParH1Function (ball (0 : Vec d) r') (Ioc J 0),
        (∀ᵐ z ∂(volume.restrict (ball (0 : Vec d) r' ×ˢ Ioc J 0)),
          w.grad z = timeMollifyVec κ u.grad z) ∧
        IsParabolicSolution a (ball 0 r') (Ioc J 0) w (fun _ => 0) ∧
        IsWeakTimeDerivative (ball (0 : Vec d) r') (Ioc J 0) w v ∧
        IsParabolicSolution a (ball 0 r') (Ioc J 0) v (fun _ => 0) ∧
        (∀ᵐ z ∂(volume.restrict (ball (0 : Vec d) r' ×ˢ Ioc J 0)),
          v.grad z = timeMollifyVec (deriv κ) u.grad z) ∧
        (∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) r')), ∀ τ ∈ Ioo J 0, ∀ i,
          HasDerivAt (fun σ => timeMollifyVec κ u.grad (x, σ) i)
              (timeMollifyVec (deriv κ) u.grad (x, τ) i) τ ∧
            ContinuousAt (fun σ => timeMollifyVec (deriv κ) u.grad (x, σ) i) τ) from h _ hε
  intro J hJ
  subst hJ
  have hκ1 : ContDiff ℝ 1 κ := hκ.of_le (by norm_num)
  have hκ' : ContDiff ℝ (1 + 1) κ := by rw [one_add_one_eq_two]; exact hκ
  obtain ⟨w, hw, hwg⟩ := exists_timeMollify_parH1 r r' (-r ^ 2) 0 ε κ hr'r hκ1 hκs u
  obtain ⟨v, hv, hvg⟩ := exists_timeMollify_parH1 r r' (-r ^ 2) 0 ε (deriv κ) hr'r hκ'.deriv'
    (tsupport_deriv_subset.trans hκs) u
  exact ⟨w, v, hwg,
    timeMollify_isParabolicSolution a r r' (-r ^ 2) 0 ε κ hr'r hκ1 hκs u w hw hwg hu,
    timeMollify_isWeakTimeDerivative r r' (-r ^ 2) 0 ε κ hr'r hκ hκs u w v hw hv,
    timeMollify_isParabolicSolution a r r' (-r ^ 2) 0 ε (deriv κ) hr'r hκ'.deriv'
      (tsupport_deriv_subset.trans hκs) u v hv hvg hu,
    hvg, timeMollify_hasDerivAt_ae r r' (-r ^ 2) 0 ε κ hr'r hκ hκs u⟩

/-- The slice bound for the time mollification `u_ε` of a solution, with a constant independent of
`ε`: for `ε < R²`, almost every time slice of `κ_ε ⋆ₜ ∇u` over `B_R`, `t ∈ (-R², 0]`, is bounded
by the constant of Lemma 8.2 for `∂ₜu ∈ H¹_par` times `‖∇u‖_{L̲²(Q_{2R})}`. -/
private theorem slice_bound_mollified {Λ : ℝ} (a : CoefficientField d Λ) (C₂ : ℝ) (hC₂ : 0 < C₂)
    (hT2 : ∀ r' : ℝ, 0 < r' → ∀ w v : PDE.ParH1Function (ball (0 : Vec d) r') (Ioc (-r' ^ 2) 0),
      IsParabolicSolution a (ball 0 r') (Ioc (-r' ^ 2) 0) w (fun _ => 0) →
      IsWeakTimeDerivative (ball (0 : Vec d) r') (Ioc (-r' ^ 2) 0) w v →
      IsParabolicSolution a (ball 0 r') (Ioc (-r' ^ 2) 0) v (fun _ => 0) →
      ∀ G H : Vec d × ℝ → Vec d,
      (∀ᵐ z ∂(volume.restrict (ball (0 : Vec d) r' ×ˢ Ioc (-r' ^ 2) 0)), G z = w.grad z) →
      (∀ᵐ z ∂(volume.restrict (ball (0 : Vec d) r' ×ˢ Ioc (-r' ^ 2) 0)), H z = v.grad z) →
      (∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) r')), ∀ τ ∈ Ioo (-r' ^ 2) 0, ∀ i,
        HasDerivAt (fun σ => G (x, σ) i) (H (x, τ) i) τ ∧
          ContinuousAt (fun σ => H (x, σ) i) τ) →
        ∀ᵐ t ∂(volume.restrict (Ioc (-(3 * r' / 4) ^ 2) (0 : ℝ))),
          vectorRms volume (ball (0 : Vec d) (3 * r' / 4)) (fun x => w.grad (x, t)) ≤
            C₂ * vectorRms volume (parabolicCylinder d r') w.grad)
    {ρ₀ : ℝ → ℝ} (hρ₀ : IsTimeMollifier ρ₀) {R : ℝ} (hR : 0 < R)
    (u : PDE.ParH1Function (ball (0 : Vec d) (2 * R)) (Ioc (-(2 * R) ^ 2) 0))
    (hu : IsParabolicSolution a (ball 0 (2 * R)) (Ioc (-(2 * R) ^ 2) 0) u (fun _ => 0))
    {ε : ℝ} (hε0 : 0 < ε) (hεR : ε < R ^ 2) :
    ∀ᵐ t ∂(volume.restrict (Ioc (-R ^ 2) (0 : ℝ))),
      vectorRms volume (ball (0 : Vec d) R)
          (fun x => timeMollifyVec (timeMollifierScale ρ₀ ε) u.grad (x, t)) ≤
        C₂ * Real.sqrt (((3 : ℝ) / 2) ^ d * ((3 : ℝ) / 2) ^ (d + 2)) *
          vectorRms volume (parabolicCylinder d (2 * R)) u.grad := by
  have hk := isSupportedTimeKernel_timeMollifierScale hρ₀ hε0
  have hκ2 := contDiff_timeMollifierScale hρ₀.1 ε
  have hκs := tsupport_subset_Icc_of_isSupportedTimeKernel hk
  obtain ⟨r', hr'def⟩ : ∃ r', r' = Real.sqrt ((2 * R) ^ 2 - ε) := ⟨_, rfl⟩
  have hsq : r' ^ 2 = (2 * R) ^ 2 - ε := by
    rw [hr'def]
    exact Real.sq_sqrt (by nlinarith [sq_nonneg R])
  have hr' : 0 < r' := by
    rw [hr'def]
    exact Real.sqrt_pos.2 (by nlinarith [sq_nonneg R])
  have hhi : r' ≤ 2 * R := by
    by_contra h
    replace h := not_le.1 h
    nlinarith [mul_pos (sub_pos.2 h) (by linarith : 0 < r' + 2 * R)]
  have hlo : 4 * R / 3 ≤ r' := by
    by_contra h
    replace h := not_le.1 h
    nlinarith [mul_pos (sub_pos.2 h) (by linarith : 0 < r' + 4 * R / 3), sq_pos_of_pos hR]
  have hε : -(2 * R) ^ 2 + ε = -r' ^ 2 := by rw [hsq]; ring
  obtain ⟨w, v, hwg, hws, hwv, hvs, hvg, hchain⟩ :=
    exists_mollify_pair a (2 * R) r' ε _ hhi hκ2 hκs hε u hu
  have hslice := hT2 r' hr' w v hws hwv hvs _ _ (hwg.mono fun z hz => hz.symm)
    (hvg.mono fun z hz => hz.symm) hchain
  have hW := integral_euclideanSq_grad_mollify_le hk hε hhi u w hwg
  have hIsub : Ioc (-R ^ 2) (0 : ℝ) ⊆ Ioc (-r' ^ 2) 0 :=
    Ioc_subset_Ioc_left (by nlinarith [sq_pos_of_pos hR])
  have hint := ae_restrict_of_ae_restrict_of_subset hIsub (ae_integrable_slice_euclideanSq w)
  have hres := slice_bound_from_energy hC₂.le hR hlo hhi w u.grad hslice hint hW
  have hRsub : ball (0 : Vec d) R ×ˢ Ioc (-R ^ 2) (0 : ℝ) ⊆ ball 0 r' ×ˢ Ioc (-r' ^ 2) 0 :=
    prod_mono (ball_zero_mono (by linarith)) hIsub
  have hgood := ae_ae_slice (ae_restrict_of_ae_restrict_of_subset hRsub hwg)
  filter_upwards [hres, hgood] with t h1 h2
  have hcongr : vectorRms volume (ball (0 : Vec d) R) (fun x => w.grad (x, t)) =
      vectorRms volume (ball (0 : Vec d) R)
        (fun x => timeMollifyVec (timeMollifierScale ρ₀ ε) u.grad (x, t)) := by
    unfold vectorRms
    congr 1
    exact average_congr (h2.mono fun x hx => by simp only [hx])
  rw [← hcongr]
  exact h1

/-- **Lemma 8.2 (`L²` gradient estimate in time slices).** There is `C(d, Λ)` such that for every
time-independent coefficient field `a`, every `R > 0` and every `u ∈ H¹_par(Q_{2R})` with
`∂ₜu - ∇·(a∇u) = 0` in `Q_{2R}`, (8.10) holds:
`‖∇u(t, ·)‖_{L̲²(B_R)} ≤ C ‖∇u‖_{L̲²(Q_{2R})}` for almost every `t ∈ (-R², 0]`. The supremum
over `t` of the book is the essential supremum, since `∇u` is an almost everywhere defined
function of `(t, x)`.

FORM (checked lc-chk3, ra44-F1): the book justifies `∂ₜu ∈ H¹_par` by difference quotients in time,
details left to the reader (AKM 18961-18969); here steps 2-7 are run for the time mollification
`u_ε = κ_ε ⋆ₜ u` (a smooth-kernel version of the difference quotient) on `Q_{r_ε}`, and the bound
passes to `u` as `ε → 0`; the printed hint also needs `∂ₜu ∈ L²_loc`, which these steps provide at
the regularized level. -/
theorem lemma_8_2 (d : ℕ) (Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (R : ℝ), 0 < R →
      ∀ u : PDE.ParH1Function (ball (0 : Vec d) (2 * R)) (Ioc (-(2 * R) ^ 2) 0),
        IsParabolicSolution a (ball 0 (2 * R)) (Ioc (-(2 * R) ^ 2) 0) u (fun _ => 0) →
          ∀ᵐ t ∂(volume.restrict (Ioc (-R ^ 2) (0 : ℝ))),
            vectorRms volume (ball (0 : Vec d) R) (fun x => u.grad (x, t)) ≤
              C * vectorRms volume (parabolicCylinder d (2 * R)) u.grad := by
  obtain ⟨C₂, hC₂, hC⟩ := lemma_8_2_of_weakTimeDerivative (d := d) (Λ := Λ)
  obtain ⟨ρ₀, hρ₀⟩ := exists_isTimeMollifier
  refine ⟨C₂ * Real.sqrt (((3 : ℝ) / 2) ^ d * ((3 : ℝ) / 2) ^ (d + 2)),
    mul_pos hC₂ (Real.sqrt_pos.2 (by positivity)), ?_⟩
  intro a R hR u hu
  have hev : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < R ^ 2 :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds (by positivity))
  refine timeMollify_slice_limit ρ₀ hρ₀ R (-(2 * R) ^ 2) (-R ^ 2) 0 (by nlinarith) u.grad
    (fun i => (u.gradMemL2 i).mono_measure (Measure.restrict_mono
      (prod_mono (ball_zero_mono (by linarith)) subset_rfl) le_rfl)) _ ?_
  filter_upwards [hev] with n hn
  exact slice_bound_mollified a C₂ hC₂ (hC a) hρ₀ hR u hu (by positivity) hn

end QSH
