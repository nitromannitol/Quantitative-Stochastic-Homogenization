import QuantitativeStochasticHomogenization.AppD.LiftingSchurTest

/-!
# Appendix D, the observation of Proposition D.5, `α ∉ ℕ`: kernels against the dual operator

Part of the filled gap d5l, conjunct F (`α = m + β`, `β ∈ (0, 1)`) of `liftingObservation_statement`
(AKM.txt 30018-30020; FILL ROUTE check lc-chk2 d5l: SOUND), step 6 of the route (first half).

* `L¹` bounds for the differences of the kernels `P_l = ∫_0^1 s^n ∂_l Φ(s) ds`: through the
  time integral for almost every point (`lintegral_sum_taylorKernel_le`), the bounds
  `C min(1, |z|^θ)` and `C |y|^{1-ε} |z|^ε` of `LiftingKernelBounds` pass to `P_l`.
* **The shear representation**: for `K ∈ L¹` and `κ` continuous with compact support,
  `(K ∗ Tκ)(x) = ∫∫ (K(x - a) - K(x - b)) κ(a, b) da db`, `Tκ(x) = ∫ (κ(x, b) - κ(b, x)) db`
  (`kconv_dualOp_eq`); with `b = a + y` this bounds `K ∗ Tκ` and its differences by
  `∫_y ∫_a |D(x - a, y)| |κ(a, a + y)|` (`enorm_kconv_dualOp_le`, `enorm_kconv_dualOp_sub_le`).
* **Minkowski and Young** (Young: main's `lintegral_conv_rpow_le`):
  `‖∫_y ∫_a E(· - a, y) k(a, y)‖_{L^p} ≤ ∫_y ‖E(·, y)‖_{L¹} ‖k(·, y)‖_{L^p}`
  (`lintegral_conv_family_le`).
-/

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Differences of the kernels `P_l` -/

/-- For almost every `t`, `s ↦ s^n ∂_l Φ(s, t)` is integrable on `(0, 1]` (`|l| ≤ 2n + 1`). -/
theorem ae_integrableOn_formula (n : ℕ) (l : List (Fin d)) (hl : l.length ≤ 2 * n + 1) :
    ∀ᵐ t : Vec d, IntegrableOn (fun s => s ^ n * heatKernelDerivFormula l (s, t))
      (Ioc (0 : ℝ) 1) := by
  obtain ⟨C, -, hC⟩ := exists_lintegral_Ioc_heatKernelDeriv_le (r := (n : ℝ)) l
    (by have : (l.length : ℝ) ≤ 2 * n + 1 := by exact_mod_cast hl
        linarith)
  have hm := measurable_formula_mul (d := d) n l
  have hfin : ∫⁻ t, ∫⁻ s in Ioc (0 : ℝ) 1, ‖s ^ n * heatKernelDerivFormula l (s, t)‖ₑ ≠ ⊤ := by
    rw [lintegral_lintegral_swap hm.enorm.aemeasurable]
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans (le_of_eq ?_) hC)
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [enorm_mul, ← heatKernelDeriv_eq_formula hs.1, Real.enorm_eq_ofReal_abs,
      abs_of_nonneg (pow_nonneg hs.1.le n), Real.rpow_natCast]
  filter_upwards [ae_lt_top hm.enorm.lintegral_prod_right' hfin] with t ht
  exact ⟨(hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ht⟩

/-- **Finite combinations of translates of `P_l`**:
`‖∑ c_i P_l(· + w_i)‖_{L¹} ≤ ∫_0^1 s^n ‖∑ c_i ∂_l Φ(s, · + w_i)‖_{L¹} ds`. -/
theorem lintegral_sum_taylorKernel_le (n : ℕ) (l : List (Fin d)) (hl : l.length ≤ 2 * n + 1)
    {ι : Type*} (S : Finset ι) (c : ι → ℝ) (w : ι → Vec d) :
    ∫⁻ t, ‖∑ i ∈ S, c i * taylorKernel n l (t + w i)‖ₑ ≤
      ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ n) *
        ∫⁻ t, ‖∑ i ∈ S, c i * heatKernelDeriv s l (t + w i)‖ₑ := by
  have hae := ae_integrableOn_formula n l hl
  have hS : ∀ᵐ t : Vec d, ∀ i ∈ S, IntegrableOn
      (fun s => s ^ n * heatKernelDerivFormula l (s, t + w i)) (Ioc (0 : ℝ) 1) := by
    rw [eventually_all_finset]
    intro i _
    exact (measurePreserving_add_right volume (w i)).quasiMeasurePreserving.ae hae
  have hf := measurable_heatKernelDerivFormula (d := d) l
  have hm : Measurable fun p : Vec d × ℝ =>
      ‖p.2 ^ n * ∑ i ∈ S, c i * heatKernelDerivFormula l (p.2, p.1 + w i)‖ₑ :=
    ((measurable_snd.pow_const n).mul (Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (hf.comp (measurable_snd.prodMk
        (measurable_fst.add_const _))))).enorm
  calc ∫⁻ t, ‖∑ i ∈ S, c i * taylorKernel n l (t + w i)‖ₑ
      ≤ ∫⁻ t, ∫⁻ s in Ioc (0 : ℝ) 1,
          ‖s ^ n * ∑ i ∈ S, c i * heatKernelDerivFormula l (s, t + w i)‖ₑ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hS] with t ht
        have he : ∑ i ∈ S, c i * taylorKernel n l (t + w i) =
            ∫ s in Ioc (0 : ℝ) 1, s ^ n * ∑ i ∈ S, c i * heatKernelDerivFormula l (s, t + w i) := by
          simp_rw [taylorKernel_eq_formula, ← integral_const_mul]
          rw [← integral_finsetSum _ fun i hi => (ht i hi).const_mul (c i)]
          refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [he]
        exact enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ t,
          ‖s ^ n * ∑ i ∈ S, c i * heatKernelDerivFormula l (s, t + w i)‖ₑ :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun t => ?_
        simp_rw [← heatKernelDeriv_eq_formula hs.1]
        rw [enorm_mul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (pow_nonneg hs.1.le n)]

/-- **One difference of `P_l`**: `‖P_l(· + z) - P_l‖_{L¹} ≤ C min(1, |z|^θ)`, `θ ∈ (0, 1)`. -/
theorem exists_lintegral_taylorKernel_translate_le (n : ℕ) (l : List (Fin d))
    (hl : l.length ≤ 2 * n + 1) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Vec d,
      ∫⁻ t, ‖taylorKernel n l (t + z) - taylorKernel n l t‖ₑ ≤
        ENNReal.ofReal (C * min 1 (euclideanNorm z ^ θ)) := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_Ioc_heatKernelDeriv_translate_le (r := (n : ℝ)) l
    (by have : (l.length : ℝ) ≤ 2 * n + 1 := by exact_mod_cast hl
        linarith) hθ0 hθ1
  refine ⟨C, hC, fun z => ?_⟩
  have key := lintegral_sum_taylorKernel_le n l hl Finset.univ ![1, -1] ![z, 0]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_one_mul,
    add_zero, ← sub_eq_add_neg] at key
  refine key.trans (le_trans (le_of_eq ?_) (h z))
  simp_rw [Real.rpow_natCast]

/-- **Two differences of `P_l`**: `‖δ_z δ_y P_l‖_{L¹} ≤ C |y|^{1-ε} |z|^ε`, `ε ∈ (0, 1)`. -/
theorem exists_lintegral_taylorKernel_translate₂_le (n : ℕ) (l : List (Fin d))
    (hl : l.length ≤ 2 * n + 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y z : Vec d,
      ∫⁻ t, ‖taylorKernel n l (t + z + y) - taylorKernel n l (t + z) -
          (taylorKernel n l (t + y) - taylorKernel n l t)‖ₑ ≤
        ENNReal.ofReal (C * euclideanNorm y ^ (1 - ε) * euclideanNorm z ^ ε) := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_Ioc_heatKernelDeriv_translate₂_le (r := (n : ℝ)) l
    (by have : (l.length : ℝ) ≤ 2 * n + 1 := by exact_mod_cast hl
        linarith) hε0 hε1
  refine ⟨C, hC, fun y z => ?_⟩
  have key := lintegral_sum_taylorKernel_le n l hl Finset.univ ![1, -1, -1, 1] ![z + y, z, y, 0]
  have e : ∀ (f : Vec d → ℝ) (t : Vec d), ∑ i : Fin 4, (![1, -1, -1, 1] : Fin 4 → ℝ) i *
      f (t + (![z + y, z, y, 0] : Fin 4 → Vec d) i) =
        f (t + z + y) - f (t + z) - (f (t + y) - f t) := fun f t => by
    simp [Fin.sum_univ_four, add_assoc]
    ring
  calc _ = ∫⁻ t, ‖∑ i : Fin 4, (![1, -1, -1, 1] : Fin 4 → ℝ) i *
        taylorKernel n l (t + (![z + y, z, y, 0] : Fin 4 → Vec d) i)‖ₑ :=
        lintegral_congr fun t => by rw [e (taylorKernel n l) t]
    _ ≤ _ := key
    _ = _ := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
        rw [Real.rpow_natCast]
        exact congrArg _ (lintegral_congr fun t => by rw [e (heatKernelDeriv s l) t])
    _ ≤ _ := h y z

/-! ## The shear representation -/

/-- The dual operator `Tκ(x) = ∫ (κ(x, b) - κ(b, x)) db`. -/
def dualOp (κ : Vec d × Vec d → ℝ) (x : Vec d) : ℝ := ∫ b, (κ (x, b) - κ (b, x))

theorem gagliardoDual_eq_dualOp (β q : ℝ) (H : Vec d × Vec d → ℝ) :
    gagliardoDual β q H = dualOp (gagliardoWeight β q H) := rfl

/-- The sections of a continuous `κ` with compact support are uniformly in `L¹`. -/
theorem exists_lintegral_section_le {κ : Vec d × Vec d → ℝ} (hκ : Continuous κ)
    (hκc : HasCompactSupport κ) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ (∀ a, ∫⁻ b, ‖κ (a, b)‖ₑ ≤ M) ∧ ∀ b, ∫⁻ a, ‖κ (a, b)‖ₑ ≤ M := by
  obtain ⟨B, hB⟩ := hκ.bounded_above_of_compact_support hκc
  obtain ⟨R, hR⟩ := hκc.isCompact.isBounded.subset_closedBall 0
  refine ⟨ENNReal.ofReal B * volume (Metric.closedBall (0 : Vec d) R),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne, ?_, ?_⟩
  · intro a
    calc ∫⁻ b, ‖κ (a, b)‖ₑ ≤ ∫⁻ b, (Metric.closedBall (0 : Vec d) R).indicator
          (fun _ => ENNReal.ofReal B) b := by
          refine lintegral_mono fun b => ?_
          by_cases hb : (a, b) ∈ tsupport κ
          · have hb' : b ∈ Metric.closedBall (0 : Vec d) R := by
              have := hR hb
              rw [Metric.mem_closedBall, dist_zero_right] at this ⊢
              exact (norm_snd_le (a, b)).trans this
            rw [indicator_of_mem hb', ← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hB _)
          · rw [image_eq_zero_of_notMem_tsupport hb, enorm_zero]; exact zero_le
      _ = _ := by rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const, mul_comm]
  · intro b
    calc ∫⁻ a, ‖κ (a, b)‖ₑ ≤ ∫⁻ a, (Metric.closedBall (0 : Vec d) R).indicator
          (fun _ => ENNReal.ofReal B) a := by
          refine lintegral_mono fun a => ?_
          by_cases ha : (a, b) ∈ tsupport κ
          · have ha' : a ∈ Metric.closedBall (0 : Vec d) R := by
              have := hR ha
              rw [Metric.mem_closedBall, dist_zero_right] at this ⊢
              exact (norm_fst_le (a, b)).trans this
            rw [indicator_of_mem ha', ← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hB _)
          · rw [image_eq_zero_of_notMem_tsupport ha, enorm_zero]; exact zero_le
      _ = _ := by rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const, mul_comm]

/-- `(a, b) ↦ K(x - a) κ(a, b)` and `(a, b) ↦ K(x - b) κ(a, b)` are integrable. -/
theorem integrable_kernel_mul_section {K : Vec d → ℝ} (hK : Integrable K) (hKm : Measurable K)
    {κ : Vec d × Vec d → ℝ} (hκ : Continuous κ) (hκc : HasCompactSupport κ) (x : Vec d) :
    Integrable (fun p : Vec d × Vec d => K (x - p.1) * κ p) (volume.prod volume) ∧
      Integrable (fun p : Vec d × Vec d => K (x - p.2) * κ p) (volume.prod volume) := by
  obtain ⟨M, hM, h1, h2⟩ := exists_lintegral_section_le hκ hκc
  have hK1 : ∫⁻ a, ‖K (x - a)‖ₑ ≠ ⊤ := by
    rw [lintegral_sub_left_eq_self (fun a => ‖K a‖ₑ) x]; exact hK.2.ne
  have hm1 : Measurable fun p : Vec d × Vec d => K (x - p.1) * κ p :=
    (hKm.comp (measurable_const.sub measurable_fst)).mul hκ.measurable
  have hm2 : Measurable fun p : Vec d × Vec d => K (x - p.2) * κ p :=
    (hKm.comp (measurable_const.sub measurable_snd)).mul hκ.measurable
  constructor
  · refine ⟨hm1.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hm1.enorm.aemeasurable]
    refine lt_of_le_of_lt (b := ∫⁻ a, ‖K (x - a)‖ₑ * M) (lintegral_mono fun a => ?_) ?_
    · simp only [enorm_mul]
      rw [lintegral_const_mul' _ _ enorm_ne_top]
      exact mul_le_mul' le_rfl (h1 a)
    · rw [lintegral_mul_const' _ _ hM]; exact ENNReal.mul_lt_top hK1.lt_top hM.lt_top
  · refine ⟨hm2.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hm2.enorm.aemeasurable]
    refine lt_of_le_of_lt (b := ∫⁻ b, ‖K (x - b)‖ₑ * M) (lintegral_mono fun b => ?_) ?_
    · simp only [enorm_mul]
      rw [lintegral_const_mul' _ _ enorm_ne_top]
      exact mul_le_mul' le_rfl (h2 b)
    · rw [lintegral_mul_const' _ _ hM]; exact ENNReal.mul_lt_top hK1.lt_top hM.lt_top

/-- **`K ∗ Tκ = ∫∫ (K(x - a) - K(x - b)) κ(a, b)`**. -/
theorem kconv_dualOp_eq {K : Vec d → ℝ} (hK : Integrable K) (hKm : Measurable K)
    {κ : Vec d × Vec d → ℝ} (hκ : Continuous κ) (hκc : HasCompactSupport κ) (x : Vec d) :
    kconv K (dualOp κ) x =
      ∫ p, (K (x - p.1) - K (x - p.2)) * κ p ∂(volume.prod volume) := by
  obtain ⟨M, hM, h1, h2⟩ := exists_lintegral_section_le hκ hκc
  obtain ⟨hI1, hI2⟩ := integrable_kernel_mul_section hK hKm hκ hκc x
  have hI2' : Integrable (fun p : Vec d × Vec d => K (x - p.1) * κ p.swap)
      (volume.prod volume) := hI2.swap
  have hsec : ∀ a, Integrable (fun b => κ (a, b)) ∧ Integrable (fun b => κ (b, a)) := fun a =>
    ⟨⟨(hκ.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable,
      (h1 a).trans_lt hM.lt_top⟩,
     ⟨(hκ.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable,
      (h2 a).trans_lt hM.lt_top⟩⟩
  rw [kconv_apply]
  calc ∫ a, K (x - a) * dualOp κ a
      = ∫ a, ∫ b, (K (x - (a, b).1) * κ (a, b) - K (x - (a, b).1) * κ (a, b).swap) := by
        refine integral_congr_ae (Eventually.of_forall fun a => ?_)
        simp only [dualOp, Prod.swap_prod_mk]
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun b => by simp only; ring)
    _ = ∫ p, (K (x - p.1) * κ p - K (x - p.1) * κ p.swap) ∂(volume.prod volume) :=
        (integral_prod _ (hI1.sub hI2')).symm
    _ = (∫ p, K (x - p.1) * κ p ∂(volume.prod volume)) -
          ∫ p, K (x - p.1) * κ p.swap ∂(volume.prod volume) := integral_sub hI1 hI2'
    _ = (∫ p, K (x - p.1) * κ p ∂(volume.prod volume)) -
          ∫ p, K (x - p.2) * κ p ∂(volume.prod volume) := by
        congr 1
        exact integral_prod_swap (fun p : Vec d × Vec d => K (x - p.2) * κ p)
    _ = _ := by
        rw [← integral_sub hI1 hI2]
        exact integral_congr_ae (Eventually.of_forall fun p => by simp only; ring)

/-- The shear `(a, y) ↦ (a, a + y)` in lower integrals. -/
theorem lintegral_prod_shear {f : Vec d × Vec d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(volume.prod volume) = ∫⁻ y, ∫⁻ a, f (a, a + y) := by
  have hg : Measurable fun a : Vec d × Vec d => f (a.1, a.1 + a.2) :=
    hf.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))
  rw [← (measurePreserving_prod_add (μ := (volume : Measure (Vec d)))
    (ν := (volume : Measure (Vec d)))).lintegral_comp hf,
    lintegral_prod_symm _ hg.aemeasurable]

/-- **The pointwise bound for `K ∗ Tκ`**. -/
theorem enorm_kconv_dualOp_le {K : Vec d → ℝ} (hK : Integrable K) (hKm : Measurable K)
    {κ : Vec d × Vec d → ℝ} (hκ : Continuous κ) (hκc : HasCompactSupport κ) (x : Vec d) :
    ‖kconv K (dualOp κ) x‖ₑ ≤
      ∫⁻ y, ∫⁻ a, ‖K (x - a) - K (x - a - y)‖ₑ * ‖κ (a, a + y)‖ₑ := by
  rw [kconv_dualOp_eq hK hKm hκ hκc x]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  have hm : Measurable fun p : Vec d × Vec d => ‖(K (x - p.1) - K (x - p.2)) * κ p‖ₑ :=
    (((hKm.comp (measurable_const.sub measurable_fst)).sub
      (hKm.comp (measurable_const.sub measurable_snd))).mul hκ.measurable).enorm
  rw [lintegral_prod_shear hm]
  refine lintegral_congr fun y => lintegral_congr fun a => ?_
  rw [enorm_mul, sub_add_eq_sub_sub]

/-- **The pointwise bound for the differences of `K ∗ Tκ`**. -/
theorem enorm_kconv_dualOp_sub_le {K : Vec d → ℝ} (hK : Integrable K) (hKm : Measurable K)
    {κ : Vec d × Vec d → ℝ} (hκ : Continuous κ) (hκc : HasCompactSupport κ) (x z : Vec d) :
    ‖kconv K (dualOp κ) (x + z) - kconv K (dualOp κ) x‖ₑ ≤
      ∫⁻ y, ∫⁻ a, ‖K (x - a + z) - K (x - a - y + z) - (K (x - a) - K (x - a - y))‖ₑ *
        ‖κ (a, a + y)‖ₑ := by
  obtain ⟨hA1, hA2⟩ := integrable_kernel_mul_section hK hKm hκ hκc (x + z)
  obtain ⟨hB1, hB2⟩ := integrable_kernel_mul_section hK hKm hκ hκc x
  rw [kconv_dualOp_eq hK hKm hκ hκc, kconv_dualOp_eq hK hKm hκ hκc,
    ← integral_sub ((hA1.sub hA2).congr (Eventually.of_forall fun p => by
        simp only [Pi.sub_apply]; ring))
      ((hB1.sub hB2).congr (Eventually.of_forall fun p => by simp only [Pi.sub_apply]; ring))]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  have hm : ∀ w : Vec d, Measurable fun p : Vec d × Vec d => K (w - p.1) - K (w - p.2) :=
    fun w => (hKm.comp (measurable_const.sub measurable_fst)).sub
      (hKm.comp (measurable_const.sub measurable_snd))
  have hm' : Measurable fun p : Vec d × Vec d =>
      ‖(K (x + z - p.1) - K (x + z - p.2)) * κ p - (K (x - p.1) - K (x - p.2)) * κ p‖ₑ :=
    (((hm (x + z)).mul hκ.measurable).sub ((hm x).mul hκ.measurable)).enorm
  rw [lintegral_prod_shear hm']
  refine lintegral_congr fun y => lintegral_congr fun a => ?_
  dsimp only
  rw [← sub_mul, enorm_mul, show x + z - a = x - a + z by abel,
    show x + z - (a + y) = x - a - y + z by abel, show x - (a + y) = x - a - y by abel]

/-! ## Minkowski and Young -/

/-- **Minkowski and Young** (Young: main's `lintegral_conv_rpow_le`):
`‖∫_y ∫_a E(· - a, y) k(a, y)‖_{L^p}
≤ ∫_y ‖E(·, y)‖_{L¹} ‖k(·, y)‖_{L^p}`, in `[0, ∞]`. -/
theorem lintegral_conv_family_le {p : ℝ} (hp : 1 < p) {E k : Vec d → Vec d → ℝ≥0∞}
    (hE : Measurable (Function.uncurry E)) (hk : Measurable (Function.uncurry k)) :
    (∫⁻ x, (∫⁻ y, ∫⁻ a, E (x - a) y * k a y) ^ p) ^ (1 / p) ≤
      ∫⁻ y, (∫⁻ t, E t y) * (∫⁻ a, k a y ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hF : Measurable (Function.uncurry fun x y => ∫⁻ a, E (x - a) y * k a y) := by
    refine Measurable.lintegral_prod_right' (f := fun q : (Vec d × Vec d) × Vec d =>
      E (q.1.1 - q.2) q.1.2 * k q.2 q.1.2) ?_
    exact (hE.comp ((measurable_fst.fst.sub measurable_snd).prodMk measurable_fst.snd)).mul
      (hk.comp (measurable_snd.prodMk measurable_fst.snd))
  refine (lintegral_rpow_lintegral_le hp.le hF).trans (lintegral_mono fun y => ?_)
  -- Young's inequality of main
  have hEy : Measurable fun t => E t y := hE.comp (measurable_id.prodMk measurable_const)
  have hky : Measurable fun a => k a y := hk.comp (measurable_id.prodMk measurable_const)
  refine (ENNReal.rpow_le_rpow (lintegral_conv_rpow_le hp hEy hky) (by positivity)).trans
    (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

end QSH
