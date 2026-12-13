import QuantitativeStochasticHomogenization.AppD.LiftingSchurTest

/-!
# Appendix D, the observation of Proposition D.5, `α ∉ ℕ`: kernels against the dual operator

Part of the filled gap d5l, conjunct F (`α = m + β`, `β ∈ (0, 1)`) of `liftingObservation_statement`
(AKM.txt 30018-30020; FILL ROUTE check lc-chk2 d5l: SOUND), step 6 of the route (first half).

* `L¹` bounds for the differences of the kernels `P_l = ∫_0^1 s^n ∂_l Φ(s) ds`: through the
  time integral for almost every point (`lintegral_sum_taylorKernel_le`), the bounds
  `C min(1, |z|^θ)` and `C |y|^{1-ε} |z|^ε` of `LiftingKernelBounds` pass to `P_l`.
* **The shear representation**: for `K ∈ L¹`, `(K ∗ TH)(x) = ∫∫ (K(x - a) - K(x - b)) κ(a, b)`
  with `κ = gagliardoWeight β q H` (`kconv_gagliardoDual_eq`, from G2's
  `integral_gagliardoQuotient_mul_eq`); with `b = a + y` this bounds `K ∗ TH` and its differences
  by `∫_y ∫_a |D(x - a, y)| |κ(a, a + y)|` (`enorm_kconv_gagliardoDual_le`, `_sub_le`).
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

/-- **`K ∗ TH = ∫∫ (K(x - a) - K(x - b)) κ(a, b)`**, `κ = gagliardoWeight β q H`: G2's
`integral_gagliardoQuotient_mul_eq` at `G = K(x - ·)`. -/
theorem kconv_gagliardoDual_eq (β q : ℝ) {K : Vec d → ℝ} (hK : Integrable K)
    {H : Vec d × Vec d → ℝ} (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H)
    (hsupp : tsupport H ⊆ offDiagonal d) (x : Vec d) :
    kconv K (gagliardoDual β q H) x =
      ∫ p, (K (x - p.1) - K (x - p.2)) * gagliardoWeight β q H p ∂(volume.prod volume) := by
  rw [kconv_apply, ← integral_gagliardoQuotient_mul_eq β q
    (hK.comp_sub_left x).locallyIntegrable hH hHc hsupp]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [gagliardoQuotient, gagliardoWeight]
  ring

/-- The differences of `K ∗ F` are `K(· + z) - K` against `F`. -/
theorem kconv_add_sub_eq {K : Vec d → ℝ} (hK : Integrable K) {F : Vec d → ℝ}
    (hF : Continuous F) (hFc : HasCompactSupport F) (x z : Vec d) :
    kconv K F (x + z) - kconv K F x = kconv (fun t => K (t + z) - K t) F x := by
  obtain ⟨C, hC⟩ := hF.bounded_above_of_compact_support hFc
  have hI : ∀ w, Integrable fun a => K (w - a) * F a := fun w =>
    (hK.comp_sub_left w).mul_bdd hF.aestronglyMeasurable (Eventually.of_forall hC)
  rw [kconv_apply, kconv_apply, kconv_apply, ← integral_sub (hI _) (hI _)]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  simp only [show x + z - a = x - a + z by abel]
  ring

/-- The shear `(a, y) ↦ (a, a + y)` in lower integrals. -/
theorem lintegral_prod_shear {f : Vec d × Vec d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(volume.prod volume) = ∫⁻ y, ∫⁻ a, f (a, a + y) := by
  have hg : Measurable fun a : Vec d × Vec d => f (a.1, a.1 + a.2) :=
    hf.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))
  rw [← (measurePreserving_prod_add (μ := (volume : Measure (Vec d)))
    (ν := (volume : Measure (Vec d)))).lintegral_comp hf,
    lintegral_prod_symm _ hg.aemeasurable]

/-- **The pointwise bound for `K ∗ TH`**. -/
theorem enorm_kconv_gagliardoDual_le (β q : ℝ) {K : Vec d → ℝ} (hK : Integrable K)
    (hKm : Measurable K) {H : Vec d × Vec d → ℝ} (hH : ContDiff ℝ ∞ H)
    (hHc : HasCompactSupport H) (hsupp : tsupport H ⊆ offDiagonal d) (x : Vec d) :
    ‖kconv K (gagliardoDual β q H) x‖ₑ ≤
      ∫⁻ y, ∫⁻ a, ‖K (x - a) - K (x - a - y)‖ₑ * ‖gagliardoWeight β q H (a, a + y)‖ₑ := by
  rw [kconv_gagliardoDual_eq β q hK hH hHc hsupp x]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  have hm : Measurable fun p : Vec d × Vec d =>
      ‖(K (x - p.1) - K (x - p.2)) * gagliardoWeight β q H p‖ₑ :=
    (((hKm.comp (measurable_const.sub measurable_fst)).sub
      (hKm.comp (measurable_const.sub measurable_snd))).mul
      (contDiff_gagliardoWeight β q hH hsupp).continuous.measurable).enorm
  rw [lintegral_prod_shear hm]
  refine lintegral_congr fun y => lintegral_congr fun a => ?_
  rw [enorm_mul, sub_add_eq_sub_sub]

/-- **The pointwise bound for the differences of `K ∗ TH`**: the previous bound for the kernel
`K(· + z) - K`. -/
theorem enorm_kconv_gagliardoDual_sub_le (β q : ℝ) {K : Vec d → ℝ} (hK : Integrable K)
    (hKm : Measurable K) {H : Vec d × Vec d → ℝ} (hH : ContDiff ℝ ∞ H)
    (hHc : HasCompactSupport H) (hsupp : tsupport H ⊆ offDiagonal d) (x z : Vec d) :
    ‖kconv K (gagliardoDual β q H) (x + z) - kconv K (gagliardoDual β q H) x‖ₑ ≤
      ∫⁻ y, ∫⁻ a, ‖K (x - a + z) - K (x - a - y + z) - (K (x - a) - K (x - a - y))‖ₑ *
        ‖gagliardoWeight β q H (a, a + y)‖ₑ := by
  rw [kconv_add_sub_eq hK (contDiff_gagliardoDual β q hH hHc hsupp).continuous
    (hasCompactSupport_gagliardoDual β q hHc)]
  refine (enorm_kconv_gagliardoDual_le β q ((hK.comp_add_right z).sub hK)
    ((hKm.comp (measurable_id.add_const z)).sub hKm) hH hHc hsupp x).trans (le_of_eq ?_)
  refine lintegral_congr fun y => lintegral_congr fun a => ?_
  simp only [Pi.sub_apply]
  congr 2
  ring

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
