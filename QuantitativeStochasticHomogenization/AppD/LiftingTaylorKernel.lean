import QuantitativeStochasticHomogenization.AppD.LiftingKernelBounds
import QuantitativeStochasticHomogenization.AppD.LiftingObservationInteger

/-!
# Appendix D, the observation of Proposition D.5, `α ∉ ℕ`: the Taylor remainder as a test

Part of the filled gap d5l, conjunct F (`α = m + β`, `β ∈ (0, 1)`) of `liftingObservation_statement`
(AKM.txt 30018-30020; FILL ROUTE check lc-chk2 d5l: SOUND), step 3 of the route.

In (D.21) to order `n + 1` (`distribPairing_eq_taylor`), the remainder
`∫_0^1 (-s)^n/n! ∫ (∂_v Φ(s) ∗ u) Δ^{n+1} g ds` is written as `∑_o ± ∫ u ∂_{A_o} Ψ_o` with ONE
kernel: `Ψ_o = P ∗ ∂_{B_o} g`, `P = ∫_0^1 s^n Φ(s, ·) ds` (`taylorKernel n []`), where
`L_o = o o v` (the doubled word of `o : Fin (n+1) → Fin d`, then `v`), `A_o` its first `k` letters
and `B_o` the others (`distribPairing_eq_taylor_kernel`). The steps:
* `taylorKernel n l = ∫_0^1 s^n ∂_l Φ(s) ds` is measurable, and in `L¹` for `|l| ≤ 2n + 1`
  (`lintegral_enorm_taylorKernel_le`, with the bounds of `LiftingKernelBounds`);
* Fubini twice: `∫ u (K ∗ ψ) = ∫ K(t) ∫ u ψ(· - t) dt` for `K ∈ L¹` (`integral_mul_kconv_eq`), and
  `∫ u (P ∗ ψ) = ∫_0^1 s^n ∫ u (Φ(s) ∗ ψ) ds` (`integral_mul_kconv_taylorKernel`);
* `∂_A (P ∗ ψ) = P ∗ ∂_A ψ` for `P ∈ L¹_loc`, `ψ ∈ C_c^∞` (`foldr_coordinateDerivative_kconv`),
  in `L^p` (`memLp_foldr_kconv_taylorKernel`);
* `P ∗ ∂_l χ = P_{l̄} ∗ χ` (`kconv_taylorKernel_foldr`).
-/

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology Nat

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The Taylor kernels** `P_l = ∫_0^1 s^n ∂_l Φ(s, ·) ds`; `P = P_[]`. -/
def taylorKernel (n : ℕ) (l : List (Fin d)) (x : Vec d) : ℝ :=
  ∫ s in Ioc (0 : ℝ) 1, s ^ n * heatKernelDeriv s l x

/-- The kernel with the measurable formula for `∂_l Φ` in place of `∂_l Φ`. -/
theorem taylorKernel_eq_formula (n : ℕ) (l : List (Fin d)) (x : Vec d) :
    taylorKernel n l x = ∫ s in Ioc (0 : ℝ) 1, s ^ n * heatKernelDerivFormula l (s, x) :=
  setIntegral_congr_fun measurableSet_Ioc fun s hs => by
    rw [heatKernelDeriv_eq_formula hs.1]

theorem measurable_formula_mul (n : ℕ) (l : List (Fin d)) :
    Measurable fun p : Vec d × ℝ => p.2 ^ n * heatKernelDerivFormula l (p.2, p.1) :=
  (measurable_snd.pow_const n).mul
    ((measurable_heatKernelDerivFormula l).comp (measurable_snd.prodMk measurable_fst))

theorem measurable_taylorKernel (n : ℕ) (l : List (Fin d)) :
    Measurable (taylorKernel (d := d) n l) := by
  have h : taylorKernel (d := d) n l =
      fun x => ∫ s in Ioc (0 : ℝ) 1, s ^ n * heatKernelDerivFormula l (s, x) :=
    funext (taylorKernel_eq_formula n l)
  rw [h]
  exact (StronglyMeasurable.integral_prod_right
    (f := fun (x : Vec d) (s : ℝ) => s ^ n * heatKernelDerivFormula l (s, x))
    (measurable_formula_mul n l).stronglyMeasurable).measurable

/-- `‖P_l‖_{L¹} ≤ ∫_0^1 s^n ‖∂_l Φ(s)‖_{L¹} ds`. -/
theorem lintegral_enorm_taylorKernel_le (n : ℕ) (l : List (Fin d)) :
    ∫⁻ x, ‖taylorKernel n l x‖ₑ ≤
      ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ n) * ∫⁻ x, ‖heatKernelDeriv s l x‖ₑ := by
  calc ∫⁻ x, ‖taylorKernel n l x‖ₑ
      ≤ ∫⁻ x, ∫⁻ s in Ioc (0 : ℝ) 1, ‖s ^ n * heatKernelDerivFormula l (s, x)‖ₑ := by
        refine lintegral_mono fun x => ?_
        rw [taylorKernel_eq_formula]
        exact enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ x, ‖s ^ n * heatKernelDerivFormula l (s, x)‖ₑ :=
        lintegral_lintegral_swap (measurable_formula_mul n l).enorm.aemeasurable
    _ = _ := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        rw [enorm_mul, ← heatKernelDeriv_eq_formula hs.1, Real.enorm_eq_ofReal_abs,
          abs_of_nonneg (pow_nonneg hs.1.le n)]

/-- **`P_l ∈ L¹`** for `|l| ≤ 2n + 1`. -/
theorem integrable_taylorKernel (n : ℕ) (l : List (Fin d)) (hl : l.length ≤ 2 * n + 1) :
    Integrable (taylorKernel (d := d) n l) := by
  refine ⟨(measurable_taylorKernel n l).aestronglyMeasurable, ?_⟩
  obtain ⟨C, -, hC⟩ := exists_lintegral_Ioc_heatKernelDeriv_le (r := (n : ℝ)) l
    (by have : (l.length : ℝ) ≤ 2 * n + 1 := by exact_mod_cast hl
        linarith)
  refine lt_of_le_of_lt ((lintegral_enorm_taylorKernel_le n l).trans ?_)
    (ENNReal.ofReal_lt_top (r := C))
  simp_rw [← Real.rpow_natCast]
  exact hC

/-! ## Fubini -/

/-- `(∫ |u|^p)^{1/p} < ∞` for `u ∈ L^p`. -/
theorem lintegral_rpow_one_div_ne_top {p : ℝ} (hp : 0 < p) {u : Vec d → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) volume) : (∫⁻ x, ‖u x‖ₑ ^ p) ^ (1 / p) ≠ ⊤ := by
  have h := hu.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    hu.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le] at h
  exact h.ne

/-- **Hölder's inequality against a translate**. -/
theorem lintegral_enorm_mul_translate_le {p q : ℝ} (hpq : p.HolderConjugate q) {u ψ : Vec d → ℝ}
    (hu : AEStronglyMeasurable u volume) (hψ : Measurable ψ) (t : Vec d) :
    ∫⁻ x, ‖u x‖ₑ * ‖ψ (x - t)‖ₑ ≤
      (∫⁻ x, ‖u x‖ₑ ^ p) ^ (1 / p) * (∫⁻ x, ‖ψ x‖ₑ ^ q) ^ (1 / q) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hu.enorm
    (hψ.comp (measurable_id.sub_const t)).enorm.aemeasurable
  simp only [Pi.mul_apply, Function.comp_apply, id] at h
  rwa [lintegral_sub_right_eq_self (fun x => ‖ψ x‖ₑ ^ q) t] at h

/-- **Fubini for a kernel in `L¹`**: `∫ u (K ∗ ψ) = ∫ K(t) ∫ u(x) ψ(x - t) dx dt`. -/
theorem integral_mul_kconv_eq {q : ℝ} (hq : 1 < q) {u : Vec d → ℝ}
    (hu : MemLp u (ENNReal.ofReal q) volume) {K : Vec d → ℝ} (hK : Integrable K)
    (hKm : Measurable K) {ψ : Vec d → ℝ} (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) :
    ∫ x, u x * kconv K ψ x = ∫ t, K t * ∫ x, u x * ψ (x - t) := by
  have hpq : q.HolderConjugate (q / (q - 1)) := Real.HolderConjugate.conjExponent hq
  have hψL : MemLp ψ (ENNReal.ofReal (q / (q - 1))) volume := hψ.memLp_of_hasCompactSupport hcψ
  set A := (∫⁻ x, ‖u x‖ₑ ^ q) ^ (1 / q) * (∫⁻ x, ‖ψ x‖ₑ ^ (q / (q - 1))) ^ (1 / (q / (q - 1)))
    with hAdef
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top (lintegral_rpow_one_div_ne_top hpq.pos hu)
    (lintegral_rpow_one_div_ne_top hpq.symm.pos hψL)
  set F : Vec d × Vec d → ℝ := fun p => u p.1 * (K p.2 * ψ (p.1 - p.2)) with hF
  have hFm : AEStronglyMeasurable F (volume.prod volume) :=
    hu.aestronglyMeasurable.comp_fst.mul ((hKm.comp measurable_snd).aestronglyMeasurable.mul
      (hψ.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable)
  have hFi : Integrable F (volume.prod volume) := by
    refine ⟨hFm, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hFm.enorm]
    refine lt_of_le_of_lt (b := ∫⁻ t, ‖K t‖ₑ * A) (lintegral_mono fun t => ?_) ?_
    · simp only [hF, enorm_mul]
      simp_rw [mul_left_comm _ ‖K t‖ₑ]
      rw [lintegral_const_mul' _ _ enorm_ne_top]
      exact mul_le_mul' le_rfl
        (lintegral_enorm_mul_translate_le hpq hu.aestronglyMeasurable hψ.measurable t)
    · rw [lintegral_mul_const' _ _ hA]
      exact ENNReal.mul_lt_top hK.2 hA.lt_top
  calc ∫ x, u x * kconv K ψ x = ∫ x, ∫ t, F (x, t) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hF, kconv, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        exact (integral_const_mul _ _).symm
    _ = ∫ t, ∫ x, F (x, t) := by rw [← integral_prod _ hFi, integral_prod_symm _ hFi]
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only [hF]
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only
        ring

/-- **Fubini in time**: for `w` bounded and `|l| ≤ 2n + 1`,
`∫ P_l w = ∫_0^1 s^n ∫ ∂_l Φ(s) w ds`, and the time integrand is integrable on `(0, 1]`. -/
theorem integral_taylorKernel_mul_eq (n : ℕ) (l : List (Fin d)) (hl : l.length ≤ 2 * n + 1)
    {w : Vec d → ℝ} (hw : AEStronglyMeasurable w volume) {B : ℝ} (hB : ∀ t, |w t| ≤ B) :
    IntegrableOn (fun s => s ^ n * ∫ t, heatKernelDeriv s l t * w t) (Ioc (0 : ℝ) 1) ∧
      ∫ t, taylorKernel n l t * w t =
        ∫ s in Ioc (0 : ℝ) 1, s ^ n * ∫ t, heatKernelDeriv s l t * w t := by
  set G : Vec d × ℝ → ℝ := fun p => p.2 ^ n * heatKernelDerivFormula l (p.2, p.1) * w p.1
    with hG
  have hGm : AEStronglyMeasurable G (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
    (measurable_formula_mul n l).aestronglyMeasurable.mul hw.comp_fst
  obtain ⟨C, -, hC⟩ := exists_lintegral_Ioc_heatKernelDeriv_le (r := (n : ℝ)) l
    (by have : (l.length : ℝ) ≤ 2 * n + 1 := by exact_mod_cast hl
        linarith)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hGi : Integrable G (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    refine ⟨hGm, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hGm.enorm]
    refine lt_of_le_of_lt (b := ∫⁻ s in Ioc (0 : ℝ) 1, (ENNReal.ofReal (s ^ (n : ℝ)) *
      ∫⁻ t, ‖heatKernelDeriv s l t‖ₑ) * ENNReal.ofReal B)
      (setLIntegral_mono' measurableSet_Ioc fun s hs => ?_) ?_
    · calc ∫⁻ t, ‖G (t, s)‖ₑ
          ≤ ∫⁻ t, ENNReal.ofReal (s ^ (n : ℝ)) * ‖heatKernelDeriv s l t‖ₑ * ENNReal.ofReal B := by
            refine lintegral_mono fun t => ?_
            simp only [hG, enorm_mul]
            rw [← heatKernelDeriv_eq_formula hs.1, Real.rpow_natCast, Real.enorm_eq_ofReal_abs,
              abs_of_nonneg (pow_nonneg hs.1.le n), Real.enorm_eq_ofReal_abs (w t)]
            exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hB t))
        _ = _ := by
            rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    · rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top (hC.trans_lt ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
  have hint : IntegrableOn (fun s => ∫ t, G (t, s)) (Ioc (0 : ℝ) 1) := hGi.integral_prod_right
  have heq : ∀ s ∈ Ioc (0 : ℝ) 1,
      ∫ t, G (t, s) = s ^ n * ∫ t, heatKernelDeriv s l t * w t := by
    intro s hs
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [hG]
    rw [← heatKernelDeriv_eq_formula hs.1]
    ring
  refine ⟨hint.congr_fun heq measurableSet_Ioc, ?_⟩
  calc ∫ t, taylorKernel n l t * w t = ∫ t, ∫ s in Ioc (0 : ℝ) 1, G (t, s) := by
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only [hG]
        rw [taylorKernel_eq_formula, ← integral_mul_const]
    _ = ∫ s in Ioc (0 : ℝ) 1, ∫ t, G (t, s) := by
        rw [← integral_prod _ hGi, integral_prod_symm _ hGi]
    _ = _ := setIntegral_congr_fun measurableSet_Ioc heq

/-- `w(t) = ∫ u(x) ψ(x - t) dx` is measurable and bounded by Hölder. -/
theorem integral_mul_translate_bound {q : ℝ} (hq : 1 < q) {u : Vec d → ℝ}
    (hu : MemLp u (ENNReal.ofReal q) volume) {ψ : Vec d → ℝ} (hψ : Continuous ψ)
    (hcψ : HasCompactSupport ψ) :
    AEStronglyMeasurable (fun t => ∫ x, u x * ψ (x - t)) volume ∧
      ∃ B : ℝ, ∀ t, |∫ x, u x * ψ (x - t)| ≤ B := by
  have hpq : q.HolderConjugate (q / (q - 1)) := Real.HolderConjugate.conjExponent hq
  have hψL : MemLp ψ (ENNReal.ofReal (q / (q - 1))) volume := hψ.memLp_of_hasCompactSupport hcψ
  set A := (∫⁻ x, ‖u x‖ₑ ^ q) ^ (1 / q) * (∫⁻ x, ‖ψ x‖ₑ ^ (q / (q - 1))) ^ (1 / (q / (q - 1)))
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top (lintegral_rpow_one_div_ne_top hpq.pos hu)
    (lintegral_rpow_one_div_ne_top hpq.symm.pos hψL)
  refine ⟨AEStronglyMeasurable.integral_prod_right'
    (f := fun p : Vec d × Vec d => u p.2 * ψ (p.2 - p.1))
    (hu.aestronglyMeasurable.comp_snd.mul
      (hψ.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable),
    A.toReal, fun t => ?_⟩
  rw [← Real.norm_eq_abs, ← toReal_enorm]
  refine ENNReal.toReal_mono hA ((enorm_integral_le_lintegral_enorm _).trans ?_)
  simp_rw [enorm_mul]
  exact lintegral_enorm_mul_translate_le hpq hu.aestronglyMeasurable hψ.measurable t

/-- **`∫ u (P ∗ ψ) = ∫_0^1 s^n ∫ u (Φ(s) ∗ ψ) ds`**, and the time integrand is integrable. -/
theorem integral_mul_kconv_taylorKernel {q : ℝ} (hq : 1 < q) {u : Vec d → ℝ}
    (hu : MemLp u (ENNReal.ofReal q) volume) (n : ℕ) {ψ : Vec d → ℝ} (hψ : Continuous ψ)
    (hcψ : HasCompactSupport ψ) :
    IntegrableOn (fun s => s ^ n * ∫ x, u x * heatSmooth s ψ x) (Ioc (0 : ℝ) 1) ∧
      ∫ x, u x * kconv (taylorKernel n []) ψ x =
        ∫ s in Ioc (0 : ℝ) 1, s ^ n * ∫ x, u x * heatSmooth s ψ x := by
  obtain ⟨hwm, B, hB⟩ := integral_mul_translate_bound hq hu hψ hcψ
  obtain ⟨hI, hE⟩ := integral_taylorKernel_mul_eq n [] (by simp) hwm hB
  have hs : ∀ s ∈ Ioc (0 : ℝ) 1, s ^ n * ∫ t, heatKernelDeriv s [] t * ∫ x, u x * ψ (x - t) =
      s ^ n * ∫ x, u x * heatSmooth s ψ x := by
    intro s hs
    show _ = s ^ n * ∫ x, u x * kconv (euclideanHeatKernel s) ψ x
    rw [integral_mul_kconv_eq hq hu (integrable_euclideanHeatKernel hs.1)
      (continuous_euclideanHeatKernel s).measurable hψ hcψ]
    rfl
  refine ⟨hI.congr_fun hs measurableSet_Ioc, ?_⟩
  rw [integral_mul_kconv_eq hq hu (integrable_taylorKernel n [] (by simp))
    (measurable_taylorKernel n []) hψ hcψ, hE]
  exact setIntegral_congr_fun measurableSet_Ioc hs

/-! ## Derivatives -/

/-- **`∂_A (K ∗ ψ) = K ∗ ∂_A ψ`** for `K ∈ L¹_loc` and `ψ ∈ C_c^∞`. -/
theorem foldr_coordinateDerivative_kconv {K : Vec d → ℝ} (hK : LocallyIntegrable K volume)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (A : List (Fin d)) :
    A.foldr coordinateDerivative (kconv K ψ) = kconv K (A.foldr coordinateDerivative ψ) := by
  induction A with
  | nil => rfl
  | cons j A ih =>
    rw [List.foldr_cons, List.foldr_cons, ih]
    have h := foldr_coordinateDerivative_smooth hψ hcψ A
    exact coordinateDerivative_kconv hK ⟨h.1, h.2⟩ j

/-- `K ∗ ψ` is smooth for `K ∈ L¹_loc` and `ψ ∈ C_c^∞`. -/
theorem contDiff_kconv {K : Vec d → ℝ} (hK : LocallyIntegrable K volume) {ψ : Vec d → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) : ContDiff ℝ ∞ (kconv K ψ) :=
  hcψ.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hK hψ

/-! ## The remainder -/

/-- **(D.21) with the remainder as tests against `u`**: for `u ∈ L^q`, a test `g`, a word `v` and
`n, k ∈ ℕ`, with `L_o = o o v`, `A_o` its first `k` letters and `B_o` the others,
`⟨∂^v u, g⟩ = ∑_{j ≤ n} (-1)^j/j! ∫ (∂^v Φ(1) ∗ u) Δ^j g
  - (-1)^{n+|v|}/n! ∑_o ∫ u ∂_{A_o} (P ∗ ∂_{B_o} g)`, `P = ∫_0^1 s^n Φ(s) ds`. -/
theorem distribPairing_eq_taylor_kernel {q : ℝ} (hq : 1 < q) {u : Vec d → ℝ}
    (hu : MemLp u (ENNReal.ofReal q) volume) {g : Vec d → ℝ} (hg : ContDiff ℝ ∞ g)
    (hcg : HasCompactSupport g) (v : List (Fin d)) (n k : ℕ) :
    distribPairing {v} (fun _ => u) g =
      (∑ j ∈ Finset.range (n + 1), (-1) ^ j / (j ! : ℝ) *
        ∫ x, distribHeatFlow {v} (fun _ => u) 1 x * iterLaplacian j g x) -
      (-1) ^ (n + v.length) / (n ! : ℝ) * ∑ o : Fin (n + 1) → Fin d,
        ∫ x, u x * ((doubledList o ++ v).take k).foldr coordinateDerivative
          (kconv (taylorKernel n []) (((doubledList o ++ v).drop k).foldr coordinateDerivative g))
          x := by
  have hf : ∀ l ∈ ({v} : Finset (List (Fin d))), MemLp ((fun _ => u) l) (ENNReal.ofReal q)
      volume := fun _ _ => hu
  rw [distribPairing_eq_taylor hq hf hg hcg n]
  congr 1
  have hPl : LocallyIntegrable (taylorKernel (d := d) n []) volume :=
    (integrable_taylorKernel n [] (by simp)).locallyIntegrable
  have hv := foldr_coordinateDerivative_smooth hg hcg v
  set ψ : (Fin (n + 1) → Fin d) → Vec d → ℝ :=
    fun o => (doubledList o ++ v).foldr coordinateDerivative g with hψ
  have hsm : ∀ o, ContDiff ℝ ∞ (ψ o) ∧ HasCompactSupport (ψ o) := fun o =>
    foldr_coordinateDerivative_smooth hg hcg _
  -- the time integrand on `(0, 1]`
  have hpt : ∀ s ∈ Ioc (0 : ℝ) 1, (-s) ^ n / (n ! : ℝ) *
      ∫ x, distribHeatFlow {v} (fun _ => u) s x * iterLaplacian (n + 1) g x =
      (-1) ^ (n + v.length) / (n ! : ℝ) *
        ∑ o, s ^ n * ∫ x, u x * heatSmooth s (ψ o) x := by
    intro s hs
    have hU : ∀ x, distribHeatFlow {v} (fun _ => u) s x = kconv (heatKernelDeriv s v) u x :=
      fun x => by simp [distribHeatFlow]
    simp_rw [hU]
    rw [← integral_mul_heatSmooth_iterLaplacian_foldr hs.1 hq hu hg hcg (n + 1) v]
    have hsum : ∀ x, heatSmooth s (iterLaplacian (n + 1) (v.foldr coordinateDerivative g)) x =
        ∑ o, heatSmooth s (ψ o) x := by
      intro x
      rw [iterLaplacian_eq_sum hv.1 (n + 1), heatSmooth_finsetSum Finset.univ
        (fun o _ => ⟨(foldr_coordinateDerivative_smooth hv.1 hv.2 _).1.continuous,
          (foldr_coordinateDerivative_smooth hv.1 hv.2 _).2⟩) x]
      refine Finset.sum_congr rfl fun o _ => ?_
      simp only [hψ, List.foldr_append]
    simp_rw [hsum, Finset.mul_sum]
    rw [integral_finsetSum _ fun o _ => integrable_mul_heatSmooth_test hq.le hu (hsm o).1
      (hsm o).2 hs.1 hs.2, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [neg_pow, pow_add]
    ring
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_fun measurableSet_Ioc hpt,
    integral_const_mul, integral_finsetSum _ fun o _ =>
      (integral_mul_kconv_taylorKernel hq hu n (hsm o).1.continuous (hsm o).2).1]
  congr 1
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [← (integral_mul_kconv_taylorKernel hq hu n (hsm o).1.continuous (hsm o).2).2]
  have hB := foldr_coordinateDerivative_smooth hg hcg ((doubledList o ++ v).drop k)
  rw [foldr_coordinateDerivative_kconv hPl hB.1 hB.2, ← List.foldr_append, List.take_append_drop]

/-- **The derivatives of `Ψ = P ∗ ψ` are in `L^p`**:
`‖∂_A (P ∗ ψ)‖_{L^p} ≤ ‖P‖_{L¹} ‖∂_A ψ‖_{L^p}`. -/
theorem memLp_foldr_kconv_taylorKernel {p : ℝ} (hp : 1 < p) (n : ℕ) {ψ : Vec d → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (A : List (Fin d)) :
    MemLp (A.foldr coordinateDerivative (kconv (taylorKernel n []) ψ)) (ENNReal.ofReal p)
        volume ∧
      eLpNorm (A.foldr coordinateDerivative (kconv (taylorKernel n []) ψ)) (ENNReal.ofReal p)
        volume ≤ (∫⁻ z, ‖taylorKernel (d := d) n [] z‖ₑ) *
          eLpNorm (A.foldr coordinateDerivative ψ) (ENNReal.ofReal p) volume := by
  have hP := integrable_taylorKernel (d := d) n [] (by simp)
  have hA := foldr_coordinateDerivative_smooth hψ hcψ A
  rw [foldr_coordinateDerivative_kconv hP.locallyIntegrable hψ hcψ]
  exact memLp_kconv_of_memLp hp hP (measurable_taylorKernel n [])
    (hA.1.continuous.memLp_of_hasCompactSupport hA.2)

/-- **The kernels `P_γ`**: `P ∗ ∂_l χ = P_{l̄} ∗ χ` (`l̄` the reversed word) for `|l| ≤ 2n + 1` and
`χ ∈ C_c^∞`. -/
theorem kconv_taylorKernel_foldr (n : ℕ) (l : List (Fin d)) (hl : l.length ≤ 2 * n + 1)
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) (x : Vec d) :
    kconv (taylorKernel n []) (l.foldr coordinateDerivative χ) x =
      kconv (taylorKernel n l.reverse) χ x := by
  have hl' := foldr_coordinateDerivative_smooth hχ hcχ l
  obtain ⟨C₁, hC₁⟩ := hl'.1.continuous.bounded_above_of_compact_support hl'.2
  obtain ⟨C₂, hC₂⟩ := hχ.continuous.bounded_above_of_compact_support hcχ
  have hm : ∀ f : Vec d → ℝ, Continuous f →
      AEStronglyMeasurable (fun t => f (x - t)) volume := fun f hf =>
    (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  simp only [kconv, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [(integral_taylorKernel_mul_eq n [] (by simp) (hm _ hl'.1.continuous)
      (B := C₁) fun t => by rw [← Real.norm_eq_abs]; exact hC₁ _).2,
    (integral_taylorKernel_mul_eq n l.reverse (by simpa using hl) (hm _ hχ.continuous)
      (B := C₂) fun t => by rw [← Real.norm_eq_abs]; exact hC₂ _).2]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
  have h := congrFun (convolution_foldr_coordinateDerivative hχ hcχ l
    (contDiff_euclideanHeatKernel (d := d) s)) x
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul] at h
  exact congrArg (s ^ n * ·) h

end QSH
