import QuantitativeStochasticHomogenization.Ch08.Sec02.GlobalMeyersEnergyLimit

/-!
# Section 8.2, (8.17): the Steklov inequality integrated in time

Armstrong–Kuusi–Mourrat, Section 8.2, the global Meyers estimate (8.17) (AKM 19150-19162).
Filled gap: (8.17) is cited; the energy inequality up to the parabolic boundary is proved by
Steklov averaging (RULING-8-2 item 7). This file is step 3 of the route in
`GlobalMeyersEnergy.lean`, integrated over `J = (t₀, t₁) ∩ (-∞, s]`.

With `I = (t₀, t₁)`, `V` the extension of `v²` by zero outside `U × I` and `W` the extension of
`ψ²` by zero outside `U × J`:

* `integrated_steklov_le_pdz`: the inequality `ae_steklov_slice_le_pdz` integrated over `J`
  (Fubini), `(2h)⁻¹ ∫_{U × J} ψ² (v² - V(· - h)) ≤ -∑ᵢ ∫_{U × J} Φ_i G^h_i`;
* `setIntegral_translate_pdz`: the translation `τ ↦ τ + h` gives
  `∫_{U × J} ψ² V(· - h) = ∫_{U × I} W(· + h) v²`;
* `steklovDiff_le_pdz`: with `D_h = 1_{τ + h ∈ J} (ψ² - ψ(· + h)²) v² / (2h)`,
  `∫_{U × I} D_h ≤ -∑ᵢ ∫_{U × J} Φ_i G^h_i`, since `W - W(· + h) ≥ 1_{τ + h ∈ J} (ψ² - ψ(· + h)²)`
  on `U × I`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Bounded factors -/

/-- A bounded factor times an `L²` function is in `L²`. -/
theorem memLp_mul_bdd_gen_pdz {α : Type*} [MeasurableSpace α] {μ : Measure α} {χ f : α → ℝ}
    (hχ : AEStronglyMeasurable χ μ) {M : ℝ} (hχb : ∀ x, |χ x| ≤ M) (hf : MemLp f 2 μ) :
    MemLp (fun x => χ x * f x) 2 μ :=
  hf.of_le_mul (c := M) (hχ.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs (χ x)]
      exact mul_le_mul_of_nonneg_right (hχb x) (norm_nonneg _))

/-- A bounded factor times an integrable function is integrable. -/
theorem integrable_bdd_mul_pdz {α : Type*} [MeasurableSpace α] {μ : Measure α} {χ f : α → ℝ}
    (hχ : AEStronglyMeasurable χ μ) {M : ℝ} (hχb : ∀ x, |χ x| ≤ M) (hf : Integrable f μ) :
    Integrable (fun x => χ x * f x) μ :=
  (hf.norm.const_mul M).mono' (hχ.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs (χ x)]
      exact mul_le_mul_of_nonneg_right (hχb x) (norm_nonneg _))

theorem continuous_parSpaceGrad_pdz {ψ : Vec d × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (i : Fin d) :
    Continuous fun z => PDE.parSpaceGrad ψ z i := by
  unfold PDE.parSpaceGrad
  exact (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem continuous_parTimeDeriv_pdz {ψ : Vec d × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    Continuous fun z => PDE.parTimeDeriv ψ z := by
  unfold PDE.parTimeDeriv
  exact (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- `Φ_i ∈ L²(U × I)`. -/
theorem memLp_cutoffTestGrad_pdz {U : Set (Vec d)} {I : Set ℝ} (v : PDE.ParH1Function U I)
    {ψ : Vec d × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {K : ℝ}
    (hK : ∀ z, |ψ z| ≤ K ∧ |PDE.parTimeDeriv ψ z| ≤ K ∧
      PDE.vecNormSq (PDE.parSpaceGrad ψ z) ≤ K) (i : Fin d) :
    MemLp (fun z => cutoffTestGrad_pdz v.toFun v.grad ψ z i) 2
      (volume.restrict (U ×ˢ I)) := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK (0, 0)).1
  have h1 := memLp_mul_bdd_gen_pdz (χ := fun z => ψ z ^ 2) (M := K ^ 2)
    (hψ.continuous.pow 2).aestronglyMeasurable (fun z => by
      show |ψ z ^ 2| ≤ K ^ 2
      have h := (hK z).1
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_abs (ψ z), abs_nonneg (ψ z), mul_self_le_mul_self (abs_nonneg (ψ z)) h])
    (v.gradMemL2 i)
  have h2 := memLp_mul_bdd_gen_pdz (χ := fun z => 2 * ψ z * PDE.parSpaceGrad ψ z i)
    (M := 2 * (K * (K + 1)))
    ((continuous_const.mul hψ.continuous).mul
      (continuous_parSpaceGrad_pdz hψ i)).aestronglyMeasurable
    (fun z => by
      show |2 * ψ z * PDE.parSpaceGrad ψ z i| ≤ 2 * (K * (K + 1))
      rw [abs_mul, abs_mul, abs_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hK z).1
        (abs_parSpaceGrad_le_pdz (fun z => (hK z).2.2) z i) (abs_nonneg _) hK0) zero_le_two)
    v.memL2
  have e : (fun z => cutoffTestGrad_pdz v.toFun v.grad ψ z i) = fun z =>
      ψ z ^ 2 * v.grad z i + 2 * ψ z * PDE.parSpaceGrad ψ z i * v.toFun z := by
    funext z
    unfold cutoffTestGrad_pdz
    ring
  rw [e]
  exact h1.add h2

/-- `v² ψ ∂ₜψ ∈ L¹(U × I)`. -/
theorem integrableOn_sq_mul_timeDeriv_pdz {U : Set (Vec d)} {I : Set ℝ}
    (v : PDE.ParH1Function U I) {ψ : Vec d × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {K : ℝ}
    (hK : ∀ z, |ψ z| ≤ K ∧ |PDE.parTimeDeriv ψ z| ≤ K ∧
      PDE.vecNormSq (PDE.parSpaceGrad ψ z) ≤ K) :
    IntegrableOn (fun z => v.toFun z ^ 2 * ψ z * PDE.parTimeDeriv ψ z) (U ×ˢ I) := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK (0, 0)).1
  have h := integrable_bdd_mul_pdz (μ := volume.restrict (U ×ˢ I))
    (χ := fun z => ψ z * PDE.parTimeDeriv ψ z) (M := K * K)
    (hψ.continuous.mul (continuous_parTimeDeriv_pdz hψ)).aestronglyMeasurable
    (fun z => by
      show |ψ z * PDE.parTimeDeriv ψ z| ≤ K * K
      rw [abs_mul]
      exact mul_le_mul (hK z).1 (hK z).2.1 (abs_nonneg _) hK0)
    v.memL2.integrable_sq
  have e : (fun z => v.toFun z ^ 2 * ψ z * PDE.parTimeDeriv ψ z) = fun z =>
      ψ z * PDE.parTimeDeriv ψ z * v.toFun z ^ 2 := by
    funext z
    ring
  rw [e]
  exact h

theorem abs_sq_le_sq_pdz {ψ : Vec d × ℝ → ℝ} {K : ℝ} (hψK : ∀ z, |ψ z| ≤ K)
    (z : Vec d × ℝ) : |ψ z ^ 2| ≤ K ^ 2 := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hψK z) 2

/-- The translation `(x, τ) ↦ (x, τ - h)` preserves the Lebesgue measure of `ℝ^d × ℝ`. -/
theorem measurePreserving_sub_time_pdz (h : ℝ) :
    MeasurePreserving (fun z : Vec d × ℝ => (z.1, z.2 - h)) volume volume :=
  (MeasurePreserving.id (volume : Measure (Vec d))).prod (measurePreserving_sub_right volume h)

/-- `∫ f(z.1, z.2 - h) dz = ∫ f` on `ℝ^d × ℝ`. -/
theorem integral_comp_sub_time_pdz (f : Vec d × ℝ → ℝ) (h : ℝ) :
    ∫ z : Vec d × ℝ, f (z.1, z.2 - h) = ∫ z, f z := by
  let e : (Vec d × ℝ) ≃ᵐ (Vec d × ℝ) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Vec d)) (MeasurableEquiv.subRight h)
  have he : MeasurePreserving e volume volume := measurePreserving_sub_time_pdz h
  exact he.integral_comp' f

/-- `z ↦ V(z.1, z.2 - h)` is integrable, `V` the extension of `v²` by zero. -/
theorem integrableOn_sqExt_shift_pdz {U : Set (Vec d)} (hU : MeasurableSet U) {t₀ t₁ : ℝ}
    (v : PDE.ParH1Function U (Ioo t₀ t₁)) (h : ℝ) (A : Set (Vec d × ℝ)) :
    IntegrableOn (fun z => sqExt_pdz U t₀ t₁ v.toFun (z.1, z.2 - h)) A := by
  have h1 : Integrable (sqExt_pdz U t₀ t₁ v.toFun) := by
    unfold sqExt_pdz
    exact (integrable_indicator_iff (hU.prod measurableSet_Ioo)).2 v.memL2.integrable_sq
  exact ((measurePreserving_sub_time_pdz h).integrable_comp_of_integrable h1).integrableOn

/-! ## The inequality integrated over `J` -/

/-- **The integrated Steklov inequality.** For `h > 0` and `J = (t₀, t₁) ∩ (-∞, s]`:
`(2h)⁻¹ ∫_{U × J} ψ² (v² - V(· - h)) ≤ -∑ᵢ ∫_{U × J} Φ_i G^h_i`. Filled gap (AKM 19150-19162;
RULING-8-2 item 7). -/
theorem integrated_steklov_le_pdz {U : Set (Vec d)} {t₀ t₁ : ℝ} (hU : IsOpen U)
    (v : PDE.ParH1Function U (Ioo t₀ t₁)) {G : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)))
    (hdz : IsParabolicDirichletZero U t₀ t₁ v.toFun v.grad)
    (hv : IsParabolicFluxSolution U (Ioo t₀ t₁) v G)
    {ψ : Vec d × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {K : ℝ}
    (hK : ∀ z, |ψ z| ≤ K ∧ |PDE.parTimeDeriv ψ z| ≤ K ∧
      PDE.vecNormSq (PDE.parSpaceGrad ψ z) ≤ K)
    (s : ℝ) {h : ℝ} (hh : 0 < h) :
    (∫ z in U ×ˢ (Ioo t₀ t₁ ∩ Iic s), ψ z ^ 2 *
        (v.toFun z ^ 2 - sqExt_pdz U t₀ t₁ v.toFun (z.1, z.2 - h))) / (2 * h) ≤
      -∑ i, ∫ z in U ×ˢ (Ioo t₀ t₁ ∩ Iic s), cutoffTestGrad_pdz v.toFun v.grad ψ z i *
        steklovAvgST h (fluxRep_pdz U t₀ t₁ hG i) z := by
  have hJI : U ×ˢ (Ioo t₀ t₁ ∩ Iic s) ⊆ U ×ˢ Ioo t₀ t₁ :=
    prod_mono subset_rfl inter_subset_left
  have hμ : volume.restrict (U ×ˢ (Ioo t₀ t₁ ∩ Iic s)) ≤ volume.restrict (U ×ˢ Ioo t₀ t₁) :=
    Measure.restrict_mono hJI le_rfl
  have hF : IntegrableOn (fun z => ψ z ^ 2 *
      (v.toFun z ^ 2 - sqExt_pdz U t₀ t₁ v.toFun (z.1, z.2 - h)))
      (U ×ˢ (Ioo t₀ t₁ ∩ Iic s)) :=
    integrable_bdd_mul_pdz (χ := fun z => ψ z ^ 2) (M := K ^ 2)
      (hψ.continuous.pow 2).aestronglyMeasurable (abs_sq_le_sq_pdz fun z => (hK z).1)
      ((v.memL2.integrable_sq.mono_measure hμ).sub
        (integrableOn_sqExt_shift_pdz hU.measurableSet v h _))
  have hP : ∀ i, IntegrableOn (fun z => cutoffTestGrad_pdz v.toFun v.grad ψ z i *
      steklovAvgST h (fluxRep_pdz U t₀ t₁ hG i) z) (U ×ˢ (Ioo t₀ t₁ ∩ Iic s)) := fun i =>
    ((memLp_cutoffTestGrad_pdz v hψ hK i).mono_measure hμ).integrable_mul
      ((memLp_steklovAvgST (μ := (volume : Measure (Vec d)))
        (fluxRep_props_pdz hU.measurableSet hG i).1
        (fluxRep_props_pdz hU.measurableSet hG i).2.1 hh).restrict _)
  have hae := ae_restrict_of_ae_restrict_of_subset (inter_subset_left (t := Iic s))
    (ae_steklov_slice_le_pdz hU v hG hdz hv hψ hK hh)
  calc (∫ z in U ×ˢ (Ioo t₀ t₁ ∩ Iic s), ψ z ^ 2 *
        (v.toFun z ^ 2 - sqExt_pdz U t₀ t₁ v.toFun (z.1, z.2 - h))) / (2 * h)
      = ∫ t in Ioo t₀ t₁ ∩ Iic s, (∫ x in U, ψ (x, t) ^ 2 *
          (v.toFun (x, t) ^ 2 - sqExt_pdz U t₀ t₁ v.toFun (x, t - h))) / (2 * h) := by
        rw [setIntegral_prod_slices_rh hF, integral_div]
    _ ≤ ∫ t in Ioo t₀ t₁ ∩ Iic s, -∑ i, ∫ x in U,
          cutoffTestGrad_pdz v.toFun v.grad ψ (x, t) i *
            steklovAvgST h (fluxRep_pdz U t₀ t₁ hG i) (x, t) :=
        setIntegral_mono_ae_restrict ((integrableOn_slice_integral_rh hF).div_const _)
          (integrable_finsetSum _ fun i _ => integrableOn_slice_integral_rh (hP i)).neg hae
    _ = _ := by
        rw [integral_neg, integral_finsetSum _ fun i _ => integrableOn_slice_integral_rh (hP i)]
        congr 1
        exact Finset.sum_congr rfl fun i _ => (setIntegral_prod_slices_rh (hP i)).symm

/-! ## The translation in time -/

/-- The extension `W` of `ψ²` by zero outside `A`. -/
def cutW_pdz (A : Set (Vec d × ℝ)) (ψ : Vec d × ℝ → ℝ) : Vec d × ℝ → ℝ :=
  A.indicator fun w => ψ w ^ 2

theorem cutW_nonneg_pdz (A : Set (Vec d × ℝ)) (ψ : Vec d × ℝ → ℝ) (z : Vec d × ℝ) :
    0 ≤ cutW_pdz A ψ z := by
  unfold cutW_pdz
  exact indicator_nonneg (fun w _ => sq_nonneg (ψ w)) z

theorem abs_cutW_le_pdz (A : Set (Vec d × ℝ)) {ψ : Vec d × ℝ → ℝ} {K : ℝ}
    (hψK : ∀ z, |ψ z| ≤ K) (z : Vec d × ℝ) : |cutW_pdz A ψ z| ≤ K ^ 2 := by
  unfold cutW_pdz
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz]
    exact abs_sq_le_sq_pdz hψK z
  · rw [indicator_of_notMem hz, abs_zero]
    positivity

theorem measurable_cutW_pdz {A : Set (Vec d × ℝ)} (hA : MeasurableSet A)
    {ψ : Vec d × ℝ → ℝ} (hψ : Continuous ψ) : Measurable (cutW_pdz A ψ) :=
  (hψ.pow 2).measurable.indicator hA

/-- **The translation by `h` in time.** `∫_{U × J} ψ² V(· - h) = ∫_{U × I} W(· + h) u²`, with
`V = 1_{U × I} u²` and `W = 1_{U × J} ψ²`. -/
theorem setIntegral_translate_pdz {U : Set (Vec d)} (hU : MeasurableSet U) {t₀ t₁ : ℝ}
    (u ψ : Vec d × ℝ → ℝ) {J : Set ℝ} (hJ : MeasurableSet J) (h : ℝ) :
    ∫ z in U ×ˢ J, ψ z ^ 2 * sqExt_pdz U t₀ t₁ u (z.1, z.2 - h) =
      ∫ z in U ×ˢ Ioo t₀ t₁, cutW_pdz (U ×ˢ J) ψ (z.1, z.2 + h) * u z ^ 2 := by
  have hA : MeasurableSet (U ×ˢ J) := hU.prod hJ
  have hS : MeasurableSet (U ×ˢ Ioo t₀ t₁) := hU.prod measurableSet_Ioo
  rw [← integral_indicator hA, ← integral_indicator hS]
  calc ∫ z : Vec d × ℝ, (U ×ˢ J).indicator
        (fun z : Vec d × ℝ => ψ z ^ 2 * sqExt_pdz U t₀ t₁ u (z.1, z.2 - h)) z
      = ∫ z : Vec d × ℝ, (fun w : Vec d × ℝ => cutW_pdz (U ×ˢ J) ψ (w.1, w.2 + h) *
          sqExt_pdz U t₀ t₁ u w) (z.1, z.2 - h) := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [cutW_pdz, sub_add_cancel, Prod.mk.eta, indicator_mul_left]
    _ = ∫ z : Vec d × ℝ, cutW_pdz (U ×ˢ J) ψ (z.1, z.2 + h) * sqExt_pdz U t₀ t₁ u z :=
        integral_comp_sub_time_pdz (fun w : Vec d × ℝ => cutW_pdz (U ×ˢ J) ψ (w.1, w.2 + h) *
          sqExt_pdz U t₀ t₁ u w) h
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [sqExt_pdz, indicator_mul_right]

/-! ## The difference quotient of `ψ²` -/

/-- `D_h = 1_{τ + h ∈ J} (ψ² - ψ(· + h)²) u² / (2h)`. -/
def steklovDiff_pdz (J : Set ℝ) (u ψ : Vec d × ℝ → ℝ) (h : ℝ) : Vec d × ℝ → ℝ :=
  {w : Vec d × ℝ | w.2 + h ∈ J}.indicator
    fun w => (ψ w ^ 2 - ψ (w.1, w.2 + h) ^ 2) * u w ^ 2 / (2 * h)

theorem measurableSet_shift_mem_pdz {J : Set ℝ} (hJ : MeasurableSet J) (h : ℝ) :
    MeasurableSet {w : Vec d × ℝ | w.2 + h ∈ J} :=
  (measurable_snd.add_const h) hJ

theorem integrableOn_steklovDiff_pdz {U : Set (Vec d)} {I : Set ℝ} (v : PDE.ParH1Function U I)
    {J : Set ℝ} (hJ : MeasurableSet J) {ψ : Vec d × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {K : ℝ}
    (hψK : ∀ z, |ψ z| ≤ K) (h : ℝ) :
    IntegrableOn (steklovDiff_pdz J v.toFun ψ h) (U ×ˢ I) := by
  have hc : Continuous fun w : Vec d × ℝ => ψ w ^ 2 - ψ (w.1, w.2 + h) ^ 2 :=
    (hψ.continuous.pow 2).sub ((hψ.continuous.comp
      (continuous_fst.prodMk (continuous_snd.add continuous_const))).pow 2)
  have h1 := integrable_bdd_mul_pdz (μ := volume.restrict (U ×ˢ I)) hc.aestronglyMeasurable
    (M := K ^ 2 + K ^ 2) (fun w => by
      show |ψ w ^ 2 - ψ (w.1, w.2 + h) ^ 2| ≤ K ^ 2 + K ^ 2
      have a := abs_sq_le_sq_pdz hψK w
      have b := abs_sq_le_sq_pdz hψK (w.1, w.2 + h)
      rw [abs_le] at a b ⊢
      constructor <;> linarith [a.1, a.2, b.1, b.2])
    v.memL2.integrable_sq
  unfold steklovDiff_pdz
  exact (h1.div_const (2 * h)).indicator (measurableSet_shift_mem_pdz hJ h)

/-- **The lower bound by the difference quotient.** `∫_{U × I} D_h ≤ -∑ᵢ ∫_{U × J} Φ_i G^h_i`:
on `U × I`, `W - W(· + h) ≥ 1_{τ + h ∈ J} (ψ² - ψ(· + h)²)` (the part of `U × J` with
`τ + h ∉ J` is dropped, its integrand `ψ² v²` is nonnegative). Filled gap (AKM 19150-19162;
RULING-8-2 item 7). -/
theorem steklovDiff_le_pdz {U : Set (Vec d)} {t₀ t₁ : ℝ} (hU : IsOpen U)
    (v : PDE.ParH1Function U (Ioo t₀ t₁)) {G : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)))
    (hdz : IsParabolicDirichletZero U t₀ t₁ v.toFun v.grad)
    (hv : IsParabolicFluxSolution U (Ioo t₀ t₁) v G)
    {ψ : Vec d × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {K : ℝ}
    (hK : ∀ z, |ψ z| ≤ K ∧ |PDE.parTimeDeriv ψ z| ≤ K ∧
      PDE.vecNormSq (PDE.parSpaceGrad ψ z) ≤ K)
    (s : ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ z in U ×ˢ Ioo t₀ t₁, steklovDiff_pdz (Ioo t₀ t₁ ∩ Iic s) v.toFun ψ h z ≤
      -∑ i, ∫ z in U ×ˢ (Ioo t₀ t₁ ∩ Iic s), cutoffTestGrad_pdz v.toFun v.grad ψ z i *
        steklovAvgST h (fluxRep_pdz U t₀ t₁ hG i) z := by
  refine le_trans ?_ (integrated_steklov_le_pdz hU v hG hdz hv hψ hK s hh)
  have hψK : ∀ z, |ψ z| ≤ K := fun z => (hK z).1
  have hJm : MeasurableSet (Ioo t₀ t₁ ∩ Iic s) := measurableSet_Ioo.inter measurableSet_Iic
  have hA : MeasurableSet (U ×ˢ (Ioo t₀ t₁ ∩ Iic s)) := hU.measurableSet.prod hJm
  have hS : MeasurableSet (U ×ˢ Ioo t₀ t₁) := hU.measurableSet.prod measurableSet_Ioo
  have hAS : U ×ˢ (Ioo t₀ t₁ ∩ Iic s) ⊆ U ×ˢ Ioo t₀ t₁ :=
    prod_mono subset_rfl inter_subset_left
  have hμ : volume.restrict (U ×ˢ (Ioo t₀ t₁ ∩ Iic s)) ≤ volume.restrict (U ×ˢ Ioo t₀ t₁) :=
    Measure.restrict_mono hAS le_rfl
  have hv2 : IntegrableOn (fun z => v.toFun z ^ 2) (U ×ˢ Ioo t₀ t₁) := v.memL2.integrable_sq
  have hWm := measurable_cutW_pdz hA hψ.continuous
  have hshift : Measurable fun z : Vec d × ℝ => (z.1, z.2 + h) :=
    measurable_fst.prodMk (measurable_snd.add_const h)
  have i1 : IntegrableOn (fun z => ψ z ^ 2 * v.toFun z ^ 2) (U ×ˢ (Ioo t₀ t₁ ∩ Iic s)) :=
    integrable_bdd_mul_pdz (χ := fun z => ψ z ^ 2) (hψ.continuous.pow 2).aestronglyMeasurable
      (abs_sq_le_sq_pdz hψK) (Integrable.mono_measure hv2 hμ)
  have i2 : IntegrableOn (fun z => ψ z ^ 2 * sqExt_pdz U t₀ t₁ v.toFun (z.1, z.2 - h))
      (U ×ˢ (Ioo t₀ t₁ ∩ Iic s)) :=
    integrable_bdd_mul_pdz (χ := fun z => ψ z ^ 2) (hψ.continuous.pow 2).aestronglyMeasurable
      (abs_sq_le_sq_pdz hψK) (integrableOn_sqExt_shift_pdz hU.measurableSet v h _)
  have i3 : IntegrableOn (fun z => cutW_pdz (U ×ˢ (Ioo t₀ t₁ ∩ Iic s)) ψ z * v.toFun z ^ 2)
      (U ×ˢ Ioo t₀ t₁) :=
    integrable_bdd_mul_pdz hWm.aestronglyMeasurable (abs_cutW_le_pdz _ hψK) hv2
  have i4 : IntegrableOn (fun z => cutW_pdz (U ×ˢ (Ioo t₀ t₁ ∩ Iic s)) ψ (z.1, z.2 + h) *
      v.toFun z ^ 2) (U ×ˢ Ioo t₀ t₁) :=
    integrable_bdd_mul_pdz
      (χ := fun z : Vec d × ℝ => cutW_pdz (U ×ˢ (Ioo t₀ t₁ ∩ Iic s)) ψ (z.1, z.2 + h))
      (hWm.comp hshift).aestronglyMeasurable
      (fun z : Vec d × ℝ => abs_cutW_le_pdz _ hψK (z.1, z.2 + h)) hv2
  have hW1 : ∫ z in U ×ˢ (Ioo t₀ t₁ ∩ Iic s), ψ z ^ 2 * v.toFun z ^ 2 =
      ∫ z in U ×ˢ Ioo t₀ t₁, cutW_pdz (U ×ˢ (Ioo t₀ t₁ ∩ Iic s)) ψ z * v.toFun z ^ 2 := by
    have e : ∀ z, cutW_pdz (U ×ˢ (Ioo t₀ t₁ ∩ Iic s)) ψ z * v.toFun z ^ 2 =
        (U ×ˢ (Ioo t₀ t₁ ∩ Iic s)).indicator (fun z => ψ z ^ 2 * v.toFun z ^ 2) z := fun z => by
      simp only [cutW_pdz, indicator_mul_left]
    simp only [e]
    rw [setIntegral_indicator hA, inter_eq_right.2 hAS]
  have hpt : ∀ z ∈ U ×ˢ Ioo t₀ t₁, steklovDiff_pdz (Ioo t₀ t₁ ∩ Iic s) v.toFun ψ h z ≤
      (cutW_pdz (U ×ˢ (Ioo t₀ t₁ ∩ Iic s)) ψ z -
        cutW_pdz (U ×ˢ (Ioo t₀ t₁ ∩ Iic s)) ψ (z.1, z.2 + h)) * v.toFun z ^ 2 / (2 * h) := by
    intro z hz
    unfold steklovDiff_pdz
    by_cases hc : z.2 + h ∈ Ioo t₀ t₁ ∩ Iic s
    · have hs' : z.2 ≤ s := by
        have h2 : z.2 + h ≤ s := hc.2
        linarith
      have hzA : z ∈ U ×ˢ (Ioo t₀ t₁ ∩ Iic s) := ⟨hz.1, hz.2, hs'⟩
      have hzA' : (z.1, z.2 + h) ∈ U ×ˢ (Ioo t₀ t₁ ∩ Iic s) := ⟨hz.1, hc⟩
      refine le_of_eq ?_
      rw [indicator_of_mem (show z ∈ {w : Vec d × ℝ | w.2 + h ∈ Ioo t₀ t₁ ∩ Iic s} from hc)]
      unfold cutW_pdz
      rw [indicator_of_mem hzA, indicator_of_mem hzA']
    · rw [indicator_of_notMem
        (show z ∉ {w : Vec d × ℝ | w.2 + h ∈ Ioo t₀ t₁ ∩ Iic s} from hc)]
      have h0 : cutW_pdz (U ×ˢ (Ioo t₀ t₁ ∩ Iic s)) ψ (z.1, z.2 + h) = 0 := by
        unfold cutW_pdz
        exact indicator_of_notMem (fun hm => hc hm.2) _
      rw [h0, sub_zero]
      exact div_nonneg (mul_nonneg (cutW_nonneg_pdz _ _ _) (sq_nonneg _)) (by positivity)
  have i34 : IntegrableOn (fun z => (cutW_pdz (U ×ˢ (Ioo t₀ t₁ ∩ Iic s)) ψ z -
      cutW_pdz (U ×ˢ (Ioo t₀ t₁ ∩ Iic s)) ψ (z.1, z.2 + h)) * v.toFun z ^ 2 / (2 * h))
      (U ×ˢ Ioo t₀ t₁) := by
    have e : (fun z => (cutW_pdz (U ×ˢ (Ioo t₀ t₁ ∩ Iic s)) ψ z -
        cutW_pdz (U ×ˢ (Ioo t₀ t₁ ∩ Iic s)) ψ (z.1, z.2 + h)) * v.toFun z ^ 2 / (2 * h)) =
        fun z => (cutW_pdz (U ×ˢ (Ioo t₀ t₁ ∩ Iic s)) ψ z * v.toFun z ^ 2 -
          cutW_pdz (U ×ˢ (Ioo t₀ t₁ ∩ Iic s)) ψ (z.1, z.2 + h) * v.toFun z ^ 2) / (2 * h) := by
      funext z
      ring
    rw [e]
    exact (i3.sub i4).div_const _
  calc ∫ z in U ×ˢ Ioo t₀ t₁, steklovDiff_pdz (Ioo t₀ t₁ ∩ Iic s) v.toFun ψ h z
      ≤ ∫ z in U ×ˢ Ioo t₀ t₁, (cutW_pdz (U ×ˢ (Ioo t₀ t₁ ∩ Iic s)) ψ z -
          cutW_pdz (U ×ˢ (Ioo t₀ t₁ ∩ Iic s)) ψ (z.1, z.2 + h)) * v.toFun z ^ 2 / (2 * h) :=
        setIntegral_mono_on (integrableOn_steklovDiff_pdz v hJm hψ hψK h) i34 hS hpt
    _ = ((∫ z in U ×ˢ Ioo t₀ t₁, cutW_pdz (U ×ˢ (Ioo t₀ t₁ ∩ Iic s)) ψ z * v.toFun z ^ 2) -
          ∫ z in U ×ˢ Ioo t₀ t₁, cutW_pdz (U ×ˢ (Ioo t₀ t₁ ∩ Iic s)) ψ (z.1, z.2 + h) *
            v.toFun z ^ 2) / (2 * h) := by
        rw [← integral_sub i3 i4, ← integral_div]
        exact integral_congr_ae (Eventually.of_forall fun z => by beta_reduce; ring)
    _ = ((∫ z in U ×ˢ (Ioo t₀ t₁ ∩ Iic s), ψ z ^ 2 * v.toFun z ^ 2) -
          ∫ z in U ×ˢ (Ioo t₀ t₁ ∩ Iic s), ψ z ^ 2 *
            sqExt_pdz U t₀ t₁ v.toFun (z.1, z.2 - h)) / (2 * h) := by
        rw [hW1, setIntegral_translate_pdz hU.measurableSet v.toFun ψ hJm h]
    _ = _ := by
        rw [← integral_sub i1 i2]
        congr 1
        exact integral_congr_ae (Eventually.of_forall fun z => by beta_reduce; ring)

end QSH
