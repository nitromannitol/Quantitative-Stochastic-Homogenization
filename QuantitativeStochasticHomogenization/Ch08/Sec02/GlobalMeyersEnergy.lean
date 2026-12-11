import QuantitativeStochasticHomogenization.Ch08.Sec02.GlobalMeyersCaccioppoli
import QuantitativeStochasticHomogenization.Ch08.Sec01.FluxEnergy
import PDEFoundation.Sobolev.H1.ZeroExtension

/-!
# Section 8.2, (8.17): the energy inequality of `H¹_par,⊔` with a cutoff

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.2, the global Meyers estimate (8.17) (AKM 19150-19162).

Filled gap: (8.17) is cited; the energy inequality up to the parabolic boundary by Steklov
averaging (RULING-8-2 item 7). The target is `parabolicDirichletZeroCutoffEnergy_statement`
(`GlobalMeyersCaccioppoli.lean`): for `v ∈ H¹_par,⊔(I × U)`, `I = (t₀, t₁)`, with `∂ₜv = ∇·G`,
`G ∈ L²`, and a `C¹` function `ψ` with `ψ`, `∂ₜψ`, `∇ψ` bounded,
`∫∫_{U × (I ∩ (-∞, s])} G · ∇(ψ² v) ≤ ∫∫_{U × (I ∩ (-∞, s])} v² ψ ∂ₜψ`.

The route (backward Steklov difference, with `v` extended by zero before `t₀`):

1. the weak slice identity `∫_U v(t) ζ - ∫_U v(σ) ζ = -∫_σ^t ∫_U G · ∇ζ` (`fluxWeakSlice`) holds
   for `ζ = χ w` with `χ ∈ C¹` bounded with bounded gradient and `w ∈ H¹₀(U)`, by the smooth
   approximations of `w` (`fluxWeakSlice_h10`), and with `σ = t₀`, `v(t₀) = 0`, by the zero
   initial trace (`fluxWeakSlice_initial_h10`);
2. at almost every `t`, with `ζ = ψ(t)² v(t)` (the slices of `v` are in `H¹₀(U)`) and
   `σ = t - h`: `(v(t) - v(t - h)) v(t) ≥ ½ (v(t)² - v(t - h)²)` gives
   `-∫_U G_h(t) · ∇(ψ(t)² v(t)) ≥ (2h)⁻¹ ∫_U ψ(t)² (v(t)² - v(t - h)²)`, `G_h` the backward Steklov
   average of the zero extension of `G`;
3. integrated over `t ∈ (t₀, s]`, the right side is at least
   `(2h)⁻¹ ∫_{t₀}^{s-h} ∫_U (ψ(τ)² - ψ(τ + h)²) v(τ)²`, which tends to `-∫∫ ψ ∂ₜψ v²`;
4. `G_h → G` in `L²`, so the left side tends to `-∫∫ G · ∇(ψ² v)`.

This file contains step 1.
-/

open MeasureTheory Filter Topology Set
open PDE.Parabolic.WeakSlice PDE.Parabolic.Energy
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Pairings and functions of the space variable on `U × J` -/

/-- `∫ g F_n → ∫ g f` when `F_n → f` in `L²(μ)` and `g ∈ L²(μ)`. -/
theorem tendsto_integral_mul_of_eLpNorm_sub_tendsto_pdz {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g f : α → ℝ} {F : ℕ → α → ℝ} (hg : MemLp g 2 μ) (hf : MemLp f 2 μ)
    (hF : ∀ n, MemLp (F n) 2 μ)
    (hlim : Tendsto (fun n => eLpNorm (fun x => F n x - f x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, g x * F n x ∂μ) atTop (𝓝 (∫ x, g x * f x ∂μ)) := by
  have hFn_int : ∀ n, Integrable (fun x => g x * F n x) μ := fun n =>
    hg.integrable_mul (hF n)
  have hL1_bound : ∀ n, eLpNorm (fun x => g x * (F n x - f x)) 1 μ ≤
      eLpNorm g 2 μ * eLpNorm (fun x => F n x - f x) 2 μ := by
    intro n
    have hd_meas : AEStronglyMeasurable (fun x => F n x - f x) μ :=
      ((hF n).sub hf).aestronglyMeasurable
    simpa using
      (eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (μ := μ) (p := (2 : ℝ≥0∞))
        (q := (2 : ℝ≥0∞)) (r := (1 : ℝ≥0∞)) (fun a b : ℝ => a * b) 1 continuous_mul
        hg.aestronglyMeasurable hd_meas (Eventually.of_forall fun x => by simp))
  have hgtop : eLpNorm g 2 μ ≠ ⊤ := hg.eLpNorm_lt_top.ne
  have hL1 : Tendsto (fun n => eLpNorm (fun x => g x * F n x - g x * f x) 1 μ) atTop (𝓝 0) := by
    have hscaled : Tendsto (fun n => eLpNorm g 2 μ * eLpNorm (fun x => F n x - f x) 2 μ)
        atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul hlim (Or.inr hgtop)
      simpa using h
    have hfun : (fun n => eLpNorm (fun x => g x * F n x - g x * f x) 1 μ) =
        fun n => eLpNorm (fun x => g x * (F n x - f x)) 1 μ := by
      funext n
      congr 1
      funext x
      ring
    rw [hfun]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscaled
      (fun _ => by simp) hL1_bound
  exact tendsto_integral_of_L1' (μ := μ) (fun x => g x * f x) (Eventually.of_forall hFn_int) hL1

/-- `volume` on `U × J` is the product of the restrictions. -/
theorem restrict_prod_eq_pdz (U : Set (Vec d)) (J : Set ℝ) :
    volume.restrict (U ×ˢ J) = (volume.restrict U).prod (volume.restrict J) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]

/-- The `L²(U × J)` norm of a function of the space variable:
`‖f(z.1)‖_{L²(U × J)} = |J|^{1/2} ‖f‖_{L²(U)}`. -/
theorem eLpNorm_comp_fst_restrict_prod_pdz {U : Set (Vec d)} {J : Set ℝ} {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict U)) :
    eLpNorm (fun z : Vec d × ℝ => f z.1) 2 (volume.restrict (U ×ˢ J)) =
      volume J ^ ((1 : ℝ≥0∞) / 2).toReal * eLpNorm f 2 (volume.restrict U) := by
  have hmap : Measure.map Prod.fst ((volume.restrict U).prod (volume.restrict J)) =
      (volume.restrict J) univ • volume.restrict U := Measure.map_fst_prod
  have hfm : AEStronglyMeasurable f
      (Measure.map Prod.fst ((volume.restrict U).prod (volume.restrict J))) := by
    rw [hmap]; exact hf.smul_measure _
  have h := eLpNorm_map_measure (p := 2) hfm measurable_fst.aemeasurable
  rw [restrict_prod_eq_pdz]
  change eLpNorm (f ∘ Prod.fst) 2 _ = _
  rw [← h, hmap, Measure.restrict_apply_univ, eLpNorm_smul_measure_of_ne_top (by norm_num),
    smul_eq_mul]
  exact hf

/-- A function of the space variable in `L²(U)` is in `L²(U × J)` for `|J| < ∞`. -/
theorem memLp_comp_fst_pdz {U : Set (Vec d)} {J : Set ℝ} (hJ : volume J ≠ ⊤) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) :
    MemLp (fun z : Vec d × ℝ => f z.1) 2 (volume.restrict (U ×ˢ J)) := by
  rw [memLp_iff, eLpNorm_comp_fst_restrict_prod_pdz hf.aestronglyMeasurable]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hJ)
    (memLp_iff.mp hf)

/-- `f_n → 0` in `L²(U)` gives `f_n(z.1) → 0` in `L²(U × J)` for `|J| < ∞`. -/
theorem tendsto_eLpNorm_comp_fst_pdz {U : Set (Vec d)} {J : Set ℝ} (hJ : volume J ≠ ⊤)
    {f : ℕ → Vec d → ℝ} (hm : ∀ n, AEStronglyMeasurable (f n) (volume.restrict U))
    (hlim : Tendsto (fun n => eLpNorm (f n) 2 (volume.restrict U)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun z : Vec d × ℝ => f n z.1) 2 (volume.restrict (U ×ˢ J)))
      atTop (𝓝 0) := by
  have e : ∀ n, eLpNorm (fun z : Vec d × ℝ => f n z.1) 2 (volume.restrict (U ×ˢ J)) =
      volume J ^ ((1 : ℝ≥0∞) / 2).toReal * eLpNorm (f n) 2 (volume.restrict U) := fun n =>
    eLpNorm_comp_fst_restrict_prod_pdz (hm n)
  simp only [e]
  have hc : volume J ^ ((1 : ℝ≥0∞) / 2).toReal ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hJ
  have h := ENNReal.Tendsto.const_mul hlim (Or.inr hc)
  rw [mul_zero] at h
  exact h

/-! ## Products of a bounded `C¹` weight and the smooth approximations of `w ∈ H¹₀(U)` -/

/-- A bounded weight times an `L²(U)` function is in `L²(U)`. -/
theorem memLp_mul_bdd_pdz {U : Set (Vec d)} {χ f : Vec d → ℝ} (hχ : Continuous χ) {M : ℝ}
    (hχb : ∀ x, |χ x| ≤ M) (hf : MemLp f 2 (volume.restrict U)) :
    MemLp (fun x => χ x * f x) 2 (volume.restrict U) :=
  hf.of_le_mul (c := M) (hχ.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs (χ x)]
      exact mul_le_mul_of_nonneg_right (hχb x) (norm_nonneg _))

/-- `‖χ f‖_{L²} ≤ M ‖f‖_{L²}` for `|χ| ≤ M`. -/
theorem eLpNorm_mul_bdd_le_pdz {U : Set (Vec d)} {χ f : Vec d → ℝ} {M : ℝ}
    (hm : AEStronglyMeasurable (fun x => χ x * f x) (volume.restrict U))
    (hχb : ∀ x, |χ x| ≤ M) :
    eLpNorm (fun x => χ x * f x) 2 (volume.restrict U) ≤
      ENNReal.ofReal M * eLpNorm f 2 (volume.restrict U) :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm (Eventually.of_forall fun x => by
    rw [norm_mul, Real.norm_eq_abs (χ x)]
    exact mul_le_mul_of_nonneg_right (hχb x) (norm_nonneg _)) 2

/-- The `C¹` functions `ζ_n = χ w_n`, `w_n` the smooth approximations of `w ∈ H¹₀(U)`. -/
def weightedApprox_pdz {U : Set (Vec d)} (χ : Vec d → ℝ) (w : PDE.H10Function U) (n : ℕ) :
    Vec d → ℝ :=
  fun x => χ x * w.approx n x

theorem approx_contDiff_one_pdz {U : Set (Vec d)} (w : PDE.H10Function U) (n : ℕ) :
    ContDiff ℝ 1 (w.approx n) :=
  (w.approx_smooth n).of_le (by exact_mod_cast le_top)

theorem weightedApprox_contDiff_pdz {U : Set (Vec d)} {χ : Vec d → ℝ} (hχ : ContDiff ℝ 1 χ)
    (w : PDE.H10Function U) (n : ℕ) : ContDiff ℝ 1 (weightedApprox_pdz χ w n) :=
  hχ.mul (approx_contDiff_one_pdz w n)

theorem weightedApprox_hasCompactSupport_pdz {U : Set (Vec d)} (χ : Vec d → ℝ)
    (w : PDE.H10Function U) (n : ℕ) : HasCompactSupport (weightedApprox_pdz χ w n) :=
  (w.approx_hasCompactSupport n).mono fun _ hx => right_ne_zero_of_mul hx

theorem weightedApprox_tsupport_pdz {U : Set (Vec d)} (χ : Vec d → ℝ) (w : PDE.H10Function U)
    (n : ℕ) : tsupport (weightedApprox_pdz χ w n) ⊆ U :=
  subset_trans (closure_mono fun x (hx : x ∈ Function.support (weightedApprox_pdz χ w n)) =>
    (right_ne_zero_of_mul hx : w.approx n x ≠ 0)) (w.approx_support_subset n)

/-- `∇(χ w_n) = χ ∇w_n + w_n ∇χ`. -/
theorem spaceGradC1_weightedApprox_pdz {U : Set (Vec d)} {χ : Vec d → ℝ} (hχ : ContDiff ℝ 1 χ)
    (w : PDE.H10Function U) (n : ℕ) (x : Vec d) (i : Fin d) :
    PDE.spaceGradC1 (weightedApprox_pdz χ w n) x i =
      χ x * PDE.spaceGradC1 (w.approx n) x i + w.approx n x * PDE.spaceGradC1 χ x i := by
  unfold PDE.spaceGradC1 weightedApprox_pdz
  rw [fderiv_fun_mul (hχ.differentiable (by norm_num) x)
    ((approx_contDiff_one_pdz w n).differentiable (by norm_num) x)]
  simp only [add_apply, smul_apply, smul_eq_mul]

/-- The pairing of a slice `f ∈ L²(U)` with `χ w_n` tends to its pairing with `χ w`. -/
theorem tendsto_slicePairing_weightedApprox_pdz {U : Set (Vec d)} {χ : Vec d → ℝ}
    (hχ : ContDiff ℝ 1 χ) {M : ℝ} (hχb : ∀ x, |χ x| ≤ M) (w : PDE.H10Function U)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U)) :
    Tendsto (fun n => ∫ x in U, f x * weightedApprox_pdz χ w n x) atTop
      (𝓝 (∫ x in U, f x * (χ x * w.toFun x))) := by
  have hg : MemLp (fun x => χ x * f x) 2 (volume.restrict U) :=
    memLp_mul_bdd_pdz hχ.continuous hχb hf
  have hF : ∀ n, MemLp (w.approx n) 2 (volume.restrict U) := fun n =>
    ((approx_contDiff_one_pdz w n).continuous.memLp_of_hasCompactSupport
      (w.approx_hasCompactSupport n)).restrict U
  have h := tendsto_integral_mul_of_eLpNorm_sub_tendsto_pdz hg w.memL2 hF w.tendsto_approx
  have e1 : ∀ n, ∫ x in U, f x * weightedApprox_pdz χ w n x =
      ∫ x in U, χ x * f x * w.approx n x := fun n =>
    integral_congr_ae (Eventually.of_forall fun x => by
      simp only [weightedApprox_pdz]; ring)
  have e2 : ∫ x in U, f x * (χ x * w.toFun x) = ∫ x in U, χ x * f x * w.toFun x :=
    integral_congr_ae (Eventually.of_forall fun x => by beta_reduce; ring)
  simp only [e1]
  rw [e2]
  exact h

/-- The limit gradient `χ ∇w + w ∇χ`, coordinate `i`, is in `L²(U)`. -/
theorem memLp_weightedGrad_pdz {U : Set (Vec d)} {χ : Vec d → ℝ} (hχ : ContDiff ℝ 1 χ) {M : ℝ}
    (hχb : ∀ x, |χ x| ≤ M) (hχg : ∀ x i, |PDE.spaceGradC1 χ x i| ≤ M) (w : PDE.H10Function U)
    (i : Fin d) :
    MemLp (fun x => χ x * w.grad x i + w.toFun x * PDE.spaceGradC1 χ x i) 2
      (volume.restrict U) := by
  have h1 := memLp_mul_bdd_pdz hχ.continuous hχb (w.gradMemL2 i)
  have h2 := memLp_mul_bdd_pdz (spaceGradC1_continuous hχ i) (fun x => hχg x i) w.memL2
  have e : (fun x => χ x * w.grad x i + w.toFun x * PDE.spaceGradC1 χ x i) =
      fun x => χ x * w.grad x i + PDE.spaceGradC1 χ x i * w.toFun x := by
    funext x; ring
  rw [e]
  exact h1.add h2

/-- `∂_i(χ w_n) → χ ∂_i w + w ∂_i χ` in `L²(U)`. -/
theorem tendsto_eLpNorm_weightedApprox_grad_pdz {U : Set (Vec d)} {χ : Vec d → ℝ}
    (hχ : ContDiff ℝ 1 χ) {M : ℝ} (hχb : ∀ x, |χ x| ≤ M)
    (hχg : ∀ x i, |PDE.spaceGradC1 χ x i| ≤ M) (w : PDE.H10Function U) (i : Fin d) :
    Tendsto (fun n => eLpNorm (fun x => PDE.spaceGradC1 (weightedApprox_pdz χ w n) x i -
        (χ x * w.grad x i + w.toFun x * PDE.spaceGradC1 χ x i)) 2 (volume.restrict U))
      atTop (𝓝 0) := by
  set μ := volume.restrict U
  have hcg : ∀ n, Continuous fun x => PDE.spaceGradC1 (w.approx n) x i := fun n =>
    spaceGradC1_continuous (approx_contDiff_one_pdz w n) i
  have hm1 : ∀ n, AEStronglyMeasurable
      (fun x => χ x * (PDE.spaceGradC1 (w.approx n) x i - w.grad x i)) μ := fun n =>
    hχ.continuous.aestronglyMeasurable.mul
      ((hcg n).aestronglyMeasurable.sub (w.gradMemL2 i).aestronglyMeasurable)
  have hm2 : ∀ n, AEStronglyMeasurable
      (fun x => PDE.spaceGradC1 χ x i * (w.approx n x - w.toFun x)) μ := fun n =>
    (spaceGradC1_continuous hχ i).aestronglyMeasurable.mul
      ((approx_contDiff_one_pdz w n).continuous.aestronglyMeasurable.sub
        w.memL2.aestronglyMeasurable)
  have hbound : ∀ n, eLpNorm (fun x => PDE.spaceGradC1 (weightedApprox_pdz χ w n) x i -
        (χ x * w.grad x i + w.toFun x * PDE.spaceGradC1 χ x i)) 2 μ ≤
      ENNReal.ofReal M * eLpNorm (fun x => PDE.spaceGradC1 (w.approx n) x i - w.grad x i) 2 μ +
        ENNReal.ofReal M * eLpNorm (fun x => w.approx n x - w.toFun x) 2 μ := by
    intro n
    have e : (fun x => PDE.spaceGradC1 (weightedApprox_pdz χ w n) x i -
        (χ x * w.grad x i + w.toFun x * PDE.spaceGradC1 χ x i)) =
        fun x => χ x * (PDE.spaceGradC1 (w.approx n) x i - w.grad x i) +
          PDE.spaceGradC1 χ x i * (w.approx n x - w.toFun x) := by
      funext x
      rw [spaceGradC1_weightedApprox_pdz hχ]
      ring
    rw [e]
    refine (eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ ?_)
    · exact eLpNorm_mul_bdd_le_pdz (hm1 n) hχb
    · exact eLpNorm_mul_bdd_le_pdz (hm2 n) (fun x => hχg x i)
  have h1 : Tendsto (fun n => eLpNorm (fun x => PDE.spaceGradC1 (w.approx n) x i -
      w.grad x i) 2 μ) atTop (𝓝 0) := w.tendsto_approx_grad i
  have h2 : Tendsto (fun n => eLpNorm (fun x => w.approx n x - w.toFun x) 2 μ) atTop (𝓝 0) :=
    w.tendsto_approx
  have hsum := (ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.ofReal_ne_top (r := M)))).add
    (ENNReal.Tendsto.const_mul h2 (Or.inr (ENNReal.ofReal_ne_top (r := M))))
  simp only [mul_zero, add_zero] at hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => by simp)
    hbound

/-- The flux pairing `∫_{U × J} G · ∇(χ w_n)` tends to `∫_{U × J} G · (χ ∇w + w ∇χ)` for
`G ∈ L²(U × J)`, `|J| < ∞`. -/
theorem tendsto_fluxPairing_weightedApprox_pdz {U : Set (Vec d)} {J : Set ℝ}
    (hJ : volume J ≠ ⊤) {G : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ J))) {χ : Vec d → ℝ}
    (hχ : ContDiff ℝ 1 χ) {M : ℝ} (hχb : ∀ x, |χ x| ≤ M)
    (hχg : ∀ x i, |PDE.spaceGradC1 χ x i| ≤ M) (w : PDE.H10Function U) :
    Tendsto (fun n => ∫ z in U ×ˢ J, ∑ i, G z i *
        PDE.spaceGradC1 (weightedApprox_pdz χ w n) z.1 i) atTop
      (𝓝 (∫ z in U ×ˢ J, ∑ i, G z i *
        (χ z.1 * w.grad z.1 i + w.toFun z.1 * PDE.spaceGradC1 χ z.1 i))) := by
  have hFU : ∀ n i, MemLp (fun x => PDE.spaceGradC1 (weightedApprox_pdz χ w n) x i) 2
      (volume.restrict U) := fun n i =>
    ((spaceGradC1_continuous (weightedApprox_contDiff_pdz hχ w n) i).memLp_of_hasCompactSupport
      ((weightedApprox_hasCompactSupport_pdz χ w n).fderiv_apply ℝ (PDE.basisVec i))).restrict U
  have hF : ∀ n i, MemLp (fun z : Vec d × ℝ =>
      PDE.spaceGradC1 (weightedApprox_pdz χ w n) z.1 i) 2 (volume.restrict (U ×ˢ J)) :=
    fun n i => memLp_comp_fst_pdz hJ (hFU n i)
  have hf : ∀ i, MemLp (fun z : Vec d × ℝ =>
      χ z.1 * w.grad z.1 i + w.toFun z.1 * PDE.spaceGradC1 χ z.1 i) 2
      (volume.restrict (U ×ˢ J)) := fun i =>
    memLp_comp_fst_pdz hJ (memLp_weightedGrad_pdz hχ hχb hχg w i)
  have hlim : ∀ i, Tendsto (fun n => ∫ z in U ×ˢ J, G z i *
      PDE.spaceGradC1 (weightedApprox_pdz χ w n) z.1 i) atTop
      (𝓝 (∫ z in U ×ˢ J, G z i *
        (χ z.1 * w.grad z.1 i + w.toFun z.1 * PDE.spaceGradC1 χ z.1 i))) := by
    intro i
    refine tendsto_integral_mul_of_eLpNorm_sub_tendsto_pdz (hG i) (hf i) (fun n => hF n i) ?_
    exact tendsto_eLpNorm_comp_fst_pdz hJ (f := fun n x =>
        PDE.spaceGradC1 (weightedApprox_pdz χ w n) x i -
          (χ x * w.grad x i + w.toFun x * PDE.spaceGradC1 χ x i))
      (fun n => ((hFU n i).sub (memLp_weightedGrad_pdz hχ hχb hχg w i)).aestronglyMeasurable)
      (tendsto_eLpNorm_weightedApprox_grad_pdz hχ hχb hχg w i)
  have e1 : ∀ n, ∫ z in U ×ˢ J, ∑ i, G z i * PDE.spaceGradC1 (weightedApprox_pdz χ w n) z.1 i =
      ∑ i, ∫ z in U ×ˢ J, G z i * PDE.spaceGradC1 (weightedApprox_pdz χ w n) z.1 i := fun n =>
    integral_finsetSum _ fun i _ => (hG i).integrable_mul (hF n i)
  have e2 : ∫ z in U ×ˢ J, ∑ i, G z i *
        (χ z.1 * w.grad z.1 i + w.toFun z.1 * PDE.spaceGradC1 χ z.1 i) =
      ∑ i, ∫ z in U ×ˢ J, G z i *
        (χ z.1 * w.grad z.1 i + w.toFun z.1 * PDE.spaceGradC1 χ z.1 i) :=
    integral_finsetSum _ fun i _ => (hG i).integrable_mul (hf i)
  simp only [e1]
  rw [e2]
  exact tendsto_finsetSum _ fun i _ => hlim i

/-! ## The weak slice identity for `χ w`, `w ∈ H¹₀(U)` -/

/-- **The weak slice identity with an `H¹₀` factor.** For `∂ₜu = ∇·G`, `G ∈ L²`, a `C¹` weight `χ`
with `|χ|, |∂_iχ| ≤ M`, `w ∈ H¹₀(U)`, `σ < t` in `I` with `u(σ), u(t) ∈ L²(U)`:
`∫_U u(t) χ w - ∫_U u(σ) χ w = -∫_σ^t ∫_U G · (χ ∇w + w ∇χ)`. The identity `fluxWeakSlice` for
`χ w_n`, `w_n` the smooth approximations of `w`, passes to the limit. -/
theorem fluxWeakSlice_h10 {U : Set (Vec d)} {I : Set ℝ} (hU : IsOpen U) (hI : I.OrdConnected)
    (u : PDE.ParH1Function U I) {G : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ I)))
    (hu : IsParabolicFluxSolution U I u G) {χ : Vec d → ℝ} (hχ : ContDiff ℝ 1 χ) {M : ℝ}
    (hχb : ∀ x, |χ x| ≤ M) (hχg : ∀ x i, |PDE.spaceGradC1 χ x i| ≤ M) (w : PDE.H10Function U)
    {σ t : ℝ} (hσ : σ ∈ I) (ht : t ∈ I) (hσt : σ < t)
    (huσ : MemLp (fun x => u.toFun (x, σ)) 2 (volume.restrict U))
    (hut : MemLp (fun x => u.toFun (x, t)) 2 (volume.restrict U)) :
    (∫ x in U, u.toFun (x, t) * (χ x * w.toFun x)) -
        (∫ x in U, u.toFun (x, σ) * (χ x * w.toFun x)) =
      -∫ z in U ×ˢ Ioc σ t, ∑ i, G z i *
        (χ z.1 * w.grad z.1 i + w.toFun z.1 * PDE.spaceGradC1 χ z.1 i) := by
  have hJ : volume (Ioc σ t) ≠ ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hJI : U ×ˢ Ioc σ t ⊆ U ×ˢ I :=
    prod_mono subset_rfl (Ioc_subset_Icc_self.trans (hI.out hσ ht))
  have hGJ : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ Ioc σ t)) := fun i =>
    (hG i).mono_measure (Measure.restrict_mono hJI le_rfl)
  have hid : ∀ n, (∫ x in U, u.toFun (x, t) * weightedApprox_pdz χ w n x) -
      (∫ x in U, u.toFun (x, σ) * weightedApprox_pdz χ w n x) =
      -∫ z in U ×ˢ Ioc σ t, ∑ i, G z i * PDE.spaceGradC1 (weightedApprox_pdz χ w n) z.1 i :=
    fun n => by
      have h := (fluxWeakSlice hU hI u hG hu (weightedApprox_contDiff_pdz hχ w n)
        (weightedApprox_hasCompactSupport_pdz χ w n) (weightedApprox_tsupport_pdz χ w n)
        hσ ht hσt).2
      simpa only [dot] using h
  have hL := (tendsto_slicePairing_weightedApprox_pdz hχ hχb w hut).sub
    (tendsto_slicePairing_weightedApprox_pdz hχ hχb w huσ)
  have hR := (tendsto_fluxPairing_weightedApprox_pdz hJ hGJ hχ hχb hχg w).neg
  simp only [hid] at hL
  exact tendsto_nhds_unique hL hR

/-- The weak slice identity from the initial time for `C¹_c(U)` test functions: if
`∫_U u(σ) ζ → 0` as `σ ↓ t₀` for `ζ ∈ L²_c(U)` (the zero initial trace of
`IsParabolicDirichletZero`), then for `t ∈ (t₀, t₁)`, `∫_U u(t) ζ = -∫_{t₀}^t ∫_U G · ∇ζ`. -/
theorem fluxWeakSlice_initial {U : Set (Vec d)} {t₀ t₁ : ℝ} (hU : IsOpen U)
    (u : PDE.ParH1Function U (Ioo t₀ t₁)) {G : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)))
    (hu : IsParabolicFluxSolution U (Ioo t₀ t₁) u G)
    (hinit : ∀ ψ : Vec d → ℝ, PDE.IsL2c U ψ →
      Tendsto (fun t => ∫ x in U, u.toFun (x, t) * ψ x) (𝓝[>] t₀) (𝓝 0))
    {ζ : Vec d → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ) (hζU : tsupport ζ ⊆ U)
    {t : ℝ} (ht : t ∈ Ioo t₀ t₁) :
    ∫ x in U, u.toFun (x, t) * ζ x =
      -∫ z in U ×ˢ Ioc t₀ t, ∑ i, G z i * PDE.spaceGradC1 ζ z.1 i := by
  set F : Vec d × ℝ → ℝ := fun z => ∑ i, G z i * PDE.spaceGradC1 ζ z.1 i with hFdef
  have hFint : IntegrableOn F (U ×ˢ Ioc t₀ t) := by
    have h := integrableOn_dot_spaceGradC1 hG hU.measurableSet hζ hζc hζU
      (J := Ioc t₀ t) (fun τ hτ => ⟨hτ.1, hτ.2.trans_lt ht.2⟩) measurableSet_Ioc
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
    simpa only [dot, hFdef] using h
  -- the identity on `(σ, t]` for `σ ∈ (t₀, t)`
  have hσid : ∀ σ ∈ Ioo t₀ t, (∫ x in U, u.toFun (x, t) * ζ x) -
      (∫ x in U, u.toFun (x, σ) * ζ x) = -∫ z in U ×ˢ Ioc σ t, F z := by
    intro σ hσ
    have h := (fluxWeakSlice hU ordConnected_Ioo u hG hu hζ hζc hζU
      ⟨hσ.1, hσ.2.trans ht.2⟩ ht hσ.2).2
    simpa only [dot, hFdef] using h
  -- `σ ↓ t₀`: the slice term tends to `0`
  have hζL2c : PDE.IsL2c U ζ := by
    refine ⟨(hζ.continuous.memLp_of_hasCompactSupport hζc).restrict U, tsupport ζ, hζc, hζU,
      fun x hx => image_eq_zero_of_notMem_tsupport hx⟩
  have h1 := hinit ζ hζL2c
  -- `σ ↓ t₀`: the flux term tends to the integral over `(t₀, t]`
  have h2 : Tendsto (fun σ => ∫ z in U ×ˢ Ioc σ t, F z) (𝓝[>] t₀)
      (𝓝 (∫ z in U ×ˢ Ioc t₀ t, F z)) := by
    have e : ∀ σ, t₀ ≤ σ → ∫ z in U ×ˢ Ioc σ t, F z =
        ∫ z in U ×ˢ Ioc t₀ t, (U ×ˢ Ioc σ t).indicator F z := by
      intro σ hσ
      rw [integral_indicator (hU.measurableSet.prod measurableSet_Ioc),
        Measure.restrict_restrict (hU.measurableSet.prod measurableSet_Ioc)]
      congr 2
      ext ⟨x, τ⟩
      simp only [mem_inter_iff, mem_prod, mem_Ioc]
      constructor
      · rintro ⟨hx, hτ1, hτ2⟩; exact ⟨⟨hx, hτ1, hτ2⟩, hx, by linarith, hτ2⟩
      · rintro ⟨⟨hx, hτ1, hτ2⟩, -⟩; exact ⟨hx, hτ1, hτ2⟩
    have hev : ∀ᶠ σ in 𝓝[>] t₀, ∫ z in U ×ˢ Ioc σ t, F z =
        ∫ z in U ×ˢ Ioc t₀ t, (U ×ˢ Ioc σ t).indicator F z :=
      eventually_nhdsWithin_of_forall fun σ (hσ : t₀ < σ) => e σ hσ.le
    refine Tendsto.congr' (EventuallyEq.symm hev) ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖F z‖) ?_ ?_ hFint.norm ?_
    · exact Eventually.of_forall fun σ =>
        (hFint.aestronglyMeasurable.indicator (hU.measurableSet.prod measurableSet_Ioc))
    · exact Eventually.of_forall fun σ => Eventually.of_forall fun z => by
        exact norm_indicator_le_norm_self F z
    · refine (ae_restrict_mem (hU.measurableSet.prod measurableSet_Ioc)).mono fun z hz => ?_
      have hev2 : ∀ᶠ σ in 𝓝[>] t₀, (U ×ˢ Ioc σ t).indicator F z = F z := by
        filter_upwards [Ioo_mem_nhdsGT hz.2.1] with σ hσ
        exact indicator_of_mem (show z ∈ U ×ˢ Ioc σ t from ⟨hz.1, hσ.2, hz.2.2⟩) F
      exact tendsto_const_nhds.congr' (EventuallyEq.symm hev2)
  -- the limit of the identity
  have hlim : Tendsto (fun σ => (∫ x in U, u.toFun (x, t) * ζ x) -
      (∫ x in U, u.toFun (x, σ) * ζ x)) (𝓝[>] t₀)
      (𝓝 ((∫ x in U, u.toFun (x, t) * ζ x) - 0)) := tendsto_const_nhds.sub h1
  have hlim' : Tendsto (fun σ => (∫ x in U, u.toFun (x, t) * ζ x) -
      (∫ x in U, u.toFun (x, σ) * ζ x)) (𝓝[>] t₀) (𝓝 (-∫ z in U ×ˢ Ioc t₀ t, F z)) := by
    refine h2.neg.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht.1] with σ hσ
    exact (hσid σ hσ).symm
  rw [sub_zero] at hlim
  exact tendsto_nhds_unique hlim hlim'

/-- **The weak slice identity from the initial time with an `H¹₀` factor.** Under the zero initial
trace of `fluxWeakSlice_initial`, for `χ`, `w` as in `fluxWeakSlice_h10` and `t ∈ (t₀, t₁)` with
`u(t) ∈ L²(U)`: `∫_U u(t) χ w = -∫_{t₀}^t ∫_U G · (χ ∇w + w ∇χ)`. -/
theorem fluxWeakSlice_initial_h10 {U : Set (Vec d)} {t₀ t₁ : ℝ} (hU : IsOpen U)
    (u : PDE.ParH1Function U (Ioo t₀ t₁)) {G : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)))
    (hu : IsParabolicFluxSolution U (Ioo t₀ t₁) u G)
    (hinit : ∀ ψ : Vec d → ℝ, PDE.IsL2c U ψ →
      Tendsto (fun t => ∫ x in U, u.toFun (x, t) * ψ x) (𝓝[>] t₀) (𝓝 0))
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ 1 χ) {M : ℝ} (hχb : ∀ x, |χ x| ≤ M)
    (hχg : ∀ x i, |PDE.spaceGradC1 χ x i| ≤ M) (w : PDE.H10Function U) {t : ℝ}
    (ht : t ∈ Ioo t₀ t₁) (hut : MemLp (fun x => u.toFun (x, t)) 2 (volume.restrict U)) :
    ∫ x in U, u.toFun (x, t) * (χ x * w.toFun x) =
      -∫ z in U ×ˢ Ioc t₀ t, ∑ i, G z i *
        (χ z.1 * w.grad z.1 i + w.toFun z.1 * PDE.spaceGradC1 χ z.1 i) := by
  have hJ : volume (Ioc t₀ t) ≠ ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hJI : U ×ˢ Ioc t₀ t ⊆ U ×ˢ Ioo t₀ t₁ :=
    prod_mono subset_rfl fun τ hτ => ⟨hτ.1, hτ.2.trans_lt ht.2⟩
  have hGJ : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ Ioc t₀ t)) := fun i =>
    (hG i).mono_measure (Measure.restrict_mono hJI le_rfl)
  have hid : ∀ n, ∫ x in U, u.toFun (x, t) * weightedApprox_pdz χ w n x =
      -∫ z in U ×ˢ Ioc t₀ t, ∑ i, G z i * PDE.spaceGradC1 (weightedApprox_pdz χ w n) z.1 i :=
    fun n => fluxWeakSlice_initial hU u hG hu hinit (weightedApprox_contDiff_pdz hχ w n)
      (weightedApprox_hasCompactSupport_pdz χ w n) (weightedApprox_tsupport_pdz χ w n) ht
  have hL := tendsto_slicePairing_weightedApprox_pdz hχ hχb w hut
  have hR := (tendsto_fluxPairing_weightedApprox_pdz hJ hGJ hχ hχb hχg w).neg
  simp only [hid] at hL
  exact tendsto_nhds_unique hL hR

end QSH
