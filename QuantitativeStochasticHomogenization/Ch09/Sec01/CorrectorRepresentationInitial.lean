import QuantitativeStochasticHomogenization.Ch09.Sec01.CorrectorRepresentationLimit
import QuantitativeStochasticHomogenization.AppE.GreenUniquenessSteps
import QuantitativeStochasticHomogenization.Ch04.Sec05.GaussianMasses

/-!
# The corrector representation (9.3): the initial time and the identity `(I_T)`

Filled gap: the derivation of (9.3), which the book gives only formally, behind
`correctorRepresentation_9_3_statement` (named input b23, AKM.txt 21580–21595).

For a continuous `K` with a Gaussian bound, `P_tK(x) = ∫ P(t, x, y) K(y) dy` has a Gaussian bound
uniform for `t ∈ (0, T₀]` (`exists_green_mul_gaussBound`) and `P_tK → K` pointwise as `t ↓ 0`
(the initial condition (E.2), `tendsto_green_mul_initial`). By Fubini and the symmetry (E.3),
`∫ K(y) ∫ P(t, y, x) φ(x) dx dy = ∫ φ P_tK` (`integral_kernel_mul_green_pairing`), and
`∫ φ P_tK → ∫ φ K` (`tendsto_integral_mul_green_initial`). Pairing `green_pairing_sub_eq` with `K`
(`integral_kernel_mul_pairing_sub`) and letting `t₁ ↓ 0` gives the identity `(I_T)`
(`integral_flux_kernel_eq`):
`∫_0^T ∫ (∫ a(z)e · ∇_zP(t, y, z) dz) K(y) dy dt = ∫ φ P_TK - ∫ φ K`,
that is `∫_0^T ∫ u_e K = ∫ φ K - ∫ φ P_TK` with `u_e = semigroupSolution (a ·) e`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace CorrectorRepresentation

variable {d : ℕ} {Λ : ℝ}

/-! ## Gaussian integrals -/

theorem euclideanSq_sub_comm_cr (x y : Vec d) : euclideanSq (y - x) = euclideanSq (x - y) := by
  rw [← euclideanNorm_sq_cr, ← euclideanNorm_sq_cr, euclideanNorm_sub_comm]

/-- `t^{-d/2} e^{-β|x - y|²/t} = (π/β)^{d/2} Φ(t/(4β), y - x)`. -/
theorem gauss_eq_heatKernel {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) (x y : Vec d) :
    t ^ (-(d : ℝ) / 2) * Real.exp (-β * euclideanSq (x - y) / t) =
      (Real.pi / β) ^ ((d : ℝ) / 2) * euclideanHeatKernel (t / (4 * β)) (y - x) := by
  unfold euclideanHeatKernel
  rw [euclideanSq_sub_comm_cr x y]
  have hp : 0 < Real.pi / β := by positivity
  have h4 : 4 * Real.pi * (t / (4 * β)) = (Real.pi / β) * t := by field_simp
  have he : -(euclideanSq (x - y)) / (4 * (t / (4 * β))) = -β * euclideanSq (x - y) / t := by
    field_simp
  have h1 : (Real.pi / β) ^ ((d : ℝ) / 2) * (Real.pi / β) ^ (-(d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hp, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  rw [h4, he, Real.mul_rpow hp.le ht.le]
  calc t ^ (-(d : ℝ) / 2) * Real.exp (-β * euclideanSq (x - y) / t)
      = ((Real.pi / β) ^ ((d : ℝ) / 2) * (Real.pi / β) ^ (-(d : ℝ) / 2)) *
          (t ^ (-(d : ℝ) / 2) * Real.exp (-β * euclideanSq (x - y) / t)) := by
        rw [h1, one_mul]
    _ = _ := by ring

/-- `∫ t^{-d/2} e^{-β|x - y|²/t} dy = (π/β)^{d/2}`. -/
theorem integral_gauss_rpow {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) (x : Vec d) :
    Integrable (fun y => t ^ (-(d : ℝ) / 2) * Real.exp (-β * euclideanSq (x - y) / t)) ∧
      ∫ y, t ^ (-(d : ℝ) / 2) * Real.exp (-β * euclideanSq (x - y) / t) =
        (Real.pi / β) ^ ((d : ℝ) / 2) := by
  have hs : 0 < t / (4 * β) := by positivity
  simp_rw [gauss_eq_heatKernel hβ ht x]
  refine ⟨((integrable_euclideanHeatKernel hs).comp_sub_right x).const_mul _, ?_⟩
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun z => euclideanHeatKernel (t / (4 * β)) z) x,
    integral_euclideanHeatKernel hs, mul_one]

/-! ## The Gaussian bound of `P_tK` -/

/-- **Pointwise**: for `0 < t ≤ T₀`,
`|P(t, x, y) K(y)| ≤ C_G C_K e^{-c|x|²} t^{-d/2} e^{-(α/8)|x - y|²/t}`, with
`c = min(1/C_K, α/(8T₀))/2`. -/
theorem abs_green_mul_le {G : ℝ → Vec d → Vec d → ℝ} {CG α : ℝ}
    (hGa : SemigroupRegularity.HasGaussianBound G CG α)
    (hCG : 0 ≤ CG) (hα : 0 < α) {K : Vec d → ℝ} {CK : ℝ} (hCK : 0 < CK)
    (hKb : ∀ y, |K y| ≤ CK * Real.exp (-euclideanSq y / CK)) {T₀ : ℝ} (hT₀ : 0 < T₀)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T₀) (x y : Vec d) :
    |G t x y * K y| ≤ CG * CK * Real.exp (-(min (1 / CK) (α / (8 * T₀)) / 2) * euclideanSq x) *
      (t ^ (-(d : ℝ) / 2) * Real.exp (-(α / 8) * euclideanSq (x - y) / t)) := by
  set m := min (1 / CK) (α / (8 * T₀)) with hm
  set s := euclideanSq (x - y) with hs
  set q := euclideanSq y with hq
  set p := euclideanSq x with hp
  have hs0 : 0 ≤ s := euclideanSq_nonneg_cr _
  have hq0 : 0 ≤ q := euclideanSq_nonneg_cr _
  have hm0 : 0 ≤ m := le_min (by positivity) (by positivity)
  have hm1 : m ≤ 1 / CK := min_le_left _ _
  have hm2 : m ≤ α / (8 * T₀) := min_le_right _ _
  have hpq : p ≤ 2 * s + 2 * q := by
    have := euclideanSq_le_two_mul_sub_add y x
    rw [euclideanSq_sub_comm_cr] at this
    exact this
  have hst : s / T₀ ≤ s / t := div_le_div_of_nonneg_left hs0 ht htT
  have hexp : -α * s / (4 * t) + -q / CK ≤ -(m / 2) * p + -(α / 8) * s / t := by
    have e1 : -α * s / (4 * t) = -(α / 8) * (s / t) - (α / 8) * (s / t) := by
      field_simp; ring
    have e2 : -(α / 8) * s / t = -(α / 8) * (s / t) := by ring
    have e3 : -q / CK = -(1 / CK) * q := by ring
    have e4 : α / (8 * T₀) * s = (α / 8) * (s / T₀) := by field_simp
    have h1 : m * q ≤ 1 / CK * q := mul_le_mul_of_nonneg_right hm1 hq0
    have h2 : m * s ≤ α / (8 * T₀) * s := mul_le_mul_of_nonneg_right hm2 hs0
    have h3 : (α / 8) * (s / T₀) ≤ (α / 8) * (s / t) :=
      mul_le_mul_of_nonneg_left hst (by positivity)
    have h4 : m * p ≤ m * (2 * s + 2 * q) := mul_le_mul_of_nonneg_left hpq hm0
    rw [e1, e2, e3]
    nlinarith
  rw [abs_mul]
  calc |G t x y| * |K y|
      ≤ (CG * t ^ (-(d : ℝ) / 2) * Real.exp (-α * s / (4 * t))) *
          (CK * Real.exp (-q / CK)) :=
        mul_le_mul (hGa t ht x y) (hKb y) (abs_nonneg _) (by positivity)
    _ = CG * CK * t ^ (-(d : ℝ) / 2) * Real.exp (-α * s / (4 * t) + -q / CK) := by
        rw [Real.exp_add]; ring
    _ ≤ CG * CK * t ^ (-(d : ℝ) / 2) * Real.exp (-(m / 2) * p + -(α / 8) * s / t) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

/-- **The Gaussian bound of `P_tK`, uniform for `t ∈ (0, T₀]`**: there are `M ≥ 0`, `c > 0` with
`y ↦ P(t, x, y) K(y)` integrable and `∫ |P(t, x, y) K(y)| dy ≤ M e^{-c|x|²}`. -/
theorem exists_green_mul_gaussBound {Λ : ℝ} {a : CoefficientField d Λ}
    {G : ℝ → Vec d → Vec d → ℝ} {DxG DyG : ℝ → Vec d → Vec d → Vec d}
    (hG : IsParabolicGreenFunction a G DxG DyG) {CG α : ℝ}
    (hGa : SemigroupRegularity.HasGaussianBound G CG α)
    (hCG : 0 ≤ CG) (hα : 0 < α) {K : Vec d → ℝ} (hKc : Continuous K) {CK : ℝ} (hCK : 0 < CK)
    (hKb : ∀ y, |K y| ≤ CK * Real.exp (-euclideanSq y / CK)) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∃ M c : ℝ, 0 ≤ M ∧ 0 < c ∧ ∀ t : ℝ, 0 < t → t ≤ T₀ → ∀ x : Vec d,
      Integrable (fun y => G t x y * K y) ∧
        ∫ y, |G t x y * K y| ≤ M * Real.exp (-c * euclideanSq x) := by
  have hα8 : 0 < α / 8 := by positivity
  have hmin : 0 < min (1 / CK) (α / (8 * T₀)) := lt_min (by positivity) (by positivity)
  refine ⟨CG * CK * (Real.pi / (α / 8)) ^ ((d : ℝ) / 2), min (1 / CK) (α / (8 * T₀)) / 2,
    by positivity, by positivity, fun t ht htT x => ?_⟩
  obtain ⟨hi, hI⟩ := integral_gauss_rpow (d := d) hα8 ht x
  have hb := abs_green_mul_le hGa hCG hα hCK hKb hT₀ ht htT x
  have hdom : Integrable (fun y => CG * CK *
      Real.exp (-(min (1 / CK) (α / (8 * T₀)) / 2) * euclideanSq x) *
        (t ^ (-(d : ℝ) / 2) * Real.exp (-(α / 8) * euclideanSq (x - y) / t))) :=
    hi.const_mul _
  have hm : AEStronglyMeasurable (fun y => G t x y * K y) volume :=
    ((continuous_green_slice hG ht x).mul hKc).aestronglyMeasurable
  have hint : Integrable (fun y => G t x y * K y) :=
    hdom.mono' hm (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb y)
  refine ⟨hint, ?_⟩
  calc ∫ y, |G t x y * K y|
      ≤ ∫ y, CG * CK * Real.exp (-(min (1 / CK) (α / (8 * T₀)) / 2) * euclideanSq x) *
          (t ^ (-(d : ℝ) / 2) * Real.exp (-(α / 8) * euclideanSq (x - y) / t)) :=
        integral_mono hint.abs hdom hb
    _ = _ := by rw [integral_const_mul, hI]; ring

/-! ## The initial trace -/

/-- **`P_tK → K` as `t ↓ 0`** (the initial condition (E.2), tested with a bounded continuous
function). -/
theorem tendsto_green_mul_initial {Λ : ℝ} {a : CoefficientField d Λ}
    {G : ℝ → Vec d → Vec d → ℝ} {DxG DyG : ℝ → Vec d → Vec d → Vec d}
    (hG : IsParabolicGreenFunction a G DxG DyG) {K : Vec d → ℝ} (hKc : Continuous K) {CK : ℝ}
    (hKb : ∀ y, |K y| ≤ CK) (x : Vec d) :
    Tendsto (fun t => ∫ y, G t x y * K y) (𝓝[>] 0) (𝓝 (K x)) :=
  tendsto_integral_mul_of_hasInitialDirac (v := fun z => G z.2 x z.1) (hG.initial_snd x)
    (fun t ht y => hG.nonneg t ht x y) (fun t ht => continuous_green_slice hG ht x)
    (fun t ht => by
      have h := hG.mass_snd t ht x
      simp_rw [abs_of_nonneg (hG.nonneg t ht x _)] at h
      exact h) hKc hKb

/-- `(x, y) ↦ P(t, x, y)` is continuous for `t > 0`. -/
theorem continuous_green_uncurry {Λ : ℝ} {a : CoefficientField d Λ}
    {G : ℝ → Vec d → Vec d → ℝ} {DxG DyG : ℝ → Vec d → Vec d → Vec d}
    (hG : IsParabolicGreenFunction a G DxG DyG) {t : ℝ} (ht : 0 < t) :
    Continuous (fun p : Vec d × Vec d => G t p.1 p.2) :=
  hG.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
    fun _ => ⟨ht, mem_univ _⟩

/-- **Fubini for the pairing** (with the symmetry (E.3)): for `t ∈ (0, T₀]`,
`(x, y) ↦ φ(x) P(t, x, y) K(y)` is integrable, `y ↦ K(y) ∫ P(t, y, x) φ(x) dx` is integrable and
`∫ K(y) ∫ P(t, y, x) φ(x) dx dy = ∫ φ(x) P_tK(x) dx`. -/
theorem integral_kernel_mul_green_pairing {Λ : ℝ} {a : CoefficientField d Λ}
    {G : ℝ → Vec d → Vec d → ℝ} {DxG DyG : ℝ → Vec d → Vec d → Vec d}
    (hG : IsParabolicGreenFunction a G DxG DyG) {K : Vec d → ℝ} (hKc : Continuous K)
    {φ : Vec d → ℝ} (hφm : AEStronglyMeasurable φ volume)
    (hφw : ∫⁻ z, ENNReal.ofReal (Real.exp (-euclideanNorm z) * φ z ^ 2) < ⊤)
    {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c) {t : ℝ} (ht : 0 < t)
    (hb : ∀ x : Vec d, Integrable (fun y => G t x y * K y) ∧
      ∫ y, |G t x y * K y| ≤ M * Real.exp (-c * euclideanSq x)) :
    Integrable (fun y => K y * ∫ x, G t y x * φ x) ∧
      ∫ y, K y * ∫ x, G t y x * φ x = ∫ x, φ x * ∫ y, G t x y * K y := by
  set F : Vec d × Vec d → ℝ := fun p => φ p.1 * (G t p.1 p.2 * K p.2) with hF
  have hGK : AEStronglyMeasurable (fun p : Vec d × Vec d => G t p.1 p.2 * K p.2)
      ((volume : Measure (Vec d)).prod (volume : Measure (Vec d))) :=
    ((continuous_green_uncurry hG ht).mul (hKc.comp continuous_snd)).aestronglyMeasurable
  have hFm : AEStronglyMeasurable F
      ((volume : Measure (Vec d)).prod (volume : Measure (Vec d))) :=
    hφm.comp_fst.mul hGK
  obtain ⟨Cw, hCw, hw⟩ := exists_gaussBound_of_le (k := fun x : Vec d =>
    M * Real.exp (-c * euclideanSq x)) hM hc 0 fun x => by
      rw [zero_sub, show euclideanSq (-x) = euclideanSq x by
        rw [← euclideanNorm_sq_cr, ← euclideanNorm_sq_cr, ← zero_sub, euclideanNorm_sub_comm,
          sub_zero], abs_of_nonneg (by positivity)]
  have hdom : Integrable (fun x => |φ x| * (M * Real.exp (-c * euclideanSq x))) := by
    have hkc : Continuous (fun x : Vec d => M * Real.exp (-c * euclideanSq x)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_euclideanSq))
    have h := (integrable_mul_of_expWeight hφm hφw hkc.aestronglyMeasurable hCw hw).abs
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ M * Real.exp (-c * euclideanSq x))]
  have hFi : Integrable F ((volume : Measure (Vec d)).prod (volume : Measure (Vec d))) := by
    refine (integrable_prod_iff hFm).2 ⟨Eventually.of_forall fun x => ?_, ?_⟩
    · exact (hb x).1.const_mul (φ x)
    · refine hdom.mono' hFm.norm.integral_prod_right' (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simp only [hF, norm_mul, Real.norm_eq_abs]
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun y => ?_)))
        (hb x).2
      simp only [abs_mul]
  have hsym : ∀ x y, G t y x = G t x y := fun x y => hG.symm t ht y x
  have hL : ∀ y, K y * ∫ x, G t y x * φ x = ∫ x, F (x, y) := fun y => by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hF, hsym x y]
    ring
  have hR : ∀ x, φ x * ∫ y, G t x y * K y = ∫ y, F (x, y) := fun x => by
    rw [← integral_const_mul]
  refine ⟨hFi.integral_prod_right.congr (Eventually.of_forall fun y => (hL y).symm), ?_⟩
  simp_rw [hL, hR]
  exact (integral_integral_swap (f := fun x y => F (x, y)) hFi).symm

/-- **`∫ φ P_tK → ∫ φ K` as `t ↓ 0`**, for `φ` with `∫ e^{-|z|} φ² < ∞`. -/
theorem tendsto_integral_mul_green_initial {Λ : ℝ} {a : CoefficientField d Λ}
    {G : ℝ → Vec d → Vec d → ℝ} {DxG DyG : ℝ → Vec d → Vec d → Vec d}
    (hG : IsParabolicGreenFunction a G DxG DyG) {K : Vec d → ℝ} (hKc : Continuous K)
    {CK : ℝ} (hCK : 0 < CK) (hKb : ∀ y, |K y| ≤ CK * Real.exp (-euclideanSq y / CK))
    {φ : Vec d → ℝ} (hφm : AEStronglyMeasurable φ volume)
    (hφw : ∫⁻ z, ENNReal.ofReal (Real.exp (-euclideanNorm z) * φ z ^ 2) < ⊤)
    {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c)
    (hb : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : Vec d, Integrable (fun y => G t x y * K y) ∧
      ∫ y, |G t x y * K y| ≤ M * Real.exp (-c * euclideanSq x)) :
    Tendsto (fun t => ∫ x, φ x * ∫ y, G t x y * K y) (𝓝[>] 0) (𝓝 (∫ x, φ x * K x)) := by
  obtain ⟨Cw, hCw, hw⟩ := exists_gaussBound_of_le (k := fun x : Vec d =>
    M * Real.exp (-c * euclideanSq x)) hM hc 0 fun x => by
      rw [zero_sub, show euclideanSq (-x) = euclideanSq x by
        rw [← euclideanNorm_sq_cr, ← euclideanNorm_sq_cr, ← zero_sub, euclideanNorm_sub_comm,
          sub_zero], abs_of_nonneg (by positivity)]
  have hdom : Integrable (fun x => |φ x| * (M * Real.exp (-c * euclideanSq x))) := by
    have hkc : Continuous (fun x : Vec d => M * Real.exp (-c * euclideanSq x)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_euclideanSq))
    have h := (integrable_mul_of_expWeight hφm hφw hkc.aestronglyMeasurable hCw hw).abs
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ M * Real.exp (-c * euclideanSq x))]
  have hKb' : ∀ y, |K y| ≤ CK := fun y => (hKb y).trans (by
    calc CK * Real.exp (-euclideanSq y / CK) ≤ CK * 1 := by
          gcongr
          exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.2 (euclideanSq_nonneg_cr y)) hCK.le)
      _ = CK := mul_one _)
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ 1 := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    exact ⟨ht.1, ht.2⟩
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => |φ x| * (M * Real.exp (-c * euclideanSq x))) ?_ ?_ hdom ?_
  · filter_upwards [hsmall] with t ht
    have hGK : AEStronglyMeasurable (fun p : Vec d × Vec d => G t p.1 p.2 * K p.2)
        ((volume : Measure (Vec d)).prod (volume : Measure (Vec d))) :=
      ((continuous_green_uncurry hG ht.1).mul (hKc.comp continuous_snd)).aestronglyMeasurable
    exact hφm.mul hGK.integral_prod_right'
  · filter_upwards [hsmall] with t ht
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (abs_integral_le_integral_abs).trans (hb t ht.1 ht.2 x).2
  · exact Eventually.of_forall fun x =>
      (tendsto_green_mul_initial hG hKc hKb' x).const_mul (φ x)

/-! ## Pairing with `K` -/

/-- A continuous function with a Gaussian bound is integrable. -/
theorem integrable_of_gaussBound {K : Vec d → ℝ} (hKm : AEStronglyMeasurable K volume) {CK : ℝ}
    (hCK : 0 < CK) (hKb : ∀ y, |K y| ≤ CK * Real.exp (-euclideanSq y / CK)) : Integrable K := by
  have h := (integrable_exp_neg_mul_euclideanSq_sub (d := d) (by positivity : 0 < 1 / CK)
    0).const_mul CK
  refine h.mono' hKm (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, zero_sub, show euclideanSq (-y) = euclideanSq y by
    rw [← euclideanNorm_sq_cr, ← euclideanNorm_sq_cr, ← zero_sub, euclideanNorm_sub_comm,
      sub_zero], show -(1 / CK) * euclideanSq y = -euclideanSq y / CK by ring]
  exact hKb y

/-- **Fubini in `(t, y)`**: if `|∫ a(x)e · D(t, y, x) dx| ≤ B` for `t ∈ (t₁, t₂]` and `K` is
integrable, then
`∫ K(y) ∫_{(t₁, t₂]} ∫ a e · D dt dy = ∫_{(t₁, t₂]} ∫ (∫ a e · D) K(y) dy dt`. -/
theorem integral_kernel_mul_flux_swap (a : CoefficientField d Λ) (e : Vec d)
    {D : ℝ → Vec d → Vec d → Vec d}
    (hDm : Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2)) {K : Vec d → ℝ}
    (hK : Integrable K) {t₁ t₂ B : ℝ}
    (hB : ∀ t ∈ Ioc t₁ t₂, ∀ y, |∫ x, dot ((a x).mulVec e) (D t y x)| ≤ B) :
    Integrable (fun y => K y * ∫ t in Ioc t₁ t₂, ∫ x, dot ((a x).mulVec e) (D t y x)) ∧
      ∫ y, K y * ∫ t in Ioc t₁ t₂, ∫ x, dot ((a x).mulVec e) (D t y x) =
        ∫ t in Ioc t₁ t₂, ∫ y, (∫ x, dot ((a x).mulVec e) (D t y x)) * K y := by
  set ν : Measure ℝ := volume.restrict (Ioc t₁ t₂) with hν
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  set Ψ : Vec d × ℝ → ℝ := fun p => ∫ x, dot ((a x).mulVec e) (D p.2 p.1 x) with hΨ
  have hA : AEStronglyMeasurable (fun z => (a z).mulVec e) volume :=
    (aemeasurable_mulVec a aemeasurable_const).aestronglyMeasurable
  have hD3 : Measurable (fun q : (Vec d × ℝ) × Vec d => D q.1.2 q.1.1 q.2) :=
    hDm.comp (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd))
  have hf : AEStronglyMeasurable (fun q : (Vec d × ℝ) × Vec d =>
      dot ((a q.2).mulVec e) (D q.1.2 q.1.1 q.2))
      (((volume : Measure (Vec d)).prod ν).prod (volume : Measure (Vec d))) :=
    continuous_dot_cr.comp_aestronglyMeasurable (hA.comp_snd.prodMk hD3.aestronglyMeasurable)
  have hΨm : AEStronglyMeasurable Ψ ((volume : Measure (Vec d)).prod ν) :=
    hf.integral_prod_right'
  set F : Vec d × ℝ → ℝ := fun p => K p.1 * Ψ p with hF
  have hFm : AEStronglyMeasurable F ((volume : Measure (Vec d)).prod ν) :=
    hK.aestronglyMeasurable.comp_fst.mul hΨm
  have hB' : ∀ᵐ t ∂ν, ∀ y, |Ψ (y, t)| ≤ B := ae_restrict_of_forall_mem measurableSet_Ioc hB
  have hFb : ∀ y, ∀ᵐ t ∂ν, ‖F (y, t)‖ ≤ |K y| * B := fun y => by
    filter_upwards [hB'] with t ht
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (ht y) (abs_nonneg _)
  have hFi : Integrable F ((volume : Measure (Vec d)).prod ν) := by
    refine (integrable_prod_iff hFm).2 ⟨?_, ?_⟩
    · filter_upwards [hFm.prodMk_left] with y hy
      exact (integrable_const (|K y| * B)).mono' hy (hFb y)
    · refine (hK.abs.mul_const (∫ _t, B ∂ν)).mono' hFm.norm.integral_prod_right'
        (Eventually.of_forall fun y => ?_)
      calc ‖∫ t, ‖F (y, t)‖ ∂ν‖ ≤ ∫ t, ‖‖F (y, t)‖‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ _t, |K y| * B ∂ν := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_const _) ?_
            filter_upwards [hFb y] with t ht
            rw [norm_norm]
            exact ht
        _ = |K y| * ∫ _t, B ∂ν := integral_const_mul _ _
  have hL : ∀ y, K y * ∫ t in Ioc t₁ t₂, ∫ x, dot ((a x).mulVec e) (D t y x) =
      ∫ t, F (y, t) ∂ν := fun y => by
    rw [← integral_const_mul]
  have hR : ∀ t, ∫ y, (∫ x, dot ((a x).mulVec e) (D t y x)) * K y = ∫ y, F (y, t) := fun t =>
    integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
  refine ⟨hFi.integral_prod_left.congr (Eventually.of_forall fun y => (hL y).symm), ?_⟩
  exact (integral_congr_ae (Eventually.of_forall hL)).trans
    ((integral_integral_swap (f := fun y t => F (y, t)) hFi).trans
      (integral_congr_ae (Eventually.of_forall hR)).symm)

/-- **The pairing of `green_pairing_sub_eq` with `K`** (R3b, R3c): for `0 < t₁ < t₂` and a
continuous `K` with a Gaussian bound,
`∫ φ P_{t₂}K - ∫ φ P_{t₁}K = ∫_{(t₁, t₂]} ∫ (∫ a(x)e · ∇_xP(t, y, x) dx) K(y) dy dt`. -/
theorem integral_kernel_mul_pairing_sub (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    (a : CoefficientField d Λ) {G : ℝ → Vec d → Vec d → ℝ} {DxG D : ℝ → Vec d → Vec d → Vec d}
    (hG : IsParabolicGreenFunction a G DxG D)
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2))
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (D t x))
    (e : Vec d) {φ : Vec d → ℝ} {g : Vec d → Vec d} (hw : HasWeakGradient univ φ g)
    (hloc : ∀ r : ℝ, 0 < r → MemLp φ 2 (volume.restrict (ball 0 r)) ∧
      MemLp g 2 (volume.restrict (ball 0 r)))
    (hdiv : HasWeakDivergence univ (fun x => (a x).mulVec (e + g x)) (fun _ => 0))
    (hφm : AEStronglyMeasurable φ volume)
    (hφw : ∫⁻ z, ENNReal.ofReal (Real.exp (-euclideanNorm z) * φ z ^ 2) < ⊤)
    (hgm : AEStronglyMeasurable g volume)
    (hgw : ∀ s : ℝ, 0 < s →
      Integrable (fun z => euclideanHeatKernel s z * euclideanSq (e + g z)))
    {K : Vec d → ℝ} (hKc : Continuous K) {CK : ℝ} (hCK : 0 < CK)
    (hKb : ∀ y, |K y| ≤ CK * Real.exp (-euclideanSq y / CK))
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h12 : t₁ < t₂) :
    (∫ x, φ x * ∫ y, G t₂ x y * K y) - (∫ x, φ x * ∫ y, G t₁ x y * K y) =
      ∫ t in Ioc t₁ t₂, ∫ y, (∫ x, dot ((a x).mulVec e) (D t y x)) * K y := by
  have ht₂ : 0 < t₂ := ht₁.trans h12
  obtain ⟨CG, α, hα, hbd⟩ := Lemma914.exists_bounds_gradYVersion hE1 hΛ
  obtain ⟨hCG, hGa, -⟩ := hbd a G DxG D hG hY
  obtain ⟨M, c, hM, hc, hb⟩ := exists_green_mul_gaussBound hG hGa hCG hα hKc hCK hKb ht₂
  obtain ⟨i₂, e₂⟩ := integral_kernel_mul_green_pairing hG hKc hφm hφw hM hc ht₂
    (hb t₂ ht₂ le_rfl)
  obtain ⟨i₁, e₁⟩ := integral_kernel_mul_green_pairing hG hKc hφm hφw hM hc ht₁
    (hb t₁ ht₁ h12.le)
  obtain ⟨C, hC, hu⟩ := exists_abs_coeffSolution_le hE1 hΛ
  have hK : Integrable K := integrable_of_gaussBound hKc.aestronglyMeasurable hCK hKb
  have hB : ∀ t ∈ Ioc t₁ t₂, ∀ y, |∫ x, dot ((a x).mulVec e) (D t y x)| ≤
      Λ * euclideanNorm e * (C / Real.sqrt t₁) := fun t ht y => by
    refine (hu a G DxG D hG hY e t (ht₁.trans ht.1) y).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by linarith) (euclideanNorm_nonneg_cr e))
    exact div_le_div_of_nonneg_left hC.le (Real.sqrt_pos.2 ht₁) (Real.sqrt_le_sqrt ht.1.le)
  obtain ⟨hi, hswap⟩ := integral_kernel_mul_flux_swap a e hm hK hB
  rw [← e₂, ← e₁, ← integral_sub i₂ i₁, ← hswap]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [← mul_sub, green_pairing_sub_eq hE1 hΛ a hG hm hY e hw hloc hdiv hφm hφw hgm hgw y ht₁ h12]

/-- **The identity `(I_T)`** (R3c): for `T > 0` and a continuous `K` with a Gaussian bound,
`∫_0^T ∫ (∫ a(x)e · ∇_xP(t, y, x) dx) K(y) dy dt = ∫ φ P_TK - ∫ φ K`,
where `P_TK(x) = ∫ P(T, x, y) K(y) dy`. Since `u_e(t, y) = -∫ a(x)e · ∇_xP(t, y, x) dx`
(`semigroupSolution`), this is `∫_0^T ∫ u_e K = ∫ φ K - ∫ φ P_TK`. -/
theorem integral_flux_kernel_eq (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    (a : CoefficientField d Λ) {G : ℝ → Vec d → Vec d → ℝ} {DxG D : ℝ → Vec d → Vec d → Vec d}
    (hG : IsParabolicGreenFunction a G DxG D)
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2))
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (D t x))
    (e : Vec d) {φ : Vec d → ℝ} {g : Vec d → Vec d} (hw : HasWeakGradient univ φ g)
    (hloc : ∀ r : ℝ, 0 < r → MemLp φ 2 (volume.restrict (ball 0 r)) ∧
      MemLp g 2 (volume.restrict (ball 0 r)))
    (hdiv : HasWeakDivergence univ (fun x => (a x).mulVec (e + g x)) (fun _ => 0))
    (hφm : AEStronglyMeasurable φ volume)
    (hφw : ∫⁻ z, ENNReal.ofReal (Real.exp (-euclideanNorm z) * φ z ^ 2) < ⊤)
    (hgm : AEStronglyMeasurable g volume)
    (hgw : ∀ s : ℝ, 0 < s →
      Integrable (fun z => euclideanHeatKernel s z * euclideanSq (e + g z)))
    {K : Vec d → ℝ} (hKc : Continuous K) {CK : ℝ} (hCK : 0 < CK)
    (hKb : ∀ y, |K y| ≤ CK * Real.exp (-euclideanSq y / CK)) {T : ℝ} (hT : 0 < T) :
    ∫ t in (0 : ℝ)..T, ∫ y, (∫ x, dot ((a x).mulVec e) (D t y x)) * K y =
      (∫ x, φ x * ∫ y, G T x y * K y) - ∫ x, φ x * K x := by
  set Fn : ℝ → ℝ := fun t => ∫ y, (∫ x, dot ((a x).mulVec e) (D t y x)) * K y with hFn
  have hK : Integrable K := integrable_of_gaussBound hKc.aestronglyMeasurable hCK hKb
  have hII : IntervalIntegrable Fn volume 0 T := by
    have h := (intervalIntegrable_integral_semigroupSolution_mul (G := fun _ => G)
      (DxG := fun _ => DxG) (DyG := fun _ => D) hE1 hΛ a hG hY e hK hT.le).neg
    have heq : Fn = -fun t => ∫ y, semigroupSolution (fun a y => (a y).mulVec e)
        (fun _ => D) a t y * K y := funext fun t => by
      simp only [hFn, Pi.neg_apply, semigroupSolution, neg_mul, integral_neg, neg_neg]
    rw [heq]
    exact h
  have hon : IntegrableOn Fn (uIcc 0 T) := by
    rw [uIcc_of_le hT.le, integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1 hII
  have hcont := intervalIntegral.continuousOn_primitive_interval hon
  have h0 : Tendsto (fun s => ∫ t in (0 : ℝ)..s, Fn t) (𝓝[>] 0) (𝓝 0) := by
    have h := (hcont 0 left_mem_uIcc).tendsto
    rw [intervalIntegral.integral_same] at h
    rw [← nhdsWithin_Ioo_eq_nhdsGT hT]
    exact h.mono_left (nhdsWithin_mono _ (by
      rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self))
  obtain ⟨CG, α, hα, hbd⟩ := Lemma914.exists_bounds_gradYVersion hE1 hΛ
  obtain ⟨hCG, hGa, -⟩ := hbd a G DxG D hG hY
  obtain ⟨M, c, hM, hc, hb⟩ := exists_green_mul_gaussBound hG hGa hCG hα hKc hCK hKb one_pos
  have hlim := tendsto_integral_mul_green_initial hG hKc hCK hKb hφm hφw hM hc hb
  have hid : ∀ᶠ t₁ in 𝓝[>] (0 : ℝ), (∫ x, φ x * ∫ y, G T x y * K y) -
      (∫ x, φ x * ∫ y, G t₁ x y * K y) = (∫ t in (0 : ℝ)..T, Fn t) - ∫ t in (0 : ℝ)..t₁, Fn t := by
    filter_upwards [Ioo_mem_nhdsGT hT] with t₁ ht
    rw [integral_kernel_mul_pairing_sub hE1 hΛ a hG hm hY e hw hloc hdiv hφm hφw hgm hgw hKc hCK
      hKb ht.1 ht.2, intervalIntegral.integral_interval_sub_left hII
      (hII.mono_set (uIcc_subset_uIcc left_mem_uIcc (by
        rw [uIcc_of_le hT.le]; exact ⟨ht.1.le, ht.2.le⟩))),
      intervalIntegral.integral_of_le ht.2.le]
  have hL := (tendsto_const_nhds (x := ∫ x, φ x * ∫ y, G T x y * K y)).sub hlim
  have hR := (tendsto_const_nhds (x := ∫ t in (0 : ℝ)..T, Fn t)).sub h0
  rw [sub_zero] at hR
  exact (tendsto_nhds_unique (hL.congr' hid) hR).symm

/-! ## `(I_T)` for the corrector -/

/-- **The identity `(I_T)` for the corrector, almost surely** (in the notation of b23): for every
`x`, `s, s' > 0` and `T > 0`, with `K(y) = P̄(s', x - y) - P̄(s, x - y)` and
`u_e = semigroupSolution (a ·) e`,
`∫_0^T ∫ u_e(t, y) K(y) dy dt = ∫ φ_e K - ∫ φ_e(z) ∫ P(T, z, y) K(y) dy dz`. -/
theorem corrector_ae_integral_semigroupSolution_eq (hE1 : propositionE1_statement d Λ)
    (hΛ : 1 ≤ Λ) {P : Measure (CoefficientField d Λ)}
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hdata : IsGreenFunctionData P G DxG DyG) (e : Vec d) (φ : Corrector P e) :
    ∀ᵐ a ∂P, ∀ x : Vec d, ∀ s s' : ℝ, 0 < s → 0 < s' → ∀ T : ℝ, 0 < T →
      ∫ t in (0 : ℝ)..T, ∫ y, semigroupSolution (fun a y => (a y).mulVec e) DyG a t y *
          (homogenizedHeatKernel (homogenizedMatrix P) s' (x - y) -
            homogenizedHeatKernel (homogenizedMatrix P) s (x - y)) =
        (∫ y, φ.potential a y * (homogenizedHeatKernel (homogenizedMatrix P) s' (x - y) -
            homogenizedHeatKernel (homogenizedMatrix P) s (x - y))) -
          ∫ z, φ.potential a z * ∫ y, G a T z y *
            (homogenizedHeatKernel (homogenizedMatrix P) s' (x - y) -
              homogenizedHeatKernel (homogenizedMatrix P) s (x - y)) := by
  obtain ⟨hsymm, hA⟩ := Estimate970.homogenizedMatrix_symm_bounds hdata.law hΛ
  filter_upwards [φ.weak_gradient, φ.locally_square_integrable, φ.harmonic,
    corrector_ae_expWeight hΛ φ, corrector_ae_gaussWeight_grad hΛ φ]
    with a hw hloc hdiv hφ hgw
  intro x s s' hs hs' T hT
  obtain ⟨hφm, hφw⟩ := hφ
  obtain ⟨CK, hCK, hKb⟩ := exists_kernelDiff_gaussBound hsymm hΛ hA x hs hs'
  obtain ⟨D, hD, hDY, hDm, hDe⟩ := GreenGradientVersion.exists_measurable_gradY
    (hdata.family.green a) (hdata.family.sliceGradY a)
  have hgm : AEStronglyMeasurable (φ.grad a) volume :=
    (φ.measurable_grad.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have h := integral_flux_kernel_eq hE1 hΛ a hD hDm hDY e hw hloc hdiv hφm hφw hgm hgw
    (continuous_kernelDiff _ x s s') hCK hKb hT
  set K := kernelDiff (homogenizedMatrix P) x s s' with hKdef
  show ∫ t in (0 : ℝ)..T, ∫ y, semigroupSolution (fun a y => (a y).mulVec e) DyG a t y * K y =
    (∫ y, φ.potential a y * K y) - ∫ z, φ.potential a z * ∫ y, G a T z y * K y
  have hcongr : ∫ t in (0 : ℝ)..T, ∫ y, semigroupSolution (fun a y => (a y).mulVec e) DyG a t y *
      K y = -∫ t in (0 : ℝ)..T, ∫ y, (∫ z, dot ((a z).mulVec e) (D t y z)) * K y := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := by
      rw [uIoc_of_le hT.le] at ht
      exact ht.1
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [semigroupSolution]
    rw [integral_coeff_dot_congr (hDe t ht0 y).symm]
    ring
  rw [hcongr, h]
  ring

end CorrectorRepresentation

end QSH
