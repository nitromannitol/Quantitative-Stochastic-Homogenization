import QuantitativeStochasticHomogenization.Ch08.Sec02.SteklovAverage
import QuantitativeStochasticHomogenization.Ch08.Sec02.GlobalMeyersReverseHolder

/-!
# Section 8.2, (8.17): the Steklov inequality at almost every time, with the cutoff `ψ²`

Armstrong–Kuusi–Mourrat, Section 8.2, the global Meyers estimate (8.17) (AKM 19150-19162).
Filled gap: (8.17) is cited; the energy inequality up to the parabolic boundary is proved by
Steklov averaging (RULING-8-2 item 7). This file is step 3 of the route in
`GlobalMeyersEnergy.lean`, at a fixed time.

For a bounded `C¹` function `ψ` with bounded derivatives, the weight `χ = ψ(·, t)²` satisfies the
hypotheses of `steklov_slice_le_pdz`, with `∂ᵢχ = 2 ψ ∂ᵢψ` (`spaceGradC1_sq_slice_pdz`). With
`g_i` a strongly measurable representative of `G_i`, zero outside `U × (t₀, t₁)`
(`fluxRep_pdz`), and `G^h_i` its backward Steklov average in time (`steklovAvgST`), Fubini gives
`∫_{U × (max(t-h, t₀), t]} G_i φ = h ∫_U φ G^h_i(·, t)` (`setIntegral_flux_slice_eq_pdz`). So, for
almost every `t ∈ (t₀, t₁)`, with `Φ_i = ψ² ∂ᵢv + 2 ψ v ∂ᵢψ` (`cutoffTestGrad_pdz`) and `V` the
extension of `v²` by zero outside `U × (t₀, t₁)` (`sqExt_pdz`):
`(2h)⁻¹ ∫_U ψ(t)² (v(t)² - V(t - h)) ≤ -∑ᵢ ∫_U Φ_i(t) G^h_i(t)` (`ae_steklov_slice_le_pdz`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The weight `ψ(·, t)²` -/

theorem contDiff_sq_slice_pdz {ψ : Vec d × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (t : ℝ) :
    ContDiff ℝ 1 (fun x : Vec d => ψ (x, t) ^ 2) :=
  (hψ.comp (contDiff_id.prodMk contDiff_const)).pow 2

/-- `∂ᵢ (ψ(·, t)²) = 2 ψ ∂ᵢψ`. -/
theorem spaceGradC1_sq_slice_pdz {ψ : Vec d × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (t : ℝ)
    (x : Vec d) (i : Fin d) :
    PDE.spaceGradC1 (fun y : Vec d => ψ (y, t) ^ 2) x i =
      2 * ψ (x, t) * PDE.parSpaceGrad ψ (x, t) i := by
  have h1 := hasFDerivAt_prodMk_left (𝕜 := ℝ) x t
  have h2 : HasFDerivAt ψ (fderiv ℝ ψ (x, t)) (x, t) :=
    (hψ.differentiable (by norm_num) (x, t)).hasFDerivAt
  have h3 := (hasDerivAt_pow 2 (ψ (x, t))).comp_hasFDerivAt x (h2.comp x h1)
  have h4 : fderiv ℝ (fun y : Vec d => ψ (y, t) ^ 2) x = _ := h3.fderiv
  unfold PDE.spaceGradC1 PDE.parSpaceGrad
  rw [h4]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, smul_eq_mul]
  norm_num

/-- `∂ₜ (ψ(x, ·)²) = 2 ψ ∂ₜψ`. -/
theorem hasDerivAt_sq_time_pdz {ψ : Vec d × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (x : Vec d)
    (τ : ℝ) :
    HasDerivAt (fun σ => ψ (x, σ) ^ 2) (2 * ψ (x, τ) * PDE.parTimeDeriv ψ (x, τ)) τ := by
  have h1 : HasDerivAt (fun σ : ℝ => (x, σ)) ((0 : Vec d), (1 : ℝ)) τ :=
    (hasDerivAt_const τ x).prodMk (hasDerivAt_id τ)
  have h2 : HasFDerivAt ψ (fderiv ℝ ψ (x, τ)) (x, τ) :=
    (hψ.differentiable (by norm_num) (x, τ)).hasFDerivAt
  have h3 : HasDerivAt (fun σ => ψ (x, σ) ^ 2) _ τ := (h2.comp_hasDerivAt τ h1).pow (n := 2)
  convert h3 using 1
  norm_num [PDE.parTimeDeriv, Function.comp_apply]

/-- `|∂ᵢψ| ≤ K + 1` when `|∇ψ|² ≤ K`. -/
theorem abs_parSpaceGrad_le_pdz {ψ : Vec d × ℝ → ℝ} {K : ℝ}
    (hK : ∀ z, PDE.vecNormSq (PDE.parSpaceGrad ψ z) ≤ K) (z : Vec d × ℝ) (i : Fin d) :
    |PDE.parSpaceGrad ψ z i| ≤ K + 1 := by
  have hs := Finset.single_le_sum (f := fun j => PDE.parSpaceGrad ψ z j * PDE.parSpaceGrad ψ z j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  have h : PDE.parSpaceGrad ψ z i * PDE.parSpaceGrad ψ z i ≤ K := hs.trans (hK z)
  nlinarith [abs_mul_abs_self (PDE.parSpaceGrad ψ z i), abs_nonneg (PDE.parSpaceGrad ψ z i),
    sq_nonneg (|PDE.parSpaceGrad ψ z i| - 1 / 2)]

/-- The bounds of the weight `χ = ψ(·, t)²` for `steklov_slice_le_pdz`. -/
theorem sq_slice_bounds_pdz {ψ : Vec d × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {K : ℝ}
    (hK : ∀ z, |ψ z| ≤ K ∧ |PDE.parTimeDeriv ψ z| ≤ K ∧
      PDE.vecNormSq (PDE.parSpaceGrad ψ z) ≤ K) (t : ℝ) :
    (∀ x, |ψ (x, t) ^ 2| ≤ K ^ 2 + 2 * K * (K + 1)) ∧
    (∀ x i, |PDE.spaceGradC1 (fun y => ψ (y, t) ^ 2) x i| ≤ K ^ 2 + 2 * K * (K + 1)) ∧
    ∀ x, 0 ≤ ψ (x, t) ^ 2 := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK (0, 0)).1
  refine ⟨fun x => ?_, fun x i => ?_, fun x => sq_nonneg _⟩
  · have h := (hK (x, t)).1
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs (ψ (x, t)), abs_nonneg (ψ (x, t)),
      mul_self_le_mul_self (abs_nonneg (ψ (x, t))) h, mul_nonneg hK0 (by linarith : 0 ≤ K + 1)]
  · rw [spaceGradC1_sq_slice_pdz hψ, abs_mul, abs_mul, abs_two]
    have h1 := (hK (x, t)).1
    have h2 := abs_parSpaceGrad_le_pdz (fun z => (hK z).2.2) (x, t) i
    have h3 := mul_le_mul h1 h2 (abs_nonneg _) hK0
    nlinarith [abs_nonneg (ψ (x, t)), abs_nonneg (PDE.parSpaceGrad ψ (x, t) i), sq_nonneg K]

/-! ## The representative of the flux, the test gradient, the extension of `v²` -/

/-- A strongly measurable representative of `G_i` on `U × (t₀, t₁)`, zero outside. -/
def fluxRep_pdz (U : Set (Vec d)) (t₀ t₁ : ℝ) {G : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁))) (i : Fin d) :
    Vec d × ℝ → ℝ :=
  (U ×ˢ Ioo t₀ t₁).indicator ((hG i).aestronglyMeasurable.mk _)

theorem fluxRep_props_pdz {U : Set (Vec d)} (hU : MeasurableSet U) {t₀ t₁ : ℝ}
    {G : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁))) (i : Fin d) :
    StronglyMeasurable (fluxRep_pdz U t₀ t₁ hG i) ∧
    MemLp (fluxRep_pdz U t₀ t₁ hG i) 2 volume ∧
    (fun z => G z i) =ᵐ[volume.restrict (U ×ˢ Ioo t₀ t₁)] fluxRep_pdz U t₀ t₁ hG i ∧
    ∀ z ∉ U ×ˢ Ioo t₀ t₁, fluxRep_pdz U t₀ t₁ hG i z = 0 := by
  have hS : MeasurableSet (U ×ˢ Ioo t₀ t₁) := hU.prod measurableSet_Ioo
  have a := (hG i).aestronglyMeasurable
  have hae : (fun z => G z i) =ᵐ[volume.restrict (U ×ˢ Ioo t₀ t₁)]
      fluxRep_pdz U t₀ t₁ hG i := by
    filter_upwards [a.ae_eq_mk, ae_restrict_mem hS] with z hz hzS
    unfold fluxRep_pdz
    rw [indicator_of_mem hzS]
    exact hz
  refine ⟨a.stronglyMeasurable_mk.indicator hS, ?_, hae, fun z hz => ?_⟩
  · unfold fluxRep_pdz
    rw [memLp_indicator_iff_restrict hS]
    exact (hG i).ae_eq a.ae_eq_mk
  · unfold fluxRep_pdz
    exact indicator_of_notMem hz _

/-- The test gradient `Φ_i = ψ² ∂ᵢu + 2 ψ u ∂ᵢψ`, so that `∇(ψ² u) = Φ`. -/
def cutoffTestGrad_pdz (u : Vec d × ℝ → ℝ) (Du : Vec d × ℝ → Vec d) (ψ : Vec d × ℝ → ℝ)
    (z : Vec d × ℝ) (i : Fin d) : ℝ :=
  ψ z ^ 2 * Du z i + 2 * ψ z * u z * PDE.parSpaceGrad ψ z i

/-- The extension of `u²` by zero outside `U × (t₀, t₁)`. -/
def sqExt_pdz (U : Set (Vec d)) (t₀ t₁ : ℝ) (u : Vec d × ℝ → ℝ) : Vec d × ℝ → ℝ :=
  (U ×ˢ Ioo t₀ t₁).indicator fun z => u z ^ 2

theorem sqExt_eq_pdz {U : Set (Vec d)} {t₀ t₁ : ℝ} (u : Vec d × ℝ → ℝ) {x : Vec d}
    (hx : x ∈ U) {τ : ℝ} (hτ : τ < t₁) :
    sqExt_pdz U t₀ t₁ u (x, τ) = zeroExtBefore_pdz u t₀ τ x ^ 2 := by
  unfold sqExt_pdz zeroExtBefore_pdz
  by_cases h : t₀ < τ
  · rw [indicator_of_mem (show (x, τ) ∈ U ×ˢ Ioo t₀ t₁ from ⟨hx, h, hτ⟩), ite_eq_left h]
  · rw [indicator_of_notMem (show (x, τ) ∉ U ×ˢ Ioo t₀ t₁ from fun hm => h hm.2.1),
      ite_eq_right h, zero_pow two_ne_zero]

/-! ## The flux term at a fixed time by Fubini -/

/-- `∫_{U × (max(t-h, t₀), t]} G_i φ = h ∫_U φ G^h_i(·, t)` for `φ ∈ L²(U)`, `t < t₁`. -/
theorem setIntegral_flux_slice_eq_pdz {U : Set (Vec d)} (hU : MeasurableSet U) {t₀ t₁ : ℝ}
    {G : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁))) (i : Fin d)
    {φ : Vec d → ℝ} (hφ : MemLp φ 2 (volume.restrict U)) {t h : ℝ} (ht : t < t₁)
    (hh : 0 < h) :
    ∫ z in U ×ˢ Ioc (max (t - h) t₀) t, G z i * φ z.1 =
      h * ∫ x in U, φ x * steklovAvgST h (fluxRep_pdz U t₀ t₁ hG i) (x, t) := by
  obtain ⟨-, hgL, hgae, hg0⟩ := fluxRep_props_pdz hU hG i
  set g := fluxRep_pdz U t₀ t₁ hG i
  have hS : MeasurableSet (U ×ˢ Ioo t₀ t₁) := hU.prod measurableSet_Ioo
  have hAS : U ×ˢ Ioc (max (t - h) t₀) t ⊆ U ×ˢ Ioo t₀ t₁ :=
    prod_mono subset_rfl fun τ hτ => ⟨(le_max_right _ _).trans_lt hτ.1, hτ.2.trans_lt ht⟩
  have e1 : ∫ z in U ×ˢ Ioc (max (t - h) t₀) t, G z i * φ z.1 =
      ∫ z in U ×ˢ Ioc (max (t - h) t₀) t, g z * φ z.1 := by
    refine setIntegral_congr_ae (hU.prod measurableSet_Ioc) ?_
    filter_upwards [(ae_restrict_iff' hS).1 hgae] with z hz hzA
    rw [hz (hAS hzA)]
  have e2 : ∫ z in U ×ˢ Ioc (t - h) t, g z * φ z.1 =
      ∫ z in U ×ˢ Ioc (max (t - h) t₀) t, g z * φ z.1 := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hU.prod measurableSet_Ioc)
      (prod_mono subset_rfl (Ioc_subset_Ioc_left (le_max_left _ _))) fun z hz => ?_
    have hzS : z ∉ U ×ˢ Ioo t₀ t₁ := by
      rintro ⟨-, hz1, -⟩
      refine hz.2 ⟨hz.1.1, max_lt hz.1.2.1 hz1, hz.1.2.2⟩
    rw [hg0 z hzS, zero_mul]
  have hint : IntegrableOn (fun z : Vec d × ℝ => g z * φ z.1) (U ×ˢ Ioc (t - h) t) :=
    (hgL.restrict _).integrable_mul (memLp_comp_fst_pdz measure_Ioc_lt_top.ne hφ)
  rw [e1, ← e2, Measure.volume_eq_prod, setIntegral_prod _ hint, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [integral_mul_const, setIntegral_Ioc_eq_mul_steklovAvg hh]
  simp only [steklovAvgST]
  ring

/-! ## The inequality at almost every time -/

/-- **The Steklov inequality at almost every time (step 3).** For `v ∈ H¹_par,⊔`, `∂ₜv = ∇·G`,
`ψ` as in `parabolicDirichletZeroCutoffEnergy_statement`, and `h > 0`, for almost every
`t ∈ (t₀, t₁)`: `(2h)⁻¹ ∫_U ψ(t)² (v(t)² - V(t - h)) ≤ -∑ᵢ ∫_U Φ_i(t) G^h_i(t)`.
Filled gap (AKM 19150-19162; RULING-8-2 item 7). -/
theorem ae_steklov_slice_le_pdz {U : Set (Vec d)} {t₀ t₁ : ℝ} (hU : IsOpen U)
    (v : PDE.ParH1Function U (Ioo t₀ t₁)) {G : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)))
    (hdz : IsParabolicDirichletZero U t₀ t₁ v.toFun v.grad)
    (hv : IsParabolicFluxSolution U (Ioo t₀ t₁) v G)
    {ψ : Vec d × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {K : ℝ}
    (hK : ∀ z, |ψ z| ≤ K ∧ |PDE.parTimeDeriv ψ z| ≤ K ∧
      PDE.vecNormSq (PDE.parSpaceGrad ψ z) ≤ K)
    {h : ℝ} (hh : 0 < h) :
    ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      (∫ x in U, ψ (x, t) ^ 2 *
          (v.toFun (x, t) ^ 2 - sqExt_pdz U t₀ t₁ v.toFun (x, t - h))) / (2 * h) ≤
        -∑ i, ∫ x in U, cutoffTestGrad_pdz v.toFun v.grad ψ (x, t) i *
          steklovAvgST h (fluxRep_pdz U t₀ t₁ hG i) (x, t) := by
  have hprev_ae : ∀ᵐ t ∂volume, t - h ∈ Ioo t₀ t₁ →
      MemLp (fun x => v.toFun (x, t - h)) 2 (volume.restrict U) :=
    (measurePreserving_sub_right volume h).quasiMeasurePreserving.ae
      (p := fun τ => τ ∈ Ioo t₀ t₁ → MemLp (fun x => v.toFun (x, τ)) 2 (volume.restrict U))
      (ae_imp_of_ae_restrict (hdz.1.mono fun τ hτ => hτ.1))
  filter_upwards [hdz.1, ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hprev_ae]
    with t hH ht hp
  have hprev : MemLp (zeroExtBefore_pdz v.toFun t₀ (t - h)) 2 (volume.restrict U) := by
    by_cases hA : t₀ < t - h
    · have e : zeroExtBefore_pdz v.toFun t₀ (t - h) = fun x => v.toFun (x, t - h) :=
        funext fun _ => ite_eq_left hA
      rw [e]
      exact hp ⟨hA, by linarith [ht.2]⟩
    · have e : zeroExtBefore_pdz v.toFun t₀ (t - h) = fun _ => 0 :=
        funext fun _ => ite_eq_right hA
      rw [e]
      exact MemLp.zero
  obtain ⟨hχb, hχg, hχ0⟩ := sq_slice_bounds_pdz hψ hK t
  have hstep := steklov_slice_le_pdz hU v hG hv hdz.2 (contDiff_sq_slice_pdz hψ t) hχb hχg hχ0
    ht hh hH hprev
  have hΦ : ∀ x i, ψ (x, t) ^ 2 * v.grad (x, t) i +
      v.toFun (x, t) * PDE.spaceGradC1 (fun y => ψ (y, t) ^ 2) x i =
      cutoffTestGrad_pdz v.toFun v.grad ψ (x, t) i := by
    intro x i
    rw [spaceGradC1_sq_slice_pdz hψ]
    unfold cutoffTestGrad_pdz
    ring
  simp only [hΦ] at hstep
  have hφL2 : ∀ i, MemLp (fun x => cutoffTestGrad_pdz v.toFun v.grad ψ (x, t) i) 2
      (volume.restrict U) := by
    intro i
    have hw := memLp_weightedGrad_pdz (contDiff_sq_slice_pdz hψ t) hχb hχg hH.toH10Function i
    have e : (fun x => cutoffTestGrad_pdz v.toFun v.grad ψ (x, t) i) = fun x =>
        ψ (x, t) ^ 2 * v.grad (x, t) i +
          v.toFun (x, t) * PDE.spaceGradC1 (fun y => ψ (y, t) ^ 2) x i :=
      funext fun x => (hΦ x i).symm
    rw [e]
    exact hw
  have hAS : U ×ˢ Ioc (max (t - h) t₀) t ⊆ U ×ˢ Ioo t₀ t₁ :=
    prod_mono subset_rfl fun τ hτ => ⟨(le_max_right _ _).trans_lt hτ.1, hτ.2.trans_lt ht.2⟩
  have hGA : ∀ i, MemLp (fun z => G z i) 2
      (volume.restrict (U ×ˢ Ioc (max (t - h) t₀) t)) := fun i =>
    (hG i).mono_measure (Measure.restrict_mono hAS le_rfl)
  have hR : ∫ z in U ×ˢ Ioc (max (t - h) t₀) t, ∑ i, G z i *
        cutoffTestGrad_pdz v.toFun v.grad ψ (z.1, t) i =
      h * ∑ i, ∫ x in U, cutoffTestGrad_pdz v.toFun v.grad ψ (x, t) i *
        steklovAvgST h (fluxRep_pdz U t₀ t₁ hG i) (x, t) := by
    rw [integral_finsetSum
      (f := fun i z => G z i * cutoffTestGrad_pdz v.toFun v.grad ψ (z.1, t) i)
      Finset.univ fun i _ => (hGA i).integrable_mul
      (memLp_comp_fst_pdz measure_Ioc_lt_top.ne (hφL2 i)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ =>
      setIntegral_flux_slice_eq_pdz hU.measurableSet hG i (hφL2 i) ht.2 hh
  have hL : ∫ x in U, ψ (x, t) ^ 2 *
        (v.toFun (x, t) ^ 2 - sqExt_pdz U t₀ t₁ v.toFun (x, t - h)) =
      ∫ x in U, ψ (x, t) ^ 2 *
        (v.toFun (x, t) ^ 2 - zeroExtBefore_pdz v.toFun t₀ (t - h) x ^ 2) :=
    setIntegral_congr_fun hU.measurableSet fun x hx => by
      simp only [sqExt_eq_pdz v.toFun hx (show t - h < t₁ by linarith [ht.2])]
  rw [hR] at hstep
  rw [hL, div_le_iff₀ (by positivity)]
  linear_combination 2 * hstep

end QSH
