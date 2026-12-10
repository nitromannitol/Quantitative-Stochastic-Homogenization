import QuantitativeStochasticHomogenization.Ch08.Sec02.GlobalMeyersEnergyIntegrated

/-!
# Section 8.2, (8.17): the energy inequality of `H¹_par,⊔` with a cutoff

Armstrong–Kuusi–Mourrat, Section 8.2, the global Meyers estimate (8.17) (AKM 19150-19162).
Filled gap: (8.17) is cited; the energy inequality up to the parabolic boundary is proved by
Steklov averaging (RULING-8-2 item 7). This file is step 4 of the route in
`GlobalMeyersEnergy.lean`: the limit `h → 0` in `steklovDiff_le_pdz`,
`∫_{U × I} D_h ≤ -∑ᵢ ∫_{U × J} Φ_i G^h_i`.

* the left side tends to `-∫_{U × J} v² ψ ∂ₜψ` by dominated convergence: `|D_h| ≤ K² v²` by the
  mean value theorem (`abs_sq_sub_shift_le_pdz`), and `D_h → -1_{τ ≤ s} v² ψ ∂ₜψ` off the null set
  `{τ = s}` (`tendsto_steklovDiff_pdz`);
* the right side tends to `-∫_{U × J} G · Φ`, since `G^h_i → g_i` in `L²`
  (`tendsto_eLpNorm_steklovAvgST_sub`) and `g_i = G_i` almost everywhere on `U × I`
  (`tendsto_flux_steklov_pdz`).

This gives `parabolicDirichletZeroCutoffEnergy : parabolicDirichletZeroCutoffEnergy_statement`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The difference quotient: the mean value bound and the limit -/

/-- `|ψ(x, τ)² - ψ(x, τ + h)²| ≤ 2 K² h`, by the mean value theorem. -/
theorem abs_sq_sub_shift_le_pdz {ψ : Vec d × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {K : ℝ}
    (hK : ∀ z, |ψ z| ≤ K ∧ |PDE.parTimeDeriv ψ z| ≤ K ∧
      PDE.vecNormSq (PDE.parSpaceGrad ψ z) ≤ K) (x : Vec d) (τ : ℝ) {h : ℝ} (hh : 0 < h) :
    |ψ (x, τ) ^ 2 - ψ (x, τ + h) ^ 2| ≤ 2 * K ^ 2 * h := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK (0, 0)).1
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope (fun σ => ψ (x, σ) ^ 2)
    (fun σ => 2 * ψ (x, σ) * PDE.parTimeDeriv ψ (x, σ)) (by linarith : τ < τ + h)
    (fun σ _ => (hasDerivAt_sq_time_pdz hψ x σ).continuousAt.continuousWithinAt)
    (fun σ _ => hasDerivAt_sq_time_pdz hψ x σ)
  have hb : |2 * ψ (x, c) * PDE.parTimeDeriv ψ (x, c)| ≤ 2 * K ^ 2 := by
    rw [abs_mul, abs_mul, abs_two]
    have h1 := mul_le_mul (hK (x, c)).1 (hK (x, c)).2.1 (abs_nonneg _) hK0
    nlinarith [abs_nonneg (ψ (x, c)), abs_nonneg (PDE.parTimeDeriv ψ (x, c))]
  have hc' : 2 * ψ (x, c) * PDE.parTimeDeriv ψ (x, c) =
      (ψ (x, τ + h) ^ 2 - ψ (x, τ) ^ 2) / h := by
    simpa only [add_sub_cancel_left] using hc
  rw [hc', abs_div, abs_of_pos hh, div_le_iff₀ hh] at hb
  rw [abs_sub_comm]
  exact hb

/-- `|D_h| ≤ K² v²`. -/
theorem norm_steklovDiff_le_pdz {J : Set ℝ} (u : Vec d × ℝ → ℝ) {ψ : Vec d × ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) {K : ℝ}
    (hK : ∀ z, |ψ z| ≤ K ∧ |PDE.parTimeDeriv ψ z| ≤ K ∧
      PDE.vecNormSq (PDE.parSpaceGrad ψ z) ≤ K) {h : ℝ} (hh : 0 < h) (z : Vec d × ℝ) :
    ‖steklovDiff_pdz J u ψ h z‖ ≤ K ^ 2 * u z ^ 2 := by
  unfold steklovDiff_pdz
  by_cases hc : z ∈ {w : Vec d × ℝ | w.2 + h ∈ J}
  · rw [indicator_of_mem hc]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * h),
      abs_of_nonneg (sq_nonneg (u z)), div_le_iff₀ (by positivity)]
    have h1 := abs_sq_sub_shift_le_pdz hψ hK z.1 z.2 hh
    simp only [Prod.mk.eta] at h1
    nlinarith [sq_nonneg (u z), mul_le_mul_of_nonneg_right h1 (sq_nonneg (u z))]
  · rw [indicator_of_notMem hc, norm_zero]
    positivity

/-- `{τ = s}` is a null set of `ℝ^d × ℝ`. -/
theorem ae_snd_ne_pdz (s : ℝ) : ∀ᵐ z ∂(volume : Measure (Vec d × ℝ)), z.2 ≠ s := by
  rw [ae_iff]
  have e : {a : Vec d × ℝ | ¬a.2 ≠ s} = univ ×ˢ {s} := by
    ext z
    simp
  rw [e, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- **The limit of the difference quotient.** `∫_{U × I} D_h → ∫_{U × I} -1_{τ ≤ s} v² ψ ∂ₜψ`
as `h → 0⁺`, by dominated convergence. -/
theorem tendsto_steklovDiff_pdz {U : Set (Vec d)} (hU : MeasurableSet U) {t₀ t₁ : ℝ}
    (v : PDE.ParH1Function U (Ioo t₀ t₁)) {ψ : Vec d × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {K : ℝ}
    (hK : ∀ z, |ψ z| ≤ K ∧ |PDE.parTimeDeriv ψ z| ≤ K ∧
      PDE.vecNormSq (PDE.parSpaceGrad ψ z) ≤ K)
    (s : ℝ) {hs : ℕ → ℝ} (hs0 : ∀ n, 0 < hs n) (hlim : Tendsto hs atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z in U ×ˢ Ioo t₀ t₁,
        steklovDiff_pdz (Ioo t₀ t₁ ∩ Iic s) v.toFun ψ (hs n) z) atTop
      (𝓝 (∫ z in U ×ˢ Ioo t₀ t₁, {w : Vec d × ℝ | w.2 ≤ s}.indicator
        (fun w => -(v.toFun w ^ 2 * ψ w * PDE.parTimeDeriv ψ w)) z)) := by
  have hJm : MeasurableSet (Ioo t₀ t₁ ∩ Iic s) := measurableSet_Ioo.inter measurableSet_Iic
  have hS : MeasurableSet (U ×ˢ Ioo t₀ t₁) := hU.prod measurableSet_Ioo
  refine tendsto_integral_of_dominated_convergence (fun z => K ^ 2 * v.toFun z ^ 2)
    (fun n => (integrableOn_steklovDiff_pdz v hJm hψ (fun z => (hK z).1)
      (hs n)).aestronglyMeasurable)
    (v.memL2.integrable_sq.const_mul _)
    (fun n => Eventually.of_forall (norm_steklovDiff_le_pdz v.toFun hψ hK (hs0 n))) ?_
  filter_upwards [ae_restrict_of_ae (ae_snd_ne_pdz s), ae_restrict_mem hS] with z hzs hz
  rcases lt_or_gt_of_ne hzs with hlt | hgt
  · have hT := (hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_sq_time_pdz hψ z.1 z.2)).comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => (hs0 n).ne'⟩)
    have hT2 := hT.const_mul (-(v.toFun z ^ 2) / 2)
    have hlim0 : -(v.toFun z ^ 2) / 2 * (2 * ψ (z.1, z.2) * PDE.parTimeDeriv ψ (z.1, z.2)) =
        {w : Vec d × ℝ | w.2 ≤ s}.indicator
          (fun w => -(v.toFun w ^ 2 * ψ w * PDE.parTimeDeriv ψ w)) z := by
      rw [indicator_of_mem (show z ∈ {w : Vec d × ℝ | w.2 ≤ s} from hlt.le)]
      simp only [Prod.mk.eta]
      ring
    rw [← hlim0]
    refine hT2.congr' ?_
    have hpos : (0 : ℝ) < min (s - z.2) (t₁ - z.2) := lt_min (by linarith) (by linarith [hz.2.2])
    filter_upwards [hlim.eventually (gt_mem_nhds hpos)] with n hn
    obtain ⟨hn1, hn2⟩ := lt_min_iff.1 hn
    have hmem : z ∈ {w : Vec d × ℝ | w.2 + hs n ∈ Ioo t₀ t₁ ∩ Iic s} :=
      ⟨⟨by linarith [hz.2.1, hs0 n], by linarith⟩, show z.2 + hs n ≤ s by linarith⟩
    unfold steklovDiff_pdz
    rw [indicator_of_mem hmem]
    simp only [Function.comp_apply, smul_eq_mul, Prod.mk.eta]
    ring
  · have h0 : ∀ n, steklovDiff_pdz (Ioo t₀ t₁ ∩ Iic s) v.toFun ψ (hs n) z = 0 := fun n => by
      unfold steklovDiff_pdz
      refine indicator_of_notMem (fun hm => ?_) _
      have h2 : z.2 + hs n ≤ s := hm.2
      linarith [hs0 n]
    have h0' : {w : Vec d × ℝ | w.2 ≤ s}.indicator
        (fun w => -(v.toFun w ^ 2 * ψ w * PDE.parTimeDeriv ψ w)) z = 0 :=
      indicator_of_notMem (fun hm => by
        have h2 : z.2 ≤ s := hm
        linarith) _
    rw [h0']
    simp only [h0]
    exact tendsto_const_nhds

/-- The integral of the limit: `∫_{U × I} -1_{τ ≤ s} v² ψ ∂ₜψ = -∫_{U × J} v² ψ ∂ₜψ`. -/
theorem setIntegral_limit_eq_pdz {U : Set (Vec d)} {t₀ t₁ : ℝ} (u ψ ψt : Vec d × ℝ → ℝ)
    (s : ℝ) :
    ∫ z in U ×ˢ Ioo t₀ t₁, {w : Vec d × ℝ | w.2 ≤ s}.indicator
        (fun w => -(u w ^ 2 * ψ w * ψt w)) z =
      -∫ z in U ×ˢ (Ioo t₀ t₁ ∩ Iic s), u z ^ 2 * ψ z * ψt z := by
  have hset : U ×ˢ Ioo t₀ t₁ ∩ {w : Vec d × ℝ | w.2 ≤ s} = U ×ˢ (Ioo t₀ t₁ ∩ Iic s) := by
    ext z
    simp only [mem_inter_iff, mem_prod, mem_ofPred_eq, mem_Iic]
    tauto
  rw [setIntegral_indicator (measurableSet_le measurable_snd measurable_const), hset,
    integral_neg]

/-! ## The flux term -/

/-- **The limit of the flux term.** `∑ᵢ ∫_{U × J} Φ_i G^h_i → ∫_{U × J} G · Φ` as `h → 0⁺`. -/
theorem tendsto_flux_steklov_pdz {U : Set (Vec d)} {t₀ t₁ : ℝ} (hU : IsOpen U)
    (v : PDE.ParH1Function U (Ioo t₀ t₁)) {G : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)))
    {ψ : Vec d × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {K : ℝ}
    (hK : ∀ z, |ψ z| ≤ K ∧ |PDE.parTimeDeriv ψ z| ≤ K ∧
      PDE.vecNormSq (PDE.parSpaceGrad ψ z) ≤ K)
    (s : ℝ) {hs : ℕ → ℝ} (hs0 : ∀ n, 0 < hs n) (hlim : Tendsto hs atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i, ∫ z in U ×ˢ (Ioo t₀ t₁ ∩ Iic s),
        cutoffTestGrad_pdz v.toFun v.grad ψ z i *
          steklovAvgST (hs n) (fluxRep_pdz U t₀ t₁ hG i) z) atTop
      (𝓝 (∫ z in U ×ˢ (Ioo t₀ t₁ ∩ Iic s), ∑ i, G z i *
        cutoffTestGrad_pdz v.toFun v.grad ψ z i)) := by
  have hJI : U ×ˢ (Ioo t₀ t₁ ∩ Iic s) ⊆ U ×ˢ Ioo t₀ t₁ :=
    prod_mono subset_rfl inter_subset_left
  have hμ : volume.restrict (U ×ˢ (Ioo t₀ t₁ ∩ Iic s)) ≤ volume.restrict (U ×ˢ Ioo t₀ t₁) :=
    Measure.restrict_mono hJI le_rfl
  have hlimi : ∀ i, Tendsto (fun n => ∫ z in U ×ˢ (Ioo t₀ t₁ ∩ Iic s),
      cutoffTestGrad_pdz v.toFun v.grad ψ z i *
        steklovAvgST (hs n) (fluxRep_pdz U t₀ t₁ hG i) z) atTop
      (𝓝 (∫ z in U ×ˢ (Ioo t₀ t₁ ∩ Iic s), G z i *
        cutoffTestGrad_pdz v.toFun v.grad ψ z i)) := by
    intro i
    obtain ⟨hgsm, hgL, hgae, -⟩ := fluxRep_props_pdz hU.measurableSet hG i
    have hconv := tendsto_eLpNorm_steklovAvgST_sub (μ := (volume : Measure (Vec d))) hgsm hgL
      hs0 hlim
    have h := tendsto_integral_mul_of_eLpNorm_sub_tendsto_pdz
      (μ := volume.restrict (U ×ˢ (Ioo t₀ t₁ ∩ Iic s)))
      ((memLp_cutoffTestGrad_pdz v hψ hK i).mono_measure hμ) (hgL.restrict _)
      (fun n => (memLp_steklovAvgST (μ := (volume : Measure (Vec d))) hgsm hgL
        (hs0 n)).restrict _)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv (fun _ => zero_le)
        fun n => eLpNorm_mono_measure _ Measure.restrict_le_self)
    have e : ∫ z in U ×ˢ (Ioo t₀ t₁ ∩ Iic s), cutoffTestGrad_pdz v.toFun v.grad ψ z i *
          fluxRep_pdz U t₀ t₁ hG i z =
        ∫ z in U ×ˢ (Ioo t₀ t₁ ∩ Iic s), G z i * cutoffTestGrad_pdz v.toFun v.grad ψ z i := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hJI hgae] with z hz
      show cutoffTestGrad_pdz v.toFun v.grad ψ z i * fluxRep_pdz U t₀ t₁ hG i z =
        G z i * cutoffTestGrad_pdz v.toFun v.grad ψ z i
      rw [← (hz : G z i = fluxRep_pdz U t₀ t₁ hG i z), mul_comm]
    rw [← e]
    exact h
  have e2 : ∫ z in U ×ˢ (Ioo t₀ t₁ ∩ Iic s), ∑ i, G z i *
        cutoffTestGrad_pdz v.toFun v.grad ψ z i =
      ∑ i, ∫ z in U ×ˢ (Ioo t₀ t₁ ∩ Iic s), G z i * cutoffTestGrad_pdz v.toFun v.grad ψ z i :=
    integral_finsetSum (f := fun i z => G z i * cutoffTestGrad_pdz v.toFun v.grad ψ z i)
      Finset.univ fun i _ => ((hG i).mono_measure hμ).integrable_mul
        ((memLp_cutoffTestGrad_pdz v hψ hK i).mono_measure hμ)
  rw [e2]
  exact tendsto_finsetSum _ fun i _ => hlimi i

/-! ## The energy inequality -/

/-- **The energy inequality of `H¹_par,⊔` with a cutoff.** For `v ∈ H¹_par,⊔((t₀, t₁) × U)` with
`∂ₜv = ∇·G`, `G ∈ L²`, a bounded `C¹` function `ψ` with `∂ₜψ`, `∇ψ` bounded, and `s ∈ ℝ`:
`∫∫_{U × ((t₀, t₁) ∩ (-∞, s])} G · ∇(ψ² v) ≤ ∫∫_{U × ((t₀, t₁) ∩ (-∞, s])} v² ψ ∂ₜψ`.
Filled gap: (8.17) is cited (AKM 19150-19162); the proof is the Steklov averaging of
RULING-8-2 item 7, steps 1-4 of `GlobalMeyersEnergy.lean`. -/
theorem parabolicDirichletZeroCutoffEnergy : parabolicDirichletZeroCutoffEnergy_statement := by
  intro d U t₀ t₁ hU _ v G hG hdz hv ψ hψ hKex s
  obtain ⟨K, hK⟩ := hKex
  have hJI : U ×ˢ (Ioo t₀ t₁ ∩ Iic s) ⊆ U ×ˢ Ioo t₀ t₁ :=
    prod_mono subset_rfl inter_subset_left
  have hμ : volume.restrict (U ×ˢ (Ioo t₀ t₁ ∩ Iic s)) ≤ volume.restrict (U ×ˢ Ioo t₀ t₁) :=
    Measure.restrict_mono hJI le_rfl
  have hint1 : IntegrableOn (fun z => ∑ i, G z i * cutoffTestGrad_pdz v.toFun v.grad ψ z i)
      (U ×ˢ (Ioo t₀ t₁ ∩ Iic s)) :=
    integrable_finsetSum _ fun i _ => ((hG i).mono_measure hμ).integrable_mul
      ((memLp_cutoffTestGrad_pdz v hψ hK i).mono_measure hμ)
  refine ⟨hint1, (integrableOn_sq_mul_timeDeriv_pdz v hψ hK).mono_set hJI, ?_⟩
  have hs0 : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
  have hL := tendsto_steklovDiff_pdz hU.measurableSet v hψ hK s hs0
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hR := (tendsto_flux_steklov_pdz hU v hG hψ hK s hs0
    tendsto_one_div_add_atTop_nhds_zero_nat).neg
  have hle := le_of_tendsto_of_tendsto' hL hR fun n =>
    steklovDiff_le_pdz hU v hG hdz hv hψ hK s (hs0 n)
  rw [setIntegral_limit_eq_pdz v.toFun ψ (PDE.parTimeDeriv ψ) s] at hle
  exact neg_le_neg_iff.1 hle

end QSH
