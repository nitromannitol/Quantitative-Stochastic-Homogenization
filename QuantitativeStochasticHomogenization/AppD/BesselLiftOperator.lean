import QuantitativeStochasticHomogenization.AppD.BesselLiftHeatDecay
import QuantitativeStochasticHomogenization.AppD.BesselLiftKernel
import QuantitativeStochasticHomogenization.AppD.LiftingObservationInteger

/-!
# Appendix D, the corrected (D.25): the order-`0` operator `∂_w (1 - Δ)^{-M}`

Part of the filled gap for the corrected (D.25) (ERRATUM E-D.25, `besselLift_statement`). For `M ≥ 1`, `|w| = 2M` and `r ∈ (1, ∞)`:

* `exists_eLpNorm_kconv_besselKernel_foldr_le`: `‖B_M ∗ ∂_w g‖_{L^r} ≤ C ‖g‖_{L^r}` for tests `g`.
  By duality with a test `χ`, `∫ χ (B_M ∗ ∂_w g)` is a `t`-integral
  (`integral_mul_besselSmooth_eq`); `Φ(t) = Φ(t/2) ∗ Φ(t/2)` puts `M` derivatives on each side
  (`integral_mul_heatSmooth_foldr_split`); Cauchy–Schwarz in `t`, Hölder in `x`
  (`lintegral_heatGradSq_pair_le`) and (D.3) at order `0` (`heatSquare_test_le`, i.e. (D.8)) at
  `r` and at `r' = r/(r-1)` finish.
* `exists_fractionalSobolevNorm_kconv_besselKernel_foldr_le`: the same bound on
  `W^{m+σ,r}`, since `B_M ∗ ∂_w` commutes with the derivatives and with translations
  (`fractionalSeminorm_le_of_translate`).

Also Hölder's inequality and the joint integrability on `ℝ^d × (0, ∞)` of the `t`-integrands
(`integrable_bessel_prod`, `integrable_besselSmooth_prod`), used here and in `BesselLiftFamily.lean`.
-/

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology Nat

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The semigroup split of a pairing -/

/-- **The semigroup split**: for `f ∈ L^r`, `r > 1`, a test `h`, a word `L`, `k ≤ |L|` and
`s > 0`, `∫ f (Φ(s) ∗ ∂_L h) = (-1)^k ∫ (∂_A Φ(s/2) ∗ f)(∂_B Φ(s/2) ∗ h)`, `A` the first `k`
letters of `L` and `B` the remaining letters in reverse order (the order does not matter: the
derivatives of a test commute). -/
theorem integral_mul_heatSmooth_foldr_split {r : ℝ} (hr : 1 < r) {f : Vec d → ℝ}
    (hf : MemLp f (ENNReal.ofReal r) volume) {h : Vec d → ℝ} (hh : ContDiff ℝ ∞ h)
    (hch : HasCompactSupport h) (L : List (Fin d)) {k : ℕ} (hk : k ≤ L.length) {s : ℝ}
    (hs : 0 < s) :
    ∫ x, f x * heatSmooth s (L.foldr coordinateDerivative h) x =
      (-1) ^ k * ∫ x, kconv (heatKernelDeriv (s / 2) (L.take k)) f x *
        kconv (heatKernelDeriv (s / 2) (L.drop k).reverse) h x := by
  have hs2 : 0 < s / 2 := half_pos hs
  have hB := foldr_coordinateDerivative_smooth hh hch (L.drop k)
  have hAB : L.foldr coordinateDerivative h =
      (L.take k).foldr coordinateDerivative ((L.drop k).foldr coordinateDerivative h) := by
    rw [← List.foldr_append, List.take_append_drop]
  rw [hAB, integral_mul_heatSmooth_foldr_eq hs hr hf hB.1 hB.2 (L.take k),
    List.length_take_of_le hk]
  congr 1
  have hU := memLp_kconv_heatKernelDeriv hs2 hr hf (L.take k)
  rw [kconv_heatKernelDeriv_eq_heatSmooth hh hch (s / 2), List.reverse_reverse,
    integral_mul_heatSmooth_comm hs2 hU.aestronglyMeasurable
      (integrable_mul_euclideanHeatKernel_of_memLp (by positivity) hr.le hU) hB.1.continuous hB.2]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [heatSmooth_kconv_heatKernelDeriv hs2 hs2 hr.le hf, add_halves]

/-! ## Hölder and joint integrability -/

/-- **Hölder's inequality for the lower integral**:
`∫ |f| |g| ≤ ‖f‖_{L^a} ‖g‖_{L^b}` for Hölder conjugate `a, b`. -/
private theorem lintegral_enorm_mul_le_eLpNorm_mul {a b : ℝ} (hab : a.HolderConjugate b)
    {f g : Vec d → ℝ} (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ≤
      eLpNorm f (ENNReal.ofReal a) volume * eLpNorm g (ENNReal.ofReal b) volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hab.pos).ne'
      ENNReal.ofReal_ne_top hf,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hab.symm.pos).ne'
      ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hab.nonneg, ENNReal.toReal_ofReal hab.symm.nonneg]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hab hf.enorm hg.enorm
  simpa only [Pi.mul_apply] using h

/-- `∫_0^∞ t^k e^{-t} dt < ∞` as a lower integral. -/
private theorem lintegral_ofReal_pow_mul_exp_neg_lt_top (k : ℕ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ k * Real.exp (-t)) < ⊤ := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_pow_mul_exp_neg k)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => by
      have : 0 < t := ht
      positivity))]
  exact ENNReal.ofReal_lt_top

/-- **Joint integrability on `ℝ^d × (0, ∞)`**: for measurable `Φ`, `χ` measurable and Hölder
conjugate `a, b`, `(x, t) ↦ t^{M-1} e^{-t} Φ(x, t) χ(x)` is integrable if
`∫_0^∞ t^{M-1} e^{-t} ‖Φ(·, t)‖_{L^a} ‖χ‖_{L^b} dt < ∞`. -/
theorem integrable_bessel_prod {a b : ℝ} (hab : a.HolderConjugate b) (M : ℕ)
    {Φ : Vec d × ℝ → ℝ} (hΦ : Measurable Φ) {χ : Vec d → ℝ} (hχ : AEStronglyMeasurable χ volume)
    (hfin : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (M - 1) * Real.exp (-t)) *
      (eLpNorm (fun x => Φ (x, t)) (ENNReal.ofReal a) volume *
        eLpNorm χ (ENNReal.ofReal b) volume) < ⊤) :
    Integrable (fun q : Vec d × ℝ => q.2 ^ (M - 1) * Real.exp (-q.2) * (Φ q * χ q.1))
      ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hm : AEStronglyMeasurable (fun q : Vec d × ℝ => q.2 ^ (M - 1) * Real.exp (-q.2) *
      (Φ q * χ q.1)) ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    ((measurable_snd.pow_const _).mul (Real.continuous_exp.measurable.comp
      measurable_snd.neg)).aestronglyMeasurable.mul (hΦ.aestronglyMeasurable.mul hχ.comp_fst)
  refine ⟨hm, ?_⟩
  unfold HasFiniteIntegral
  rw [lintegral_prod_symm _ hm.enorm]
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_) hfin
  have ht0 : 0 < t := ht
  have e : ∀ x, ‖t ^ (M - 1) * Real.exp (-t) * (Φ (x, t) * χ x)‖ₑ =
      ENNReal.ofReal (t ^ (M - 1) * Real.exp (-t)) * (‖Φ (x, t)‖ₑ * ‖χ x‖ₑ) := fun x => by
    rw [enorm_mul (t ^ (M - 1) * Real.exp (-t)), enorm_mul (Φ (x, t)),
      Real.enorm_eq_ofReal_abs (t ^ (M - 1) * Real.exp (-t)), abs_of_nonneg (by positivity)]
  rw [lintegral_congr e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul' le_rfl (lintegral_enorm_mul_le_eLpNorm_mul hab
    (hΦ.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable hχ)

/-- The joint integrand of `∫ χ besselSmooth M ψ` is integrable on `ℝ^d × (0, ∞)` for `χ ∈ L^r`,
`r > 1`, and a continuous `ψ` with compact support. -/
theorem integrable_besselSmooth_prod (M : ℕ) {r : ℝ} (hr : 1 < r) {χ ψ : Vec d → ℝ}
    (hχ : MemLp χ (ENNReal.ofReal r) volume) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) :
    Integrable (fun q : Vec d × ℝ => q.2 ^ (M - 1) * Real.exp (-q.2) *
        (heatSmooth q.2 ψ q.1 * χ q.1))
      ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hab : (r / (r - 1)).HolderConjugate r := (Real.HolderConjugate.conjExponent hr).symm
  have hr' : 1 < r / (r - 1) := hab.lt
  have hψq : MemLp ψ (ENNReal.ofReal (r / (r - 1))) volume := hψ.memLp_of_hasCompactSupport hcψ
  refine integrable_bessel_prod hab M
    (Φ := fun q : Vec d × ℝ => heatSmooth q.2 ψ q.1)
    (stronglyMeasurable_heatSmooth_uncurry hψ.measurable).measurable hχ.aestronglyMeasurable ?_
  calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (M - 1) * Real.exp (-t)) *
        (eLpNorm (fun x => heatSmooth t ψ x) (ENNReal.ofReal (r / (r - 1))) volume *
          eLpNorm χ (ENNReal.ofReal r) volume)
      ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (M - 1) * Real.exp (-t)) *
        (eLpNorm ψ (ENNReal.ofReal (r / (r - 1))) volume * eLpNorm χ (ENNReal.ofReal r) volume) :=
        setLIntegral_mono' measurableSet_Ioi fun t ht =>
          mul_le_mul' le_rfl (mul_le_mul' (memLp_heatSmooth_of_memLp ht hr' hψq).2 le_rfl)
    _ < ⊤ := by
        rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top hψq.eLpNorm_ne_top hχ.eLpNorm_ne_top)]
        exact ENNReal.mul_lt_top (lintegral_ofReal_pow_mul_exp_neg_lt_top (M - 1))
          (ENNReal.mul_lt_top hψq.eLpNorm_lt_top hχ.eLpNorm_lt_top)

/-- **`besselSmooth M` in a pairing** (Fubini; `= (1 - Δ)^{-M}` for `M ≥ 1`): for `χ ∈ L^r`,
`r > 1`, and a continuous `ψ` with compact support,
`∫ χ besselSmooth M ψ = ((M-1)!)⁻¹ ∫_0^∞ t^{M-1} e^{-t} ∫ χ (Φ(t) ∗ ψ) dt`, and the
`t`-integrand is integrable. -/
theorem integral_mul_besselSmooth_eq (M : ℕ) {r : ℝ} (hr : 1 < r) {χ ψ : Vec d → ℝ}
    (hχ : MemLp χ (ENNReal.ofReal r) volume) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) :
    IntegrableOn (fun t => t ^ (M - 1) * Real.exp (-t) * ∫ x, χ x * heatSmooth t ψ x) (Ioi 0) ∧
    ∫ x, χ x * besselSmooth M ψ x = ((M - 1)! : ℝ)⁻¹ *
      ∫ t in Ioi (0 : ℝ), t ^ (M - 1) * Real.exp (-t) * ∫ x, χ x * heatSmooth t ψ x := by
  set F : Vec d × ℝ → ℝ := fun q => q.2 ^ (M - 1) * Real.exp (-q.2) *
    (heatSmooth q.2 ψ q.1 * χ q.1) with hF
  have hFi := integrable_besselSmooth_prod M hr hχ hψ hcψ
  have hinner : ∀ t, ∫ x, F (x, t) = t ^ (M - 1) * Real.exp (-t) * ∫ x, χ x * heatSmooth t ψ x :=
    fun t => by
      simp only [hF]
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      ring
  refine ⟨(hFi.integral_prod_right).congr (Eventually.of_forall hinner), ?_⟩
  have hsw : ∀ x, χ x * besselSmooth M ψ x =
      ((M - 1)! : ℝ)⁻¹ * ∫ t in Ioi (0 : ℝ), F (x, t) := by
    intro x
    rw [besselSmooth, mul_left_comm, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [hF]
    ring
  calc ∫ x, χ x * besselSmooth M ψ x
      = ∫ x, ((M - 1)! : ℝ)⁻¹ * ∫ t in Ioi (0 : ℝ), F (x, t) :=
        integral_congr_ae (Eventually.of_forall hsw)
    _ = ((M - 1)! : ℝ)⁻¹ * ∫ t in Ioi (0 : ℝ), ∫ x, F (x, t) := by
        rw [integral_const_mul, integral_integral_swap hFi]
    _ = _ := by simp_rw [hinner]

/-! ## Cauchy–Schwarz in `t`, Hölder in `x` -/

/-- **A mixed-norm Hölder inequality**: for Hölder conjugate `p, q`, measurable
`A, B : ℝ × ℝ^d → [0, ∞]`, a measurable weight `ρ` and an s-finite `μ` on `ℝ`,
`∫∫ ρ A B dμ dx ≤ ‖(∫ ρ A² dμ)^{1/2}‖_{L^p} ‖(∫ ρ B² dμ)^{1/2}‖_{L^q}`
(Cauchy–Schwarz in `s` for `ρ μ`, then Hölder in `x`). -/
theorem lintegral_lintegral_mul_le_mixed {p q : ℝ} (hpq : p.HolderConjugate q) {μ : Measure ℝ}
    [SFinite μ] {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ) {A B : ℝ × Vec d → ℝ≥0∞}
    (hA : Measurable A) (hB : Measurable B) :
    ∫⁻ x, ∫⁻ s, ρ s * (A (s, x) * B (s, x)) ∂μ ≤
      (∫⁻ x, (∫⁻ s, ρ s * A (s, x) ^ (2 : ℝ) ∂μ) ^ (p / 2)) ^ (1 / p) *
        (∫⁻ x, (∫⁻ s, ρ s * B (s, x) ^ (2 : ℝ) ∂μ) ^ (q / 2)) ^ (1 / q) := by
  set WA : Vec d → ℝ≥0∞ := fun x => ∫⁻ s, ρ s * A (s, x) ^ (2 : ℝ) ∂μ with hWA
  set WB : Vec d → ℝ≥0∞ := fun x => ∫⁻ s, ρ s * B (s, x) ^ (2 : ℝ) ∂μ with hWB
  have hWAm : Measurable WA :=
    ((hρ.comp measurable_fst).mul (hA.pow_const _)).lintegral_prod_left'
  have hWBm : Measurable WB :=
    ((hρ.comp measurable_fst).mul (hB.pow_const _)).lintegral_prod_left'
  have hCS : ∀ x, ∫⁻ s, ρ s * (A (s, x) * B (s, x)) ∂μ ≤
      WA x ^ (1 / 2 : ℝ) * WB x ^ (1 / 2 : ℝ) := by
    intro x
    have hAx : Measurable fun s => A (s, x) := hA.comp (measurable_id.prodMk measurable_const)
    have hBx : Measurable fun s => B (s, x) := hB.comp (measurable_id.prodMk measurable_const)
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.withDensity ρ) Real.HolderConjugate.two_two
      hAx.aemeasurable hBx.aemeasurable
    have e1 : ∫⁻ s, A (s, x) * B (s, x) ∂μ.withDensity ρ =
        ∫⁻ s, ρ s * (A (s, x) * B (s, x)) ∂μ :=
      lintegral_withDensity_eq_lintegral_mul μ hρ (hAx.mul hBx)
    have e2 : ∫⁻ s, A (s, x) ^ (2 : ℝ) ∂μ.withDensity ρ = WA x :=
      lintegral_withDensity_eq_lintegral_mul μ hρ (hAx.pow_const _)
    have e3 : ∫⁻ s, B (s, x) ^ (2 : ℝ) ∂μ.withDensity ρ = WB x :=
      lintegral_withDensity_eq_lintegral_mul μ hρ (hBx.pow_const _)
    exact (e1.symm.trans_le h).trans_eq (by rw [e2, e3])
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
    (hWAm.pow_const (1 / 2 : ℝ)).aemeasurable (hWBm.pow_const (1 / 2 : ℝ)).aemeasurable
  simp only [Pi.mul_apply] at hH
  have ep : ∀ (X : ℝ≥0∞) (r : ℝ), (X ^ (1 / 2 : ℝ)) ^ r = X ^ (r / 2) := fun X r => by
    rw [← ENNReal.rpow_mul]
    congr 1
    ring
  simp only [ep] at hH
  exact (lintegral_mono hCS).trans hH

/-- `ofReal(√a)² = ofReal(a)` for every real `a`. -/
private theorem ofReal_sqrt_rpow_two (a : ℝ) :
    ENNReal.ofReal (Real.sqrt a) ^ (2 : ℝ) = ENNReal.ofReal a := by
  rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg a)]
  rcases le_total 0 a with ha | ha
  · rw [Real.sq_sqrt ha]
  · rw [Real.sqrt_eq_zero'.mpr ha, ENNReal.ofReal_of_nonpos ha]
    simp

/-- `(∫ (c G)^{p/2})^{1/p} = c^{1/2} (∫ G^{p/2})^{1/p}` for `c < ∞`, `p > 0`. -/
private theorem lintegral_const_mul_rpow_half {p : ℝ} (hp : 0 < p) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (G : Vec d → ℝ≥0∞) :
    (∫⁻ x, (c * G x) ^ (p / 2)) ^ (1 / p) = c ^ (1 / 2 : ℝ) * (∫⁻ x, G x ^ (p / 2)) ^ (1 / p) := by
  have hp2 : 0 ≤ p / 2 := by positivity
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp2]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp2 hc),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]
  congr 2
  field_simp

/-- **The pairing of two square functions of (D.3)**: for Hölder conjugate `p, q` and `M ∈ ℕ`,
`∫_0^∞ s^M ∫ |∇^M Φ(s/2) ∗ f| |∇^M Φ(s/2) ∗ g| dx ds/s ≤ 2^M ‖S_M f‖_{L^p} ‖S_M g‖_{L^q}`,
`S_M g = (∫_0^∞ t^M |∇^M Φ(t) ∗ g|² dt/t)^{1/2}`. -/
theorem lintegral_heatGradSq_pair_le {p q : ℝ} (hpq : p.HolderConjugate q) (M : ℕ)
    {f g : Vec d → ℝ} (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ M / s) * ∫⁻ x,
        ENNReal.ofReal (Real.sqrt (heatGradSq M (s / 2) f x)) *
          ENNReal.ofReal (Real.sqrt (heatGradSq M (s / 2) g x)) ≤
      ENNReal.ofReal (2 ^ M) *
        ((∫⁻ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ M / t) *
            ENNReal.ofReal (heatGradSq M t f x)) ^ (p / 2)) ^ (1 / p) *
          (∫⁻ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ M / t) *
            ENNReal.ofReal (heatGradSq M t g x)) ^ (q / 2)) ^ (1 / q)) := by
  obtain ⟨H₁, hH₁m, hH₁⟩ := exists_measurable_heatGradSq M hf
  obtain ⟨H₂, hH₂m, hH₂⟩ := exists_measurable_heatGradSq M hg
  set ρ : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (s ^ M / s) with hρ
  have hρm : Measurable ρ := ((measurable_id.pow_const M).div measurable_id).ennreal_ofReal
  set A : ℝ × Vec d → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.sqrt (H₁ (z.1 / 2, z.2))) with hA
  set B : ℝ × Vec d → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.sqrt (H₂ (z.1 / 2, z.2))) with hB
  have hAm : Measurable A :=
    (hH₁m.comp ((measurable_fst.div_const 2).prodMk measurable_snd)).sqrt.ennreal_ofReal
  have hBm : Measurable B :=
    (hH₂m.comp ((measurable_fst.div_const 2).prodMk measurable_snd)).sqrt.ennreal_ofReal
  have hL : ∫⁻ s in Ioi (0 : ℝ), ρ s * ∫⁻ x,
        ENNReal.ofReal (Real.sqrt (heatGradSq M (s / 2) f x)) *
          ENNReal.ofReal (Real.sqrt (heatGradSq M (s / 2) g x)) =
      ∫⁻ x, ∫⁻ s in Ioi (0 : ℝ), ρ s * (A (s, x) * B (s, x)) := by
    rw [lintegral_lintegral_swap (((hρm.comp measurable_snd).mul
      ((hAm.comp measurable_swap).mul (hBm.comp measurable_swap))).aemeasurable)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    simp only [hA, hB]
    rw [hH₁ _ (half_pos hs) x, hH₂ _ (half_pos hs) x]
  -- the square functions
  have hW : ∀ (H : ℝ × Vec d → ℝ) (u : Vec d → ℝ),
      (∀ t, 0 < t → ∀ x, heatGradSq M t u x = H (t, x)) → ∀ x,
      ∫⁻ s in Ioi (0 : ℝ), ρ s * ENNReal.ofReal (Real.sqrt (H (s / 2, x))) ^ (2 : ℝ) =
        ENNReal.ofReal (2 ^ M) * ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ M / t) *
          ENNReal.ofReal (heatGradSq M t u x) := by
    intro H u hH x
    simp_rw [ofReal_sqrt_rpow_two, hρ]
    have e : ∀ s : ℝ, s ^ M / s = s ^ (M : ℝ) / s := fun s => by rw [Real.rpow_natCast]
    simp_rw [e]
    rw [lintegral_Ioi_weight_comp_half (M : ℝ) (fun t => ENNReal.ofReal (H (t, x))),
      Real.rpow_natCast]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [hH t ht x]
  have hc : ENNReal.ofReal (2 ^ M) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc2 : ENNReal.ofReal (2 ^ M) ^ (1 / 2 : ℝ) * ENNReal.ofReal (2 ^ M) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (2 ^ M) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  rw [hL]
  refine (lintegral_lintegral_mul_le_mixed hpq hρm hAm hBm).trans (le_of_eq ?_)
  simp only [hA, hB]
  simp_rw [hW H₁ f hH₁, hW H₂ g hH₂]
  rw [lintegral_const_mul_rpow_half hpq.pos hc, lintegral_const_mul_rpow_half hpq.symm.pos hc,
    mul_mul_mul_comm, hc2]

/-! ## The bound on `L^r` -/

/-- **(R4) The order-`0` operator `∂_w (1 - Δ)^{-M}`, `|w| = 2M`, on `L^r`**: for `M ≥ 1` and
`r ∈ (1, ∞)` there is `C` with `‖B_M ∗ ∂_w g‖_{L^r} ≤ C ‖g‖_{L^r}` for tests `g`. -/
theorem exists_eLpNorm_kconv_besselKernel_foldr_le {M : ℕ} (hM : 1 ≤ M) {r : ℝ} (hr : 1 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : List (Fin d), w.length = 2 * M → ∀ g : Vec d → ℝ,
      ContDiff ℝ ∞ g → HasCompactSupport g →
      eLpNorm (kconv (besselKernel M) (w.foldr coordinateDerivative g)) (ENNReal.ofReal r)
        volume ≤ ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal r) volume := by
  have hpq : r.HolderConjugate (r / (r - 1)) := Real.HolderConjugate.conjExponent hr
  have hr' : 1 < r / (r - 1) := hpq.symm.lt
  obtain ⟨C₁, hC₁, h₁⟩ := heatSquare_test_le (d := d) (by omega : 0 < M) hr'
  obtain ⟨C₂, hC₂, h₂⟩ := heatSquare_test_le (d := d) (by omega : 0 < M) hr
  have hc0 : 0 ≤ ((M - 1)! : ℝ)⁻¹ := by positivity
  have hcC : 0 ≤ ((M - 1)! : ℝ)⁻¹ * 2 ^ M * C₁ := mul_nonneg (by positivity) hC₁
  refine ⟨((M - 1)! : ℝ)⁻¹ * 2 ^ M * C₁ * C₂, mul_nonneg hcC hC₂, fun w hw g hg hcg => ?_⟩
  have hψ := foldr_coordinateDerivative_smooth hg hcg w
  have hGL : MemLp (kconv (besselKernel M) (w.foldr coordinateDerivative g))
      (ENNReal.ofReal r) volume := by
    simpa using (memLp_foldr_kconv_besselKernel M hr hψ.1 hψ.2 []).1
  have hloc : LocallyIntegrableOn (kconv (besselKernel M) (w.foldr coordinateDerivative g))
      univ volume :=
    (hGL.locallyIntegrable (by simpa using hr.le)).locallyIntegrableOn univ
  have h1 := eLpNorm_restrict_le_testSup (μ := (volume : Measure (Vec d))) isOpen_univ hr hloc
  rw [Measure.restrict_univ] at h1
  refine h1.trans (iSup_le fun χ => ?_)
  obtain ⟨χ, hχ, hcχ, -, hn⟩ := χ
  simp only
  have hχq : MemLp χ (ENNReal.ofReal (r / (r - 1))) volume :=
    hχ.continuous.memLp_of_hasCompactSupport hcχ
  -- the pairing as a `t`-integral
  have hpair : ∫ x, kconv (besselKernel M) (w.foldr coordinateDerivative g) x * χ x =
      ((M - 1)! : ℝ)⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (M - 1) * Real.exp (-t) *
        ((-1) ^ M * ∫ x, kconv (heatKernelDeriv (t / 2) (w.take M)) χ x *
          kconv (heatKernelDeriv (t / 2) (w.drop M).reverse) g x) := by
    have e1 : ∫ x, kconv (besselKernel M) (w.foldr coordinateDerivative g) x * χ x =
        ∫ x, χ x * besselSmooth M (w.foldr coordinateDerivative g) x :=
      integral_congr_ae (Eventually.of_forall fun x => by
        simp only
        rw [kconv_besselKernel_eq M hψ.1 hψ.2 x, mul_comm])
    rw [e1, (integral_mul_besselSmooth_eq M hr' hχq hψ.1.continuous hψ.2).2]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [integral_mul_heatSmooth_foldr_split hr' hχq hg hcg w (k := M) (by omega) ht]
  have hlen1 : (w.take M).length = M := by rw [List.length_take]; omega
  have hlen2 : ((w.drop M).reverse).length = M := by
    rw [List.length_reverse, List.length_drop]; omega
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ‖t ^ (M - 1) * Real.exp (-t) * ((-1) ^ M * ∫ x,
      kconv (heatKernelDeriv (t / 2) (w.take M)) χ x *
        kconv (heatKernelDeriv (t / 2) (w.drop M).reverse) g x)‖ₑ ≤
      ENNReal.ofReal (t ^ M / t) * ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq M (t / 2) χ x)) *
        ENNReal.ofReal (Real.sqrt (heatGradSq M (t / 2) g x)) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hw1 : ‖t ^ (M - 1) * Real.exp (-t)‖ₑ ≤ ENNReal.ofReal (t ^ M / t) := by
      rw [Real.enorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_of_nonneg (by positivity)]
      have e : t ^ M / t = t ^ (M - 1) := by
        rw [div_eq_iff ht0.ne', ← pow_succ, Nat.sub_add_cancel hM]
      rw [e]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith))
    have hsg : ‖((-1 : ℝ) ^ M)‖ₑ = 1 := by
      rw [Real.enorm_eq_ofReal_abs, abs_pow, abs_neg, abs_one, one_pow, ENNReal.ofReal_one]
    rw [enorm_mul (t ^ (M - 1) * Real.exp (-t)), enorm_mul ((-1 : ℝ) ^ M), hsg, one_mul]
    refine mul_le_mul' hw1 ((enorm_integral_le_lintegral_enorm _).trans
      (lintegral_mono fun x => ?_))
    rw [enorm_mul]
    have a1 := enorm_kconv_heatKernelDeriv_le_sqrt (t / 2) χ (w.take M) x
    have a2 := enorm_kconv_heatKernelDeriv_le_sqrt (t / 2) g ((w.drop M).reverse) x
    rw [hlen1] at a1
    rw [hlen2] at a2
    exact mul_le_mul' a1 a2
  have hS₁ := (h₁ χ hχ hcχ).trans (mul_le_mul' le_rfl hn)
  rw [mul_one] at hS₁
  have hS₂ := h₂ g hg hcg
  have hpair' := lintegral_heatGradSq_pair_le hpq.symm M hχ.continuous.aestronglyMeasurable
    hg.continuous.aestronglyMeasurable
  rw [← Real.enorm_eq_ofReal_abs, hpair, enorm_mul, Real.enorm_eq_ofReal_abs,
    abs_of_nonneg hc0]
  calc ENNReal.ofReal ((M - 1)! : ℝ)⁻¹ * ‖∫ t in Ioi (0 : ℝ), t ^ (M - 1) * Real.exp (-t) *
        ((-1) ^ M * ∫ x, kconv (heatKernelDeriv (t / 2) (w.take M)) χ x *
          kconv (heatKernelDeriv (t / 2) (w.drop M).reverse) g x)‖ₑ
      ≤ ENNReal.ofReal ((M - 1)! : ℝ)⁻¹ * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ M / t) *
          ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq M (t / 2) χ x)) *
            ENNReal.ofReal (Real.sqrt (heatGradSq M (t / 2) g x)) :=
        mul_le_mul' le_rfl ((enorm_integral_le_lintegral_enorm _).trans
          (setLIntegral_mono' measurableSet_Ioi hpt))
    _ ≤ ENNReal.ofReal ((M - 1)! : ℝ)⁻¹ * (ENNReal.ofReal (2 ^ M) *
          (ENNReal.ofReal C₁ * (ENNReal.ofReal C₂ * eLpNorm g (ENNReal.ofReal r) volume))) := by
        refine mul_le_mul' le_rfl (hpair'.trans (mul_le_mul' le_rfl (mul_le_mul' hS₁ hS₂)))
    _ = _ := by
        rw [ENNReal.ofReal_mul hcC, ENNReal.ofReal_mul (mul_nonneg hc0 (by positivity)),
          ENNReal.ofReal_mul hc0]
        ring

/-! ## The bound on `W^{m+σ,r}` -/

/-- `∂_l (f(· + y) - f) = (∂_l f)(· + y) - ∂_l f` for smooth `f`. -/
theorem foldr_coordinateDerivative_translate_sub {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f)
    (y : Vec d) (l : List (Fin d)) :
    l.foldr coordinateDerivative (fun x => f (x + y) - f x) =
      fun x => l.foldr coordinateDerivative f (x + y) - l.foldr coordinateDerivative f x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    simp only [List.foldr_cons]
    rw [ih]
    exact coordinateDerivative_translate_sub
      ((foldr_coordinateDerivative_contDiff hf l).differentiable (by simp)) y i x

/-- `K ∗ (ψ(· + z) - ψ) = (K ∗ ψ)(· + z) - K ∗ ψ` for `K ∈ L¹` and a continuous `ψ` with compact
support. -/
theorem kconv_translate_sub {K : Vec d → ℝ} (hK : Integrable K) {ψ : Vec d → ℝ}
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) (z x : Vec d) :
    kconv K (fun y => ψ (y + z) - ψ y) x = kconv K ψ (x + z) - kconv K ψ x := by
  obtain ⟨C, hC⟩ := hψ.bounded_above_of_compact_support hcψ
  have hI : Integrable fun a => K (x - a) * ψ a :=
    (hK.comp_sub_left x).mul_bdd hψ.aestronglyMeasurable (Eventually.of_forall hC)
  have hIz : Integrable fun a => K (x - a) * ψ (a + z) :=
    (hK.comp_sub_left x).mul_bdd (hψ.comp (continuous_id.add continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun a => hC (a + z))
  rw [kconv_apply, kconv_apply, kconv_apply]
  simp_rw [mul_sub]
  rw [integral_sub hIz hI]
  congr 1
  rw [← integral_add_right_eq_self (fun a => K (x + z - a) * ψ a) z]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  simp only
  rw [add_sub_add_right_eq_sub]

/-- **The seminorm under a translation bound**: for `σ, p > 0`, measurable `G, h` and `A < ∞`, if
`∫ |G(x + z) - G(x)|^p dx ≤ A^p ∫ |h(x + z) - h(x)|^p dx` for every `z`, then
`[G]_{σ,p} ≤ A [h]_{σ,p}`. -/
theorem fractionalSeminorm_le_of_translate {σ p : ℝ} (hσ : 0 < σ) (hp0 : 0 < p)
    {G h : Vec d → ℝ} (hG : Measurable G) (hh : Measurable h) {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (H : ∀ z, ∫⁻ x, ‖G (x + z) - G x‖ₑ ^ p ≤ A ^ p * ∫⁻ x, ‖h (x + z) - h x‖ₑ ^ p) :
    fractionalSeminorm σ p G ≤ A * fractionalSeminorm σ p h := by
  have he : (d : ℝ) + σ * p ≠ 0 := by positivity
  have hAp : A ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le hA
  unfold fractionalSeminorm
  rw [lintegral_gagliardo_eq_translate hp0 he hG, lintegral_gagliardo_eq_translate hp0 he hh]
  set k : Vec d → ℝ≥0∞ := fun z => ENNReal.ofReal (euclideanNorm z ^ (-((d : ℝ) + σ * p)))
  have hmono : ∫⁻ z, k z * ∫⁻ x, ‖G (x + z) - G x‖ₑ ^ p ≤
      A ^ p * ∫⁻ z, k z * ∫⁻ x, ‖h (x + z) - h x‖ₑ ^ p := by
    rw [← lintegral_const_mul' _ _ hAp]
    refine lintegral_mono fun z => ?_
    rw [mul_left_comm]
    exact mul_le_mul' le_rfl (H z)
  calc (ENNReal.ofReal (1 - σ) * ∫⁻ z, k z * ∫⁻ x, ‖G (x + z) - G x‖ₑ ^ p) ^ (1 / p)
      ≤ (A ^ p * (ENNReal.ofReal (1 - σ) * ∫⁻ z, k z * ∫⁻ x, ‖h (x + z) - h x‖ₑ ^ p)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow ((mul_le_mul' le_rfl hmono).trans (le_of_eq (by ring)))
          (one_div_nonneg.mpr hp0.le)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- **(R4) on the seminorm**: an `L^r` bound for `B_M ∗ ∂_w` on tests gives
`[B_M ∗ ∂_w h]_{σ,r} ≤ C [h]_{σ,r}` (`σ, r > 0`), since `B_M ∗ ∂_w` commutes with translations. -/
theorem fractionalSeminorm_kconv_besselKernel_foldr_le {M : ℕ} {r C σ : ℝ} (hσ : 0 < σ)
    (hr0 : 0 < r) (hB : ∀ w : List (Fin d), w.length = 2 * M → ∀ g : Vec d → ℝ,
      ContDiff ℝ ∞ g → HasCompactSupport g →
      eLpNorm (kconv (besselKernel M) (w.foldr coordinateDerivative g)) (ENNReal.ofReal r)
        volume ≤ ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal r) volume)
    {w : List (Fin d)} (hw : w.length = 2 * M) {h : Vec d → ℝ} (hh : ContDiff ℝ ∞ h)
    (hch : HasCompactSupport h) :
    fractionalSeminorm σ r (kconv (besselKernel M) (w.foldr coordinateDerivative h)) ≤
      ENNReal.ofReal C * fractionalSeminorm σ r h := by
  have hwh := foldr_coordinateDerivative_smooth hh hch w
  have hGc : Continuous (kconv (besselKernel M) (w.foldr coordinateDerivative h)) :=
    (contDiff_kconv (integrable_besselKernel M).locallyIntegrable hwh.1 hwh.2).continuous
  have key : ∀ f : Vec d → ℝ, Continuous f →
      eLpNorm f (ENNReal.ofReal r) volume = eLpNorm' f r volume := fun f hf => by
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr0.le]
    exact hf.aestronglyMeasurable
  refine fractionalSeminorm_le_of_translate hσ hr0 hGc.measurable hh.continuous.measurable
    ENNReal.ofReal_ne_top fun z => ?_
  have hzs : ContDiff ℝ ∞ (fun x => h (x + z) - h x) :=
    (hh.comp (contDiff_id.add contDiff_const)).sub hh
  have hzc : HasCompactSupport (fun x => h (x + z) - h x) :=
    (hch.comp_homeomorph (Homeomorph.addRight z)).sub hch
  have he : (fun x => kconv (besselKernel M) (w.foldr coordinateDerivative h) (x + z) -
      kconv (besselKernel M) (w.foldr coordinateDerivative h) x) =
      kconv (besselKernel M) (w.foldr coordinateDerivative (fun x => h (x + z) - h x)) := by
    rw [foldr_coordinateDerivative_translate_sub hh z w]
    funext x
    exact (kconv_translate_sub (integrable_besselKernel M) hwh.1.continuous hwh.2 z x).symm
  have h1 := hB w hw _ hzs hzc
  have hGz : Continuous (fun x => kconv (besselKernel M) (w.foldr coordinateDerivative h) (x + z) -
      kconv (besselKernel M) (w.foldr coordinateDerivative h) x) :=
    (hGc.comp (continuous_id.add continuous_const)).sub hGc
  rw [← he, key _ hGz, key _ hzs.continuous] at h1
  rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' hr0, lintegral_rpow_enorm_eq_rpow_eLpNorm' hr0,
    ← ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
  exact ENNReal.rpow_le_rpow h1 hr0.le

/-- **(R4) on `W^{m+σ,r}`**: for `M ≥ 1`, `r ∈ (1, ∞)`, `σ > 0` and `m ∈ ℕ` there is `C` with
`‖B_M ∗ ∂_w g‖_{W^{m+σ,r}} ≤ C ‖g‖_{W^{m+σ,r}}` for tests `g` and `|w| = 2M`: `B_M ∗ ∂_w` commutes
with the derivatives `∂_v` and with translations; `C` is the constant on `L^r`
(`exists_eLpNorm_kconv_besselKernel_foldr_le`), independent of `m` and `σ`. -/
theorem exists_fractionalSobolevNorm_kconv_besselKernel_foldr_le {M : ℕ} (hM : 1 ≤ M)
    {r σ : ℝ} (hr : 1 < r) (hσ : 0 < σ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : List (Fin d), w.length = 2 * M → ∀ g : Vec d → ℝ,
      ContDiff ℝ ∞ g → HasCompactSupport g →
      fractionalSobolevNorm m σ r (kconv (besselKernel M) (w.foldr coordinateDerivative g)) ≤
        ENNReal.ofReal C * fractionalSobolevNorm m σ r g := by
  obtain ⟨C, hC, hB⟩ := exists_eLpNorm_kconv_besselKernel_foldr_le (d := d) hM hr
  refine ⟨C, hC, fun w hw g hg hcg => ?_⟩
  have hBl := (integrable_besselKernel (d := d) M).locallyIntegrable
  have hwg := foldr_coordinateDerivative_smooth hg hcg w
  have hcomm : ∀ v : List (Fin d), v.foldr coordinateDerivative
      (kconv (besselKernel M) (w.foldr coordinateDerivative g)) =
      kconv (besselKernel M) (w.foldr coordinateDerivative (v.foldr coordinateDerivative g)) := by
    intro v
    rw [foldr_coordinateDerivative_kconv hBl hwg.1 hwg.2 v, ← List.foldr_append,
      ← List.foldr_append, foldr_coordinateDerivative_perm hg List.perm_append_comm]
  simp only [fractionalSobolevNorm, fractionalSobolevSeminorm, hcomm]
  rw [mul_add]
  refine add_le_add ?_ ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have hv := foldr_coordinateDerivative_smooth hg hcg (List.ofFn v)
    exact hB w hw _ hv.1 hv.2
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have hv := foldr_coordinateDerivative_smooth hg hcg (List.ofFn v)
    exact fractionalSeminorm_kconv_besselKernel_foldr_le hσ (by linarith) hB hw hv.1 hv.2

end QSH
