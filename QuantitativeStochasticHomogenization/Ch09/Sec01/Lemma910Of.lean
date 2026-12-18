import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma910Bounds
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem526CellSums

/-!
# Lemma 9.10

Armstrong–Kuusi–Mourrat, Lemma 9.10 (pp. 365–368), assembled from Step 1
(`lemma_9_10_step1_of`) and Step 2 on the `z`-side (erratum L910-S2): the representation
`∫ f·∇P̄ = ∫ h` (`integral_flux_eq_integral_semigroup`), the localized densities `h_r` (Lemmas 9.3 and
9.4, `exists_abs_localizedFlux_sub_le`), their locality (`exists_localSigma_ae_eq_setIntegral_localizedFlux`),
the cube sums with the per-cube centring (Filled gap L910-S2d, `exists_osBound_family_l910`), the mean
(`exists_abs_integral_expectation_flux_le`) and the dyadic sum (9.47) (`osBound_abs_of_dyadic_l910`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

set_option maxHeartbeats 8000000 in
/-- Departure from the printed proof (erratum L910-S2): Step 2 is carried out on the `z`-side, for
`h(z) = u(t/2, z)W(z)`, `W(z) = ∫ (ā − a(y))∇ₓP(t/2, y, z)·∇P̄(s, x − y) dy`, with `∫ f·∇P̄ = ∫ h`
(Fubini, `integral_flux_eq_integral_semigroup`), localized by `h_r(z) = u′(r, t/2, z)W_r(z)` (Lemma 9.3,
(9.23), (9.14)); Step 1 gives the bound (9.46′) on the cubes in `z`. Filled gap: each cube
integral is centred before Lemma A.12, and the total of the means is bounded by periodization
(exponentially small in `s`). Difference of form: Lemma A.12 is applied to
the local versions of the cube integrals, equal almost surely (`exists_local_setIntegral_latticeCell`).
Departure from the printed proof (errata E-L910-r, E-L910-A12): E-L910-r (p. 366; Lemma 9.3 is
stated for `r ∈ [2, ∞)`): the printed `r := t^{(1+ε)/2}` is `< 2` for
`t ∈ [1, 2^{2/(1+ε)})`; here `r = M t^{(1+ε)/2}`, `M = 2 + √(cd)` (`M ⩾ 2` for Lemma 9.3, `M² ⩾ cd`
for the constant-free geometric sum `geom_exp_le_l910`). E-L910-A12 (pp. 367–368): no `R` admits Lemma A.12 at the printed lattices `rℤ^d` and `2^k rℤ^d`; here the cells
have side `4(R + 1)`, `R = r + 1` for `f(r, ·)` and `R = 2^{k+1}r + 1` for `g_k`. Print slip:
`g_k(r, y)` is `F(B_{2^{k+1}r}(y))`-measurable, not `F(B_{2^k r}(y))`-measurable.

**Lemma 9.10** (p. 365): (9.44) implies (9.45). Step 2 as printed otherwise:
`r = M t^{(1+ε)/2}`, `ε = δ₁(2−σ)/d` (`δ₁` of Step 1), the families `f(r, ·)` on the cubes of side
`4(r + 2)` and `g_k = f(2^{k+1}r, ·) − f(2^k r, ·)` on the cubes of side `4(2^{k+1}r + 2)` (errata
E-L910-r, E-L910-A12), Lemma A.12 on each family, Lemma A.4 over `k`, and `δ = δ₁/2`
("shrinking δ"). -/
theorem lemma_9_10_of (hE1 : ∀ (d : ℕ) (Λ : ℝ), propositionE1_statement d Λ)
    (h93 : lemma_9_3_statement) (h94 : lemma_9_4_statement) (h99 : lemma_9_9_statement)
    (hq : quenchedGreenGradient_9_10_statement) : lemma_9_10_statement := by
  intro d hd Λ hΛ
  have hd0 : 0 < d := by omega
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hΛ0 : 0 < Λ := by linarith only [hΛ]
  obtain ⟨δ1, hδ1, hS1⟩ := lemma_9_10_step1_of h99 hq d hd Λ hΛ
  refine ⟨δ1 / 2, by positivity, ?_⟩
  intro σ hσ
  have hσ1 : 1 < σ := hσ.1
  have hσ2 : σ < 2 := hσ.2
  obtain ⟨C1, hC1, hstep1⟩ := hS1 σ hσ
  obtain ⟨C₀, hC₀⟩ := h93 d hd Λ hΛ
  obtain ⟨KE, c, β, hKE, hc, hβ, hErr⟩ :=
    exists_abs_localizedFlux_sub_le (hE1 d Λ) hd hΛ hq h94 C₀
  obtain ⟨Mh, hMh, hBh⟩ := exists_abs_fluxDensity_le (hE1 d Λ) hd hΛ hq
  obtain ⟨Cf, hCf, hfam⟩ := exists_osBound_family_l910 (Λ := Λ) hd0 hσ1 hσ2.le
  obtain ⟨Cm, hCm, hmean⟩ := exists_abs_integral_expectation_flux_le
    (semigroupSolution_regular_of hE1 d Λ) (hE1 d Λ) hΛ hd0
  have hα : (2 * Λ)⁻¹ ∈ Ioo (0 : ℝ) Λ⁻¹ := ⟨by positivity, inv_strictAnti₀ hΛ0 (by linarith only [hΛ0])⟩
  obtain ⟨Cw, hCw, hgb⟩ := exists_gradient_homogenizedHeatKernel_le_uniform (d := d) hα
  -- the exponents
  set δ : ℝ := δ1 / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have h2σ : 0 < 2 - σ := by linarith only [hσ2]
  set ε : ℝ := δ1 * (2 - σ) / d with hεdef
  have hε : 0 < ε := by positivity
  have hεd : ε * d = δ1 * (2 - σ) := by rw [hεdef]; field_simp
  set M : ℝ := 2 + Real.sqrt (c * d) with hMdef
  have hM2 : 2 ≤ M := by
    rw [hMdef]
    linarith only [Real.sqrt_nonneg (c * d)]
  have hM0 : 0 < M := by linarith only [hM2]
  have hMc : c * d ≤ M ^ 2 := by
    have h1 := Real.sq_sqrt (show 0 ≤ c * d by positivity)
    have h2 := Real.sqrt_nonneg (c * d)
    rw [hMdef]
    nlinarith only [h1, h2]
  set x0 : ℝ := 2 * M ^ 2 / c with hx0def
  have hx0 : 0 < x0 := by positivity
  have hx0d : 2 * d ≤ x0 := by
    rw [hx0def, le_div_iff₀ hc]
    nlinarith only [hMc]
  obtain ⟨Cpe, hCpe, hpe⟩ := exists_rpow_mul_exp_neg_le (x := x0) (ε := ε)
    (N := (1 + ε) * d / 4 + δ * (2 - σ)) hx0 hε
  obtain ⟨Cps, hCps, hps⟩ := exists_rpow_mul_exp_neg_le (x := Real.pi ^ 2) (ε := 1)
    (N := (d : ℝ) / 2 + 3 / 2 + δ * (2 - σ)) (by positivity) one_pos
  set cσ : ℝ := (Real.log 2 ^ σ⁻¹)⁻¹ with hcσ
  have hcσ0 : 0 < cσ := by
    have := Real.log_pos one_lt_two
    positivity
  set Cg : ℝ := 2 * (4 * Real.pi * (1 / (2 * (2 * Λ)⁻¹))) ^ ((d : ℝ) / 2) +
    2 * (4 * Real.pi * (2 / (2 * β))) ^ ((d : ℝ) / 2) with hCgdef
  have hCg : 0 < Cg := by positivity
  set θq : ℝ := thetaError (1 / 4) with hθq
  have hθq0 : 0 ≤ θq := thetaError_nonneg (by norm_num)
  set m8 : ℝ := (8 : ℝ) ^ ((d : ℝ) / 2) * M ^ ((d : ℝ) / 2) with hm8
  have hm80 : 0 < m8 := by positivity
  set A0 : ℝ := Cf * C1 * m8 with hA0
  set A1 : ℝ := Cf * m8 * (2 * (KE + 1)) * Real.sqrt Cg * Cpe with hA1
  set Bg : ℝ := Cf * (1 + cσ) * (m8 * (2 : ℝ) ^ ((d : ℝ) / 2)) * (2 * (KE + 1)) *
    Real.sqrt Cg * Cpe with hBg
  set Am : ℝ := Cm * d * θq * Real.exp (Real.pi ^ 2) * Real.exp (d * θq) * Cps + 1 with hAm
  have hA00 : 0 < A0 := by positivity
  have hA10 : 0 < A1 := by positivity
  have hBg0 : 0 < Bg := by positivity
  have hAm0 : 0 < Am := by positivity
  refine ⟨A0 + A1 + 2 * Bg + Am * cσ, ?_⟩
  intro P g G DxG DyG Du hD hDu K t hK ht h44 s hts x
  have : IsProbabilityMeasure P := hD.law.1
  have ht0 : 0 < t := by linarith only [ht]
  have hs0 : 0 < s := ht0.trans_le hts
  have hs1 : 1 ≤ s := ht.trans hts
  set A := homogenizedMatrix P with hAdef
  have hsymm : A.transpose = A := homogenizedMatrix_transpose hD.law hΛ0.le
  have hAbd : HomogenizedMatrixBounds A Λ :=
    fun ξ => ⟨euclideanSq_le_dot_homogenizedMatrix hD.law hΛ0.le ξ,
      (homogenizedMatrix_dot_bounds hD.law hΛ0.le ξ).2⟩
  set τ : ℝ := t / 2 with hτdef
  have hτ0 : 0 < τ := by positivity
  have hτs : τ ≤ s := by linarith only [hτdef, hts, ht0]
  -- the radii
  set ρt : ℝ := t ^ ((1 + ε) / 2) with hρt
  have hρt1 : 1 ≤ ρt := Real.one_le_rpow ht (by positivity)
  have hρt2 : ρt ^ 2 = t ^ (1 + ε) := by
    rw [hρt, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 1; push_cast; ring
  have htε : t ≤ t ^ (1 + ε) := by
    calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
      _ ≤ t ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le ht (by linarith only [hε])
  set r : ℕ → ℝ := fun k => M * ρt * 2 ^ k with hrdef
  have hr2 : ∀ k, 2 ≤ r k := fun k => by
    have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have : 2 * 1 * 1 ≤ M * ρt * 2 ^ k := by
      apply mul_le_mul (mul_le_mul hM2 hρt1 zero_le_one hM0.le) h2k zero_le_one (by positivity)
    simpa [hrdef] using this
  have hrmono : ∀ k, r k ≤ r (k + 1) := fun k => by
    simp only [hrdef, pow_succ]
    have h : 0 ≤ M * ρt * 2 ^ k := by positivity
    nlinarith only [h]
  have hrsq : ∀ k, r k ^ 2 / (c * τ) = (4 : ℝ) ^ k * (x0 * t ^ ε) := fun k => by
    simp only [hrdef, hx0def, hτdef]
    rw [mul_pow, mul_pow, hρt2, Real.rpow_add ht0, Real.rpow_one, ← pow_mul,
      show (2 : ℝ) ^ (k * 2) = 4 ^ k by rw [mul_comm, pow_mul]; norm_num]
    field_simp
  have hτr : ∀ k, τ ∈ Ioc (0 : ℝ) (r k ^ 2) := fun k => by
    refine ⟨hτ0, ?_⟩
    have h1 : t ≤ ρt ^ 2 := hρt2 ▸ htε
    have h2 : ρt ^ 2 ≤ r k ^ 2 := by
      have : ρt ≤ r k := by
        have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        have : 1 * ρt * 1 ≤ M * ρt * 2 ^ k :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hM2]) (by linarith only [hρt1])) h2k zero_le_one
            (by positivity)
        simpa [hrdef] using this
      exact pow_le_pow_left₀ (zero_le_one.trans hρt1) this 2
    linarith only [hτdef, ht0, h1, h2]
  -- the localized kernels (Lemma 9.3)
  choose Pr DPr hPr using fun k => hC₀ G DxG DyG hD.green hD.sliceGradY hD.sliceGradX
    hD.measurable_green hD.measurable_gradY (r k) (hr2 k)
  -- the densities
  set h : CoefficientField d Λ → Vec d → ℝ := fun a z => semigroupSolution g DyG a τ z *
    ∫ y, dot ((A - a y).mulVec (DxG a τ y z)) (gradient (homogenizedHeatKernel A s) (x - y))
    with hhdef
  set hr : ℕ → CoefficientField d Λ → Vec d → ℝ := fun k a z =>
    semigroupSolution g (DPr k) a τ z *
      ∫ y, dot ((A - a y).mulVec (DPr k a τ z y)) (gradient (homogenizedHeatKernel A s) (x - y))
    with hrdef'
  set Gs : Vec d → ℝ := fun z => (τ + s) ^ (-(d : ℝ) / 2) *
      Real.exp (-((2 * Λ)⁻¹ * euclideanSq (z - x)) / (4 * (τ + s))) +
    s ^ (-(d : ℝ) / 2) * Real.exp (-β * euclideanSq (x - z) / (8 * s)) with hGsdef
  obtain ⟨hGsi, hGs2i, hGs2⟩ := integral_sq_errorGauss_le (d := d) hα.1 hβ hs0
    (show s ≤ τ + s by linarith only [hτ0]) x
  have hGs0 : ∀ z, 0 < Gs z := fun z => by simp only [hGsdef]; positivity
  set ek : ℕ → ℝ := fun k => (KE + 1) / τ * Real.exp (-(r k ^ 2) / (c * τ)) * s ^ (-(1 / 2 : ℝ))
    with hekdef
  have hek0 : ∀ k, 0 < ek k := fun k => by simp only [hekdef]; positivity
  have hekf : ∀ k, ek k = (KE + 1) * (2 / t) * Real.exp (-((4 : ℝ) ^ k * (x0 * t ^ ε))) *
      s ^ (-(1 / 2 : ℝ)) := fun k => by
    simp only [hekdef]
    rw [neg_div, hrsq k, hτdef]
    field_simp
  have hekmono : ∀ k, ek (k + 1) ≤ ek k := fun k => by
    simp only [hekdef]
    gcongr
    exact hrmono k
  set E : ℕ → Vec d → ℝ := fun k z => ek k * Gs z with hEdef
  have hE0 : ∀ k z, 0 < E k z := fun k z => mul_pos (hek0 k) (hGs0 z)
  have hEi : ∀ k, Integrable (E k) := fun k => hGsi.const_mul _
  have hE2i : ∀ k, Integrable fun z => E k z ^ 2 := fun k => by
    have := hGs2i.const_mul (ek k ^ 2)
    refine this.congr (ae_of_all _ fun z => ?_)
    simp only [hEdef]; ring
  have hE2 : ∀ k, ∫ z, E k z ^ 2 ≤ ek k ^ 2 * (Cg * s ^ (-(d : ℝ) / 2)) := fun k => by
    have e : (fun z => E k z ^ 2) = fun z => ek k ^ 2 * Gs z ^ 2 := by
      funext z; simp only [hEdef]; ring
    rw [e, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hGs2 (sq_nonneg _)
  have hEmono : ∀ k z, E (k + 1) z ≤ E k z := fun k z =>
    mul_le_mul_of_nonneg_right (hekmono k) (hGs0 z).le
  -- the pointwise bounds
  have hErrk : ∀ k a z, |h a z - hr k a z| ≤ E k z := fun k a z => by
    have h1 := hErr P g G DxG DyG Du hD hDu (r k) (hr2 k) (Pr k) (DPr k) (hPr k) A hsymm hAbd τ s
      (hτr k) hτs a x z
    refine h1.trans ?_
    simp only [hEdef, hekdef, hGsdef]
    gcongr
    linarith only []
  set Bh : Vec d → ℝ := fun z => Mh * t⁻¹ * s ^ (-(1 / 2 : ℝ)) * Gs z with hBhdef
  have hBh0 : ∀ z, 0 ≤ Bh z := fun z => by simp only [hBhdef]; have := hGs0 z; positivity
  have hBhi : Integrable Bh := hGsi.const_mul _
  have hhb : ∀ a z, |h a z| ≤ Bh z := fun a z => by
    refine (hBh P g G DxG DyG hD t s ht0 hτs x a z).trans ?_
    simp only [hBhdef, hGsdef]
    have : 0 ≤ s ^ (-(d : ℝ) / 2) * Real.exp (-β * euclideanSq (x - z) / (8 * s)) := by positivity
    have h0 : 0 ≤ Mh * t⁻¹ * s ^ (-(1 / 2 : ℝ)) := by positivity
    nlinarith only [mul_nonneg h0 this]
  have hhm : ∀ a, Measurable (h a) := fun a => measurable_fluxDensity_l910 hD A hτ0 hs0 x a
  have hrm : ∀ k a, Measurable (hr k a) := fun k a =>
    measurable_localizedDensity_l910 hD (hPr k) (hτr k) A hs0 x a
  have hhi : ∀ a, Integrable (h a) := fun a =>
    hBhi.mono' (hhm a).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hhb a z)
  have hrb : ∀ k a z, |hr k a z| ≤ Bh z + E k z := fun k a z => by
    have h1 := hhb a z
    have h2 := hErrk k a z
    have := abs_sub_abs_le_abs_sub (hr k a z) (h a z)
    rw [abs_sub_comm (hr k a z)] at this
    linarith only [h1, h2, this]
  have hri : ∀ k a, Integrable (hr k a) := fun k a =>
    (hBhi.add (hEi k)).mono' (hrm k a).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hrb k a z)
  -- the locality (Step 2 on the `z`-side)
  have hloc : ∀ k (z' : Vec d) (ρ : ℝ), 0 < ρ → ∀ Q : Set (Vec d), MeasurableSet Q →
      Q ⊆ ball z' ρ → ∃ X : CoefficientField d Λ → ℝ,
        Measurable[localSigma (ball z' (ρ + (r k + 1)))] X ∧
          (fun a => ∫ z in Q, hr k a z) =ᵐ[P] X := by
    intro k z' ρ hρ Q hQm hQ
    obtain ⟨X, hX, hXe⟩ := exists_localSigma_ae_eq_setIntegral_localizedFlux (hE1 d Λ) hΛ hD
      (hPr k) (hτr k) hsymm hAbd hs0 x z' hρ hQm hQ
    refine ⟨X, ?_, hXe⟩
    rwa [← add_assoc]
  -- the powers of `t` and `s`
  set T0 : ℝ := t ^ (-(δ * (2 - σ)) - 1) * s ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) with hT0def
  have hT0 : 0 < T0 := by positivity
  have hρd : ρt ^ ((d : ℝ) / 2) = t ^ ((1 + ε) * d / 4) := by
    rw [hρt, ← Real.rpow_mul ht0.le]; congr 1; ring
  have hsd : s ^ (-(1 / 2 : ℝ)) * s ^ (-(d : ℝ) / 4) = s ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) := by
    rw [← Real.rpow_add hs0]; congr 1; ring
  set α1 : ℝ := -(δ1 * (2 - σ)) - 1 - (d : ℝ) / 4 with hα1
  have hP1 : t ^ α1 * ρt ^ ((d : ℝ) / 2) ≤ t ^ (-(δ * (2 - σ)) - 1) := by
    rw [hρd, ← Real.rpow_add ht0]
    refine Real.rpow_le_rpow_of_exponent_le ht ?_
    rw [hα1, hδdef]
    have : (1 + ε) * d / 4 = (d : ℝ) / 4 + ε * d / 4 := by ring
    rw [this, hεd]
    nlinarith only [mul_nonneg hδ1.le h2σ.le]
  have hy0 : x0 ≤ x0 * t ^ ε := le_mul_of_one_le_right hx0.le (Real.one_le_rpow ht hε.le)
  have hP2 : ρt ^ ((d : ℝ) / 2) * t⁻¹ * Real.exp (-(x0 * t ^ ε)) ≤
      Cpe * t ^ (-(δ * (2 - σ)) - 1) := by
    have h1 := hpe t ht
    have e : ρt ^ ((d : ℝ) / 2) * t⁻¹ = t ^ ((1 + ε) * d / 4 + δ * (2 - σ)) *
        t ^ (-(δ * (2 - σ)) - 1) := by
      rw [hρd, ← Real.rpow_add ht0, ← Real.rpow_neg_one, ← Real.rpow_add ht0]
      congr 1; ring
    rw [e]
    calc t ^ ((1 + ε) * d / 4 + δ * (2 - σ)) * t ^ (-(δ * (2 - σ)) - 1) *
          Real.exp (-(x0 * t ^ ε))
        = (t ^ ((1 + ε) * d / 4 + δ * (2 - σ)) * Real.exp (-(x0 * t ^ ε))) *
          t ^ (-(δ * (2 - σ)) - 1) := by ring
      _ ≤ Cpe * t ^ (-(δ * (2 - σ)) - 1) := by gcongr
  have hgeo : ∀ k, ((2 : ℝ) ^ k) ^ ((d : ℝ) / 2) * Real.exp (-((4 : ℝ) ^ k * (x0 * t ^ ε))) ≤
      (1 / 2) ^ k * Real.exp (-(x0 * t ^ ε)) := fun k =>
    geom_exp_le_l910 (show 1 ≤ d by omega) (hx0d.trans hy0) k
  have hs4 : Real.sqrt (s ^ (-(d : ℝ) / 2)) = s ^ (-(d : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs0.le]; congr 1; ring
  have hsqE : ∀ k, Real.sqrt (∫ z, E k z ^ 2) ≤ ek k * (Real.sqrt Cg * s ^ (-(d : ℝ) / 4)) :=
    fun k => by
      refine (Real.sqrt_le_sqrt (hE2 k)).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hek0 k).le, Real.sqrt_mul hCg.le, hs4]
  -- the cells and Step 1
  set Φ : Vec d → ℝ := fun z => euclideanHeatKernel (2 * Λ * (t + s)) (z - x) with hΦdef
  obtain ⟨hΦi, hΦ2i, hΦ2⟩ := integral_sq_heatKernel_le (d := d) hΛ ht0.le hs0 x
  set b1 : ℝ := C1 * K * t ^ α1 * s ^ (-(1 / 2 : ℝ)) with hb1
  have hb10 : 0 ≤ b1 := by have : 0 < K := by linarith only [hK]
                           positivity
  have hcube : ∀ (L : ℝ), 0 < L → ∀ j (f : Vec d → ℝ),
      ∫ z in cube (L • latticeShift j) L, f z = ∫ z in latticeCell L j, f z :=
    fun L hL j f => setIntegral_congr_set (cube_ae_eq_latticeCell_526 hL j)
  have hcellE : ∀ (L : ℝ) (j : LatticeIndex d) k (a : CoefficientField d Λ),
      |(∫ z in latticeCell L j, h a z) - ∫ z in latticeCell L j, hr k a z| ≤
        ∫ z in latticeCell L j, E k z := fun L j k a => by
    have e : ∫ z in latticeCell L j, (h a z - hr k a z) =
        (∫ z in latticeCell L j, h a z) - ∫ z in latticeCell L j, hr k a z :=
      integral_sub (hhi a).integrableOn (hri k a).integrableOn
    calc |(∫ z in latticeCell L j, h a z) - ∫ z in latticeCell L j, hr k a z|
        = |∫ z in latticeCell L j, (h a z - hr k a z)| := by rw [e]
      _ ≤ ∫ z in latticeCell L j, E k z := ?_
    refine abs_integral_le_integral_abs.trans ?_
    exact setIntegral_mono_on ((hhi a).sub (hri k a)).integrableOn.abs (hEi k).integrableOn
      (measurableSet_latticeCell L j) fun z _ => hErrk k a z
  -- the family `f(r, ·)`
  set L0 : ℝ := 4 * (r 0 + 1 + 1) with hL0
  have hL0pos : 0 < L0 := by have := hr2 0; positivity
  have hcell0 : ∀ j, ∃ Z : CoefficientField d Λ → ℝ,
      OsBound P Z σ (b1 * ∫ z in latticeCell L0 j, Φ z) ∧
        ∀ᵐ a ∂P, |∫ z in latticeCell L0 j, hr 0 a z| ≤ Z a + ∫ z in latticeCell L0 j, E 0 z := by
    intro j
    have hst : OsBound P (fun a => |∫ z in cube (L0 • latticeShift j) L0, h a z|) σ
        (b1 * ∫ z in cube (L0 • latticeShift j) L0, Φ z) :=
      hstep1 P g G DxG DyG hD K t hK ht h44 s hts x (L0 • latticeShift j) L0 hL0pos
    simp only [hcube L0 hL0pos j] at hst
    refine ⟨_, hst, ae_of_all _ fun a => ?_⟩
    have := hcellE L0 j 0 a
    have h3 := abs_sub_abs_le_abs_sub (∫ z in latticeCell L0 j, hr 0 a z)
      (∫ z in latticeCell L0 j, h a z)
    have h4 : |(∫ z in latticeCell L0 j, hr 0 a z) - ∫ z in latticeCell L0 j, h a z| =
        |(∫ z in latticeCell L0 j, h a z) - ∫ z in latticeCell L0 j, hr 0 a z| :=
      abs_sub_comm (∫ z in latticeCell L0 j, hr 0 a z) (∫ z in latticeCell L0 j, h a z)
    linarith only [this, h3, h4]
  have hS0 : ∀ N : ℕ, ∑ j ∈ latticeBox d N, (b1 * ∫ z in latticeCell L0 j, Φ z) ^ 2 ≤
      b1 ^ 2 * (L0 ^ d * ∫ z, Φ z ^ 2) := fun N => by
    simp_rw [mul_pow]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_sq_setIntegral_latticeCell_le hL0pos hΦi hΦ2i _)
      (sq_nonneg _)
  obtain ⟨Y0, hY0m, hY0e, hY0i, hY0os⟩ := hfam P hD.law (hr 0) (fun z => Bh z + E 0 z) (E 0)
    (r 0 + 1) L0 (b1 ^ 2 * (L0 ^ d * ∫ z, Φ z ^ 2)) (fun j => b1 * ∫ z in latticeCell L0 j, Φ z)
    (hri 0) (hBhi.add (hEi 0)) (fun z => add_nonneg (hBh0 z) (hE0 0 z).le)
    (fun a => ae_of_all _ (hrb 0 a)) (by linarith only [hr2 0]) le_rfl (hloc 0) (hEi 0) (hE2i 0)
    (hE0 0) hcell0 hS0
  have hsqL0 : Real.sqrt (L0 ^ d) ≤ m8 * ρt ^ ((d : ℝ) / 2) := by
    have e : L0 = 4 * (r 0 + 2) := by rw [hL0]; ring
    rw [e]
    refine (sqrt_pow_cell_le_l910 (hr2 0)).trans (le_of_eq ?_)
    simp only [hrdef, pow_zero, mul_one, hm8]
    rw [Real.mul_rpow hM0.le (zero_le_one.trans hρt1)]
    ring
  have hB0 : Cf * (Real.sqrt (b1 ^ 2 * (L0 ^ d * ∫ z, Φ z ^ 2)) +
      Real.sqrt (L0 ^ d) * Real.sqrt (∫ z, E 0 z ^ 2)) ≤ (A0 * K + A1) * T0 := by
    have hΦs : Real.sqrt (∫ z, Φ z ^ 2) ≤ s ^ (-(d : ℝ) / 4) := by
      exact (Real.sqrt_le_sqrt hΦ2).trans (le_of_eq hs4)
    have h1 : Real.sqrt (b1 ^ 2 * (L0 ^ d * ∫ z, Φ z ^ 2)) ≤
        b1 * (m8 * ρt ^ ((d : ℝ) / 2)) * s ^ (-(d : ℝ) / 4) := by
      have e1 : Real.sqrt (b1 ^ 2 * (L0 ^ d * ∫ z, Φ z ^ 2)) =
          b1 * (Real.sqrt (L0 ^ d) * Real.sqrt (∫ z, Φ z ^ 2)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hb10, Real.sqrt_mul (pow_nonneg hL0pos.le d)]
      rw [e1]
      calc b1 * (Real.sqrt (L0 ^ d) * Real.sqrt (∫ z, Φ z ^ 2))
          ≤ b1 * ((m8 * ρt ^ ((d : ℝ) / 2)) * s ^ (-(d : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hsqL0 hΦs (Real.sqrt_nonneg _)
              (by positivity)) hb10
        _ = b1 * (m8 * ρt ^ ((d : ℝ) / 2)) * s ^ (-(d : ℝ) / 4) := by ring
    have h1' : b1 * (m8 * ρt ^ ((d : ℝ) / 2)) * s ^ (-(d : ℝ) / 4) ≤ C1 * K * m8 * T0 := by
      have : 0 < K := by linarith only [hK]
      calc b1 * (m8 * ρt ^ ((d : ℝ) / 2)) * s ^ (-(d : ℝ) / 4)
          = C1 * K * m8 * ((t ^ α1 * ρt ^ ((d : ℝ) / 2)) *
            (s ^ (-(1 / 2 : ℝ)) * s ^ (-(d : ℝ) / 4))) := by rw [hb1]; ring
        _ ≤ C1 * K * m8 * (t ^ (-(δ * (2 - σ)) - 1) *
            (s ^ (-(1 / 2 : ℝ)) * s ^ (-(d : ℝ) / 4))) := by gcongr
        _ = C1 * K * m8 * T0 := by rw [hsd, hT0def]
    have h2 : Real.sqrt (L0 ^ d) * Real.sqrt (∫ z, E 0 z ^ 2) ≤
        m8 * (2 * (KE + 1)) * Real.sqrt Cg * Cpe * T0 := by
      have hE := hsqE 0
      rw [hekf 0] at hE
      calc Real.sqrt (L0 ^ d) * Real.sqrt (∫ z, E 0 z ^ 2)
          ≤ (m8 * ρt ^ ((d : ℝ) / 2)) * ((KE + 1) * (2 / t) *
              Real.exp (-((4 : ℝ) ^ 0 * (x0 * t ^ ε))) * s ^ (-(1 / 2 : ℝ)) *
              (Real.sqrt Cg * s ^ (-(d : ℝ) / 4))) :=
            mul_le_mul hsqL0 hE (Real.sqrt_nonneg _) (by positivity)
        _ = m8 * (2 * (KE + 1)) * Real.sqrt Cg *
              (ρt ^ ((d : ℝ) / 2) * t⁻¹ * Real.exp (-(x0 * t ^ ε))) *
              (s ^ (-(1 / 2 : ℝ)) * s ^ (-(d : ℝ) / 4)) := by
            simp only [pow_zero, one_mul]; ring
        _ ≤ m8 * (2 * (KE + 1)) * Real.sqrt Cg * (Cpe * t ^ (-(δ * (2 - σ)) - 1)) *
              (s ^ (-(1 / 2 : ℝ)) * s ^ (-(d : ℝ) / 4)) := by gcongr
        _ = m8 * (2 * (KE + 1)) * Real.sqrt Cg * Cpe * T0 := by rw [hsd, hT0def]; ring
    calc Cf * (Real.sqrt (b1 ^ 2 * (L0 ^ d * ∫ z, Φ z ^ 2)) +
          Real.sqrt (L0 ^ d) * Real.sqrt (∫ z, E 0 z ^ 2))
        ≤ Cf * (C1 * K * m8 * T0 + m8 * (2 * (KE + 1)) * Real.sqrt Cg * Cpe * T0) := by
          gcongr; exact h1.trans h1'
      _ = (A0 * K + A1) * T0 := by rw [hA0, hA1]; ring
  -- the families `g_k = f(2^{k+1}r, ·) − f(2^k r, ·)`
  set Lk : ℕ → ℝ := fun k => 4 * (r (k + 1) + 1 + 1) with hLk
  have hLkpos : ∀ k, 0 < Lk k := fun k => by have := hr2 (k + 1); simp only [hLk]; positivity
  have hfamk : ∀ k, ∃ Y : CoefficientField d Λ → ℝ, Measurable Y ∧
      (∀ᵐ a ∂P, Y a = ∫ z, (hr (k + 1) a z - hr k a z)) ∧ Integrable Y P ∧
      OsBound P (fun a => |Y a - ∫ a', Y a' ∂P|) σ
        (Cf * (Real.sqrt (cσ ^ 2 * (Lk k ^ d * ∫ z, E k z ^ 2)) +
          Real.sqrt (Lk k ^ d) * Real.sqrt (∫ z, E k z ^ 2))) := by
    intro k
    have hHb : ∀ a z, |hr (k + 1) a z - hr k a z| ≤ 2 * Bh z + 2 * E k z := fun a z => by
      have h1 := hrb (k + 1) a z
      have h2 := hrb k a z
      have h3 := hEmono k z
      have := abs_sub (hr (k + 1) a z) (hr k a z)
      linarith only [h1, h2, h3, this]
    have hlock : ∀ (z' : Vec d) (ρ : ℝ), 0 < ρ → ∀ Q : Set (Vec d), MeasurableSet Q →
        Q ⊆ ball z' ρ → ∃ X : CoefficientField d Λ → ℝ,
          Measurable[localSigma (ball z' (ρ + (r (k + 1) + 1)))] X ∧
            (fun a => ∫ z in Q, (hr (k + 1) a z - hr k a z)) =ᵐ[P] X := by
      intro z' ρ hρ Q hQm hQ
      obtain ⟨X1, hX1, hX1e⟩ := hloc (k + 1) z' ρ hρ Q hQm hQ
      obtain ⟨X2, hX2, hX2e⟩ := hloc k z' ρ hρ Q hQm hQ
      refine ⟨fun a => X1 a - X2 a, ?_, ?_⟩
      · let _ : MeasurableSpace (CoefficientField d Λ) :=
          localSigma (ball z' (ρ + (r (k + 1) + 1)))
        have hsub : ball z' (ρ + (r k + 1)) ⊆ ball z' (ρ + (r (k + 1) + 1)) := fun w hw => by
          have hw' : euclideanNorm (w - z') < ρ + (r k + 1) := hw
          show euclideanNorm (w - z') < ρ + (r (k + 1) + 1)
          linarith only [hrmono k, hw']
        exact hX1.sub (hX2.mono (monotone_localSigma hsub) le_rfl)
      · filter_upwards [hX1e, hX2e] with a h1 h2
        rw [integral_sub (hri (k + 1) a).integrableOn (hri k a).integrableOn]
        exact congrArg₂ (· - ·) h1 h2
    have hcellk : ∀ j, ∃ Z : CoefficientField d Λ → ℝ,
        OsBound P Z σ ((∫ z in latticeCell (Lk k) j, E k z) / Real.log 2 ^ σ⁻¹) ∧
          ∀ᵐ a ∂P, |∫ z in latticeCell (Lk k) j, (hr (k + 1) a z - hr k a z)| ≤
            Z a + ∫ z in latticeCell (Lk k) j, E k z := by
      intro j
      refine ⟨_, osBound_setIntegral_latticeCell_const (P := P) (by linarith only [hσ1]) (hLkpos k) j
        (hEi k) (hE0 k), ae_of_all _ fun a => ?_⟩
      have hle : ∀ z, |hr (k + 1) a z - hr k a z| ≤ E k z + E k z := fun z => by
        have h1 := hErrk (k + 1) a z
        have h2 := hErrk k a z
        have h3 := hEmono k z
        have e : hr (k + 1) a z - hr k a z = (h a z - hr k a z) - (h a z - hr (k + 1) a z) := by
          ring
        rw [e]
        have := abs_sub (h a z - hr k a z) (h a z - hr (k + 1) a z)
        linarith only [h1, h2, h3, this]
      calc |∫ z in latticeCell (Lk k) j, (hr (k + 1) a z - hr k a z)|
          ≤ ∫ z in latticeCell (Lk k) j, (E k z + E k z) :=
            abs_integral_le_integral_abs.trans (setIntegral_mono_on
              ((hri (k + 1) a).sub (hri k a)).integrableOn.abs
              ((hEi k).add (hEi k)).integrableOn (measurableSet_latticeCell _ j) fun z _ => hle z)
        _ = (∫ z in latticeCell (Lk k) j, E k z) + ∫ z in latticeCell (Lk k) j, E k z :=
            integral_add (hEi k).integrableOn (hEi k).integrableOn
    have hSk : ∀ N : ℕ, ∑ j ∈ latticeBox d N,
        ((∫ z in latticeCell (Lk k) j, E k z) / Real.log 2 ^ σ⁻¹) ^ 2 ≤
          cσ ^ 2 * (Lk k ^ d * ∫ z, E k z ^ 2) := fun N => by
      simp_rw [div_eq_mul_inv, mul_pow]
      rw [← Finset.sum_mul, mul_comm, hcσ]
      exact mul_le_mul_of_nonneg_left (sum_sq_setIntegral_latticeCell_le (hLkpos k) (hEi k)
        (hE2i k) _) (sq_nonneg _)
    exact hfam P hD.law (fun a z => hr (k + 1) a z - hr k a z) (fun z => 2 * Bh z + 2 * E k z)
      (E k) (r (k + 1) + 1) (Lk k) (cσ ^ 2 * (Lk k ^ d * ∫ z, E k z ^ 2))
      (fun j => (∫ z in latticeCell (Lk k) j, E k z) / Real.log 2 ^ σ⁻¹)
      (fun a => (hri (k + 1) a).sub (hri k a)) ((hBhi.const_mul 2).add ((hEi k).const_mul 2))
      (fun z => by have := hBh0 z; have := (hE0 k z).le; positivity)
      (fun a => ae_of_all _ (hHb a)) (by linarith only [hr2 (k + 1)]) le_rfl hlock (hEi k) (hE2i k)
      (hE0 k) hcellk hSk
  choose Y hYm hYe hYi hYos using hfamk
  have hBk : ∀ k, Cf * (Real.sqrt (cσ ^ 2 * (Lk k ^ d * ∫ z, E k z ^ 2)) +
      Real.sqrt (Lk k ^ d) * Real.sqrt (∫ z, E k z ^ 2)) ≤ Bg * T0 * (1 / 2) ^ k := by
    intro k
    have hL : Real.sqrt (Lk k ^ d) ≤ m8 * (2 : ℝ) ^ ((d : ℝ) / 2) * ρt ^ ((d : ℝ) / 2) *
        ((2 : ℝ) ^ k) ^ ((d : ℝ) / 2) := by
      have e : Lk k = 4 * (r (k + 1) + 2) := by simp only [hLk]; ring
      rw [e]
      refine (sqrt_pow_cell_le_l910 (hr2 (k + 1))).trans (le_of_eq ?_)
      simp only [hrdef, hm8, pow_succ]
      rw [show M * ρt * (2 ^ k * 2) = M * ρt * 2 * 2 ^ k by ring,
        Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hM0.le (zero_le_one.trans hρt1)]
      ring
    have hE := hsqE k
    rw [hekf k] at hE
    have e1 : Real.sqrt (cσ ^ 2 * (Lk k ^ d * ∫ z, E k z ^ 2)) =
        cσ * (Real.sqrt (Lk k ^ d) * Real.sqrt (∫ z, E k z ^ 2)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcσ0.le,
        Real.sqrt_mul (pow_nonneg (hLkpos k).le d)]
    rw [e1]
    have hprod : Real.sqrt (Lk k ^ d) * Real.sqrt (∫ z, E k z ^ 2) ≤
        m8 * (2 : ℝ) ^ ((d : ℝ) / 2) * (2 * (KE + 1)) * Real.sqrt Cg * Cpe * T0 * (1 / 2) ^ k := by
      calc Real.sqrt (Lk k ^ d) * Real.sqrt (∫ z, E k z ^ 2)
          ≤ (m8 * (2 : ℝ) ^ ((d : ℝ) / 2) * ρt ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ k) ^ ((d : ℝ) / 2)) *
              ((KE + 1) * (2 / t) * Real.exp (-((4 : ℝ) ^ k * (x0 * t ^ ε))) *
                s ^ (-(1 / 2 : ℝ)) * (Real.sqrt Cg * s ^ (-(d : ℝ) / 4))) :=
            mul_le_mul hL hE (Real.sqrt_nonneg _) (by positivity)
        _ = m8 * (2 : ℝ) ^ ((d : ℝ) / 2) * (2 * (KE + 1)) * Real.sqrt Cg *
              (ρt ^ ((d : ℝ) / 2) * t⁻¹) *
              (((2 : ℝ) ^ k) ^ ((d : ℝ) / 2) * Real.exp (-((4 : ℝ) ^ k * (x0 * t ^ ε)))) *
              (s ^ (-(1 / 2 : ℝ)) * s ^ (-(d : ℝ) / 4)) := by ring
        _ ≤ m8 * (2 : ℝ) ^ ((d : ℝ) / 2) * (2 * (KE + 1)) * Real.sqrt Cg *
              (ρt ^ ((d : ℝ) / 2) * t⁻¹) *
              ((1 / 2) ^ k * Real.exp (-(x0 * t ^ ε))) *
              (s ^ (-(1 / 2 : ℝ)) * s ^ (-(d : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hgeo k) (by positivity))
              (by positivity)
        _ = m8 * (2 : ℝ) ^ ((d : ℝ) / 2) * (2 * (KE + 1)) * Real.sqrt Cg *
              (ρt ^ ((d : ℝ) / 2) * t⁻¹ * Real.exp (-(x0 * t ^ ε))) * (1 / 2) ^ k *
              (s ^ (-(1 / 2 : ℝ)) * s ^ (-(d : ℝ) / 4)) := by ring
        _ ≤ m8 * (2 : ℝ) ^ ((d : ℝ) / 2) * (2 * (KE + 1)) * Real.sqrt Cg *
              (Cpe * t ^ (-(δ * (2 - σ)) - 1)) * (1 / 2) ^ k *
              (s ^ (-(1 / 2 : ℝ)) * s ^ (-(d : ℝ) / 4)) := by gcongr
        _ = _ := by rw [hsd, hT0def]; ring
    calc Cf * (cσ * (Real.sqrt (Lk k ^ d) * Real.sqrt (∫ z, E k z ^ 2)) +
          Real.sqrt (Lk k ^ d) * Real.sqrt (∫ z, E k z ^ 2))
        = Cf * (1 + cσ) * (Real.sqrt (Lk k ^ d) * Real.sqrt (∫ z, E k z ^ 2)) := by ring
      _ ≤ Cf * (1 + cσ) * (m8 * (2 : ℝ) ^ ((d : ℝ) / 2) * (2 * (KE + 1)) * Real.sqrt Cg * Cpe *
            T0 * (1 / 2) ^ k) := by gcongr
      _ = Bg * T0 * (1 / 2) ^ k := by rw [hBg]; ring
  -- the representation `∫ f·∇P̄ = ∫ h` (S2a)
  set I : CoefficientField d Λ → ℝ := fun a => ∫ y, dot ((A - a y).mulVec (Du a t y))
    (gradient (homogenizedHeatKernel A s) (x - y)) with hIdef
  have hIh : ∀ a, I a = ∫ z, h a z := fun a => by
    have hw : ∀ w : Vec d, euclideanNorm (gradient (homogenizedHeatKernel A s) w) ≤
        (Cw * s ^ (-(1 / 2 : ℝ)) * s ^ (-(d : ℝ) / 2)) *
          Real.exp (-(2 * Λ)⁻¹ * euclideanSq w / (4 * s)) := fun w => hgb A hsymm hAbd s hs0 w
    exact integral_flux_eq_integral_semigroup (hE1 d Λ) hΛ hD hDu A ht0 hs0 hα.1 hw a x
  obtain ⟨hIi, hIm⟩ := hmean P g G DxG DyG Du hD hDu t s ht hs1 x
  -- the dyadic sum
  set e : ℕ → ℝ := fun N => ek N * ∫ z, Gs z with hedef
  have hIntE : ∀ N, ∫ z, E N z = e N := fun N => by
    simp only [hEdef, hedef]; rw [integral_const_mul]
  have hJ : ∀ N, ∀ᵐ a ∂P, |Y0 a + ∑ k ∈ Finset.range N, Y k a - I a| ≤ e N := by
    intro N
    filter_upwards [hY0e, ae_all_iff.2 hYe] with a h0 hk
    have htel : ∀ n, Y0 a + ∑ k ∈ Finset.range n, Y k a = ∫ z, hr n a z := by
      intro n
      induction n with
      | zero => simp [h0]
      | succ n ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ih, hk n,
          integral_sub (hri (n + 1) a) (hri n a)]
        ring
    rw [htel N, hIh a, ← integral_sub (hri N a) (hhi a), ← hIntE N]
    refine abs_integral_le_integral_abs.trans (integral_mono ((hri N a).sub (hhi a)).abs (hEi N)
      fun z => ?_)
    rw [abs_sub_comm]
    exact hErrk N a z
  have he : Tendsto e atTop (𝓝 0) := by
    have hb : ∀ N, e N ≤ ((KE + 1) * (2 / t) * s ^ (-(1 / 2 : ℝ)) * ∫ z, Gs z) * (1 / 2) ^ N :=
      fun N => by
        have hg := hgeo N
        have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ N) ^ ((d : ℝ) / 2) :=
          Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity)
        have h2 : Real.exp (-((4 : ℝ) ^ N * (x0 * t ^ ε))) ≤ (1 / 2) ^ N := by
          have h3 : Real.exp (-(x0 * t ^ ε)) ≤ 1 :=
            Real.exp_le_one_iff.2 (neg_nonpos.mpr (mul_nonneg hx0.le (Real.rpow_nonneg ht0.le _)))
          calc Real.exp (-((4 : ℝ) ^ N * (x0 * t ^ ε)))
              ≤ ((2 : ℝ) ^ N) ^ ((d : ℝ) / 2) * Real.exp (-((4 : ℝ) ^ N * (x0 * t ^ ε))) := by
                simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
            _ ≤ (1 / 2) ^ N * Real.exp (-(x0 * t ^ ε)) := hg
            _ ≤ (1 / 2) ^ N := mul_le_of_le_one_right (pow_nonneg (by norm_num) _) h3
        have hG : 0 ≤ ∫ z, Gs z := integral_nonneg fun z => (hGs0 z).le
        simp only [hedef]
        rw [hekf N]
        have : 0 ≤ (KE + 1) * (2 / t) * s ^ (-(1 / 2 : ℝ)) := by positivity
        calc (KE + 1) * (2 / t) * Real.exp (-((4 : ℝ) ^ N * (x0 * t ^ ε))) *
              s ^ (-(1 / 2 : ℝ)) * ∫ z, Gs z
            = ((KE + 1) * (2 / t) * s ^ (-(1 / 2 : ℝ))) *
                Real.exp (-((4 : ℝ) ^ N * (x0 * t ^ ε))) * ∫ z, Gs z := by ring
          _ ≤ ((KE + 1) * (2 / t) * s ^ (-(1 / 2 : ℝ))) * (1 / 2) ^ N * ∫ z, Gs z := by gcongr
          _ = _ := by ring
    have h0 : ∀ N, 0 ≤ e N := fun N => mul_nonneg (hek0 N).le
      (integral_nonneg fun z => (hGs0 z).le)
    have hlim : Tendsto (fun N : ℕ => ((KE + 1) * (2 / t) * s ^ (-(1 / 2 : ℝ)) * ∫ z, Gs z) *
        (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (by norm_num)).const_mul ((KE + 1) * (2 / t) * s ^ (-(1 / 2 : ℝ)) * ∫ z, Gs z)
    exact squeeze_zero h0 hb hlim
  -- the mean
  have hmB : |∫ a, I a ∂P| ≤ Am * T0 := by
    have hs4 : 1 / 4 ≤ s / 4 := by linarith only [hs1]
    set θs : ℝ := thetaError (s / 4) with hθs
    have hθs0 : 0 ≤ θs := thetaError_nonneg (by positivity)
    have hθs1 : θs ≤ θq * Real.exp (Real.pi ^ 2) * Real.exp (-(Real.pi ^ 2 * s)) := by
      refine (thetaError_le_mul_exp_quarter hs4).trans (le_of_eq ?_)
      rw [hθq, mul_assoc (thetaError (1 / 4)), ← Real.exp_add]; congr 2; ring
    have hθs2 : θs ≤ θq := by
      refine hθs1.trans ?_
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_of_le_one_right hθq0 (Real.exp_le_one_iff.2 (by nlinarith only [mul_nonneg (sq_nonneg Real.pi) (sub_nonneg.mpr hs1)]))
    have hpow := one_add_pow_sub_one_le_l910 (d := d) hθs0
    have hexp : Real.exp (d * θs) ≤ Real.exp (d * θq) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hθs2 (Nat.cast_nonneg d))
    have hts4 : t ^ ((d : ℝ) / 4) ≤ s ^ ((d : ℝ) / 4) :=
      Real.rpow_le_rpow ht0.le hts (by positivity)
    have hpsb : s ^ ((d : ℝ) / 4) * Real.exp (-(Real.pi ^ 2 * s)) ≤ Cps * T0 := by
      have h1 := hps s hs1
      rw [Real.rpow_one] at h1
      have e : s ^ ((d : ℝ) / 4) = s ^ ((d : ℝ) / 2 + 3 / 2 + δ * (2 - σ)) *
          (s ^ (-(δ * (2 - σ)) - 1) * s ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4)) := by
        rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]; congr 1; ring
      have h2 : s ^ (-(δ * (2 - σ)) - 1) ≤ t ^ (-(δ * (2 - σ)) - 1) :=
        Real.rpow_le_rpow_of_nonpos ht0 hts (by linarith only [mul_nonneg hδ.le h2σ.le])
      rw [e, hT0def]
      calc s ^ ((d : ℝ) / 2 + 3 / 2 + δ * (2 - σ)) *
            (s ^ (-(δ * (2 - σ)) - 1) * s ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4)) *
            Real.exp (-(Real.pi ^ 2 * s))
          = (s ^ ((d : ℝ) / 2 + 3 / 2 + δ * (2 - σ)) * Real.exp (-(Real.pi ^ 2 * s))) *
            (s ^ (-(δ * (2 - σ)) - 1) * s ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4)) := by ring
        _ ≤ Cps * (t ^ (-(δ * (2 - σ)) - 1) * s ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4)) := by gcongr
    calc |∫ a, I a ∂P| ≤ Cm * t ^ ((d : ℝ) / 4) * ((1 + θs) ^ d - 1) := hIm
      _ ≤ Cm * s ^ ((d : ℝ) / 4) * (d * (θq * Real.exp (Real.pi ^ 2) *
            Real.exp (-(Real.pi ^ 2 * s))) * Real.exp (d * θq)) := by
          have hX0 : 0 ≤ (1 + θs) ^ d - 1 := by
            have hh := one_le_pow₀ (show (1 : ℝ) ≤ 1 + θs by linarith only [hθs0]) (n := d)
            linarith only [hh]
          have hXY : (1 + θs) ^ d - 1 ≤ d * (θq * Real.exp (Real.pi ^ 2) *
              Real.exp (-(Real.pi ^ 2 * s))) * Real.exp (d * θq) :=
            hpow.trans (mul_le_mul (mul_le_mul_of_nonneg_left hθs1 (Nat.cast_nonneg d)) hexp
              (Real.exp_pos _).le (by positivity))
          exact mul_le_mul (mul_le_mul_of_nonneg_left hts4 hCm.le) hXY hX0 (by positivity)
      _ = Cm * d * θq * Real.exp (Real.pi ^ 2) * Real.exp (d * θq) *
            (s ^ ((d : ℝ) / 4) * Real.exp (-(Real.pi ^ 2 * s))) := by ring
      _ ≤ Cm * d * θq * Real.exp (Real.pi ^ 2) * Real.exp (d * θq) * (Cps * T0) := by gcongr
      _ ≤ Am * T0 := by rw [hAm]; nlinarith only [hT0]
  -- the assembly
  obtain ⟨Z, hZ, hZle⟩ := osBound_abs_of_dyadic_l910 (P := P) hσ1.le (I := I) (Y₀ := Y0) (Y := Y)
    (e := e) (B₀ := (A0 * K + A1) * T0) (B := Bg * T0) (Bm := Am * T0) hIi hY0i hYi hJ he
    (hY0os.mono_scale hB0) (fun k => (hYos k).mono_scale (hBk k)) (by positivity) hmB
  have hsc : (A0 * K + A1) * T0 + 2 * (Bg * T0) + Am * T0 / Real.log 2 ^ σ⁻¹ ≤
      (A0 + A1 + 2 * Bg + Am * cσ) * K * t ^ (-(δ * (2 - σ)) - 1) *
        s ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) := by
    have e : (A0 + A1 + 2 * Bg + Am * cσ) * K * t ^ (-(δ * (2 - σ)) - 1) *
        s ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) = (A0 + A1 + 2 * Bg + Am * cσ) * K * T0 := by
      rw [hT0def]; ring
    rw [e, div_eq_mul_inv, ← hcσ]
    have hK1 : 1 ≤ K := hK
    nlinarith only [mul_le_mul_of_nonneg_left hK1 (show 0 ≤ (A1 + 2 * Bg + Am * cσ) * T0 by positivity)]
  have hZ' := (hZ.mono_scale hsc).aeOsBound_of_ae_eq (X := Z) (ae_of_all _ fun _ => rfl)
  exact AEOsBound.of_le (continuous_abs.measurable.comp_aemeasurable hIi.aemeasurable) hZ' hZle

end QSH
