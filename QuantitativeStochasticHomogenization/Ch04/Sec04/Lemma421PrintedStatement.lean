import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421PrintedAssembly
import QuantitativeStochasticHomogenization.Ch04.Sec04.PilotLocalization
import QuantitativeStochasticHomogenization.Ch05.Sec04CentralLimitTheoremForJ1
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma317

/-!
# Lemma 4.21 as printed, (4.91)

Armstrong–Kuusi–Mourrat, Lemma 4.21 (pp. 155-161), in the following form:
under (4.84) and `Fluc(s, α)`, for every localized family with the constants `σ, θ` of Lemma 4.20
at `k = m` ((4.86)) and the constant `C₀` of (4.87), and every `r ≥ 2`, the left-hand side of
(4.91) is at most `O_s(C r^{-γ})`.

The proof follows the book: Step 2 ((4.94), `estimate_4_94`), Step 3 ((4.99) with the absorption,
`estimate_4_99_absorbed`), Steps 4-5 ((4.101)-(4.102), `HarmonicA1.column_bound`), the printed `ρ`
(`printed_column_on_good_event`), and Step 6 with the frame of the corrected coordinates
(`localizationDistance491_le_eventually`), on the event `{Y_{γs} ≤ r}`; off this event the left
side of (4.91) is at most `2` (`exists_osBound_of_cap`).

Filled gap: the book's (4.88) is used in a quantitative form, a deterministic
lower bound of the frame of the localized basis on `{r ≥ r₀} ∩ {Y_{γs} ≤ r}`.
CORRESPONDENCE: `Y_{γs}` includes the sublinearity scale of the correctors (Definition 4.5); here
it is the maximum of the scales of Lemma 4.20 (at `k = m` and `k = 1`), of Definition 4.5, of
Lemma 3.17 at exponent `γs` (both (3.85) and (3.86)) and the deterministic `r₀`.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

namespace QSH

/-- (4.102)'s scale in square-root form: `(r/S) S^{−α} ≤ r^{−γ}`. -/
theorem scale_sqrt_421 {r α δ γ ε : ℝ} (hr : 1 ≤ r) (hα : 0 ≤ α)
    (hε : ε ≤ (α * (1 + δ) + δ - γ) / (1 + α)) :
    r / r ^ (1 + δ - ε) * (r ^ (1 + δ - ε)) ^ (-α) ≤ r ^ (-γ) := by
  have h := scale_4_102 hr hα hε
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hS : 0 < r ^ (1 + δ - ε) := Real.rpow_pos_of_pos hr0 _
  have e1 : (r ^ (1 + δ - ε)) ^ (-2 * α) = ((r ^ (1 + δ - ε)) ^ (-α)) ^ 2 := by
    rw [sq, ← Real.rpow_add hS]; congr 1; ring
  have e2 : r ^ (-2 * γ) = (r ^ (-γ)) ^ 2 := by
    rw [sq, ← Real.rpow_add hr0]; congr 1; ring
  rw [e1, e2, ← mul_pow] at h
  have hx0 : 0 ≤ r / r ^ (1 + δ - ε) * (r ^ (1 + δ - ε)) ^ (-α) := by positivity
  calc r / r ^ (1 + δ - ε) * (r ^ (1 + δ - ε)) ^ (-α)
      = Real.sqrt ((r / r ^ (1 + δ - ε) * (r ^ (1 + δ - ε)) ^ (-α)) ^ 2) :=
        (Real.sqrt_sq hx0).symm
    _ ≤ Real.sqrt ((r ^ (-γ)) ^ 2) := Real.sqrt_le_sqrt h
    _ = r ^ (-γ) := Real.sqrt_sq (Real.rpow_nonneg hr0.le _)

/-- (3.86) on the balls `B_ρ`, `ρ ≥ S ≥ X`, in the form of Step 2, from Lemma 3.17 (for the
linearized correctors) and the local square integrability of the correctors. -/
theorem h386_of_lemma317 {d : ℕ} {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
    {H : HomogenizationData P} {a : CoefficientField d Λ} {X C₃ S : ℝ} (hXS : X ≤ S) (hS : 0 < S)
    (hC : 0 ≤ C₃)
    (hloc : ∀ i : Fin d, ∀ R : ℝ, 0 < R →
      MemLp ((H.corrector (unitVector i)).potential a) 2 (volume.restrict (ball 0 R)) ∧
      MemLp ((H.corrector (unitVector i)).grad a) 2 (volume.restrict (ball 0 R)))
    (h : ∀ r : ℝ, X ≤ r → ∀ e : Vec d, euclideanNorm e = 1 →
      Real.sqrt (⨍ x in ball 0 r, euclideanSq ((H.linearize.corrector e).grad a x)) ≤ C₃) :
    ∀ ρ : ℝ, S ≤ ρ → ∀ i : Fin d,
      IntegrableOn (fun x => euclideanSq ((H.corrector (unitVector i)).grad a x)) (ball 0 ρ) ∧
      ⨍ x in ball 0 ρ, euclideanSq ((H.corrector (unitVector i)).grad a x) ≤ C₃ ^ 2 := by
  intro ρ hρ i
  have hρ0 : 0 < ρ := hS.trans_le hρ
  refine ⟨integrable_euclideanSq_of_memLp (hloc i ρ hρ0).2, ?_⟩
  have h1 := h ρ (hXS.trans hρ) (unitVector i) (euclideanNorm_unitVector_421 i)
  simp only [HomogenizationData.linearize_grad_unitVector] at h1
  exact (Real.sqrt_le_left hC).1 h1

/-- The exponents of the proof of Lemma 4.21, for every `α > 0` (Proposition 4.11 extension):
`ε` of (4.84) as in `exponents_421`, and `m` with `1 ≤ m`, `d ≤ 2m` and `γ < εm`. Where the
printed `m = ⌈d(1 + δ)/ε⌉` of (4.86) gives `γ < εm`, it is that `m`; otherwise
`m := ⌈((d ∨ α)(1+δ) + δ)ε^{−1}⌉ + 1`.
Filled gap (Proposition 4.11 extension): for α > d the printed "εm/(1+δ) ⩾ d > α"
(p. 160) fails ("d > α" holds only for α < d), and the printed m of (4.86) need not give
εm ⩾ α(1+δ−ε); Step 3 is closed by the Lean bookkeeping γ < εm (`eventually_tail_421`), with the
printed m where it gives γ < εm and m := ⌈((d ∨ α)(1+δ) + δ)ε^{−1}⌉ + 1 otherwise.
Departure from the printed proof (minor, no print error for α ⩽ d; DEVIATIONS, Lemma 4.21 (4.86)): where the printed
m does not give γ < εm (only for s < 1), the larger m, so that the Lean bookkeeping
`eventually_tail_421` (γ < εm) applies; the printed m elsewhere. -/
theorem exponents_421_ext {d : ℕ} (hd : 2 ≤ d) {δ α γ : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (hγ1 : γ < α * (1 + δ) + δ) :
    localizationEpsilon δ α γ ≤ (α * (1 + δ) + δ - γ) / (1 + α) ∧
      0 < localizationEpsilon δ α γ ∧ localizationEpsilon δ α γ < δ ∧
      ∃ m : ℕ, 1 ≤ m ∧ d ≤ 2 * m ∧ γ < localizationEpsilon δ α γ * m := by
  have hd0 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  set ε := localizationEpsilon δ α γ with hεdef
  have hε1 : ε ≤ (α * (1 + δ) + δ - γ) / (1 + α) := min_le_left _ _
  have hε2 : ε ≤ δ / 2 := min_le_right _ _
  have hε0 : 0 < ε := lt_min (div_pos (by linarith) (by linarith)) (by linarith)
  have hεδ : ε < δ := by linarith
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = ⌈(d : ℝ) * (1 + δ) / ε⌉₊ := ⟨_, rfl⟩
  have hmge : (d : ℝ) * (1 + δ) / ε ≤ m := hmdef ▸ Nat.le_ceil _
  have hdδ : (d : ℝ) * (1 + δ) ≤ ε * m := by
    rw [div_le_iff₀ hε0] at hmge; linarith
  have h2d : (d : ℝ) * 2 ≤ (d : ℝ) * (1 + δ) / ε := by
    rw [le_div_iff₀ hε0]; nlinarith
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hdm : d ≤ 2 * m := by
    have : (d : ℝ) ≤ 2 * m := by linarith
    exact_mod_cast this
  by_cases hγm : γ < ε * m
  · exact ⟨hε1, hε0, hεδ, m, hm1, hdm, hγm⟩
  -- otherwise the larger `m`
  set X := max (d : ℝ) α * (1 + δ) + δ with hX
  obtain ⟨m', hm'def⟩ : ∃ m' : ℕ, m' = ⌈X / ε⌉₊ + 1 := ⟨_, rfl⟩
  have hXm : X < ε * m' := by
    have h1 : X / ε ≤ (m' : ℝ) - 1 := by
      rw [hm'def]
      push_cast
      linarith [Nat.le_ceil (X / ε)]
    rw [div_le_iff₀ hε0] at h1
    linarith
  have hdX : (d : ℝ) * (1 + δ) ≤ X := by
    have := mul_le_mul_of_nonneg_right (le_max_left (d : ℝ) α) (by linarith : (0 : ℝ) ≤ 1 + δ)
    linarith
  have hmm' : m ≤ m' := by
    rw [hmdef, hm'def]
    exact (Nat.ceil_mono (div_le_div_of_nonneg_right hdX hε0.le)).trans (Nat.le_succ _)
  have hαX : α * (1 + δ) ≤ max (d : ℝ) α * (1 + δ) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  exact ⟨hε1, hε0, hεδ, m', by omega, by omega, by linarith⟩

/-- The exponents of the proof of Lemma 4.21: `ε` of (4.84), with `0 < ε < δ` and
`ε ≤ (α(1 + δ) + δ − γ)/(1 + α)`, and `m = ⌈d(1 + δ)/ε⌉` of (4.86), with `1 ≤ m`, `d ≤ 2m` and
`γ < εm`. -/
theorem exponents_421 {d : ℕ} (hd : 2 ≤ d) {δ α γ : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (hαd : α ≤ (d : ℝ) / 2) (hγ1 : γ < α * (1 + δ) + δ) :
    localizationEpsilon δ α γ ≤ (α * (1 + δ) + δ - γ) / (1 + α) ∧
      0 < localizationEpsilon δ α γ ∧ localizationEpsilon δ α γ < δ ∧
      ∃ m : ℕ, 1 ≤ m ∧ d ≤ 2 * m ∧ γ < localizationEpsilon δ α γ * m := by
  -- `hαd` is not needed: `exponents_421_ext` holds for every `α > 0`
  have _ := hαd
  exact exponents_421_ext hd hδ hα hγ1

/-- A positive upper bound of a real number. -/
theorem exists_pos_ge_421 (x : ℝ) : ∃ K : ℝ, 0 < K ∧ x ≤ K :=
  ⟨max x 0 + 1, add_pos_of_nonneg_of_pos (le_max_right _ _) one_pos,
    by linarith [le_max_left x 0]⟩

/-- The deterministic conditions of the scale `r₀` used in Step 2 of Lemma 4.21: eventually in
`r`, with `S = r^b`, `1 ≤ σ S`, `C_M S^{−μ_M} ≤ 1/(4Λ)`, `C_M S^{−μ_M} ≤ 1/4` and `1 ≤ r`. -/
theorem eventually_scale_421 {σ CM μM Λ b : ℝ} (hσ : 0 < σ) (hμM : 0 < μM) (hΛ0 : 0 < Λ)
    (hb : 0 < b) :
    ∀ᶠ r : ℝ in atTop, 1 ≤ σ * r ^ b ∧
      CM * (r ^ b) ^ (-μM) ≤ 1 / (4 * Λ) ∧ CM * (r ^ b) ^ (-μM) ≤ 1 / 4 ∧
      1 ≤ r := by
  have hS := tendsto_rpow_atTop hb
  have f1 := (hS.const_mul_atTop hσ).eventually_ge_atTop 1
  have f2 : Tendsto (fun r : ℝ => CM * (r ^ b) ^ (-μM)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop hμM).comp hS).const_mul CM
    rwa [mul_zero] at this
  filter_upwards [f1, f2.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / (4 * Λ) by positivity)),
    f2.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)),
    eventually_ge_atTop (1 : ℝ)] with r h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- The maximizers of Step 2 of the proof of Lemma 4.21: for each `j` and `a`, a maximizer `v'_j`
of `J₁(·, Φ_{0,S}, 0, (2Λ)⁻¹ ā e_j)` wherever the structure of `J₁` and the mask hold (an element
of `A₁` elsewhere); it is a maximizer almost surely. -/
theorem exists_maximizers_421 {d : ℕ} (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) (H : HomogenizationData P)
    {S : ℝ} (hS0 : 0 < S) :
    ∃ vmax : Fin d → (a : CoefficientField d Λ) → HarmonicA1 a,
      (∀ j a, J1Structure H a → J1Mask H a (heatKernel 0 S) →
        IsJ1Maximizer a (heatKernel 0 S) 0
          ((2 * Λ)⁻¹ • H.homogenized.mulVec (unitVector j)) (vmax j a)) ∧
      ∀ j, ∀ᵐ a ∂P, IsJ1Maximizer a (heatKernel 0 S) 0
        ((2 * Λ)⁻¹ • H.homogenized.mulVec (unitVector j)) (vmax j a) := by
  have hex : ∀ (j : Fin d) (a : CoefficientField d Λ), ∃ v : HarmonicA1 a,
      J1Structure H a → J1Mask H a (heatKernel 0 S) →
      IsJ1Maximizer a (heatKernel 0 S) 0
        ((2 * Λ)⁻¹ • H.homogenized.mulVec (unitVector j)) v := by
    intro j a
    by_cases h : J1Structure H a ∧ J1Mask H a (heatKernel 0 S)
    · obtain ⟨v, hv, -⟩ := h.1.exists_isJ1Maximizer h.2 0
        ((2 * Λ)⁻¹ • H.homogenized.mulVec (unitVector j))
      exact ⟨v, fun _ _ => hv⟩
    · exact ⟨HarmonicA1.ofMem (solutionGrowthSpace_mono (Nat.zero_le 1)
        (const_mem_solutionGrowthSpace a 0)), fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose vmax hvmax using hex
  refine ⟨vmax, hvmax, fun j => ?_⟩
  filter_upwards [ae_j1Structure hd hΛ hP H, ae_j1Mask_heatKernel hd hΛ hP H] with a h1 h2
  exact hvmax j a h1 (h2 0 _ hS0)

/-- The `O_s` bound of the printed `ρ` of Lemma 4.21: if `Z'_j ≤ O_s(c₀)` for every `j`, then
`K r^{−γ} (Σ_j max(c₀⁻¹ Z'_j, 0) + 1) ≤ O_s(K θ_S r^{−γ})`, `θ_S` the constant of the finite sum
of `O_s(1)` terms and of the constant `1`. -/
theorem osBound_printed_rho_421 {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s c₀ K8 r γ : ℝ} (hs : 0 < s) (hc₀0 : 0 < c₀) (hK80 : 0 < K8)
    (hr0 : 0 < r) {Z' : Fin d → Ω → ℝ} (hZ'Os : ∀ j, OsBound P (Z' j) s c₀) :
    OsBound P (fun a => K8 * r ^ (-γ) * (∑ j, max (c₀⁻¹ * Z' j a) 0 + 1)) s
      (K8 * (2 * ((2 : ℝ) ^ s⁻¹ * max
        ((2 * (2 : ℝ) ^ s⁻¹) ^ (Finset.univ : Finset (Fin d)).card * 1)
        (1 / Real.log 2 ^ s⁻¹))) * r ^ (-γ)) := by
  have hj : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      OsBound P (fun a => max (c₀⁻¹ * Z' j a) 0) s 1 := by
    intro j _
    have h := ((hZ'Os j).const_mul (inv_pos.2 hc₀0)).max_zero
    rwa [inv_mul_cancel₀ hc₀0.ne'] at h
  have hsum := osBound_finset_sum_of_pos Finset.univ hs one_pos hj
  have hadd := osBound_add_of_pos hsum (osBound_const_421 (P := P) one_pos hs)
  have hmul := hadd.const_mul (mul_pos hK80 (Real.rpow_pos_of_pos hr0 (-γ)))
  refine hmul.mono_scale (le_of_eq ?_)
  ring

/-- Step 6 of Lemma 4.21 at the printed `ρ`: if the printed columns satisfy
`‖√Φ_r ∇w_j − √Φ_r ∇u_j‖ ≤ K_ρ r^{−γ} (max(Z_j, 0)/c₀ + 1)` and the left side of (4.91) is at most
`8ρ/μ₀` whenever every column is within `ρ`, then it is at most
`8 K_ρ/μ₀ · r^{−γ} (Σ_j max(c₀⁻¹ Z'_j, 0) + 1)` for `Z_j = Z'_j`. -/
theorem localizationDistance491_le_printed_rho {d : ℕ} {Λ : ℝ} {a : CoefficientField d Λ}
    {T S σ θ C₀ r γ Kρ c₀ μ₀ : ℝ} (hr0 : 0 < r) (hKρ0 : 0 < Kρ) (hc₀0 : 0 < c₀)
    (W' : LocalizedBasis a 0 T S σ θ C₀) (u : Fin d → HarmonicA1 a) (Z Z' : Fin d → ℝ)
    (hZZ : ∀ j, Z j = Z' j)
    (hu : ∀ j, ‖heatTuple hr0.ne' (W'.coordinate j).toPair.2 -
        heatTuple hr0.ne' ((u j).ballGrad 0 T)‖ ≤ Kρ * r ^ (-γ) * (max (Z j) 0 / c₀ + 1))
    (hD : ∀ ρ, 0 ≤ ρ → (∀ i, ‖heatTuple hr0.ne' (W'.coordinate i).toPair.2 -
        heatTuple hr0.ne' ((u i).ballGrad 0 T)‖ ≤ ρ) →
      localizationDistance491 W' r ≤ ENNReal.ofReal (8 * ρ / μ₀)) :
    localizationDistance491 W' r ≤
      ENNReal.ofReal (8 * Kρ / μ₀ * r ^ (-γ) * (∑ j, max (c₀⁻¹ * Z' j) 0 + 1)) := by
  set ρ : ℝ := Kρ * r ^ (-γ) * (∑ j, max (Z j) 0 / c₀ + 1) with hρ
  have hterm : ∀ j, 0 ≤ max (Z j) 0 / c₀ := fun j => div_nonneg (le_max_right _ _) hc₀0.le
  have hρ0 : 0 ≤ ρ := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hterm j
    have := Real.rpow_nonneg hr0.le (-γ)
    positivity
  have hρi : ∀ i, ‖heatTuple hr0.ne' (W'.coordinate i).toPair.2 -
      heatTuple hr0.ne' ((u i).ballGrad 0 T)‖ ≤ ρ := fun i => by
    refine (hu i).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hKρ0.le
      (Real.rpow_nonneg hr0.le _)))
    have := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hterm j) (Finset.mem_univ i)
    linarith
  refine (hD ρ hρ0 hρi).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have hsum : ∑ j, max (Z j) 0 / c₀ = ∑ j, max (c₀⁻¹ * Z' j) 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hZZ j, ← max_div_div_right hc₀0.le, zero_div, div_eq_inv_mul]
  rw [hρ, hsum]
  ring

/-- The scales below the maximum `Y_{γs}` in the proof of Lemma 4.21. -/
theorem le_of_max_le_421 {x₁ x₂ x₃ x₄ x₅ x₆ r : ℝ}
    (hXr : max (max (max x₁ x₂) (max x₃ x₄)) (max x₅ x₆) ≤ r) :
    x₁ ≤ r ∧ x₂ ≤ r ∧ x₃ ≤ r ∧ x₄ ≤ r ∧ x₅ ≤ r := by
  have hXmr : x₁ ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hXr)
  have hX1r : x₂ ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hXr)
  have hRfr : x₃ ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hXr)
  have hYr : x₄ ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hXr)
  have hX3r : x₅ ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hXr)
  exact ⟨hXmr, hX1r, hRfr, hYr, hX3r⟩

/-- The scales `S = r^{1+δ−ε}` and `T = r^{1+δ}` of the proof of Lemma 4.21 for `r ≥ 1`:
`0 < S`, `r ≤ S ≤ T`, `S^{−α} ≤ 1` and `S^{1−α} = S S^{−α}`. -/
theorem scale_facts_421 {r δ ε α : ℝ} (hr1 : 1 ≤ r) (hε0 : 0 < ε) (hεδ : ε < δ) (hα : 0 < α) :
    0 < r ^ (1 + δ - ε) ∧ r ≤ r ^ (1 + δ - ε) ∧ r ^ (1 + δ - ε) ≤ r ^ (1 + δ) ∧
      (r ^ (1 + δ - ε)) ^ (-α) ≤ 1 ∧
      (r ^ (1 + δ - ε)) ^ (1 - α) = r ^ (1 + δ - ε) * (r ^ (1 + δ - ε)) ^ (-α) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hS0 : 0 < r ^ (1 + δ - ε) := Real.rpow_pos_of_pos hr0 _
  have hrS : r ≤ r ^ (1 + δ - ε) := by
    calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
      _ ≤ r ^ (1 + δ - ε) := Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
  have hST : r ^ (1 + δ - ε) ≤ r ^ (1 + δ) :=
    Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
  have hp1 : (r ^ (1 + δ - ε)) ^ (-α) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (hr1.trans hrS) (by linarith)
  have hSa : (r ^ (1 + δ - ε)) ^ (1 - α) =
      r ^ (1 + δ - ε) * (r ^ (1 + δ - ε)) ^ (-α) := by
    rw [show (1 : ℝ) - α = 1 + -α by ring, Real.rpow_add hS0, Real.rpow_one]
  exact ⟨hS0, hrS, hST, hp1, hSa⟩

/-- **Lemma 4.21**, (4.91), by the printed steps, for `α < d/s` (Proposition 4.11 extension)
(`exponents_421_ext`). -/
theorem lemma_4_21_ext (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 < Λ) (δ s α γ : ℝ)
    (hδ : 0 < δ) (hs : 0 < s) (hs2 : s < 2) (hα : 0 < α) (hαs : α < (d : ℝ) / s)
    (hγ : 0 < γ) (hγ1 : γ < α * (1 + δ) + δ) (hγ2 : γ < (d : ℝ) / s) :
    ∃ σ θ C₀ : ℝ, 0 < σ ∧ σ ≤ 1 / 2 ∧ 0 < θ ∧ θ ≤ 1 / 2 ∧ 0 < C₀ ∧
      ∀ CF : ℝ, 0 < CF → ∃ C : ℝ, 0 < C ∧
        ∀ P : Measure (CoefficientField d Λ), FlucLaw s α CF P →
        ∀ W : LocalizedFamily d Λ δ γ α σ θ C₀, ∀ (r : ℝ) (hr : 2 ≤ r),
          ∃ Y : CoefficientField d Λ → ℝ, OsBound P Y s (C * r ^ (-γ)) ∧
            ∀ᵐ a ∂P, localizationDistance491 (W a 0 r hr) r ≤ ENNReal.ofReal (Y a) := by
  have hΛ0 : 0 < Λ := by linarith
  have hd0 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  -- the exponents `ε` and `m` of (4.84) and (4.86)
  obtain ⟨hε1, hε0, hεδ, m, hm1, hdm, hγm⟩ := exponents_421_ext hd hδ hα hγ1
  set ε := localizationEpsilon δ α γ with hεdef
  have hsγ0 : 0 < γ * s := mul_pos hγ hs
  have hsγd : γ * s < d := (lt_div_iff₀ hs).1 hγ2
  -- Lemma 4.20 at `k = m` and `k = 1` (Step 3), at the exponent `γs`
  obtain ⟨σ₀m, C20m, θm, hσ₀m, hσ₀m2, hC20m, hθm, hθm2, h3m⟩ := ae_step3Event hd hΛ m
  obtain ⟨σ₀1, C201, θ1, -, -, -, -, -, h31⟩ := ae_step3Event hd hΛ 1
  obtain ⟨CIm, δm, CIIIm, CXm, hCIm, hδm, hCIIIm, hCXm, h3m'⟩ := h3m (γ * s) hsγ0 hsγd
  obtain ⟨CI1, δ1, CIII1, CX1, -, -, hCIII1, hCX1, h31'⟩ := h31 (γ * s) hsγ0 hsγd
  -- Use (3.85) and (3.86) on the same scale from Lemma 3.17.
  obtain ⟨β3, C3, ε3, D3, α3, hβ3, hC3, -, -, -, h317⟩ := lemma_3_17 d hd Λ hΛ
  obtain ⟨δ3, A3, Cα3, Cs3, -, -, -, -, hCs3, h317'⟩ := h317 (γ * s) hsγ0 hsγd
  have hμ : 0 < β3 * ((d : ℝ) - γ * s) := mul_pos hβ3 (by linarith)
  have hC₁ : 0 ≤ C3 := hC3.le
  -- the minimal scale (Definition 4.5)
  obtain ⟨δM, μM, CM, -, -, hμM, hCM, hMS⟩ := exists_isMinimalScale hd hΛ hsγ0 hsγd
  -- the constants `σ, θ, C₀` of the statement
  have hRR : 0 ≤ 4 * Λ * Real.sqrt (2 * Λ) * Real.sqrt (2 * d * (1 + C3 ^ 2)) := by positivity
  refine ⟨σ₀m, θm, max (4 * Λ * Real.sqrt (2 * Λ) * Real.sqrt (2 * d * (1 + C3 ^ 2)))
    (128 * Real.sqrt Λ * Real.sqrt (2 ^ d) * (1 + C3)), hσ₀m, hσ₀m2, hθm,
    hθm2, lt_max_of_lt_right (by positivity), fun CF hCF => ?_⟩
  set C₀ := max (4 * Λ * Real.sqrt (2 * Λ) * Real.sqrt (2 * d * (1 + C3 ^ 2)))
    (128 * Real.sqrt Λ * Real.sqrt (2 ^ d) * (1 + C3)) with hC₀def
  have hC₀ : 0 < C₀ := lt_max_of_lt_right (by positivity)
  have hσ2 : 2 * σ₀m ^ 2 ≤ 1 := by nlinarith
  have hθ1 : θm ≤ 1 := by linarith
  -- Steps 2-5
  obtain ⟨Cz, hCz, h494⟩ := estimate_4_94_ext hd hΛ hs hs2 hα hαs hCF hσ₀m hσ2 hθm
  obtain ⟨Cp, cₑ, K₁, K₀, G₁, G₂, hCp, hcₑ, hK₁, hK₀, hG₁, hG₂, hcol⟩ :=
    printed_column_on_good_event (d := d) hd hΛ.le hσ₀m hθm hθ1 hm1
  obtain ⟨Ct, hCt, htail⟩ := tail_4_102 (d := d) (γ := γ) hεδ
  obtain ⟨Kρ, hKρ0, hKρ⟩ := exists_pos_ge_421 ((Cz + 1) *
        (Real.sqrt (2 * (4 * Real.pi) ^ (-(d : ℝ) / 2) *
          volume.real (ball (0 : Vec d) 1) * G₁) * constant4101 d Λ CIII1 *
          Real.sqrt ((2 * Cp * (1 + C20m) + 1) / volume.real (ball (0 : Vec d) 1)) +
        Real.sqrt (2 * (4 * Real.pi) ^ (-(d : ℝ) / 2) * volume.real (ball (0 : Vec d) 1) * G₂ *
          Ct) * (C₀ + C₀ + 64 * Real.sqrt Λ * Real.sqrt (2 ^ d) * ((d : ℝ) * 2 ^ (d + 2)) *
            (CIII1 + 1) * Real.sqrt ((2 * Cp * (1 + C20m) + 1) / volume.real (ball (0 : Vec d) 1)) *
              (2 + 2 * C3))))
  -- the deterministic scale `r₀`
  have hvol : 0 < volume.real (ball (0 : Vec d) 1) := volume_real_ball_pos (0 : Vec d) one_pos
  have ev1 := localizationDistance491_le_eventually (Λ := Λ) hd hΛ.le hσ₀m hθm hθ1 hm1 hdm hε0
    hεδ hμ C3 C₀ CIm δm CIIIm C20m σ₀m CI1 δ1 CIII1 C201 σ₀1 θ1 hC₁ hC₀.le
    hCIm hδm hCIIIm hC20m.le le_rfl hCIII1
  have ev2 := eventually_tail_421 hε0 hεδ hm1 hγm (A := Cz)
    (R := 4 * Λ * Real.sqrt (2 * Λ) * Real.sqrt (2 * d * (1 + C3 ^ 2)) + 1) (B := Cz)
    (Ce := K₀ * CIIIm * C₀) hCz.le (by positivity) hCz (by positivity)
  have ev3 := eventually_smallness_421 (d := d) hε0 hεδ hμ hm1 0
    ((d : ℝ) * 2 ^ (d + 1) * C3) (Cp * (1 + C20m) * K₁ * (1 + CIm) ^ 2)
    (2 * cₑ) (volume.real (ball (0 : Vec d) 1) / 2) 0 0 0 0 0 0 0 0 1 1 (by positivity)
    (by linarith) one_pos one_pos
  have ev4 := eventually_scale_421 (CM := CM) hσ₀m hμM hΛ0 (show 0 < 1 + δ - ε by linarith)
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 (ev1.and (ev2.and (ev3.and ev4)))
  have hr₁ : 0 < max r₀ 1 := lt_max_of_lt_right one_pos
  -- the constants of the scale and of the printed `ρ`
  obtain ⟨CX, hCXdef⟩ : ∃ CX : ℝ, CX = (2 : ℝ) ^ (γ * s)⁻¹ * max ((2 : ℝ) ^ (γ * s)⁻¹ *
      max ((2 : ℝ) ^ (γ * s)⁻¹ * max CXm CX1) CM)
      ((2 : ℝ) ^ (γ * s)⁻¹ * max Cs3 (max r₀ 1 / Real.log 2 ^ (γ * s)⁻¹)) := ⟨_, rfl⟩
  have hCX : 0 < CX := by
    rw [hCXdef]
    exact mul_pos (by positivity) (lt_max_of_lt_right (mul_pos (by positivity)
      (lt_max_of_lt_left hCs3)))
  obtain ⟨θS, hθS⟩ : ∃ θS : ℝ, θS = 2 * ((2 : ℝ) ^ s⁻¹ * max
      ((2 * (2 : ℝ) ^ s⁻¹) ^ (Finset.univ : Finset (Fin d)).card * 1)
      (1 / Real.log 2 ^ s⁻¹)) := ⟨_, rfl⟩
  have hθS0 : 0 < θS := by
    rw [hθS]; exact mul_pos two_pos (mul_pos (by positivity) (lt_max_of_lt_left (by positivity)))
  obtain ⟨K8, hK8⟩ : ∃ K8 : ℝ, K8 = 8 * Kρ / (Real.sqrt (heatGramConstant d) / d) := ⟨_, rfl⟩
  have hK80 : 0 < K8 := by
    rw [hK8]
    have := heatGramConstant_pos d
    positivity
  refine ⟨(2 : ℝ) ^ s⁻¹ * max (2 * CX ^ γ) (K8 * θS),
    mul_pos (by positivity) (lt_max_of_lt_right (mul_pos hK80 hθS0)), ?_⟩
  intro P hFl W r hr2
  obtain ⟨hP, J, hJv, hFlJ⟩ := hFl
  have : IsProbabilityMeasure P := hP.1
  have hr0 : 0 < r := by linarith
  obtain ⟨H, Y, hY⟩ := hMS P hP
  obtain ⟨Xm, hXmOs, hXm⟩ := h3m' P hP
  obtain ⟨X1, hX1Os, hX1⟩ := h31' P hP
  obtain ⟨X3, Y3, hX3Os, hX3, -, h317a⟩ := h317' P hP H
  -- the scale `Y_{γs}`
  set Xs : CoefficientField d Λ → ℝ := fun a =>
    max (max (max (Xm a) (X1 a)) (Y a 0)) (max (X3 a) (max r₀ 1)) with hXsdef
  have hXsOs : OsBound P Xs (γ * s) CX := by
    rw [hCXdef]
    exact osBound_max (osBound_max (osBound_max hXmOs hX1Os) (hY.osBound 0))
      (osBound_max hX3Os (osBound_const_421 hr₁ hsγ0))
  have hXs0 : ∀ a, 0 ≤ Xs a := fun a =>
    hr₁.le.trans ((le_max_right _ _).trans (le_max_right _ _))
  -- the bound on the event `{Y_{γs} ≤ r}`
  obtain ⟨Zf, hZfOs, hgood⟩ : ∃ Zf : CoefficientField d Λ → ℝ,
      OsBound P Zf s (K8 * θS * r ^ (-γ)) ∧ ∀ᵐ a ∂P, Xs a ≤ r →
        localizationDistance491 (W a 0 r hr2) r ≤ ENNReal.ofReal (Zf a) := by
    by_cases hrr : max r₀ 1 ≤ r
    swap
    · refine ⟨fun _ => 0, osBound_zero hs (by positivity), ae_of_all _ fun a ha => ?_⟩
      exact absurd ((le_max_right _ _).trans ((le_max_right _ _).trans ha)) hrr
    have hr₀r : r₀ ≤ r := (le_max_left _ _).trans hrr
    have hr1 : 1 ≤ r := (le_max_right _ _).trans hrr
    obtain ⟨hev1, ⟨hc, hc'⟩, ⟨h2rS, hsmallA, hexpA, -, -⟩, ⟨hσS, hεJ, hε'J, -⟩⟩ := hr₀ r hr₀r
    obtain ⟨hS0, hrS, hST, hp1, hSa⟩ := scale_facts_421 hr1 hε0 hεδ hα
    have hT1 : 1 ≤ 2 * r ^ (1 + δ) := by linarith
    -- the maximizers of Step 2
    obtain ⟨vmax, hvmax, hvae⟩ := exists_maximizers_421 hd hΛ hP H hS0
    -- Step 2, (4.94)
    have h4 := fun j => h494 P hP H J hJv hFlJ (r ^ (1 + δ - ε)) (r ^ (1 + δ)) hσS hST j
      (vmax j) (hvae j)
    choose Z hZOs hZev using h4
    have h4' := fun j => (hZOs j).exists_osBound
    choose Z' hZZ' hZ'Os using h4'
    set c₀ : ℝ := Cz * (r ^ (1 + δ - ε)) ^ (1 - α) with hc₀
    have hc₀0 : 0 < c₀ := mul_pos hCz (Real.rpow_pos_of_pos hS0 _)
    refine ⟨fun a => K8 * r ^ (-γ) * (∑ j, max (c₀⁻¹ * Z' j a) 0 + 1), ?_, ?_⟩
    · -- the `O_s` bound of the printed `ρ`
      rw [hθS]
      exact osBound_printed_rho_421 hs hc₀0 hK80 hr0 hZ'Os
    · -- the good event
      filter_upwards [hXm, hX1, h317a, hY.prop43 0, hY.prop321 0,
        ae_j1Structure hd hΛ hP H, ae_j1Mask_heatKernel hd hΛ hP H,
        ae_all_iff.2 hZev, ae_all_iff.2 hZZ',
        ae_all_iff.2 fun i : Fin d => (H.linearize.corrector (unitVector i)).weak_gradient,
        ae_all_iff.2 fun i : Fin d => (H.linearize.corrector (unitVector i)).locally_square_integrable,
        ae_all_iff.2 fun i : Fin d => (H.linearize.corrector (unitVector i)).harmonic,
        ae_all_iff.2 fun i : Fin d => (H.corrector (unitVector i)).locally_square_integrable]
        with a hEm hE1 h317 h43 h321 hJ hMask hev hZZ hw hm hh hloc
      intro hXr
      obtain ⟨⟨⟨hXmr, hX1r⟩, hYr⟩, hX3r, -, -⟩ :
          ((Xm a ≤ r ∧ X1 a ≤ r) ∧ Y a 0 ≤ r) ∧ X3 a ≤ r ∧ r₀ ≤ r ∧ 1 ≤ r := by
        simpa only [hXsdef, max_le_iff] using hXr
      have hcoord : Nonempty (SublinearCoordinates a (β3 * ((d : ℝ) - γ * s)) C3 (X3 a)) := by
        refine ⟨⟨fun i => (H.linearize.corrector (unitVector i)).potential a,
          fun i => (H.linearize.corrector (unitVector i)).grad a, hw, hm, hh, ?_⟩⟩
        intro i R hR
        have hR0 : 0 < R := one_pos.trans_le ((hX3 a).trans hR)
        have h385 := (h317.2.2.1 R hR (unitVector i) (euclideanNorm_unitVector_421 i)).1
        have he : ENNReal.ofReal (Real.sqrt
            (ballOscillation ((H.linearize.corrector (unitVector i)).potential a) R)) ≤
            ENNReal.ofReal (C3 * R ^ (1 - β3 * ((d : ℝ) - γ * s))) :=
          (le_self_add.trans le_self_add).trans le_self_add |>.trans h385
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 he
      obtain ⟨F⟩ := hcoord
      let W' : LocalizedBasis a 0 (r ^ (1 + δ)) (r ^ (1 + δ - ε)) σ₀m θm C₀ := W a 0 r hr2
      have hA := H.homogenizedMatrixBounds hΛ0.le
      have hMaskS := hMask 0 _ hS0
      have h386 := h386_of_lemma317 (hX3r.trans hrS) hS0 hC3.le hloc
        (fun r' hr' e he => (h317.2.2.1 r' hr' e he).2)
      have hb : Real.exp (-(r ^ (1 + δ - ε) / (2 * r))) * (r ^ (1 + δ) / r) ^ d ≤
          Ct * (r ^ (-γ)) ^ 2 := by
        have h := htail r hr1
        rwa [show r ^ (-2 * γ) = (r ^ (-γ)) ^ 2 by
          rw [sq, ← Real.rpow_add hr0]; congr 1; ring] at h
      have hsmall : (d : ℝ) * 2 ^ (d + 1) * (C3 *
          (r ^ (1 + δ - ε)) ^ (-(β3 * ((d : ℝ) - γ * s)))) ≤ 1 / 2 := by
        have e : (d : ℝ) * 2 ^ (d + 1) * (C3 *
            (r ^ (1 + δ - ε)) ^ (-(β3 * ((d : ℝ) - γ * s)))) =
            (d : ℝ) * 2 ^ (d + 1) * C3 *
              (r ^ (1 + δ - ε)) ^ (-(β3 * ((d : ℝ) - γ * s))) := by ring
        rw [e]; exact hsmallA
      -- the printed columns
      have hcolj : ∀ j : Fin d, ∃ u : HarmonicA1 a,
          ‖heatTuple hr0.ne' (W'.coordinate j).toPair.2 -
              heatTuple hr0.ne' (u.ballGrad 0 (r ^ (1 + δ)))‖ ≤
            Kρ * r ^ (-γ) * (max (Z j a) 0 / c₀ + 1) := fun j =>
        hcol H a hJ hA F hμ (homogenizedMatrix P) CIm δm CIIIm C20m σ₀m (Xm a)
          (homogenizedMatrix P) CI1 δ1 CIII1 C201 σ₀1 θ1 (X1 a) r (r ^ (1 + δ - ε))
          (r ^ (1 + δ)) C₀ (Z j a) Cz (CM * (r ^ (1 + δ - ε)) ^ (-μM))
          (CM * (r ^ (1 + δ - ε)) ^ (-μM)) C3 Ct (r ^ (-γ)) ((r ^ (1 + δ - ε)) ^ (-α)) α Kρ j
          (vmax j a) (W'.coordinate j) hr0 hMaskS
          (hvmax j a hJ hMaskS) hεJ (h43 _ (hYr.trans hrS)) hε'J (h321 _ (hYr.trans hrS)) h386
          (fun c hc => hev j _ _ C3 hεJ (h43 _ (hYr.trans hrS)) hε'J (h321 _ (hYr.trans hrS))
            h386 c hc C₀ _ (W'.selected j).1 (le_max_left _ _))
          (le_max_left _ _) (W'.selected j).1 hEm hCIm hδm hCIIIm hC20m.le le_rfl
          (hXmr.trans hrS) hexpA hE1 hCIII1 hX1r hX3r h2rS hST hT1 hC₁ hsmall hCz hCt
          (Real.rpow_nonneg hr0.le _) (Real.rpow_pos_of_pos hS0 _) hp1 hSa
          (scale_sqrt_421 hr1 hα.le hε1) hb hc hc' hKρ
      choose u hu using hcolj
      have h487 : ∀ j, vectorRms volume (ball 0 (r ^ (1 + δ)))
          (fun x => unitVector j + F.gφ j x) ≤ C₀ := fun j =>
        (F.vectorRms_column_le hΛ.le hμ hC₁ (by positivity) (by linarith) hT1 j).trans
          (le_max_right _ _)
      rw [hK8]
      exact localizationDistance491_le_printed_rho hr0 hKρ0 hc₀0 W' u (fun j => Z j a)
        (fun j => Z' j a) hZZ hu fun ρ hρ0 hρi => hev1 hr0 H a hJ F (homogenizedMatrix P)
          (homogenizedMatrix P) (Xm a) (X1 a) ρ W' u hEm (hXmr.trans hrS) hE1 hX1r hX3r h487
          hρ0 hρi
  -- Step 6 with the cap
  exact exists_osBound_of_cap hr0 hγ hXsOs hXs0 hZfOs
    (fun a => localizationDistance491_le_two (W a 0 r hr2) r) hgood

/-- **Lemma 4.21**, (4.91), as printed: under (4.84) and `Fluc(s, α)`, for every localized family
`W` with the constants `σ, θ` of Lemma 4.20 at `k = m` (4.86) and the constant `C₀` of (4.87), and
every `r ≥ 2`, the left-hand side of (4.91) is at most `O_s(C r^{-γ})`. -/
theorem lemma_4_21_printed (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 < Λ) (δ s α γ : ℝ)
    (hδ : 0 < δ) (hs : 0 < s) (hs2 : s < 2) (hα : 0 < α) (hαd : α ≤ (d : ℝ) / 2)
    (hγ : 0 < γ) (hγ1 : γ < α * (1 + δ) + δ) (hγ2 : γ < (d : ℝ) / s) :
    ∃ σ θ C₀ : ℝ, 0 < σ ∧ σ ≤ 1 / 2 ∧ 0 < θ ∧ θ ≤ 1 / 2 ∧ 0 < C₀ ∧
      ∀ CF : ℝ, 0 < CF → ∃ C : ℝ, 0 < C ∧
        ∀ P : Measure (CoefficientField d Λ), FlucLaw s α CF P →
        ∀ W : LocalizedFamily d Λ δ γ α σ θ C₀, ∀ (r : ℝ) (hr : 2 ≤ r),
          ∃ Y : CoefficientField d Λ → ℝ, OsBound P Y s (C * r ^ (-γ)) ∧
            ∀ᵐ a ∂P, localizationDistance491 (W a 0 r hr) r ≤ ENNReal.ofReal (Y a) :=
  lemma_4_21_ext d hd Λ hΛ δ s α γ hδ hs hs2 hα (lt_div_of_le_half_l411 (by omega) hs hs2 hαd) hγ
      hγ1
    hγ2

end QSH
