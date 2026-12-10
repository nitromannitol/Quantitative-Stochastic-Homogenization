import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem526Assembly

/-!
# Theorem 5.26: (5.77) jointly for `J₁`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Theorem 5.26 (AKM 14520-14796).

* The left sides of (5.77) and (5.78), `j1WeightedFluctuation` and `j1PointFluctuation`, as in the
  approved statement (drafts/ch5-516-525-526-532-statements.lean:166-176).
* (5.77) jointly for finitely many `(f_k, p_k, q_k)`, `f_k ∈ L¹ ∩ L^∞`, against the vector
  white noise of covariance `quadFormCovariance μ`
  (`tendstoInDistribution_j1WeightedFluctuation_526`), for
  `η > η' = η₁(1 + δ)` (`etaPrime526`) with the library window of `proposition_5_25`: the version
  `V` of `J₁` (`exists_quadratic_heatVersion`), the bounded representatives of `f_k`
  (`exists_bounded_rep_526`), the parameters of step 9 (c) (`exists_parameters_526`) and
  `tendstoInDistribution_version_whiteNoise_526`, then `J₁ = V` almost surely
  (`tendstoInDistribution_congr_ae_526`).
* Step 12 ((5.78) from (5.77)) and the joint vector (step 13) are not here: erratum question
  E-5.26-S12 on the use of Theorem 4.6 (iii) in step 12.
-/

open MeasureTheory ProbabilityTheory Filter Topology Function

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- The left side of (5.77):
`r^{d/2} ∫ f(x) (J₁(Φ_{rx,r^η}, p, q) - E[J₁(Φ_{rx,r^η}, p, q)]) dx`. -/
def j1WeightedFluctuation (P : Measure (CoefficientField d Λ)) (η r : ℝ) (f : Vec d → ℝ)
    (p q : Vec d) (a : CoefficientField d Λ) : ℝ :=
  r ^ ((d : ℝ) / 2) *
    ∫ x, f x * (J1Heat a (r • x) (r ^ η) p q - ∫ a', J1Heat a' (r • x) (r ^ η) p q ∂P)

/-- The left side of (5.78): `r^{d/2} (J₁(Φ_{rz,r}, p, q) - E[J₁(Φ_{rz,r}, p, q)])`. -/
def j1PointFluctuation (P : Measure (CoefficientField d Λ)) (r : ℝ) (z p q : Vec d)
    (a : CoefficientField d Λ) : ℝ :=
  r ^ ((d : ℝ) / 2) * (J1Heat a (r • z) r p q - ∫ a', J1Heat a' (r • z) r p q ∂P)

/-- The exponent `η' = η₁(1 + δ)` of (5.84) with the library window `η₁ = (144d+8)/(162d+18)`,
`δ = 1/8` of `proposition_5_25`. -/
def etaPrime526 (d : ℕ) : ℝ := (144 * d + 8) / (162 * d + 18) * (1 + 1 / 8)

/-- A class in `L¹ ∩ L^∞` has a bounded measurable integrable representative. -/
theorem exists_bounded_rep_526 (f : Lp ℝ 2 (volume : Measure (Vec d)))
    (hf1 : Integrable (f : Vec d → ℝ)) (hfi : MemLp (f : Vec d → ℝ) ⊤ volume) :
    ∃ g : Vec d → ℝ, Measurable g ∧ (∃ B : ℝ, ∀ x, |g x| ≤ B) ∧ Integrable g ∧
      (f : Vec d → ℝ) =ᵐ[volume] g := by
  set B : ℝ := (eLpNormEssSup (f : Vec d → ℝ) volume).toReal with hBdef
  have hE : eLpNormEssSup (f : Vec d → ℝ) volume ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hfi.aestronglyMeasurable]
    exact hfi.eLpNorm_ne_top
  have hae : ∀ᵐ x ∂volume, |(f : Vec d → ℝ) x| ≤ B := by
    filter_upwards [ae_le_eLpNormEssSup (μ := volume) (f := (f : Vec d → ℝ))] with x hx
    rw [← Real.norm_eq_abs, ← toReal_enorm]
    exact ENNReal.toReal_mono hE hx
  have hfm : Measurable (f : Vec d → ℝ) := (Lp.stronglyMeasurable f).measurable
  refine ⟨fun x => max (-B) (min B (f x)), (measurable_const.max (measurable_const.min hfm)),
    ⟨max B (-B), fun x => ?_⟩, ?_, ?_⟩
  · rw [abs_le]
    constructor
    · have := le_max_left (-B) (min B ((f : Vec d → ℝ) x))
      have := neg_le_abs B
      have := le_max_left B (-B)
      have := le_max_right B (-B)
      linarith
    · have := min_le_left B ((f : Vec d → ℝ) x)
      have := le_max_left B (-B)
      have := le_max_right B (-B)
      exact max_le (by linarith) (by linarith)
  · refine hf1.congr ?_
    filter_upwards [hae] with x hx
    rw [abs_le] at hx
    rw [min_eq_right hx.2, max_eq_right hx.1]
  · filter_upwards [hae] with x hx
    rw [abs_le] at hx
    rw [min_eq_right hx.2, max_eq_right hx.1]

/-- Convergence in law is unchanged by changing each variable on a null set. -/
theorem tendstoInDistribution_congr_ae_526 {E Ω Ω' : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X Y : ℝ → Ω → E} {Z : Ω' → E}
    (h : TendstoInDistribution X atTop Z (fun _ => P) μ') (he : ∀ r, X r =ᵐ[P] Y r) :
    TendstoInDistribution Y atTop Z (fun _ => P) μ' := by
  refine ⟨fun r => (h.forall_aemeasurable r).congr (he r), h.aemeasurable_limit,
    h.tendsto.congr fun r => ?_⟩
  exact Subtype.ext (Measure.map_congr (he r))

/-- **(5.77) jointly** (Theorem 5.26, steps 1-11): with the library window of
`proposition_5_25` (`s = 3/2`, `δ = 1/8`, `γ = (9d+1)/16`, `η₁ = (144d+8)/(162d+18)`), for
`η ∈ (η₁(1 + δ), 1)`, `μ` as in Proposition 5.25 and `W` the vector white noise of covariance
`quadFormCovariance μ`, for `f_k ∈ L¹ ∩ L^∞`:
`(r^{d/2} ∫ f_k(x) (J₁(Φ_{rx,r^η}, p_k, q_k) - E[·]) dx)_k → (∫ f_k W(·, p_k, q_k))_k` in law.
The parameters are `t₁ = r^{η₁}`, `L = r^κ` with `κ = (η₁(1 + δ) + η)/2`, `b = η₁/κ`,
`β = (b(1 + δ) + 1)/2` (`exists_parameters_526`), the version `V` of `J₁` from
`exists_quadratic_heatVersion` and the bounded representatives of `f_k`. -/
theorem tendstoInDistribution_j1WeightedFluctuation_526 (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) {η₁ : ℝ} (hη₁ : η₁ < 1)
    (μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ))
    (hμG : IsGaussianQuadraticForm μ) (hμ : haveI := hP.1; IsJ1QuadraticLimit P η₁ μ)
    {Ω : Type*} [MeasurableSpace Ω] (Pw : Measure Ω) [IsProbabilityMeasure Pw]
    (Wn : Lp (EuclideanSpace ℝ (Fin ((d + d) * (d + d)))) 2 (volume : Measure (Vec d)) → Ω → ℝ)
    (hWn : WhiteNoise.IsVectorWhiteNoise d ((d + d) * (d + d)) Pw (quadFormCovariance μ) Wn)
    {η : ℝ} (hη' : etaPrime526 d < η) (hη1 : η < 1)
    {κ : Type*} [Fintype κ] (f : κ → Lp ℝ 2 (volume : Measure (Vec d)))
    (hf : ∀ k, Integrable (f k : Vec d → ℝ) ∧ MemLp (f k : Vec d → ℝ) ⊤ volume)
    (pf qf : κ → Vec d) :
    haveI := hP.1
    TendstoInDistribution (fun r a k => j1WeightedFluctuation P η r (f k) (pf k) (qf k) a)
      atTop (fun o k => Wn (quadNoiseTest (f k) (pf k) (qf k)) o) (fun _ => P) Pw := by
  have := hP.1
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  -- the window of `proposition_5_25`
  set η₀ : ℝ := (144 * d + 8) / (162 * d + 18) with hη₀def
  have hA : (0 : ℝ) < 162 * d + 18 := by linarith
  have hηγ0 : η₀ * ((9 * d + 1) / 16) = (18 * (d : ℝ) + 1) / 36 := by
    rw [hη₀def]
    field_simp
    ring
  have h98 : (1 + 1 / 8 : ℝ)⁻¹ = 8 / 9 := by norm_num
  have hw : BlockWindow d (3 / 2) (1 / 8) ((9 * d + 1) / 16) η₀ := by
    refine ⟨by norm_num, by norm_num, by norm_num, by linarith, lt_min ?_ (by linarith), ?_, ?_,
      ?_⟩
    · rw [lt_div_iff₀ (by norm_num)]
      linarith
    · rw [hη₀def, lt_div_iff₀ hA]
      linarith
    · rw [gt_iff_lt, hηγ0]
      linarith
    · rw [h98, hη₀def, div_lt_iff₀ hA]
      linarith
  obtain ⟨α, σ, θ, C₀, C', hc, hloc⟩ := localizedEnergy_holds d hd Λ (3 / 2) (1 / 8)
    ((9 * d + 1) / 16) hΛ hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1
  obtain ⟨W, hW⟩ := hloc P hP
  obtain ⟨V, hVm, hV, hVb, hVq⟩ :=
    exists_quadratic_heatVersion hd hΛ hP (homogenizationDataExists d hd Λ hΛ P hP).some
  -- the bounded representatives
  choose g hgm hgB hgi hfg using fun k => exists_bounded_rep_526 (f k) (hf k).1 (hf k).2
  choose B hB using hgB
  have hB0 : ∀ k, 0 ≤ B k := fun k => (abs_nonneg _).trans (hB k 0)
  have hgB' : ∀ k x, |g k x| ≤ ∑ k', B k' := fun k x =>
    (hB k x).trans (Finset.single_le_sum (fun k' _ => hB0 k') (Finset.mem_univ k))
  -- the exponents
  have hη₀pos : 0 < η₀ := by linarith [hw.2.2.2.2.2.1]
  have hγ : 0 < (9 * (d : ℝ) + 1) / 16 := by positivity
  have hη'def : etaPrime526 d = η₀ * (1 + 1 / 8) := rfl
  set κ' : ℝ := (η₀ * (1 + 1 / 8) + η) / 2 with hκdef
  have hκη : κ' < η := by rw [hκdef]; linarith
  have hκlow : η₀ * (1 + 1 / 8) < κ' := by rw [hκdef]; linarith
  have hκ0 : 0 < κ' := by nlinarith
  have hκ1 : κ' < 1 := hκη.trans hη1
  set bb : ℝ := η₀ / κ' with hbbdef
  have hκbb : κ' * bb = η₀ := by rw [hbbdef]; field_simp
  have hbb9 : bb * (1 + 1 / 8) < 1 := by
    rw [hbbdef, div_mul_eq_mul_div, div_lt_one hκ0]
    exact hκlow
  set β : ℝ := (bb * (1 + 1 / 8) + 1) / 2 with hβdef
  have hb : η₀ ≤ bb := by
    rw [hbbdef, le_div_iff₀ hκ0]
    nlinarith
  have hb1 : bb < 1 := by nlinarith
  have hbβ : bb * (1 + 1 / 8) ≤ β := by rw [hβdef]; linarith
  have hβ1 : β < 1 := by rw [hβdef]; linarith
  have heβ : η₀ * (1 + 1 / 8) < κ' * β := by
    have : κ' * β = (η₀ * (1 + 1 / 8) + κ') / 2 := by
      rw [hβdef, ← hκbb]
      ring
    rw [this]
    linarith
  have hηγ : (d : ℝ) / 2 < η * ((9 * d + 1) / 16) := by
    have h1 := hw.2.2.2.2.2.2.1
    have : η₀ < η := by nlinarith
    nlinarith
  obtain ⟨t₁, ρ, L, hρ, hpar, ht₁, hparC, hLt, hparF, hparM, hL, hτ⟩ :=
    exists_parameters_526 hd (e := η₀) (κ := κ') (η := η) (β := β) (bb := bb) (δ := 1 / 8)
      (γ := (9 * d + 1) / 16) (η₀ := η₀) hη₀pos (by norm_num) hκ0 hκη hη1 hw.2.2.2.2.2.2.1
      hβ1 heβ hκbb.ge (by nlinarith) hη₀pos.le
  have h := tendstoInDistribution_version_whiteNoise_526 hd hΛ hw hb hb1 hbβ hβ1 hc hP W hW hVm hV
    hVb hVq hη₁ μ hμG hμ Pw Wn hWn (by linarith) hηγ f g hgm hgB' hgi hfg pf qf hρ hpar ht₁
    hparC hLt hparF hparM hL hτ
  -- the version and `J₁`
  refine tendstoInDistribution_congr_ae_526 h fun r => ?_
  filter_upwards [hV] with a ha
  funext k
  have hE : ∀ x : Vec d, ∫ a', V a' (r • x, r ^ η, pf k, qf k) ∂P =
      ∫ a', J1Heat a' (r • x) (r ^ η) (pf k) (qf k) ∂P := fun x =>
    integral_congr_ae (hV.mono fun a' h' => h' _)
  unfold weightedFluct526 centered526 j1WeightedFluctuation
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hfg k] with x hx
  rw [hx, hE x, ha (r • x, r ^ η, pf k, qf k)]

end QSH
