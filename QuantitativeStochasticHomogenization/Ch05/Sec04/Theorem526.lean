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
* Step 12 ((5.78) from (5.77)), `tendstoInMeasure_j1PointFluctuation_sub_526`, by the approved
  erratum E-5.26-S12 (ROUTE DEVIATION, see its docstring): (5.87) at the outer scale
  `√(r² + r^{2η})`, (5.87) for `J₁(Φ_{rz,r})` and `J₁(Φ_{rz,√(r²+r^{2η})})` at the inner scale
  `r^{η'}`, Theorem 4.6 (iii) at `r^{η'}` and the heat-kernel bound
  `‖Φ(t₁) - Φ(t₀)‖_{L¹} ≤ C (t₁ - t₀)/t₀` (`integral_abs_euclideanHeatKernel_sub_le_526`).
* `theorem_5_26`: (5.77) and (5.78) jointly, with `η' = etaPrime526 d`, by Slutsky's lemma
  (Remark 5.4) from (5.77) for the weights `(f_k)_k` and `(Φ(1, · - z_l))_l` and step 12.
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


/-- `Φ(t, x) ≤ (t₁/t₀)^{d/2} Φ(t₁, x)` for `0 < t₀ ≤ t ≤ t₁`. -/
theorem euclideanHeatKernel_le_of_mem_Icc_526 {t₀ t₁ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t)
    (ht₁ : t ≤ t₁) (x : Vec d) :
    euclideanHeatKernel t x ≤ (t₁ / t₀) ^ ((d : ℝ) / 2) * euclideanHeatKernel t₁ x := by
  have htpos : 0 < t := ht₀.trans_le ht
  have ht1pos : 0 < t₁ := htpos.trans_le ht₁
  unfold euclideanHeatKernel
  have hE : Real.exp (-(euclideanSq x) / (4 * t)) ≤ Real.exp (-(euclideanSq x) / (4 * t₁)) := by
    apply Real.exp_le_exp.2
    have hx := euclideanSq_nonneg x
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hx (by positivity) (by linarith)
  have hA : 0 < (4 * Real.pi * t) ^ ((d : ℝ) / 2) := by positivity
  have hC : 0 < (4 * Real.pi * t₁) ^ ((d : ℝ) / 2) := by positivity
  have key : (4 * Real.pi * t₁) ^ ((d : ℝ) / 2) ≤
      (t₁ / t₀) ^ ((d : ℝ) / 2) * (4 * Real.pi * t) ^ ((d : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ ht₀]
    have := Real.pi_pos
    nlinarith [mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 4 * Real.pi * t₁)]
  have hP : (4 * Real.pi * t) ^ (-(d : ℝ) / 2) ≤
      (t₁ / t₀) ^ ((d : ℝ) / 2) * (4 * Real.pi * t₁) ^ (-(d : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      ← div_eq_mul_inv, le_div_iff₀ hC, inv_mul_le_iff₀ hA]
    linarith
  calc (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-(euclideanSq x) / (4 * t))
      ≤ ((t₁ / t₀) ^ ((d : ℝ) / 2) * (4 * Real.pi * t₁) ^ (-(d : ℝ) / 2)) *
          Real.exp (-(euclideanSq x) / (4 * t₁)) :=
        mul_le_mul hP hE (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- `u ≤ e^{u/2}` for `u ≥ 0`. -/
theorem le_exp_half_526 {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.exp (u / 2) := by
  have h := Real.add_one_le_exp (u / 4)
  have e : Real.exp (u / 2) = Real.exp (u / 4) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [e]
  nlinarith [sq_nonneg (1 - u / 4)]

/-- The time derivative of the heat kernel:
`|∂ₜΦ(t, x)| ≤ t⁻¹ (2^{d/2} Φ(2t, x) + (d/2) Φ(t, x))`. -/
theorem abs_heatKernel_timeDeriv_le_526 {t : ℝ} (ht : 0 < t) (x : Vec d) :
    |euclideanHeatKernel t x * (euclideanSq x / (4 * t ^ 2) - (d : ℝ) / (2 * t))| ≤
      t⁻¹ * ((2 : ℝ) ^ ((d : ℝ) / 2) * euclideanHeatKernel (2 * t) x +
        (d : ℝ) / 2 * euclideanHeatKernel t x) := by
  have hΦ : 0 ≤ euclideanHeatKernel t x := euclideanHeatKernel_nonneg ht.le x
  have hx := euclideanSq_nonneg x
  set u : ℝ := euclideanSq x / (4 * t) with hu
  have hu0 : 0 ≤ u := by positivity
  -- `Φ(t, x) u ≤ 2^{d/2} Φ(2t, x)`
  have h2 : euclideanHeatKernel t x * u ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * euclideanHeatKernel (2 * t) x := by
    unfold euclideanHeatKernel
    have e1 : (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) =
        (2 : ℝ) ^ (-(d : ℝ) / 2) * (4 * Real.pi * t) ^ (-(d : ℝ) / 2) := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      ring_nf
    have e2 : (2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by norm_num), show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring,
        Real.rpow_zero]
    have e3 : -(euclideanSq x) / (4 * (2 * t)) = -u / 2 := by
      rw [hu]; field_simp
    have e4 : -(euclideanSq x) / (4 * t) = -u := by rw [hu, neg_div]
    rw [e1, e3, e4]
    have hexp : Real.exp (-u) * u ≤ Real.exp (-u / 2) := by
      have h := le_exp_half_526 hu0
      have e5 : Real.exp (-u / 2) = Real.exp (-u) * Real.exp (u / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e5]
      exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    calc (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-u) * u
        = (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * (Real.exp (-u) * u) := by ring
      _ ≤ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-u / 2) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (2 : ℝ) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ (-(d : ℝ) / 2) *
            (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-u / 2)) := by
          rw [← mul_assoc, ← mul_assoc, e2, one_mul]
  have e : euclideanHeatKernel t x * (euclideanSq x / (4 * t ^ 2) - (d : ℝ) / (2 * t)) =
      t⁻¹ * (euclideanHeatKernel t x * u - (d : ℝ) / 2 * euclideanHeatKernel t x) := by
    rw [hu]; field_simp
  rw [e, abs_mul, abs_of_pos (inv_pos.2 ht)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 ht).le
  have hd : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have h3 : 0 ≤ euclideanHeatKernel t x * u := mul_nonneg hΦ hu0
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hd hΦ]

/-- The constant of the heat kernel `L¹` bound `‖Φ(t₁) - Φ(t₀)‖₁ ≤ C (t₁ - t₀)/t₀`. -/
def heatL1Const526 (d : ℕ) : ℝ :=
  (2 : ℝ) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ ((d : ℝ) / 2) + (d : ℝ) / 2)

/-- **The heat kernel `L¹` difference bound**: for `0 < t₀ ≤ t₁ ≤ 2 t₀`,
`∫ |Φ(t₁, x) - Φ(t₀, x)| dx ≤ C (t₁ - t₀) / t₀`. -/
theorem integral_abs_euclideanHeatKernel_sub_le_526 {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (h01 : t₀ ≤ t₁)
    (h2 : t₁ ≤ 2 * t₀) :
    ∫ x : Vec d, |euclideanHeatKernel t₁ x - euclideanHeatKernel t₀ x| ≤
      heatL1Const526 d * ((t₁ - t₀) / t₀) := by
  have ht₁ : 0 < t₁ := ht₀.trans_le h01
  set K : ℝ := (t₁ / t₀) ^ ((d : ℝ) / 2) with hK
  set B : Vec d → ℝ := fun x => t₀⁻¹ * K * ((2 : ℝ) ^ ((d : ℝ) / 2) *
    euclideanHeatKernel (2 * t₁) x + (d : ℝ) / 2 * euclideanHeatKernel t₁ x) with hB
  have hpt : ∀ x : Vec d, |euclideanHeatKernel t₁ x - euclideanHeatKernel t₀ x| ≤
      B x * (t₁ - t₀) := by
    intro x
    have hderiv : ∀ t ∈ Set.Icc t₀ t₁, HasDerivWithinAt (fun s => euclideanHeatKernel s x)
        (euclideanHeatKernel t x * (euclideanSq x / (4 * t ^ 2) - (d : ℝ) / (2 * t)))
        (Set.Icc t₀ t₁) t := fun t ht =>
      (hasDerivAt_euclideanHeatKernel_time_of_sq x (ht₀.trans_le ht.1)).hasDerivWithinAt
    have hbound : ∀ t ∈ Set.Icc t₀ t₁,
        ‖euclideanHeatKernel t x * (euclideanSq x / (4 * t ^ 2) - (d : ℝ) / (2 * t))‖ ≤ B x := by
      intro t ht
      have htp : 0 < t := ht₀.trans_le ht.1
      rw [Real.norm_eq_abs]
      refine (abs_heatKernel_timeDeriv_le_526 htp x).trans ?_
      have hK1 := euclideanHeatKernel_le_of_mem_Icc_526 ht₀ ht.1 ht.2 x
      have hK2 := euclideanHeatKernel_le_of_mem_Icc_526 (by linarith : 0 < 2 * t₀)
        (by linarith [ht.1] : 2 * t₀ ≤ 2 * t) (by linarith [ht.2] : 2 * t ≤ 2 * t₁) x
      rw [show 2 * t₁ / (2 * t₀) = t₁ / t₀ by field_simp] at hK2
      have hn1 := euclideanHeatKernel_nonneg htp.le x
      have hn2 := euclideanHeatKernel_nonneg (by linarith : (0 : ℝ) ≤ 2 * t) x
      have hinv : t⁻¹ ≤ t₀⁻¹ := inv_anti₀ ht₀ ht.1
      have hin : 0 ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * euclideanHeatKernel (2 * t) x +
          (d : ℝ) / 2 * euclideanHeatKernel t x := by positivity
      calc t⁻¹ * ((2 : ℝ) ^ ((d : ℝ) / 2) * euclideanHeatKernel (2 * t) x +
            (d : ℝ) / 2 * euclideanHeatKernel t x)
          ≤ t₀⁻¹ * ((2 : ℝ) ^ ((d : ℝ) / 2) * euclideanHeatKernel (2 * t) x +
            (d : ℝ) / 2 * euclideanHeatKernel t x) :=
            mul_le_mul_of_nonneg_right hinv hin
        _ ≤ t₀⁻¹ * ((2 : ℝ) ^ ((d : ℝ) / 2) * (K * euclideanHeatKernel (2 * t₁) x) +
            (d : ℝ) / 2 * (K * euclideanHeatKernel t₁ x)) := by
            apply mul_le_mul_of_nonneg_left _ (inv_pos.2 ht₀).le
            have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := by positivity
            have hdp : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
            exact add_le_add (mul_le_mul_of_nonneg_left hK2 h2p)
              (mul_le_mul_of_nonneg_left hK1 hdp)
        _ = B x := by rw [hB]; ring
    have h := (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (Set.left_mem_Icc.2 h01) (Set.right_mem_Icc.2 h01)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h01)] at h
    exact h
  have hBi : Integrable B := by
    rw [hB]
    exact (((integrable_euclideanHeatKernel (by linarith : (0 : ℝ) < 2 * t₁)).const_mul _).add
      ((integrable_euclideanHeatKernel ht₁).const_mul _)).const_mul _
  have hBint : ∫ x, B x = t₀⁻¹ * K * ((2 : ℝ) ^ ((d : ℝ) / 2) + (d : ℝ) / 2) := by
    rw [hB, integral_const_mul, integral_add
      ((integrable_euclideanHeatKernel (by linarith : (0 : ℝ) < 2 * t₁)).const_mul _)
      ((integrable_euclideanHeatKernel ht₁).const_mul _), integral_const_mul, integral_const_mul,
      integral_euclideanHeatKernel (by linarith), integral_euclideanHeatKernel ht₁]
    ring
  have hK2 : K ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := by
    rw [hK]
    exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ ht₀).2 (by linarith)) (by positivity)
  calc ∫ x : Vec d, |euclideanHeatKernel t₁ x - euclideanHeatKernel t₀ x|
      ≤ ∫ x, B x * (t₁ - t₀) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
          (hBi.mul_const _) (Eventually.of_forall hpt)
    _ = (t₁ - t₀) * (t₀⁻¹ * K * ((2 : ℝ) ^ ((d : ℝ) / 2) + (d : ℝ) / 2)) := by
        rw [integral_mul_const, hBint]; ring
    _ ≤ (t₁ - t₀) * (t₀⁻¹ * (2 : ℝ) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ ((d : ℝ) / 2) + (d : ℝ) / 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hK2 (inv_pos.2 ht₀).le
    _ = heatL1Const526 d * ((t₁ - t₀) / t₀) := by
        rw [heatL1Const526]; field_simp

section Step12

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A bounded measurable random variable is integrable. -/
theorem integrable_of_abs_le_526 {X : Ω → ℝ} (hX : Measurable X) {C : ℝ} (h : ∀ ω, |X ω| ≤ C) :
    Integrable X P :=
  (integrable_const C).mono' hX.aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact h ω)

/-- `ω ↦ ∫ k(y) g(ω, y) dy` is measurable for `k` measurable and `g` jointly measurable. -/
theorem measurable_integral_mul_526 {k : Vec d → ℝ} (hk : Measurable k) {g : Ω → Vec d → ℝ}
    (hg : Measurable fun w : Ω × Vec d => g w.1 w.2) :
    Measurable fun ω => ∫ y, k y * g ω y :=
  (((hk.comp measurable_snd).mul hg).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Vec d)))).measurable

/-- `y ↦ E[g(·, y)]` is measurable for `g` jointly measurable. -/
theorem measurable_integral_left_526 {g : Ω → Vec d → ℝ}
    (hg : Measurable fun w : Ω × Vec d => g w.1 w.2) :
    Measurable fun y => ∫ ω, g ω y ∂P :=
  (hg.stronglyMeasurable.integral_prod_left' (μ := P)).measurable

/-- `|∫ k g| ≤ (∫ |k|) C` for `|g| ≤ C`. -/
theorem abs_integral_mul_le_526 {k g : Vec d → ℝ} (hk : Integrable k) {C : ℝ}
    (hg : ∀ y, |g y| ≤ C) : |∫ y, k y * g y| ≤ (∫ y, |k y|) * C := by
  refine (abs_integral_le_integral_abs).trans ?_
  rw [← integral_mul_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun y => abs_nonneg _) (hk.abs.mul_const C)
    (ae_of_all _ fun y => ?_)
  show |k y * g y| ≤ |k y| * C
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hg y) (abs_nonneg _)

/-- `y ↦ k(y) g(ω, y)` is integrable for `k` integrable and `g` bounded jointly measurable. -/
theorem integrable_mul_of_abs_le_526 {k : Vec d → ℝ} (hk : Integrable k) {g : Ω → Vec d → ℝ}
    (hg : Measurable fun w : Ω × Vec d => g w.1 w.2) {C : ℝ} (hb : ∀ ω y, |g ω y| ≤ C) (ω : Ω) :
    Integrable fun y => k y * g ω y :=
  hk.mul_bdd (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hb ω y)

/-- **Fubini for a heat average**: `E ∫ k(y) g(·, y) dy = ∫ k(y) E g(·, y) dy`. -/
theorem integral_integral_mul_swap_526 {k : Vec d → ℝ} (hk : Integrable k) {g : Ω → Vec d → ℝ}
    (hg : Measurable fun w : Ω × Vec d => g w.1 w.2) {C : ℝ} (hb : ∀ ω y, |g ω y| ≤ C) :
    ∫ ω, (∫ y, k y * g ω y) ∂P = ∫ y, k y * ∫ ω, g ω y ∂P := by
  have hi : Integrable (uncurry fun (ω : Ω) (y : Vec d) => k y * g ω y)
      (P.prod (volume : Measure (Vec d))) := by
    refine (((integrable_const (1 : ℝ)).mul_prod hk.norm).mul_const C).mono'
      ((hk.aestronglyMeasurable.comp_snd).mul hg.aestronglyMeasurable) (ae_of_all _ fun w => ?_)
    change ‖k w.2 * g w.1 w.2‖ ≤ 1 * ‖k w.2‖ * C
    rw [norm_mul, one_mul, Real.norm_eq_abs (g _ _)]
    exact mul_le_mul_of_nonneg_left (hb _ _) (norm_nonneg _)
  rw [integral_integral_swap hi]
  exact integral_congr_ae (ae_of_all _ fun y => integral_const_mul _ _)

/-- **The estimate of step 12 (erratum E-5.26-S12)** for a bounded jointly measurable family
`v(t, ω, y)` (a version of `J₁(Φ_{y,t})`) and integrable kernels `k₁, k₂, k₃`: if
`X₁ = v(R, c) - ∫ k₁ v(a, ·)`, `X₂ = v(r, c) - ∫ k₂ v(b, ·)`, `X₃ = v(R, c) - ∫ k₃ v(b, ·)`
have `E|Xᵢ| ≤ eᵢ` and the centred `v(b, y)` have `E|v(b, y) - E v(b, y)| ≤ e₄`, then
`E|(v(r, c) - E v(r, c)) - ∫ k₁ (v(a, ·) - E v(a, ·))| ≤ 2 (e₁ + e₂ + e₃ + ‖k₂ - k₃‖₁ e₄)`. -/
theorem integral_abs_step12_le_526 {v : ℝ → Ω → Vec d → ℝ} {M : ℝ}
    (hvm : ∀ t, Measurable fun w : Ω × Vec d => v t w.1 w.2)
    (hvb : ∀ t, 0 < t → ∀ ω y, |v t ω y| ≤ M) (c : Vec d) {r a b R e₁ e₂ e₃ e₄ : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) (hR : 0 < R) {k₁ k₂ k₃ : Vec d → ℝ}
    (hk₁m : Measurable k₁) (hk₂m : Measurable k₂) (hk₃m : Measurable k₃)
    (hk₁ : Integrable k₁) (hk₂ : Integrable k₂) (hk₃ : Integrable k₃)
    (h₁ : ∫ ω, |v R ω c - ∫ y, k₁ y * v a ω y| ∂P ≤ e₁)
    (h₂ : ∫ ω, |v r ω c - ∫ y, k₂ y * v b ω y| ∂P ≤ e₂)
    (h₃ : ∫ ω, |v R ω c - ∫ y, k₃ y * v b ω y| ∂P ≤ e₃)
    (h₄ : ∀ y, ∫ ω, |v b ω y - ∫ ω', v b ω' y ∂P| ∂P ≤ e₄) :
    Integrable (fun ω => (v r ω c - ∫ ω', v r ω' c ∂P) -
        ∫ y, k₁ y * (v a ω y - ∫ ω', v a ω' y ∂P)) P ∧
    ∫ ω, |(v r ω c - ∫ ω', v r ω' c ∂P) -
        ∫ y, k₁ y * (v a ω y - ∫ ω', v a ω' y ∂P)| ∂P ≤
      2 * (e₁ + e₂ + e₃ + (∫ y, |k₂ y - k₃ y|) * e₄) := by
  have hem : ∀ t, Measurable fun y => ∫ ω', v t ω' y ∂P := fun t =>
    measurable_integral_left_526 (hvm t)
  have heb : ∀ t, 0 < t → ∀ y, |∫ ω', v t ω' y ∂P| ≤ M := fun t ht y => by
    have h := norm_integral_le_of_norm_le_const (μ := P) (f := fun ω => v t ω y)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hvb t ht ω y)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
    exact h
  have hpt : ∀ t, Measurable fun ω => v t ω c := fun t =>
    (hvm t).comp (measurable_id.prodMk measurable_const)
  have hint : ∀ t, 0 < t → ∀ {k : Vec d → ℝ}, Integrable k → ∀ ω,
      Integrable fun y => k y * v t ω y :=
    fun t ht _ hk ω => integrable_mul_of_abs_le_526 hk (hvm t) (hvb t ht) ω
  have hinte : ∀ t, 0 < t → ∀ {k : Vec d → ℝ}, Integrable k →
      Integrable fun y => k y * ∫ ω', v t ω' y ∂P :=
    fun t ht _ hk => hk.mul_bdd (hem t).aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact heb t ht y)
  -- the random variables `Xᵢ` and `Z`
  have hXi : ∀ t s, 0 < t → 0 < s → ∀ {k : Vec d → ℝ}, Measurable k → Integrable k →
      Integrable (fun ω => |v t ω c - ∫ y, k y * v s ω y|) P := by
    intro t s ht hs k hkm hk
    refine integrable_of_abs_le_526 ((hpt t).sub (measurable_integral_mul_526 hkm (hvm s))).abs
      (C := M + (∫ y, |k y|) * M) fun ω => ?_
    rw [abs_abs]
    refine (abs_sub _ _).trans (add_le_add (hvb t ht ω c) ?_)
    exact abs_integral_mul_le_526 hk fun y => hvb s hs ω y
  have hgm : Measurable fun w : Ω × Vec d => v b w.1 w.2 - ∫ ω', v b ω' w.2 ∂P :=
    (hvm b).sub ((hem b).comp measurable_snd)
  have hgb : ∀ ω y, |v b ω y - ∫ ω', v b ω' y ∂P| ≤ 2 * M := fun ω y => by
    have h1 := hvb b hb ω y
    have h2 := heb b hb y
    exact (abs_sub _ _).trans (by linarith)
  have hk : Integrable fun y => k₂ y - k₃ y := hk₂.sub hk₃
  have hkm : Measurable fun y => k₂ y - k₃ y := hk₂m.sub hk₃m
  set Z : Ω → ℝ := fun ω => ∫ y, (k₂ y - k₃ y) * (v b ω y - ∫ ω', v b ω' y ∂P) with hZ
  have hZm : Measurable Z := measurable_integral_mul_526 hkm hgm
  have hZb : ∀ ω, |Z ω| ≤ (∫ y, |k₂ y - k₃ y|) * (2 * M) := fun ω =>
    abs_integral_mul_le_526 hk fun y => hgb ω y
  have hZi : Integrable Z P := integrable_of_abs_le_526 hZm hZb
  have hEZ : ∫ ω, |Z ω| ∂P ≤ (∫ y, |k₂ y - k₃ y|) * e₄ := by
    have hgabs : Measurable fun w : Ω × Vec d => |v b w.1 w.2 - ∫ ω', v b ω' w.2 ∂P| := hgm.abs
    calc ∫ ω, |Z ω| ∂P
        ≤ ∫ ω, (∫ y, |k₂ y - k₃ y| * |v b ω y - ∫ ω', v b ω' y ∂P|) ∂P := by
          refine integral_mono hZi.abs ?_ fun ω => ?_
          · exact integrable_of_abs_le_526 (measurable_integral_mul_526 hkm.abs hgabs)
              (C := (∫ y, |(|k₂ y - k₃ y|)|) * (2 * M))
              fun ω => abs_integral_mul_le_526 hk.abs fun y => by rw [abs_abs]; exact hgb ω y
          · refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
            exact integral_congr_ae (ae_of_all _ fun y => abs_mul _ _)
      _ = ∫ y, |k₂ y - k₃ y| * ∫ ω, |v b ω y - ∫ ω', v b ω' y ∂P| ∂P :=
          integral_integral_mul_swap_526 hk.abs hgabs (C := 2 * M)
            fun ω y => by rw [abs_abs]; exact hgb ω y
      _ ≤ ∫ y, |k₂ y - k₃ y| * e₄ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg (abs_nonneg _)
            (integral_nonneg fun ω => abs_nonneg _)) (hk.abs.mul_const _)
            (ae_of_all _ fun y => mul_le_mul_of_nonneg_left (h₄ y) (abs_nonneg _))
      _ = (∫ y, |k₂ y - k₃ y|) * e₄ := integral_mul_const _ _
  -- the decomposition
  set cst : ℝ := ∫ y, (k₂ y - k₃ y) * ∫ ω', v b ω' y ∂P with hcst
  set Y : Ω → ℝ := fun ω => (v r ω c - ∫ y, k₂ y * v b ω y) -
    (v R ω c - ∫ y, k₃ y * v b ω y) + (v R ω c - ∫ y, k₁ y * v a ω y) + Z ω with hY
  have hdec : ∀ ω, v r ω c - ∫ y, k₁ y * v a ω y = Y ω + cst := by
    intro ω
    have hz : Z ω = (∫ y, k₂ y * v b ω y) - (∫ y, k₃ y * v b ω y) - cst := by
      have i1 : Integrable (fun y => (k₂ y - k₃ y) * v b ω y) := hint b hb hk ω
      have i2 : Integrable (fun y => (k₂ y - k₃ y) * ∫ ω', v b ω' y ∂P) := hinte b hb hk
      have i3 : Integrable (fun y => k₂ y * v b ω y) := hint b hb hk₂ ω
      have i4 : Integrable (fun y => k₃ y * v b ω y) := hint b hb hk₃ ω
      calc Z ω = ∫ y, ((k₂ y - k₃ y) * v b ω y - (k₂ y - k₃ y) * ∫ ω', v b ω' y ∂P) :=
            integral_congr_ae (ae_of_all _ fun y => by ring)
        _ = (∫ y, (k₂ y - k₃ y) * v b ω y) - cst := integral_sub i1 i2
        _ = (∫ y, (k₂ y * v b ω y - k₃ y * v b ω y)) - cst := by
            congr 1
            exact integral_congr_ae (ae_of_all _ fun y => by ring)
        _ = _ := by rw [integral_sub i3 i4]
    rw [hY]
    simp only
    rw [hz]
    ring
  have hYm : Measurable Y :=
    (((hpt r).sub (measurable_integral_mul_526 hk₂m (hvm b))).sub
      ((hpt R).sub (measurable_integral_mul_526 hk₃m (hvm b)))).add
      ((hpt R).sub (measurable_integral_mul_526 hk₁m (hvm a))) |>.add hZm
  have hi1 := hXi R a hR ha hk₁m hk₁
  have hi2 := hXi r b hr hb hk₂m hk₂
  have hi3 := hXi R b hR hb hk₃m hk₃
  have hYi : Integrable Y P := by
    refine Integrable.mono' (((hi2.add hi3).add hi1).add hZi.abs) hYm.aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, hY]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
  have hEY : ∫ ω, |Y ω| ∂P ≤ e₁ + e₂ + e₃ + (∫ y, |k₂ y - k₃ y|) * e₄ := by
    calc ∫ ω, |Y ω| ∂P
        ≤ ∫ ω, (|v r ω c - ∫ y, k₂ y * v b ω y| + |v R ω c - ∫ y, k₃ y * v b ω y| +
            |v R ω c - ∫ y, k₁ y * v a ω y| + |Z ω|) ∂P := by
          refine integral_mono hYi.abs (((hi2.add hi3).add hi1).add hZi.abs) fun ω => ?_
          rw [hY]
          exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
            (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
      _ = (∫ ω, |v r ω c - ∫ y, k₂ y * v b ω y| ∂P) +
            (∫ ω, |v R ω c - ∫ y, k₃ y * v b ω y| ∂P) +
            (∫ ω, |v R ω c - ∫ y, k₁ y * v a ω y| ∂P) + ∫ ω, |Z ω| ∂P := by
          have i23 : Integrable (fun ω => |v r ω c - ∫ y, k₂ y * v b ω y| +
              |v R ω c - ∫ y, k₃ y * v b ω y|) P := hi2.add hi3
          have i231 : Integrable (fun ω => |v r ω c - ∫ y, k₂ y * v b ω y| +
              |v R ω c - ∫ y, k₃ y * v b ω y| + |v R ω c - ∫ y, k₁ y * v a ω y|) P :=
            i23.add hi1
          rw [integral_add i231 hZi.abs, integral_add i23 hi1, integral_add hi2 hi3]
      _ ≤ _ := by linarith
  -- the centring
  have hAi : Integrable (fun ω => v r ω c - ∫ y, k₁ y * v a ω y) P :=
    (integrable_of_abs_le_526 (hpt r) fun ω => hvb r hr ω c).sub
      (integrable_of_abs_le_526 (measurable_integral_mul_526 hk₁m (hvm a))
        fun ω => abs_integral_mul_le_526 hk₁ fun y => hvb a ha ω y)
  have hEA : ∫ ω, (v r ω c - ∫ y, k₁ y * v a ω y) ∂P =
      (∫ ω', v r ω' c ∂P) - ∫ y, k₁ y * ∫ ω', v a ω' y ∂P := by
    rw [integral_sub (integrable_of_abs_le_526 (hpt r) fun ω => hvb r hr ω c)
      (integrable_of_abs_le_526 (measurable_integral_mul_526 hk₁m (hvm a))
        fun ω => abs_integral_mul_le_526 hk₁ fun y => hvb a ha ω y),
      integral_integral_mul_swap_526 hk₁ (hvm a) (hvb a ha)]
  have hpath : ∀ ω, (v r ω c - ∫ ω', v r ω' c ∂P) -
      ∫ y, k₁ y * (v a ω y - ∫ ω', v a ω' y ∂P) =
      Y ω - ∫ ω', Y ω' ∂P := by
    intro ω
    have hY' : ∫ ω', Y ω' ∂P = (∫ ω', v r ω' c ∂P) - (∫ y, k₁ y * ∫ ω', v a ω' y ∂P) - cst := by
      have e : ∫ ω', Y ω' ∂P = ∫ ω', ((v r ω' c - ∫ y, k₁ y * v a ω' y) - cst) ∂P :=
        integral_congr_ae (ae_of_all _ fun ω' => by linarith [hdec ω'])
      rw [e, integral_sub hAi (integrable_const _), integral_const, probReal_univ, one_smul, hEA]
    have hsplit : ∫ y, k₁ y * (v a ω y - ∫ ω', v a ω' y ∂P) =
        (∫ y, k₁ y * v a ω y) - ∫ y, k₁ y * ∫ ω', v a ω' y ∂P := by
      rw [← integral_sub (hint a ha hk₁ ω) (hinte a ha hk₁)]
      exact integral_congr_ae (ae_of_all _ fun y => by ring)
    rw [hsplit, hY']
    linarith [hdec ω]
  refine ⟨(hYi.sub (integrable_const _)).congr (ae_of_all _ fun ω => (hpath ω).symm), ?_⟩
  calc ∫ ω, |(v r ω c - ∫ ω', v r ω' c ∂P) - ∫ y, k₁ y * (v a ω y - ∫ ω', v a ω' y ∂P)| ∂P
      = ∫ ω, |Y ω - ∫ ω', Y ω' ∂P| ∂P :=
        integral_congr_ae (ae_of_all _ fun ω => congrArg abs (hpath ω))
    _ ≤ ∫ ω, (|Y ω| + |∫ ω', Y ω' ∂P|) ∂P :=
        integral_mono (hYi.sub (integrable_const _)).abs (hYi.abs.add (integrable_const _))
          fun ω => abs_sub _ _
    _ = (∫ ω, |Y ω| ∂P) + |∫ ω', Y ω' ∂P| := by
        rw [integral_add hYi.abs (integrable_const _), integral_const, probReal_univ, one_smul]
    _ ≤ 2 * ∫ ω, |Y ω| ∂P := by
        have := abs_integral_le_integral_abs (f := Y) (μ := P)
        linarith
    _ ≤ _ := by linarith

end Step12

section Step12J1


/-- Convergence in probability from `L¹` bounds tending to zero. -/
theorem tendstoInMeasure_of_integral_abs_le_526 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {B : ℝ → ℝ} (hXi : ∀ᶠ r in atTop, Integrable (X r) P)
    (hB : ∀ᶠ r in atTop, ∫ ω, |X r ω| ∂P ≤ B r) (hB0 : Tendsto B atTop (𝓝 0)) :
    TendstoInMeasure P X atTop 0 := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  have hle : ∀ᶠ r in atTop, eLpNorm (X r - 0) 1 P ≤ ENNReal.ofReal (B r) := by
    filter_upwards [hXi, hB] with r hi hb
    rw [sub_zero, eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hi]
    · exact ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using hb)
    all_goals exact hi.aestronglyMeasurable
  have h0 : Tendsto (fun r => ENNReal.ofReal (B r)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hB0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ => zero_le) hle

/-- The mean of a nonnegative `X ≤ O_s(θ)`: `E X ≤ θ (1 + 2 ⌈s⁻¹⌉!)`. -/
theorem integral_le_of_aeOsBound_526 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {s θ : ℝ} (h : AEOsBound P X s θ)
    (h0 : ∀ ω, 0 ≤ X ω) : ∫ ω, X ω ∂P ≤ θ * (1 + 2 * (⌈s⁻¹⌉₊.factorial : ℝ)) := by
  obtain ⟨Y, hXY, hY⟩ := h.exists_osBound
  have hY' : OsBound P (fun ω => max (Y ω) 0) s θ := by
    refine ⟨hY.1.max measurable_const, hY.2.1, hY.2.2.1, ?_⟩
    simpa only [max_eq_left (le_max_right _ _), max_le_iff, le_refl, and_true,
      max_idem, max_assoc] using hY.2.2.2
  calc ∫ ω, X ω ∂P = ∫ ω, max (Y ω) 0 ∂P :=
        integral_congr_ae (hXY.mono fun ω hω => by
          show X ω = max (Y ω) 0
          rw [← hω, max_eq_left (h0 ω)])
    _ ≤ _ := hY'.integral_le_of_nonneg fun ω => le_max_right _ _

/-- **The change of variables of step 12**:
`∫ Φ_{z,1}(x) g(r x) dx = ∫ Φ_{rz,r}(y) g(y) dy` for `r > 0`. -/
theorem integral_heatKernel_one_mul_smul_526 (z : Vec d) {r : ℝ} (hr : 0 < r)
    (g : Vec d → ℝ) :
    ∫ x, heatKernel z 1 x * g (r • x) = ∫ y, heatKernel (r • z) r y * g y := by
  have h := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Vec d)))
    (fun y => heatKernel (r • z) r y * g y) r (hR := hr.le)
  have hk : ∀ x : Vec d, heatKernel (r • z) r (r • x) = (r ^ d)⁻¹ * heatKernel z 1 x := by
    intro x
    simp only [heatKernel]
    rw [← smul_sub]
    have e := euclideanHeatKernel_sqrt_smul (d := d) (t := r ^ 2) (by positivity) (x - z)
    rw [Real.sqrt_sq hr.le] at e
    rw [e, one_pow]
  simp only [hk, Module.finrank_fin_fun, smul_eq_mul] at h
  have e : ∫ x, (r ^ d)⁻¹ * heatKernel z 1 x * g (r • x) =
      (r ^ d)⁻¹ * ∫ x, heatKernel z 1 x * g (r • x) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [e] at h
  exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ hr.ne')) h

end Step12J1

section Step12Main


/-- `(r^e)² ≤ r²/2` for large `r` when `e < 1`. -/
theorem eventually_rpow_sq_le_half_526 {e : ℝ} (he : e < 1) :
    ∀ᶠ r : ℝ in atTop, (r ^ e) ^ 2 ≤ r ^ 2 / 2 := by
  have h := tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 2 - 2 * e)
  filter_upwards [h.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_gt_atTop 0] with r hr hr0
  have e1 : (r ^ e) ^ 2 = r ^ (-(2 - 2 * e)) * r ^ 2 := by
    rw [← Real.rpow_natCast (r ^ e) 2, ← Real.rpow_mul hr0.le, ← Real.rpow_natCast r 2,
      ← Real.rpow_add hr0]
    congr 1
    push_cast
    ring
  rw [e1]
  nlinarith [pow_pos hr0 2]

/-- `r^{d/2} (r^e)^{-y} = r^{-(e y - d/2)}`. -/
theorem rpow_half_mul_rpow_rpow_526 {r : ℝ} (hr : 0 < r) (e y : ℝ) :
    r ^ ((d : ℝ) / 2) * (r ^ e) ^ (-y) = r ^ (-(e * y - (d : ℝ) / 2)) := by
  rw [← Real.rpow_mul hr.le, ← Real.rpow_add hr]
  congr 1
  ring

/-- `r^{d/2} (2 (r^η)² / r²) (r^ζ)^{-d/2} = 2 r^{-(ζ d/2 + 2 - 2η - d/2)}`. -/
theorem rpow_step12_heat_526 {r : ℝ} (hr : 0 < r) (η ζ : ℝ) :
    r ^ ((d : ℝ) / 2) * (2 * (r ^ η) ^ 2 / r ^ 2) * (r ^ ζ) ^ (-((d : ℝ) / 2)) =
      2 * r ^ (-(ζ * ((d : ℝ) / 2) + (2 - 2 * η) - (d : ℝ) / 2)) := by
  have e1 : (r ^ η) ^ 2 = r ^ (2 * η) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 1
    push_cast
    ring
  have e2 : r ^ 2 = r ^ (2 : ℝ) := (Real.rpow_two r).symm
  have e3 : (r ^ ζ) ^ (-((d : ℝ) / 2)) = r ^ (ζ * -((d : ℝ) / 2)) :=
    (Real.rpow_mul hr.le _ _).symm
  calc r ^ ((d : ℝ) / 2) * (2 * (r ^ η) ^ 2 / r ^ 2) * (r ^ ζ) ^ (-((d : ℝ) / 2))
      = 2 * (r ^ ((d : ℝ) / 2) * r ^ (2 * η) / r ^ (2 : ℝ) * r ^ (ζ * -((d : ℝ) / 2))) := by
        rw [e1, e2, e3]
        ring
    _ = _ := by
        rw [← Real.rpow_add hr, ← Real.rpow_sub hr, ← Real.rpow_add hr]
        congr 2
        ring

/-- The scales of step 12: for `r > 1`, `(r^η)², (r^ζ)² ≤ r²/2` and `R = √(r² + (r^η)²)`. -/
theorem step12_scales_526 {r A b : ℝ} (hr : 0 < r) (hA : 0 < A) (hb : 0 < b)
    (hA2 : A ^ 2 ≤ r ^ 2 / 2) (hb2 : b ^ 2 ≤ r ^ 2 / 2) :
    b < r ∧ r < Real.sqrt (r ^ 2 + A ^ 2) ∧ A < Real.sqrt (r ^ 2 + A ^ 2) ∧
      Real.sqrt (r ^ 2 + A ^ 2) ^ 2 = r ^ 2 + A ^ 2 := by
  have hR2 : Real.sqrt (r ^ 2 + A ^ 2) ^ 2 = r ^ 2 + A ^ 2 := Real.sq_sqrt (by positivity)
  have hr2 : 0 < r ^ 2 := by positivity
  have hA2' : 0 < A ^ 2 := by positivity
  refine ⟨?_, ?_, ?_, hR2⟩
  · rw [← Real.sqrt_sq hb.le, ← Real.sqrt_sq hr.le]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  · rw [Real.lt_sqrt hr.le]; linarith
  · rw [Real.lt_sqrt hA.le]; linarith

/-- **The bound of step 12 at one scale `r`** (erratum E-5.26-S12), for a bounded jointly
measurable family `v` whose additivity errors (Theorem 4.6 (i)) and fluctuations
(Theorem 4.6 (iii)) have the means `Ca ρ^{-d} κa` and `Cf ρ^{-d/2} κf`: with `A = r^η`,
`b = r^ζ`, `R = √(r² + A²)`, the centred `v(r, c)` minus the `Φ_{c,r}` average of the centred
`v(A, ·)` has mean absolute value, times `r^{d/2}`, at most
`2 (Ca κa r^{-(ηd - d/2)} + 2 Ca κa r^{-(ζd - d/2)} + 2 C_heat Cf κf r^{-(ζd/2 + 2 - 2η - d/2)})`.
-/
theorem integral_abs_step12_rpow_le_526 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {v : ℝ → Ω → Vec d → ℝ} {M Ca Cf κa κf : ℝ}
    (hvm : ∀ t, Measurable fun w : Ω × Vec d => v t w.1 w.2)
    (hvb : ∀ t, 0 < t → ∀ ω y, |v t ω y| ≤ M) (hCf : 0 ≤ Cf) (hκf : 0 ≤ κf)
    (hEadd : ∀ (c : Vec d) (ρ R' : ℝ), 1 ≤ ρ → ρ < R' →
      ∫ a, |v R' a c - ∫ y, heatKernel c (Real.sqrt (R' ^ 2 - ρ ^ 2)) y * v ρ a y| ∂P ≤
        Ca * ρ ^ (-(d : ℝ)) * κa)
    (hEfl : ∀ (y : Vec d) (ρ : ℝ), 1 ≤ ρ →
      ∫ a, |v ρ a y - ∫ a', v ρ a' y ∂P| ∂P ≤ Cf * ρ ^ (-((d : ℝ) / 2)) * κf)
    {η ζ r : ℝ} (hr : 0 < r) (hra : 1 ≤ r ^ η) (hrb : 1 ≤ r ^ ζ)
    (hra2 : (r ^ η) ^ 2 ≤ r ^ 2 / 2) (hrb2 : (r ^ ζ) ^ 2 ≤ r ^ 2 / 2) (c : Vec d) :
    Integrable (fun ω => (v r ω c - ∫ ω', v r ω' c ∂P) -
        ∫ y, heatKernel c r y * (v (r ^ η) ω y - ∫ ω', v (r ^ η) ω' y ∂P)) P ∧
    r ^ ((d : ℝ) / 2) * ∫ ω, |(v r ω c - ∫ ω', v r ω' c ∂P) -
        ∫ y, heatKernel c r y * (v (r ^ η) ω y - ∫ ω', v (r ^ η) ω' y ∂P)| ∂P ≤
      2 * (Ca * κa * r ^ (-(η * d - (d : ℝ) / 2)) + Ca * κa * r ^ (-(ζ * d - (d : ℝ) / 2)) +
        Ca * κa * r ^ (-(ζ * d - (d : ℝ) / 2)) +
        heatL1Const526 d * 2 * (Cf * κf) *
          r ^ (-(ζ * ((d : ℝ) / 2) + (2 - 2 * η) - (d : ℝ) / 2))) := by
  have hA0 : 0 < r ^ η := by linarith
  have hb0 : 0 < r ^ ζ := by linarith
  obtain ⟨hbr, hrR, hAR, hR2⟩ := step12_scales_526 hr hA0 hb0 hra2 hrb2
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Real.sqrt (r ^ 2 + (r ^ η) ^ 2) := ⟨_, rfl⟩
  rw [← hR] at hrR hAR hR2
  have hR0 : 0 < R := hr.trans hrR
  have hbR : r ^ ζ < R := hbr.trans hrR
  have hb2r : (r ^ ζ) ^ 2 < r ^ 2 := by nlinarith
  have ht0 : 0 < r ^ 2 - (r ^ ζ) ^ 2 := by linarith
  have ht1 : 0 < R ^ 2 - (r ^ ζ) ^ 2 := by nlinarith
  have hρ₂ : 0 < Real.sqrt (r ^ 2 - (r ^ ζ) ^ 2) := Real.sqrt_pos.2 ht0
  have hρ₃ : 0 < Real.sqrt (R ^ 2 - (r ^ ζ) ^ 2) := Real.sqrt_pos.2 ht1
  have hρ₁ : Real.sqrt (R ^ 2 - (r ^ η) ^ 2) = r := by
    rw [hR2, add_sub_cancel_right, Real.sqrt_sq hr.le]
  have hkm : ∀ (c : Vec d) (ρ : ℝ), Measurable (heatKernel c ρ) := fun c ρ =>
    ((continuous_euclideanHeatKernel _).comp (continuous_id.sub continuous_const)).measurable
  have h₁ := hEadd c (r ^ η) R hra hAR
  rw [hρ₁] at h₁
  have he₄ : 0 ≤ Cf * (r ^ ζ) ^ (-((d : ℝ) / 2)) * κf := by positivity
  obtain ⟨hTi, hT⟩ := integral_abs_step12_le_526 (P := P) hvm hvb c hr hA0 hb0 hR0
    (hkm _ _) (hkm _ _) (hkm _ _) (integrable_heatKernel _ hr) (integrable_heatKernel _ hρ₂)
    (integrable_heatKernel _ hρ₃) h₁ (hEadd c (r ^ ζ) r hrb hbr)
    (hEadd c (r ^ ζ) R hrb hbR) (fun y => hEfl y (r ^ ζ) hrb)
  refine ⟨hTi, ?_⟩
  -- the heat kernel difference
  have hL₀0 : 0 ≤ heatL1Const526 d := by rw [heatL1Const526]; positivity
  have hL : ∫ y, |heatKernel c (Real.sqrt (r ^ 2 - (r ^ ζ) ^ 2)) y -
      heatKernel c (Real.sqrt (R ^ 2 - (r ^ ζ) ^ 2)) y| ≤
      heatL1Const526 d * (2 * (r ^ η) ^ 2 / r ^ 2) := by
    have hs := integral_sub_right_eq_self (μ := (volume : Measure (Vec d)))
      (fun y => |euclideanHeatKernel (R ^ 2 - (r ^ ζ) ^ 2) y -
        euclideanHeatKernel (r ^ 2 - (r ^ ζ) ^ 2) y|) c
    have e : ∫ y, |heatKernel c (Real.sqrt (r ^ 2 - (r ^ ζ) ^ 2)) y -
        heatKernel c (Real.sqrt (R ^ 2 - (r ^ ζ) ^ 2)) y| =
        ∫ y, |euclideanHeatKernel (R ^ 2 - (r ^ ζ) ^ 2) (y - c) -
          euclideanHeatKernel (r ^ 2 - (r ^ ζ) ^ 2) (y - c)| := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [heatKernel]
      rw [Real.sq_sqrt ht0.le, Real.sq_sqrt ht1.le, abs_sub_comm]
    rw [e, hs]
    have h01 : r ^ 2 - (r ^ ζ) ^ 2 ≤ R ^ 2 - (r ^ ζ) ^ 2 := by rw [hR2]; nlinarith
    have h2t : R ^ 2 - (r ^ ζ) ^ 2 ≤ 2 * (r ^ 2 - (r ^ ζ) ^ 2) := by rw [hR2]; linarith
    refine (integral_abs_euclideanHeatKernel_sub_le_526 (d := d) ht0 h01 h2t).trans
      (mul_le_mul_of_nonneg_left ?_ hL₀0)
    rw [show R ^ 2 - (r ^ ζ) ^ 2 - (r ^ 2 - (r ^ ζ) ^ 2) = (r ^ η) ^ 2 by rw [hR2]; ring]
    rw [div_le_div_iff₀ ht0 (by positivity)]
    nlinarith [sq_nonneg (r ^ η)]
  have k1 := rpow_half_mul_rpow_rpow_526 (d := d) hr η d
  have k2 := rpow_half_mul_rpow_rpow_526 (d := d) hr ζ d
  have k3 := rpow_step12_heat_526 (d := d) hr η ζ
  have hrd : 0 ≤ r ^ ((d : ℝ) / 2) := by positivity
  calc r ^ ((d : ℝ) / 2) * ∫ ω, |(v r ω c - ∫ ω', v r ω' c ∂P) -
        ∫ y, heatKernel c r y * (v (r ^ η) ω y - ∫ ω', v (r ^ η) ω' y ∂P)| ∂P
      ≤ r ^ ((d : ℝ) / 2) * (2 * (Ca * (r ^ η) ^ (-(d : ℝ)) * κa +
          Ca * (r ^ ζ) ^ (-(d : ℝ)) * κa + Ca * (r ^ ζ) ^ (-(d : ℝ)) * κa +
          (heatL1Const526 d * (2 * (r ^ η) ^ 2 / r ^ 2)) *
            (Cf * (r ^ ζ) ^ (-((d : ℝ) / 2)) * κf))) := by
        refine mul_le_mul_of_nonneg_left (hT.trans ?_) hrd
        have := mul_le_mul_of_nonneg_right hL he₄
        linarith
    _ = _ := by
        linear_combination 2 * (Ca * κa * k1 + Ca * κa * k2 + Ca * κa * k2 +
          heatL1Const526 d * (Cf * κf) * k3)

/-- `J₁` and the version in step 12: almost surely, for `t > 0`, the left side of (5.78) minus
the left side of (5.77) at `f = Φ(1, · - z)` is `c₀^{-2} r^{d/2}` times the quantity of
`integral_abs_step12_rpow_le_526` for `v(t, a, y) = V(a, (y, t, c₀ p, c₀ q))`. -/
theorem j1Point_sub_j1Weighted_ae_eq_526 {P : Measure (CoefficientField d Λ)}
    [IsProbabilityMeasure P] {V : CoefficientField d Λ → HeatObservationIndex d → ℝ}
    (hV : ∀ᵐ a ∂P, ∀ i, V a i = J1Heat a i.1 i.2.1 i.2.2.1 i.2.2.2) {η c₀ r : ℝ} (hr : 0 < r)
    {z p q : Vec d} {v : ℝ → CoefficientField d Λ → Vec d → ℝ}
    (hquad : ∀ a y t, 0 < t → V a (y, t, p, q) = (c₀ ^ 2)⁻¹ * v t a y) :
    ∀ᵐ a ∂P, j1PointFluctuation P r z p q a -
        j1WeightedFluctuation P η r (heatKernel z 1) p q a =
      (c₀ ^ 2)⁻¹ * r ^ ((d : ℝ) / 2) * ((v r a (r • z) - ∫ a', v r a' (r • z) ∂P) -
        ∫ y, heatKernel (r • z) r y * (v (r ^ η) a y - ∫ a', v (r ^ η) a' y ∂P)) := by
  have hA0 : 0 < r ^ η := by positivity
  filter_upwards [hV] with a ha
  have hE : ∀ y t, 0 < t →
      ∫ a', J1Heat a' y t p q ∂P = (c₀ ^ 2)⁻¹ * ∫ a', v t a' y ∂P := by
    intro y t ht
    rw [← integral_const_mul]
    exact integral_congr_ae (hV.mono fun a' ha' => by
      show J1Heat a' y t p q = (c₀ ^ 2)⁻¹ * v t a' y
      rw [← hquad a' y t ht, ha'])
  have hJ : ∀ y t, 0 < t → J1Heat a y t p q = (c₀ ^ 2)⁻¹ * v t a y := fun y t ht => by
    rw [← hquad a y t ht, ha]
  have hin : ∀ x : Vec d, J1Heat a (r • x) (r ^ η) p q -
      ∫ a', J1Heat a' (r • x) (r ^ η) p q ∂P =
      (c₀ ^ 2)⁻¹ * (v (r ^ η) a (r • x) - ∫ a', v (r ^ η) a' (r • x) ∂P) := fun x => by
    rw [hJ _ _ hA0, hE _ _ hA0]
    ring
  have hcv := integral_heatKernel_one_mul_smul_526 z hr
    (fun y => (c₀ ^ 2)⁻¹ * (v (r ^ η) a y - ∫ a', v (r ^ η) a' y ∂P))
  have hpull : ∫ y, heatKernel (r • z) r y *
      ((c₀ ^ 2)⁻¹ * (v (r ^ η) a y - ∫ a', v (r ^ η) a' y ∂P)) =
      (c₀ ^ 2)⁻¹ * ∫ y, heatKernel (r • z) r y *
        (v (r ^ η) a y - ∫ a', v (r ^ η) a' y ∂P) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => by ring)
  unfold j1PointFluctuation j1WeightedFluctuation
  simp only [hin]
  rw [hcv, hpull, hJ _ _ hr, hE _ _ hr]
  ring

/-- **(5.78) from (5.77), step 12 of Theorem 5.26** (AKM 14772-14791):
`r^{d/2} (J₁(Φ_{rz,r}, p, q) - E[·]) - r^{d/2} ∫ Φ(1, x - z) (J₁(Φ_{rx,r^η}, p, q) - E[·]) dx → 0`
in probability, for `η ∈ (1/2, 1)` and every `p, q`.

ROUTE DEVIATION (erratum E-5.26-S12): the print replaces Φ(r² − r^{2η}) by Φ(r²) with Theorem
4.6(iii) at the scale r^η, which closes only for d ≤ 3; we apply (5.87) to both J₁(Φ_{rz,r}) and
J₁(Φ_{rz,√(r²+r^{2η})}) at the scale r^{η'}, η' ∈ (max(η, 1 − 4(1−η)/d), 1), and Theorem 4.6(iii)
at r^{η'}.

Here (5.87) is used in the form of Theorem 4.6 (i) with constants chosen before the law
(`uniformAdditivityJ1_holds`, error `O_{1/2}(C ρ^{-d})` at the inner scale `ρ`), three times:
at the scales `(r^η, R)` with `R = √(r² + r^{2η})` (so that `√(R² - r^{2η}) = r`), `(r^{η'}, r)`
and `(r^{η'}, R)`; Theorem 4.6 (iii) is `uniformFluctuationJ1_holds` at the scale `r^{η'}`; the
heat-kernel bound is `integral_abs_euclideanHeatKernel_sub_le_526`; the integration of the
pointwise bounds is `integral_abs_step12_le_526` (Lemma A.4 is used through the means of the
`O_s` bounds). We take `η' = (max(η, 1 - 4(1-η)/d) + 1)/2`. The general `p, q` reduce to the
unit ball by the quadratic dependence of the version `V` of `J₁`. -/
theorem tendstoInMeasure_j1PointFluctuation_sub_526 (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) {η : ℝ} (hη : 1 / 2 < η)
    (hη1 : η < 1) (z p q : Vec d) :
    TendstoInMeasure P (fun r a => j1PointFluctuation P r z p q a -
      j1WeightedFluctuation P η r (heatKernel z 1) p q a) atTop 0 := by
  have := hP.1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨V, hVm, hV, hVb, hVq⟩ :=
    exists_quadratic_heatVersion hd hΛ hP (homogenizationDataExists d hd Λ hΛ P hP).some
  -- the reduction to the unit ball
  have hnp0 : 0 ≤ euclideanNorm p := Real.sqrt_nonneg _
  have hnq0 : 0 ≤ euclideanNorm q := Real.sqrt_nonneg _
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = (euclideanNorm p + euclideanNorm q + 1)⁻¹ := ⟨_, rfl⟩
  have hS0 : 0 < euclideanNorm p + euclideanNorm q + 1 := by linarith
  have hc₀0 : 0 < c₀ := by rw [hc₀]; exact inv_pos.2 hS0
  have hp1 : euclideanNorm (c₀ • p) < 1 := by
    rw [euclideanNorm_smul_eq_abs_mul, abs_of_pos hc₀0, hc₀, inv_mul_eq_div, div_lt_one hS0]
    linarith
  have hq1 : euclideanNorm (c₀ • q) < 1 := by
    rw [euclideanNorm_smul_eq_abs_mul, abs_of_pos hc₀0, hc₀, inv_mul_eq_div, div_lt_one hS0]
    linarith
  obtain ⟨v, hv⟩ : ∃ v : ℝ → CoefficientField d Λ → Vec d → ℝ,
      v = fun t a y => V a (y, t, c₀ • p, c₀ • q) := ⟨_, rfl⟩
  have hvm : ∀ t, Measurable fun w : CoefficientField d Λ × Vec d => v t w.1 w.2 := fun t => by
    rw [hv]
    exact hVm.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  set M : ℝ := Λ * euclideanSq (c₀ • p) + euclideanSq (c₀ • q) with hM
  have hvb : ∀ t, 0 < t → ∀ a y, |v t a y| ≤ M := fun t ht a y => by
    obtain ⟨h0, h1⟩ := hVb a y t ht (c₀ • p) (c₀ • q)
    rw [hv]
    rw [abs_of_nonneg h0]
    exact h1
  have hquad : ∀ a y t, 0 < t → V a (y, t, p, q) = (c₀ ^ 2)⁻¹ * v t a y := by
    intro a y t ht
    have h1 := hVq a y t ht (c₀ • p) (c₀ • q)
    rw [quadFormValue_smul, ← hVq a y t ht p q] at h1
    rw [hv]
    simp only
    rw [h1]
    field_simp
  -- the means of the `O_s` bounds of Theorem 4.6 (i) and (iii)
  obtain ⟨Ca, hCa, hadd⟩ := uniformAdditivityJ1_holds d hd Λ 1 hΛ one_pos one_lt_two
  obtain ⟨Cf, hCf, hfl⟩ := uniformFluctuationJ1_holds d hd Λ 1 hΛ one_pos one_lt_two
  obtain ⟨κa, hκa, hEadd⟩ : ∃ κa : ℝ, 0 ≤ κa ∧ ∀ (c : Vec d) (ρ R' : ℝ), 1 ≤ ρ → ρ < R' →
      ∫ a, |v R' a c - ∫ y, heatKernel c (Real.sqrt (R' ^ 2 - ρ ^ 2)) y * v ρ a y| ∂P ≤
        Ca * ρ ^ (-(d : ℝ)) * κa := by
    refine ⟨1 + 2 * (⌈((1 : ℝ) / 2)⁻¹⌉₊.factorial : ℝ), by positivity,
      fun c ρ R' hρ hρR => ?_⟩
    have h := integral_le_of_aeOsBound_526
      (hadd P hP c ρ R' hρ hρR _ _ hp1 hq1).2 fun _ => abs_nonneg _
    refine Eq.trans_le (integral_congr_ae (hV.mono fun a ha => ?_)) h
    simp only [hv, ha]
  obtain ⟨κf, hκf, hEfl⟩ : ∃ κf : ℝ, 0 ≤ κf ∧ ∀ (y : Vec d) (ρ : ℝ), 1 ≤ ρ →
      ∫ a, |v ρ a y - ∫ a', v ρ a' y ∂P| ∂P ≤ Cf * ρ ^ (-((d : ℝ) / 2)) * κf := by
    refine ⟨1 + 2 * (⌈(1 : ℝ)⁻¹⌉₊.factorial : ℝ), by positivity, fun y ρ hρ => ?_⟩
    have h := integral_le_of_aeOsBound_526
      (hfl P hP y ρ hρ _ _ hp1 hq1).2 fun _ => abs_nonneg _
    have hE : ∫ a', v ρ a' y ∂P = ∫ a', J1Heat a' y ρ (c₀ • p) (c₀ • q) ∂P :=
      integral_congr_ae (hV.mono fun a ha => by simp only [hv, ha])
    rw [hE]
    refine Eq.trans_le (integral_congr_ae (hV.mono fun a ha => ?_)) h
    simp only [hv, ha]
  -- the intermediate exponent `η'` of the erratum (here `ζ`)
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ, ζ = (max η (1 - 4 * (1 - η) / d) + 1) / 2 := ⟨_, rfl⟩
  have hmax1 : max η (1 - 4 * (1 - η) / d) < 1 :=
    max_lt hη1 (by have : 0 < 4 * (1 - η) / d := by apply div_pos <;> linarith
                   linarith)
  have hηζ : η < ζ := by
    have := le_max_left η (1 - 4 * (1 - η) / d)
    rw [hζ]; linarith
  have hζ1 : ζ < 1 := by rw [hζ]; linarith
  have hζlow : 1 - 4 * (1 - η) / d < ζ := by
    have := le_max_right η (1 - 4 * (1 - η) / d)
    rw [hζ]; linarith
  have hη0 : 0 < η := by linarith
  have hζ0 : 0 < ζ := by linarith
  have hε₁ : 0 < η * d - (d : ℝ) / 2 := by nlinarith
  have hε₂ : 0 < ζ * d - (d : ℝ) / 2 := by nlinarith
  have hε₃ : 0 < ζ * ((d : ℝ) / 2) + (2 - 2 * η) - (d : ℝ) / 2 := by
    have h4 : 4 * (1 - η) / d * d = 4 * (1 - η) := div_mul_cancel₀ _ hd0.ne'
    nlinarith [mul_lt_mul_of_pos_right hζlow hd0]
  set B : ℝ → ℝ := fun r => (c₀ ^ 2)⁻¹ * (2 * (Ca * κa * r ^ (-(η * d - (d : ℝ) / 2)) +
    Ca * κa * r ^ (-(ζ * d - (d : ℝ) / 2)) + Ca * κa * r ^ (-(ζ * d - (d : ℝ) / 2)) +
    heatL1Const526 d * 2 * (Cf * κf) *
      r ^ (-(ζ * ((d : ℝ) / 2) + (2 - 2 * η) - (d : ℝ) / 2)))) with hB
  have hB0 : Tendsto B atTop (𝓝 0) := by
    have t1 := tendsto_rpow_neg_atTop hε₁
    have t2 := tendsto_rpow_neg_atTop hε₂
    have t3 := tendsto_rpow_neg_atTop hε₃
    have := (((((t1.const_mul (Ca * κa)).add (t2.const_mul (Ca * κa))).add
      (t2.const_mul (Ca * κa))).add (t3.const_mul (heatL1Const526 d * 2 * (Cf * κf)))).const_mul
      2).const_mul (c₀ ^ 2)⁻¹
    simpa only [mul_zero, add_zero] using this
  have hmain : ∀ᶠ r in atTop,
      Integrable (fun a => j1PointFluctuation P r z p q a -
        j1WeightedFluctuation P η r (heatKernel z 1) p q a) P ∧
      ∫ a, |j1PointFluctuation P r z p q a -
        j1WeightedFluctuation P η r (heatKernel z 1) p q a| ∂P ≤ B r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (tendsto_rpow_atTop hη0).eventually_ge_atTop 1,
      (tendsto_rpow_atTop hζ0).eventually_ge_atTop 1,
      eventually_rpow_sq_le_half_526 hη1, eventually_rpow_sq_le_half_526 hζ1]
      with r hr hra hrb hra2 hrb2
    obtain ⟨hTi, hT⟩ := integral_abs_step12_rpow_le_526 (P := P) (ζ := ζ) hvm hvb hCf.le hκf
      hEadd hEfl hr hra hrb hra2 hrb2 (r • z)
    have hD := j1Point_sub_j1Weighted_ae_eq_526 (η := η) (z := z) hV hr hquad
    have hcpos : 0 < (c₀ ^ 2)⁻¹ * r ^ ((d : ℝ) / 2) := by positivity
    refine ⟨(hTi.const_mul ((c₀ ^ 2)⁻¹ * r ^ ((d : ℝ) / 2))).congr
      (hD.mono fun a h => h.symm), ?_⟩
    rw [integral_congr_ae (hD.mono fun a h => by rw [h, abs_mul, abs_of_pos hcpos]),
      integral_const_mul]
    have := mul_le_mul_of_nonneg_left hT (inv_nonneg.2 (sq_nonneg c₀))
    simp only [hB]
    linarith
  exact tendstoInMeasure_of_integral_abs_le_526 (hmain.mono fun r h => h.1)
    (hmain.mono fun r h => h.2) hB0

end Step12Main
universe u

section Theorem526


/-- `1/2 < η' < 1` for `η' = etaPrime526 d`. -/
theorem etaPrime526_mem (hd : 2 ≤ d) : 1 / 2 < etaPrime526 d ∧ etaPrime526 d < 1 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hA : (0 : ℝ) < 162 * d + 18 := by linarith
  unfold etaPrime526
  rw [div_mul_eq_mul_div, lt_div_iff₀ hA, div_lt_one hA]
  constructor <;> nlinarith

/-- `Φ_{z,r}` is bounded by `(4π r²)^{-d/2}`. -/
theorem heatKernel_le_526 (z : Vec d) (r : ℝ) (x : Vec d) :
    heatKernel z r x ≤ (4 * Real.pi * r ^ 2) ^ (-(d : ℝ) / 2) := by
  unfold heatKernel euclideanHeatKernel
  refine mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _) (Real.exp_le_one_iff.2 ?_)
  have := euclideanSq_nonneg (x - z)
  have : 0 ≤ 4 * r ^ 2 := by positivity
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) this

/-- **Theorem 5.26** (AKM 13810-13835, proof 14520-14796): (5.77) and (5.78) jointly.
Steps 1-11 are `tendstoInDistribution_j1WeightedFluctuation_526`, step 12 ((5.78) from (5.77)) is
`tendstoInMeasure_j1PointFluctuation_sub_526` (ROUTE DEVIATION (erratum E-5.26-S12), see there),
and the joint law (Remark 5.4) is Slutsky's lemma
(`tendstoInDistribution_of_tendstoInMeasure_sub`) applied to the vector of (5.77) for the weights
`(f_k)_k` and `(Φ(1, · - z_l))_l`. -/
theorem theorem_5_26 (hd : 2 ≤ d) :
    ∃ η' : ℝ, 1 / 2 < η' ∧ η' < 1 ∧
      ∀ (Λ : ℝ), 1 < Λ → ∀ (P : Measure (CoefficientField d Λ)) (hP : LawHypotheses P),
        haveI := hP.1;
        ∀ (η₁ : ℝ), η₁ < 1 → ∀ μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ),
          IsGaussianQuadraticForm μ → IsJ1QuadraticLimit P η₁ μ →
        ∀ (Ω : Type u) [MeasurableSpace Ω] (Pw : Measure Ω) [IsProbabilityMeasure Pw]
          (W : Lp (EuclideanSpace ℝ (Fin ((d + d) * (d + d)))) 2 (volume : Measure (Vec d)) →
            Ω → ℝ),
          WhiteNoise.IsVectorWhiteNoise d ((d + d) * (d + d)) Pw (quadFormCovariance μ) W →
        ∀ η : ℝ, η' < η → η < 1 →
        ∀ (m n : ℕ) (f : Fin m → Lp ℝ 2 (volume : Measure (Vec d))),
          (∀ k, Integrable (f k : Vec d → ℝ) ∧ MemLp (f k : Vec d → ℝ) ⊤ volume) →
        ∀ (pf qf : Fin m → Vec d) (z pz qz : Fin n → Vec d)
          (φ : Fin n → Lp ℝ 2 (volume : Measure (Vec d))),
          (∀ l, (φ l : Vec d → ℝ) =ᵐ[volume] heatKernel (z l) 1) →
        TendstoInDistribution
          (fun (r : ℝ) (a : CoefficientField d Λ) =>
            Sum.elim (fun k => j1WeightedFluctuation P η r (f k) (pf k) (qf k) a)
              (fun l => j1PointFluctuation P r (z l) (pz l) (qz l) a))
          atTop
          (fun o => Sum.elim (fun k => W (quadNoiseTest (f k) (pf k) (qf k)) o)
            (fun l => W (quadNoiseTest (φ l) (pz l) (qz l)) o))
          (fun _ => P) Pw := by
  obtain ⟨h12, h1⟩ := etaPrime526_mem hd
  refine ⟨etaPrime526 d, h12, h1, ?_⟩
  intro Λ hΛ P hP
  have := hP.1
  intro η₁ hη₁ μ hμG hμ Ω _ Pw _ W hW η hη' hη1 m n f hf pf qf z pz qz φ hφ
  -- (5.77) for the weights `(f_k)_k` and `(φ_l)_l`
  have hφ' : ∀ l, Integrable (φ l : Vec d → ℝ) ∧ MemLp (φ l : Vec d → ℝ) ⊤ volume := fun l =>
    ⟨(integrable_heatKernel (z l) one_pos).congr (hφ l).symm,
      (memLp_top_of_bound (C := (4 * Real.pi * 1 ^ 2) ^ (-(d : ℝ) / 2))
        (Lp.aestronglyMeasurable _) ((hφ l).mono fun x hx => by
          rw [hx, Real.norm_eq_abs, abs_of_nonneg (heatKernel_nonneg _ _ _)]
          exact heatKernel_le_526 _ _ _))⟩
  have hX := tendstoInDistribution_j1WeightedFluctuation_526 hd hΛ hP hη₁ μ hμG hμ Pw W hW hη'
    hη1 (Sum.elim f φ) (fun k => Sum.rec (fun k => hf k) (fun l => hφ' l) k)
    (Sum.elim pf pz) (Sum.elim qf qz)
  have hZ : (fun o (k : Fin m ⊕ Fin n) =>
      W (quadNoiseTest (Sum.elim f φ k) (Sum.elim pf pz k) (Sum.elim qf qz k)) o) =
      fun o => Sum.elim (fun k => W (quadNoiseTest (f k) (pf k) (qf k)) o)
        (fun l => W (quadNoiseTest (φ l) (pz l) (qz l)) o) := by
    funext o k
    cases k <;> rfl
  rw [hZ] at hX
  -- step 12 for each `l`, and Slutsky
  obtain ⟨V, hVm, hV, -, -⟩ :=
    exists_quadratic_heatVersion hd hΛ hP (homogenizationDataExists d hd Λ hΛ P hP).some
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hX ?_ fun r => ?_
  · refine tendstoInMeasure_pi_526 fun k => ?_
    cases k with
    | inl k =>
      refine tendstoInMeasure_of_integral_abs_le_526 (B := fun _ => 0)
        (Eventually.of_forall fun r => ?_) (Eventually.of_forall fun r => ?_) tendsto_const_nhds
      · simp only [Pi.sub_apply, Sum.elim_inl, sub_self]
        exact integrable_zero _ _ _
      · simp only [Pi.sub_apply, Sum.elim_inl, sub_self, abs_zero, integral_zero, le_refl]
    | inr l =>
      have h := tendstoInMeasure_j1PointFluctuation_sub_526 hd hΛ hP (h12.trans hη') hη1
        (z l) (pz l) (qz l)
      refine h.congr' (Eventually.of_forall fun r => ae_of_all _ fun a => ?_)
        (ae_of_all _ fun _ => rfl)
      simp only [Pi.sub_apply, Sum.elim_inr]
      congr 1
      unfold j1WeightedFluctuation
      congr 1
      exact integral_congr_ae ((hφ l).mono fun x hx => by simp only [hx])
  · refine aemeasurable_pi_iff.2 fun k => ?_
    cases k with
    | inl k => exact (hX.forall_aemeasurable r).eval (Sum.inl k)
    | inr l =>
      have hVi : Measurable fun a : CoefficientField d Λ => V a (r • z l, r, pz l, qz l) :=
        hVm.comp (f := fun a => (a, ((r • z l, r, pz l, qz l) : HeatObservationIndex d)))
          (measurable_id.prodMk measurable_const)
      refine ((hVi.sub_const (∫ a', J1Heat a' (r • z l) r (pz l) (qz l) ∂P)).const_mul
        (r ^ ((d : ℝ) / 2))).aemeasurable.congr (hV.mono fun a ha => ?_)
      simp only [Sum.elim_inr, j1PointFluctuation, ha]

end Theorem526

end QSH
