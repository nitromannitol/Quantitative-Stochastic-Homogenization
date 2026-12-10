import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem526Remark531

/-!
# Theorem 5.26, step 9 (b): the variance of the blocks

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 5.26, step 1 (AKM 14542-14545): "We know from Proposition 5.25 that, as
`r → ∞`, the random variable `r^{d/2} ⨍_{□_r} J̄₁^{(δ)}(·, r^{η₁})` converges in law to a centered
Gaussian; we let `σ²` be the variance of this Gaussian."

With the vector weights of erratum E-5.26-S2, the combination of Remark 5.31 has coefficients
`λ = (λ_b)_b` at the polarization points `(v_b/3, v'_b/3)`, `(v_b, v'_b) = f_i ± f_j`
(`polarPoint`). Its variance `σ(λ)²` is identified here with the law `μ` of the Gaussian
quadratic form `Q` of (5.72): by uniqueness of limits in law, `81 σ(λ)²` is the variance of
`Σ_b λ_b Q(v_b, v'_b)` under `μ` (`map_polarCombo_eq_gaussianReal_526`,
`integral_sq_polarCombo_526`).
-/

open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- The number `2 (2d)²` of polarization points. -/
abbrev polarCount (d : ℕ) : ℕ := 2 * ((d + d) * (d + d))

/-- The first blocks `v_b / 3` of the polarization points, in the unit ball. -/
def polarP3 (b : Fin (polarCount d)) : Vec d := (3 : ℝ)⁻¹ • pairFst (polarPoint b)

/-- The second blocks `v'_b / 3` of the polarization points, in the unit ball. -/
def polarQ3 (b : Fin (polarCount d)) : Vec d := (3 : ℝ)⁻¹ • pairSnd (polarPoint b)

/-- The combination `Σ_b λ_b Q(v_b, v'_b)` of the values of the quadratic form `Q_M` at the
polarization points. -/
def polarCombo (e : Fin (polarCount d) → ℝ) (M : Fin (d + d) → Fin (d + d) → ℝ) : ℝ :=
  ∑ b, e b * quadFormValue M (pairFst (polarPoint b)) (pairSnd (polarPoint b))

theorem continuous_polarCombo (e : Fin (polarCount d) → ℝ) :
    Continuous (polarCombo (d := d) e) := by
  unfold polarCombo quadFormValue
  fun_prop

/-! ## The polarization coefficients -/

/-- The coefficients `c_b(p, q)` of the polarization: `Q(p, q) = Σ_b c_b(p, q) Q(v_b, v'_b)` for
every quadratic form `Q` (`sum_polarCoeff_mul`, `polarCombo_polarCoeff`). -/
def polarCoeff (p q : Vec d) (b : Fin (polarCount d)) : ℝ :=
  polarFormCLM p q (Pi.single b 1)

theorem sum_polarCoeff_mul (p q : Vec d) (V : Fin (polarCount d) → ℝ) :
    ∑ b, polarCoeff p q b * V b = quadFormValue (polarMatrix V) p q := by
  rw [← polarFormCLM_apply]
  conv_rhs => rw [pi_eq_sum_univ' V]
  simp only [map_sum, map_smul, smul_eq_mul, polarCoeff]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem pairVec_pairFst_pairSnd (v : Fin (d + d) → ℝ) : pairVec (pairFst v) (pairSnd v) = v := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [pairVec, pairFst, Fin.append_left]
  · simp only [pairVec, pairSnd, Fin.append_right]

/-- **Polarization of `Q_M`**: `Σ_b c_b(p, q) Q_M(v_b, v'_b) = Q_M(p, q)`. -/
theorem polarCombo_polarCoeff (M : Fin (d + d) → Fin (d + d) → ℝ) (p q : Vec d) :
    polarCombo (polarCoeff p q) M = quadFormValue M p q := by
  unfold polarCombo
  rw [sum_polarCoeff_mul]
  have hF : ∀ v : Fin (d + d) → ℝ, quadFormValue M (pairFst v) (pairSnd v) =
      ∑ i, ∑ j, v i * v j * ((1 / 2 : ℝ) * M i j) := fun v => by
    unfold quadFormValue
    rw [pairVec_pairFst_pairSnd, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  have h := quadFormValue_polarMatrix hF p q
  rw [← h, hF]
  unfold quadFormValue
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- `polarCombo` is linear in the coefficients. -/
theorem polarCombo_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (e : ι → Fin (polarCount d) → ℝ) (M : Fin (d + d) → Fin (d + d) → ℝ) :
    polarCombo (fun b => ∑ k ∈ s, a k * e k b) M = ∑ k ∈ s, a k * polarCombo (e k) M := by
  unfold polarCombo
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring

section General

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A negligible scalar family tends to zero in probability. -/
theorem Negligible.tendstoInMeasure_526 {X : ℝ → Ω → ℝ} (h : Negligible P X) :
    TendstoInMeasure P X atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] using h ε hε

end General

section Limit

variable {P : Measure (CoefficientField d Λ)} [IsProbabilityMeasure P]
  {V : CoefficientField d Λ → HeatObservationIndex d → ℝ} {s δ γ α σ θ C₀ C' : ℝ}

omit [IsProbabilityMeasure P] in
/-- The combination block of Remark 5.31 at the polarization points `(v_b/3, v'_b/3)` is
`1/9` of the combination of the polarization blocks. -/
theorem nine_mul_comboBlock_polar_526 (W : LocalizedFamily d Λ δ γ α σ θ C₀) (η r : ℝ)
    (z : Vec d) (e : Fin (polarCount d) → ℝ) (a : CoefficientField d Λ) :
    9 * comboBlock P W η e polarP3 polarQ3 r z a = ∑ b, e b * polarBlocks P W η r z a b := by
  unfold comboBlock comboIntegral
  simp_rw [polarBlocks_eq_nine_mul W η r z a]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [polarP3, polarQ3]
  ring

/-- **(5.85) and Lemma 5.29 (iii) at the polarization points**, as in the proof of (5.72): the
left side of (5.72) at `(v_b, v'_b)` and the polarization block at the heat scale `r^{η₁}` differ
by a quantity tending to zero in probability, for `η ∈ [η₁, 1)`. -/
theorem negligible_versionFluctuation_sub_polarBlocks_526 (hd : 2 ≤ d) (hΛ : 1 < Λ) {η₁ η : ℝ}
    (hw : BlockWindow d s δ γ η₁) (hη₁ : η₁ ≤ η) (hη : η < 1)
    (hc : LocalizationConstants d δ γ α σ θ C₀ C') (hP : LawHypotheses P)
    (W : LocalizedFamily d Λ δ γ α σ θ C₀) (hW : IsLocalization P s δ γ α σ θ C₀ C' W)
    (hVm : Measurable (Function.uncurry V))
    (hV : ∀ᵐ a ∂P, ∀ i, V a i = J1Heat a i.1 i.2.1 i.2.2.1 i.2.2.2)
    (hVb : ∀ a x t, 0 < t → ∀ p q, 0 ≤ V a (x, t, p, q) ∧
      V a (x, t, p, q) ≤ Λ * euclideanSq p + euclideanSq q)
    (hVq : ∀ a x t, 0 < t → ∀ p q, V a (x, t, p, q) = quadFormValue (polarMatrix fun k =>
      V a (x, t, pairFst (polarPoint k), pairSnd (polarPoint k))) p q)
    (z : Vec d) (l : Fin (polarCount d)) :
    Negligible P fun r a =>
      versionFluctuation P V η r z (pairFst (polarPoint l)) (pairSnd (polarPoint l)) a -
        polarBlocks P W η₁ r z a l := by
  obtain ⟨hs1, -, hδ, hγ, -, hη12, hηγ, -⟩ := id hw
  obtain ⟨-, -, -, hσ, -, hθ, -, hC₀, hC'⟩ := id hc
  have hΛ0 : 0 ≤ Λ := by linarith
  have hγ0 : 0 < γ := lt_of_le_of_lt (mul_nonneg (by positivity) (by linarith)) hγ
  have hη0 : 0 < η := by linarith
  have hηγ' : (d : ℝ) / 2 < η * γ :=
    lt_of_lt_of_le hηγ (mul_le_mul_of_nonneg_right hη₁ hγ0.le)
  have hsq : ∀ v : Vec d, euclideanNorm v < 1 → euclideanSq v ≤ 1 := fun v hv => by
    unfold euclideanNorm at hv
    have h0 := euclideanSq_nonneg v
    have := Real.sqrt_lt' one_pos |>.mp hv
    linarith
  have hVk3 : ∀ a x t, 0 < t → |V a (x, t, (3 : ℝ)⁻¹ • pairFst (polarPoint l),
      (3 : ℝ)⁻¹ • pairSnd (polarPoint l))| ≤ Λ + 1 := by
    intro a x t ht
    obtain ⟨h0, h1⟩ := hVb a x t ht ((3 : ℝ)⁻¹ • pairFst (polarPoint l))
      ((3 : ℝ)⁻¹ • pairSnd (polarPoint l))
    have := hsq _ (norm_pairFst_polarPoint_lt l)
    have := hsq _ (norm_pairSnd_polarPoint_lt l)
    rw [abs_of_nonneg h0]
    nlinarith
  refine (((negligible_versionFluctuation_sub hs1.le hΛ0 hσ hθ hC₀ hC' W hW hVm hV
    (norm_pairFst_polarPoint_lt l) (norm_pairSnd_polarPoint_lt l)
    (fun a x t ht => hVk3 a x t ht) hη0 hηγ' z).add
    (negligible_centeredJ1_change hd hΛ hw hη₁ hη hc hP W hW z (norm_pairFst_polarPoint_lt l)
      (norm_pairSnd_polarPoint_lt l))).const_mul 9).of_le ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  refine Eventually.of_forall fun a => le_of_eq ?_
  have hV9 : ∀ a x, V a (x, r ^ η, pairFst (polarPoint l), pairSnd (polarPoint l)) =
      9 * V a (x, r ^ η, (3 : ℝ)⁻¹ • pairFst (polarPoint l),
        (3 : ℝ)⁻¹ • pairSnd (polarPoint l)) := fun a x => by
    have ht := Real.rpow_pos_of_pos hr η
    rw [hVq a x _ ht, hVq a x _ ht ((3 : ℝ)⁻¹ • _), quadFormValue_eq_nine_mul]
  rw [versionFluctuation_eq_nine_mul hV9, polarBlocks_eq_nine_mul, ← mul_sub,
    sub_add_sub_cancel]

/-- **The variance of the blocks of Remark 5.31 (step 1 of the proof of Theorem 5.26)**: if the
combination blocks at the polarization points `(v_b/3, v'_b/3)` with coefficients `λ` are
`N(σ², λ₂, c)` for every `λ₂`, `c > 0` and all large `r` (Remark 5.31), and `μ` is the law of the
limit `Q` of (5.72), then `Σ_b λ_b Q(v_b, v'_b)` has law `N(0, 81 σ²)` under `μ`: both are limits
in law of the same variables (up to terms tending to zero in probability). -/
theorem map_polarCombo_eq_gaussianReal_526 (hd : 2 ≤ d) (hΛ : 1 < Λ) {η₀ : ℝ}
    (hw : BlockWindow d s δ γ η₀) (hc : LocalizationConstants d δ γ α σ θ C₀ C')
    (hP : LawHypotheses P) (W : LocalizedFamily d Λ δ γ α σ θ C₀)
    (hW : IsLocalization P s δ γ α σ θ C₀ C' W)
    (hVm : Measurable (Function.uncurry V))
    (hV : ∀ᵐ a ∂P, ∀ i, V a i = J1Heat a i.1 i.2.1 i.2.2.1 i.2.2.2)
    (hVb : ∀ a x t, 0 < t → ∀ p q, 0 ≤ V a (x, t, p, q) ∧
      V a (x, t, p, q) ≤ Λ * euclideanSq p + euclideanSq q)
    (hVq : ∀ a x t, 0 < t → ∀ p q, V a (x, t, p, q) = quadFormValue (polarMatrix fun k =>
      V a (x, t, pairFst (polarPoint k), pairSnd (polarPoint k))) p q)
    {η₁ : ℝ} (hη₁ : η₁ < 1) (μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ))
    (hμ : IsJ1QuadraticLimit P η₁ μ) (e : Fin (polarCount d) → ℝ) {ς : ℝ}
    (hς : ∀ L c : ℝ, 0 < c → ∀ᶠ r in atTop,
      IsNearGaussian P (comboBlock P W η₀ e polarP3 polarQ3 r 0) (ς ^ 2) L c) :
    (μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)).map (polarCombo e) =
      gaussianReal 0 (81 * ς ^ 2).toNNReal := by
  obtain ⟨-, -, hδ, -, -, -, -, hηδ⟩ := id hw
  obtain ⟨-, -, -, hσc, -, hθc, -, hC₀c, -⟩ := id hc
  have hΛ0 : 0 ≤ Λ := by linarith
  have hη₀1 : η₀ < 1 := hηδ.trans (inv_lt_one_of_one_lt₀ (by linarith))
  set ηs : ℝ := max η₁ η₀ with hηs
  have hηs1 : ηs < 1 := max_lt hη₁ hη₀1
  -- the left sides of (5.72) at the polarization points, and their combination
  set X : ℝ → CoefficientField d Λ → Fin (polarCount d) → ℝ := fun r a b =>
    j1CubeFluctuation P ηs r 0 (pairFst (polarPoint b)) (pairSnd (polarPoint b)) a with hXdef
  have hX : TendstoInDistribution X atTop
      (fun M b => quadFormValue M (pairFst (polarPoint b)) (pairSnd (polarPoint b)))
      (fun _ => P) (μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)) :=
    hμ ηs (le_max_left _ _) hηs1 0 (polarCount d) (fun b => pairFst (polarPoint b))
      (fun b => pairSnd (polarPoint b))
  have hg : Continuous fun v : Fin (polarCount d) → ℝ => ∑ b, e b * v b := by fun_prop
  have hXe := hX.continuous_comp hg
  -- the blocks of Remark 5.31 converge to a Gaussian
  have hBm : ∀ r, AEMeasurable (comboBlock P W η₀ e polarP3 polarQ3 r 0) P := fun r =>
    (measurable_comboBlock hΛ0 hσc hθc hC₀c W P η₀ e polarP3 polarQ3 r 0).aemeasurable
  obtain ⟨σ', hσ', hlim⟩ := tendstoInDistribution_gaussianReal_of_isNearGaussian (l := atTop)
    (P := fun _ : ℝ => P) hBm fun L c hc' => ⟨ς, hς L c hc'⟩
  have hvar : σ' ^ 2 = ς ^ 2 := by
    refine eq_of_abs_sub_le_all fun ε hε => ?_
    obtain ⟨r, h1, h2⟩ := ((hσ' 1 (ε / 4) (by positivity)).and
      (hς 1 (ε / 4) (by positivity))).exists
    have := h1.abs_sub_variance_le h2 one_pos
    linarith
  have h9 := hlim.continuous_comp (continuous_const_mul (9 : ℝ))
  -- Slutsky: the combination of (5.72) has the same limit
  have hY := tendstoInDistribution_of_tendstoInMeasure_sub
    (fun r => (fun v : Fin (polarCount d) → ℝ => ∑ b, e b * v b) ∘ X r) _ h9 ?_
    hXe.forall_aemeasurable
  · have hu := tendstoInDistribution_unique _ hXe hY
    have e1 : ((fun v : Fin (polarCount d) → ℝ => ∑ b, e b * v b) ∘
        fun M b => quadFormValue M (pairFst (polarPoint b)) (pairSnd (polarPoint b))) =
        polarCombo e := rfl
    rw [e1] at hu
    rw [hu, ← Measure.map_map (measurable_const_mul 9) measurable_id, Measure.map_id,
      gaussianReal_map_const_mul, mul_zero, hvar]
    congr 1
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal']
    rw [max_eq_left (by positivity : (0 : ℝ) ≤ 81 * ς ^ 2), max_eq_left (sq_nonneg ς)]
    ring
  · refine Negligible.tendstoInMeasure_526 ?_
    have hE := fun l => negligible_versionFluctuation_sub_polarBlocks_526 hd hΛ hw
      (le_max_right η₁ η₀) hηs1 hc hP W hW hVm hV hVb hVq 0 l
    refine ((negligible_finset_sum Finset.univ fun l _ => (hE l).const_mul (e l))).of_le ?_
    refine Eventually.of_forall fun r => ?_
    filter_upwards [ae_j1CubeFluctuation_eq_versionFluctuation hV] with a ha
    refine le_of_eq ?_
    simp only [Pi.sub_apply, Function.comp_apply, hXdef, ha,
      nine_mul_comboBlock_polar_526, ← Finset.sum_sub_distrib, ← mul_sub]
    rfl

/-- **The variance as a second moment**: if `Σ_b λ_b Q(v_b, v'_b)` has law `N(0, v)` under `μ`,
`v ≥ 0`, then its second moment under `μ` is `v`. -/
theorem integral_sq_polarCombo_526 (μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ))
    (e : Fin (polarCount d) → ℝ) {v : ℝ} (hv : 0 ≤ v)
    (h : (μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)).map (polarCombo e) =
      gaussianReal 0 v.toNNReal) :
    ∫ M, polarCombo e M ^ 2 ∂(μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)) = v := by
  have hm := (continuous_polarCombo (d := d) e).measurable
  rw [← integral_map hm.aemeasurable (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x ^ 2) _),
    h, ← variance_of_integral_eq_zero aemeasurable_id' integral_id_gaussianReal,
    variance_fun_id_gaussianReal, Real.coe_toNNReal _ hv]

end Limit

end QSH
