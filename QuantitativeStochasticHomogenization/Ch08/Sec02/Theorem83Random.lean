import QuantitativeStochasticHomogenization.Ch08.Sec02.Statements
import QuantitativeStochasticHomogenization.Ch02.Sec03.Theorem218
import QuantitativeStochasticHomogenization.Ch04.Sec01.HomogenizedBounds
import QuantitativeStochasticHomogenization.Ch08.Sec02.StochasticInput

/-!
# Section 8.2: Theorem 8.3, (8.13), from (8.21) and the stochastic input

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 8, Section 8.2, the last paragraph of the proof of Theorem 8.3: (8.13) follows from the
deterministic estimate (8.21) (`theorem_8_3_statement`) by "exactly the same argument as the one
in the proof of Theorem 2.18" (the passage from Theorem 1.17 to Theorem 2.18,
`theorem_2_18_of_theorem_1_17`), with the stochastic input of Lemma 3.17, here on both regimes
(`section_8_2_stochastic_input_two_regimes`): `E(ε) ≤ C ε^{β(d - s)}` for `ε X_s ≤ 1` and
`E(ε) ≤ C (ε X_s)^{d/2}` for `ε X_s > 1`.

The proof (`theorem_8_3_random_of`):

* `δ' = min(δ, δ₀)`, with `δ₀(U, d, Λ)` the exponent of (8.21); the data in `W^{1,2+δ}_par` are in
  `W^{1,2+δ'}_par`, with smaller normalized norms (`isParabolicW1pData_mono_exponent`,
  `parabolicSobolevNorm_mono_exponent`);
* `s = (σ + d)/2 ∈ (σ, d)` and the random scale `X_s = O_s(C)` of the stochastic input;
  `X_σ = (X_s)₊^m`, `m = max(σ, d/2)`, is `O_{s/m}(C^m)`, and `O_{s/m} ⊆ O₁` since `m ≤ s`
  (`OsBound.rpow`, `OsBound.mono_exponent`);
* for `ε X_s ≤ 1`: (8.21) with `r = ε^θ`, `θ = β₀'(d - σ)/(4K)`, `K = 3 + (2 + d)/2`,
  `β₀' = min(β₀, 1)` (so `ε ≤ r < 1`), gives
  `r^{δ'/(4+2δ')} + r^{-K} E(ε) ≤ ε^{β(d-σ)} + C ε^{β₀'(d-σ)/4} ≤ (1 + C) ε^{β(d-σ)}`
  with `β = β₀' δ'/((4 + 2δ') 4K)`, independent of `σ` and `I`;
* for `ε X_s > 1`: (8.21) with `r = 1/2` gives `2^{-γ} + 2^K E(ε) ≤ (1 + 2^K C)(ε X_s)^{d/2}`, and
  `(ε X_s)^{d/2} ≤ (ε X_s)^m ≤ X_σ ε^σ` (`ε X_s > 1`, `ε ≤ 1`, `σ ≤ m`).

The exponent `β` depends on `δ`, `U`, `d`, `Λ` (through `δ₀(U, d, Λ)`), as in
`theorem_8_3_random_statement`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Smaller exponents for the data -/

/-- The volume-normalized `L^p` norm increases with `p`. -/
theorem spaceTimeMeanLpNorm_mono_exponent {E : Type*} [NormedAddCommGroup E]
    (V : Set (Vec d × ℝ)) {p q : ℝ≥0∞} (hpq : p ≤ q) (f : Vec d × ℝ → E) :
    spaceTimeMeanLpNorm V p f ≤ spaceTimeMeanLpNorm V q f := by
  unfold spaceTimeMeanLpNorm
  by_cases h0 : volume V = 0
  · have : volume.restrict V = 0 := Measure.restrict_eq_zero.2 h0
    simp [this]
  by_cases ht : volume V = ∞
  · simp [ht]
  have : IsProbabilityMeasure ((volume V)⁻¹ • volume.restrict V) :=
    ⟨by rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel h0 ht]⟩
  exact eLpNorm_le_eLpNorm_of_exponent_le hpq

/-- The norm (8.5) of `W^{1,p}_par` increases with `p`. -/
theorem parabolicSobolevNorm_mono_exponent (V : Set (Vec d × ℝ)) {p q : ℝ≥0∞} (hpq : p ≤ q)
    (f : Vec d × ℝ → ℝ) (Df G : Vec d × ℝ → Vec d) :
    parabolicSobolevNorm V p f Df G ≤ parabolicSobolevNorm V q f Df G := by
  unfold parabolicSobolevNorm
  gcongr <;> exact spaceTimeMeanLpNorm_mono_exponent V hpq _

/-- On a cylinder of finite measure, `W^{1,q}_par ⊆ W^{1,p}_par` for `p ≤ q`. -/
theorem isParabolicW1pData_mono_exponent {U : Set (Vec d)} {I : Set ℝ}
    (hV : volume (U ×ˢ I) ≠ ∞) {p q : ℝ≥0∞} (hpq : p ≤ q) {f : PDE.ParH1Function U I}
    {G : Vec d × ℝ → Vec d} (h : IsParabolicW1pData U I q f G) : IsParabolicW1pData U I p f G := by
  have : IsFiniteMeasure (volume.restrict (U ×ˢ I)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hV.lt_top⟩
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1.mono_exponent hpq, fun i => (h2 i).mono_exponent hpq,
    fun i => (h3 i).mono_exponent hpq, h4⟩

/-- A cylinder `U × (t₀, t₁)` with `U ⊆ □₀` has finite measure. -/
theorem volume_prod_Ioo_ne_top_of_subset_triadicCube {U : Set (Vec d)}
    (hU : U ⊆ triadicCube d 0) (t₀ t₁ : ℝ) : volume (U ×ˢ Ioo t₀ t₁) ≠ ∞ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top
    (ne_top_of_le_ne_top (volume_triadicCube_ne_top d 0) (measure_mono hU)) (by simp)

/-! ## The exponents -/

/-- The real inequality of the regime `ε X_s ≤ 1`: with `r = ε^θ`, `θ = b(d - σ)/(4K)`,
`β = bγ/(4K)`, `γ ≤ 1 ≤ K` and `ε^{β₀(d-s)} ≤ ε^{b(d-s)}`, `s = (σ + d)/2`,
`r^γ + r^{-K} (C₀ ε^{β₀(d-s)}) ≤ (1 + C₀) ε^{β(d-σ)}`. -/
theorem rpow_add_rpow_neg_mul_le_of_rate {ε b β₀ γ K σ C₀ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hb : 0 < b) (hbβ : b ≤ β₀) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hK : 1 ≤ K) (hσd : σ ≤ d)
    (hC₀ : 0 ≤ C₀) :
    (ε ^ (b * ((d : ℝ) - σ) / (4 * K))) ^ γ +
        (ε ^ (b * ((d : ℝ) - σ) / (4 * K))) ^ (-K) *
          (C₀ * ε ^ (β₀ * ((d : ℝ) - (σ + d) / 2))) ≤
      (1 + C₀) * ε ^ (b * γ / (4 * K) * ((d : ℝ) - σ)) := by
  have hK0 : 0 < K := by linarith
  have hds : 0 ≤ (d : ℝ) - σ := by linarith
  have e1 : (ε ^ (b * ((d : ℝ) - σ) / (4 * K))) ^ γ =
      ε ^ (b * γ / (4 * K) * ((d : ℝ) - σ)) := by
    rw [← Real.rpow_mul hε.le]
    congr 1
    field_simp
  have h2 : ε ^ (β₀ * ((d : ℝ) - (σ + d) / 2)) ≤ ε ^ (b * ((d : ℝ) - (σ + d) / 2)) :=
    Real.rpow_le_rpow_of_exponent_ge hε hε1 (mul_le_mul_of_nonneg_right hbβ (by linarith))
  have e3 : (ε ^ (b * ((d : ℝ) - σ) / (4 * K))) ^ (-K) * ε ^ (b * ((d : ℝ) - (σ + d) / 2)) =
      ε ^ (b * ((d : ℝ) - σ) / 4) := by
    rw [← Real.rpow_mul hε.le, ← Real.rpow_add hε]
    congr 1
    field_simp
    ring
  have h4 : ε ^ (b * ((d : ℝ) - σ) / 4) ≤ ε ^ (b * γ / (4 * K) * ((d : ℝ) - σ)) := by
    refine Real.rpow_le_rpow_of_exponent_ge hε hε1 ?_
    have hβ : b * γ / (4 * K) ≤ b / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left hγ1 hb.le]
    have := mul_le_mul_of_nonneg_right hβ hds
    linarith
  have hr0 : 0 ≤ (ε ^ (b * ((d : ℝ) - σ) / (4 * K))) ^ (-K) := by positivity
  calc (ε ^ (b * ((d : ℝ) - σ) / (4 * K))) ^ γ +
        (ε ^ (b * ((d : ℝ) - σ) / (4 * K))) ^ (-K) *
          (C₀ * ε ^ (β₀ * ((d : ℝ) - (σ + d) / 2))) ≤
        ε ^ (b * γ / (4 * K) * ((d : ℝ) - σ)) +
          C₀ * ((ε ^ (b * ((d : ℝ) - σ) / (4 * K))) ^ (-K) *
            ε ^ (b * ((d : ℝ) - (σ + d) / 2))) := by
        rw [e1]
        refine add_le_add le_rfl ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hr0) hC₀
    _ ≤ ε ^ (b * γ / (4 * K) * ((d : ℝ) - σ)) +
          C₀ * ε ^ (b * γ / (4 * K) * ((d : ℝ) - σ)) := by
        rw [e3]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 hC₀)
    _ = (1 + C₀) * ε ^ (b * γ / (4 * K) * ((d : ℝ) - σ)) := by ring

/-- **The regime `ε X_s > 1` of (8.13), in numbers**: with `r = 1/2` in (8.21), `E ≤ C₀ Z` and
`1 ≤ Z ≤ Y`, `C₁ (2^{-γ} + 2^K E) N' ≤ C₁ (1 + 2^K C₀) Y N` for `N' ≤ N`. -/
theorem half_rpow_add_mul_le {C₁ C₀ K γ Y Z : ℝ} {E N N' : ℝ≥0∞} (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀)
    (hγ : 0 ≤ γ) (hZ1 : 1 ≤ Z) (hZY : Z ≤ Y) (hE : E ≤ ENNReal.ofReal (C₀ * Z))
    (hN : N' ≤ N) :
    ENNReal.ofReal C₁ * (ENNReal.ofReal ((1 / 2 : ℝ) ^ γ) +
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (-K)) * E) * N' ≤
      ENNReal.ofReal (C₁ * (1 + (1 / 2 : ℝ) ^ (-K) * C₀) * Y) * N := by
  have hk0 : 0 ≤ (1 / 2 : ℝ) ^ (-K) := by positivity
  have hCZ : 0 ≤ C₀ * Z := mul_nonneg hC₀ (by linarith)
  have hA : ENNReal.ofReal ((1 / 2 : ℝ) ^ γ) + ENNReal.ofReal ((1 / 2 : ℝ) ^ (-K)) * E ≤
      ENNReal.ofReal ((1 + (1 / 2 : ℝ) ^ (-K) * C₀) * Y) := by
    refine le_trans (add_le_add le_rfl (mul_le_mul' le_rfl hE)) ?_
    rw [← ENNReal.ofReal_mul hk0, ← ENNReal.ofReal_add (by positivity) (mul_nonneg hk0 hCZ)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr1 : (1 / 2 : ℝ) ^ γ ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hγ
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZY hC₀) hk0]
  calc _ ≤ ENNReal.ofReal C₁ * ENNReal.ofReal ((1 + (1 / 2 : ℝ) ^ (-K) * C₀) * Y) * N :=
        mul_le_mul' (mul_le_mul' le_rfl hA) hN
    _ = _ := by
        rw [← ENNReal.ofReal_mul hC₁]
        congr 2
        ring

/-! ## Theorem 8.3, (8.13) -/

/-- **Theorem 8.3**, (8.13), from the deterministic form (8.21) and the stochastic input of
Lemma 3.17 on both regimes (`section_8_2_stochastic_input_two_regimes`): for `ε X_s ≤ 1` the
mesoscale `r = ε^θ` in (8.21) and `E(ε) ≤ C ε^{β(d - s)}`, `s = (σ + d)/2`; for `ε X_s > 1` the
scale `r = 1/2` in (8.21) and `E(ε) ≤ C (ε X_s)^{d/2}`.

Difference of form (ra40 FORM 4): `X_σ = (X_s)₊^{max(σ, d/2)}` is built from the minimal scale `X_s` of
the stochastic input (F3 in `StochasticInput.lean`), and its constant goes into the constant `C` of
(8.13). -/
theorem theorem_8_3_random_of (h83 : theorem_8_3_statement) : theorem_8_3_random_statement := by
  intro d Λ hd hΛ δ hδ U hU hUc
  obtain ⟨δ₀, hδ₀, h83U⟩ := h83 d Λ hd U hU hUc
  obtain ⟨β₀, hβ₀, hinβ⟩ := section_8_2_stochastic_input_two_regimes d Λ hd hΛ
  -- the exponents
  obtain ⟨δ', hδ'⟩ : ∃ δ' : ℝ, δ' = min δ δ₀ := ⟨_, rfl⟩
  have hδ'0 : 0 < δ' := by rw [hδ']; exact lt_min hδ hδ₀
  have hδ'δ : δ' ≤ δ := by rw [hδ']; exact min_le_left _ _
  have hδ'δ₀ : δ' ≤ δ₀ := by rw [hδ']; exact min_le_right _ _
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = min β₀ 1 := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hbdef]; exact lt_min hβ₀ one_pos
  have hbβ : b ≤ β₀ := by rw [hbdef]; exact min_le_left _ _
  have hb1 : b ≤ 1 := by rw [hbdef]; exact min_le_right _ _
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = δ' / (4 + 2 * δ') := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by rw [hγdef]; positivity
  have hγ1 : γ ≤ 1 := by rw [hγdef, div_le_one (by positivity)]; linarith
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 3 + (2 + (d : ℝ)) / 2 := ⟨_, rfl⟩
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hK1 : 1 ≤ K := by rw [hKdef]; linarith
  refine ⟨b * γ / (4 * K), by positivity, fun σ hσ hσd t₀ t₁ ht₀ ht₀₁ ht₁ => ?_⟩
  -- the constants
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = (σ + d) / 2 := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hsdef]; linarith
  have hsd : s < d := by rw [hsdef]; linarith
  have hσs : σ ≤ s := by rw [hsdef]; linarith
  obtain ⟨C₀, hC₀, hinC⟩ := hinβ s hs0 hsd
  obtain ⟨C₁, hC₁, h83C⟩ := h83U δ' hδ'0 hδ'δ₀ t₀ t₁ ht₀ ht₀₁ ht₁
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = max σ ((d : ℝ) / 2) := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hmdef]; exact lt_max_of_lt_left hσ
  have hσm : σ ≤ m := by rw [hmdef]; exact le_max_left _ _
  have hdm : (d : ℝ) / 2 ≤ m := by rw [hmdef]; exact le_max_right _ _
  have hms : m ≤ s := by rw [hmdef]; exact max_le hσs (by rw [hsdef]; linarith)
  obtain ⟨C₂, hC₂def⟩ : ∃ C₂ : ℝ, C₂ = C₁ * (1 + (1 / 2 : ℝ) ^ (-K) * C₀) := ⟨_, rfl⟩
  have hC₂ : 0 < C₂ := by rw [hC₂def]; positivity
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = (2 * Real.exp 1 - 1) ^ (1 : ℝ)⁻¹ * C₀ ^ m := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    have : 1 < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [hκdef]
    exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos hC₀ _)
  refine ⟨C₁ * (1 + C₀) + C₂ + κ, by positivity, fun P hP => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  obtain ⟨X, hXos, hae⟩ := hinC P hP
  -- the random variable `X_σ = (X_s)₊^m`, `m = max(σ, d/2)`
  have hY : OsBound P (fun a => max (X a) 0) s C₀ := by
    obtain ⟨hm, hs, hθ, hint⟩ := hXos
    refine ⟨hm.max measurable_const, hs, hθ, ?_⟩
    have e : ∀ a, max (max (X a) 0) 0 = max (X a) 0 := fun a => max_eq_left (le_max_right _ _)
    simpa only [e] using hint
  have hYσ := (hY.rpow (fun a => le_max_right _ _) hm0).mono_exponent one_pos
    ((one_le_div hm0).2 hms)
  refine ⟨fun a => max (X a) 0 ^ m,
    hYσ.mono_scale (by rw [← hκdef]; nlinarith [mul_pos hC₁ (by linarith : (0 : ℝ) < 1 + C₀)]),
    fun a => Real.rpow_nonneg (le_max_right _ _) _, ?_⟩
  filter_upwards [hae] with a ha
  obtain ⟨hX1, φ, Dφ, hφ, hE⟩ := ha
  intro ε hε hε2 f G hf uε u h1 h2 h3 h4
  have hε1 : ε < 1 := by linarith
  have hV := volume_prod_Ioo_ne_top_of_subset_triadicCube hUc t₀ t₁
  have hsym := homogenizedMatrix_transpose hP hΛ0
  have hell : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ ((homogenizedMatrix P).mulVec ξ) ∧
      dot ξ ((homogenizedMatrix P).mulVec ξ) ≤ Λ * euclideanSq ξ := fun ξ =>
    ⟨euclideanSq_le_dot_homogenizedMatrix hP hΛ0 ξ, (homogenizedMatrix_dot_bounds hP hΛ0 ξ).2⟩
  have hX0 : 0 ≤ X a := by linarith
  have hXa : max (X a) 0 = X a := max_eq_left hX0
  simp only [hXa]
  obtain ⟨N, hNdef⟩ : ∃ N, N = parabolicSobolevNorm (U ×ˢ Ioo t₀ t₁) (ENNReal.ofReal (2 + δ))
      f.toFun f.grad G := ⟨_, rfl⟩
  rw [← hNdef]
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = ε ^ (b * γ / (4 * K) * ((d : ℝ) - σ)) + X a ^ m * ε ^ σ :=
    ⟨_, rfl⟩
  rw [← hQdef]
  have hQ0 : 0 ≤ ε ^ (b * γ / (4 * K) * ((d : ℝ) - σ)) := by positivity
  have hQ1 : 0 ≤ X a ^ m * ε ^ σ := by positivity
  -- the target in the form `C Q N`
  have hfin : ∀ c : ℝ, 0 ≤ c → c ≤ (C₁ * (1 + C₀) + C₂ + κ) * Q →
      ENNReal.ofReal c * N ≤ ENNReal.ofReal (C₁ * (1 + C₀) + C₂ + κ) * N * ENNReal.ofReal Q := by
    intro c _ hc
    rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hc) le_rfl
  by_cases hεX : ε * X a ≤ 1
  · -- the regime `ε X_s ≤ 1`: (8.21) with `r = ε^θ`
    have hθ0 : 0 < b * ((d : ℝ) - σ) / (4 * K) := by
      have : 0 < (d : ℝ) - σ := by linarith
      positivity
    have hθ1 : b * ((d : ℝ) - σ) / (4 * K) ≤ 1 := by
      rw [div_le_one (by positivity), hKdef]
      nlinarith [mul_le_mul_of_nonneg_right hb1 (by linarith : (0 : ℝ) ≤ (d : ℝ) - σ)]
    have hεr : ε ≤ ε ^ (b * ((d : ℝ) - σ) / (4 * K)) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hε hε1.le hθ1
    have hr1 : ε ^ (b * ((d : ℝ) - σ) / (4 * K)) < 1 := Real.rpow_lt_one hε.le hε1 hθ0
    have hf' := isParabolicW1pData_mono_exponent hV
      (ENNReal.ofReal_le_ofReal (by linarith : 2 + δ' ≤ 2 + δ)) hf
    have hmain := h83C a (homogenizedMatrix P) hsym hell φ Dφ hφ ε hε hε2 f G hf' uε u h1 h2
      h3 h4 _ hεr hr1
    have hN := parabolicSobolevNorm_mono_exponent (U ×ˢ Ioo t₀ t₁)
      (ENNReal.ofReal_le_ofReal (by linarith : 2 + δ' ≤ 2 + δ)) f.toFun f.grad G
    rw [← hNdef] at hN
    have hEa := (hE ε hε).1 hεX
    rw [hsdef] at hEa
    have hreal := rpow_add_rpow_neg_mul_le_of_rate (d := d) hε hε1.le hb0 hbβ hγ0 hγ1 hK1
      hσd.le hC₀.le
    rw [← hKdef, ← hγdef] at hmain
    refine hmain.trans ?_
    have hA : ENNReal.ofReal ((ε ^ (b * ((d : ℝ) - σ) / (4 * K))) ^ γ) +
        ENNReal.ofReal ((ε ^ (b * ((d : ℝ) - σ) / (4 * K))) ^ (-K)) *
          cauchyDirichletCorrectorError a (homogenizedMatrix P) ε φ Dφ ≤
        ENNReal.ofReal ((1 + C₀) * ε ^ (b * γ / (4 * K) * ((d : ℝ) - σ))) := by
      refine le_trans (add_le_add le_rfl (mul_le_mul' le_rfl hEa)) ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
        (by positivity)]
      exact ENNReal.ofReal_le_ofReal hreal
    calc ENNReal.ofReal C₁ *
          (ENNReal.ofReal ((ε ^ (b * ((d : ℝ) - σ) / (4 * K))) ^ γ) +
            ENNReal.ofReal ((ε ^ (b * ((d : ℝ) - σ) / (4 * K))) ^ (-K)) *
              cauchyDirichletCorrectorError a (homogenizedMatrix P) ε φ Dφ) *
          parabolicSobolevNorm (U ×ˢ Ioo t₀ t₁) (ENNReal.ofReal (2 + δ')) f.toFun f.grad G ≤
        ENNReal.ofReal C₁ *
          ENNReal.ofReal ((1 + C₀) * ε ^ (b * γ / (4 * K) * ((d : ℝ) - σ))) * N :=
          mul_le_mul' (mul_le_mul' le_rfl hA) hN
      _ = ENNReal.ofReal (C₁ * ((1 + C₀) * ε ^ (b * γ / (4 * K) * ((d : ℝ) - σ)))) * N := by
          rw [ENNReal.ofReal_mul hC₁.le]
      _ ≤ _ := by
          refine hfin _ (by positivity) ?_
          have hc : C₁ * (1 + C₀) ≤ C₁ * (1 + C₀) + C₂ + κ := by linarith
          have hq : ε ^ (b * γ / (4 * K) * ((d : ℝ) - σ)) ≤ Q := by rw [hQdef]; linarith
          calc C₁ * ((1 + C₀) * ε ^ (b * γ / (4 * K) * ((d : ℝ) - σ))) =
                (C₁ * (1 + C₀)) * ε ^ (b * γ / (4 * K) * ((d : ℝ) - σ)) := by ring
            _ ≤ (C₁ * (1 + C₀) + C₂ + κ) * Q :=
                mul_le_mul hc hq hQ0 (by positivity)
  · -- the regime `ε X_s > 1`: (8.21) with `r = 1/2` and `E(ε) ≤ C₀ (ε X_s)^{d/2}`
    replace hεX := lt_of_not_ge hεX
    have hf' := isParabolicW1pData_mono_exponent hV
      (ENNReal.ofReal_le_ofReal (by linarith : 2 + δ' ≤ 2 + δ)) hf
    have hmain := h83C a (homogenizedMatrix P) hsym hell φ Dφ hφ ε hε hε2 f G hf' uε u h1 h2
      h3 h4 (1 / 2) hε2 (by norm_num)
    have hN := parabolicSobolevNorm_mono_exponent (U ×ˢ Ioo t₀ t₁)
      (ENNReal.ofReal_le_ofReal (by linarith : 2 + δ' ≤ 2 + δ)) f.toFun f.grad G
    rw [← hNdef] at hN
    have hEa := (hE ε hε).2 hεX
    rw [← hKdef, ← hγdef] at hmain
    -- `(ε X_s)^{d/2} ≤ (ε X_s)^m = X_s^m ε^m ≤ X_s^m ε^σ`
    have hXm : (ε * X a) ^ ((d : ℝ) / 2) ≤ X a ^ m * ε ^ σ := by
      have e1 : (ε * X a) ^ m = X a ^ m * ε ^ m := by rw [Real.mul_rpow hε.le hX0, mul_comm]
      calc (ε * X a) ^ ((d : ℝ) / 2) ≤ (ε * X a) ^ m :=
            Real.rpow_le_rpow_of_exponent_le hεX.le hdm
        _ = X a ^ m * ε ^ m := e1
        _ ≤ X a ^ m * ε ^ σ := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hε hε1.le hσm) (by positivity)
    refine (hmain.trans (half_rpow_add_mul_le hC₁.le hC₀.le hγ0.le
      (Real.one_le_rpow hεX.le (by positivity)) hXm hEa hN)).trans (hfin _ (by positivity) ?_)
    have hc : C₂ ≤ C₁ * (1 + C₀) + C₂ + κ := by
      have : 0 ≤ C₁ * (1 + C₀) := by positivity
      linarith
    have hq : X a ^ m * ε ^ σ ≤ Q := by rw [hQdef]; linarith
    calc C₁ * (1 + (1 / 2 : ℝ) ^ (-K) * C₀) * (X a ^ m * ε ^ σ) = C₂ * (X a ^ m * ε ^ σ) := by
          rw [hC₂def]
      _ ≤ (C₁ * (1 + C₀) + C₂ + κ) * Q := mul_le_mul hc hq (by positivity) (by positivity)

end QSH
