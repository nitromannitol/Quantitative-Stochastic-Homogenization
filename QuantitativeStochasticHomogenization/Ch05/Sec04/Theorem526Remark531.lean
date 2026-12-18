import QuantitativeStochasticHomogenization.Ch05.Sec04.Proposition525Steps
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem526NearGaussianSum

/-!
# Theorem 5.26, step 9: Remark 5.31, uniformly

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Remark 5.31 (pp. 230–231): "for each `λ₂ < ∞` and `c > 0`, there exists a sufficiently large
scale `r₀` such that, for every `r ≥ r₀` and `z ∈ ℝ^d`,
`r^{-d/2} ∫_{□_r(z)} J₁^{(δ)}(·, r^η) = N(σ², λ₂, c)`", used in the proof of Theorem 5.26
(p. 233) on the trimmed cubes `□̃_{r^κ}(z)` at the inner scale `r^{η₁}`.

Proved here (`remark_5_31_uniform_526`), for the combinations `Σ_b λ_b J̄₁^{(δ)}(·, t, p_b, q_b)`
of (5.105):

* one variance `σ(λ)²` per combination, uniformly in `z` (`exists_isNearGaussian_comboBlock_526`:
  (5.106), `eventually_isNearGaussian_comboBlock`, with a single `σ` for all `λ₂`, `c` by
  `tendstoInDistribution_gaussianReal_of_isNearGaussian` and `IsNearGaussian.abs_sub_variance_le`);
* uniformly over `λ ∈ [-1, 1]^B`, by a finite net, Lemma 5.29 (i) for the block of `λ - λ'`
  (`exists_osBound_abs_comboIntegral_cube`) and Lemma 5.30 (erratum E-5.26-S2);
* at any scale `t ∈ [R^η, R^b]`, `b < 1`, by Lemma 5.29 (iii)
  (`exists_osBound_abs_comboIntegral_change`) and Lemma 5.30, as in the book's second sentence
  ("from the statement of Proposition 5.25 and ... Lemma 5.29(i)");
* on any `S` between `□_{R - R^β}(z)` and `□_R(z)`, `β < 1`, by Lemma 5.29 (ii)
  (`exists_smallCentered_comboIntegral_frame`) and Lemma 5.30 (the book: "by stationarity and
  Lemma 5.29(ii)"; the trimmed cubes of `TrimmedBlocks.lean` are such sets).

The variances are bounded on `[-1, 1]^B` (`IsNearGaussian.le_of_centeredOsBound_526`: a centered
`𝒪_s(θ)` variable that is `N(v, λ₁, c)` has `v ≤ 2c + 2θ²`).
-/

open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

namespace QSH

section General

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The variance of a centered bounded variable**: if `X = N(v, λ₁, c)` with `λ₁ > 0` and
`X = 𝒪_s(θ)` (centered), then `v ≤ 2c + 2θ²`. -/
theorem IsNearGaussian.le_of_centeredOsBound_526 [IsProbabilityMeasure P] {X : Ω → ℝ}
    {v L c s θ : ℝ} (h : IsNearGaussian P X v L c) (hL : 0 < L)
    (hX : CenteredOsBound P X s θ) : v ≤ 2 * c + 2 * θ ^ 2 := by
  have hθ : 0 < θ := hX.2.2.2.1
  set m : ℝ := min (L / 2) θ⁻¹ with hmdef
  have hm0 : 0 < m := lt_min (by linarith) (inv_pos.2 hθ)
  have hmL : m < L := (min_le_left _ _).trans_lt (by linarith)
  have hmθ : |m| * θ ≤ 1 := by
    rw [abs_of_pos hm0]
    calc m * θ ≤ θ⁻¹ * θ := mul_le_mul_of_nonneg_right (min_le_right _ _) hθ.le
      _ = 1 := inv_mul_cancel₀ hθ.ne'
  obtain ⟨-, hub⟩ := hX.log_integral_exp_le hmθ
  rw [Real.one_rpow, max_self, one_mul] at hub
  obtain ⟨-, hng⟩ := h m ⟨by linarith, hmL⟩
  have h1 := (abs_le.1 hng).1
  have hm2 : 0 < m ^ 2 := by positivity
  have key : (v / 2) * m ^ 2 ≤ (c + θ ^ 2) * m ^ 2 := by nlinarith
  have := le_of_mul_le_mul_right key hm2
  linarith

end General

section Combo

variable {d : ℕ} {Λ δ γ α σ θ C₀ : ℝ}

/-- The combination (5.105) is linear in its coefficients. -/
theorem comboIntegral_eq_add_sub_526 (P : Measure (CoefficientField d Λ))
    (W : LocalizedFamily d Λ δ γ α σ θ C₀) (t : ℝ) {n : ℕ} (c c' : Fin n → ℝ)
    (p q : Fin n → Vec d) (S : Set (Vec d)) (a : CoefficientField d Λ) :
    comboIntegral P W t c p q S a =
      comboIntegral P W t c' p q S a + comboIntegral P W t (c - c') p q S a := by
  unfold comboIntegral
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by simp only [Pi.sub_apply]; ring

/-- The combination (5.105) is homogeneous in its coefficients. -/
theorem comboIntegral_const_mul_526 (P : Measure (CoefficientField d Λ))
    (W : LocalizedFamily d Λ δ γ α σ θ C₀) (t : ℝ) {n : ℕ} (x : ℝ) (c : Fin n → ℝ)
    (p q : Fin n → Vec d) (S : Set (Vec d)) (a : CoefficientField d Λ) :
    comboIntegral P W t (fun k => x * c k) p q S a = x * comboIntegral P W t c p q S a := by
  unfold comboIntegral
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **(5.106) with one variance**: for a combination with `|c_k| ≤ 1`, there is `σ` such that,
for every `λ₂` and `c' > 0`, the blocks `r^{-d/2} ∫_{□_r(z)} Σ_k c_k J̄₁^{(δ)}(·, r^η)` are
`N(σ², λ₂, c')` for all large `r`, uniformly in `z`. -/
theorem exists_isNearGaussian_comboBlock_526 {s η : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hw : BlockWindow d s δ γ η) {C' : ℝ} (hc : LocalizationConstants d δ γ α σ θ C₀ C')
    (P : Measure (CoefficientField d Λ)) (hP : LawHypotheses P)
    (W : LocalizedFamily d Λ δ γ α σ θ C₀) (hW : IsLocalization P s δ γ α σ θ C₀ C' W)
    {n : ℕ} (c : Fin n → ℝ) (p q : Fin n → Vec d) (hc1 : ∀ k, |c k| ≤ 1)
    (hp : ∀ k, euclideanNorm (p k) < 1) (hq : ∀ k, euclideanNorm (q k) < 1) :
    ∃ ς : ℝ, ∀ L c' : ℝ, 0 < c' → ∀ᶠ r in atTop, ∀ z,
      IsNearGaussian P (comboBlock P W η c p q r z) (ς ^ 2) L c' := by
  have := hP.1
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨-, -, -, hσc, -, hθc, -, hC₀c, -⟩ := id hc
  have hbase := eventually_isNearGaussian_comboBlock hd hΛ hw hc P hP W hW c p q hc1 hp hq
  obtain ⟨ς, hς, -⟩ := tendstoInDistribution_gaussianReal_of_isNearGaussian (l := atTop)
    (P := fun _ : ℝ => P) (X := fun r => comboBlock P W η c p q r 0)
    (fun r => (measurable_comboBlock hΛ0 hσc hθc hC₀c W P η c p q r 0).aemeasurable)
    (fun L c' hc' => (hbase L c' hc').imp fun _ h => h.mono fun _ hr => hr 0)
  refine ⟨ς, fun L c' hc' => ?_⟩
  obtain ⟨σ', hσ'⟩ := hbase (max L 1) (c' / 3) (by positivity)
  filter_upwards [hσ', hς (max L 1) (c' / 3) (by positivity)] with r h1 h2 z
  have hv := (h1 0).abs_sub_variance_le h2 (lt_of_lt_of_le one_pos (le_max_right _ _))
  have e : ς ^ 2 + (σ' ^ 2 - ς ^ 2) = σ' ^ 2 := by ring
  have h3 : IsNearGaussian P (comboBlock P W η c p q r z) (ς ^ 2 + (σ' ^ 2 - ς ^ 2)) (max L 1)
      (c' / 3) := by
    rw [e]
    exact h1 z
  refine h3.of_add_variance.mono (le_max_left _ _) ?_
  linarith

end Combo

section Main

universe u

/-- **Lemma 5.30, in the form used for Remark 5.31**: for `λ₂ = L₀`, a variance bound `K` and
`c > 0` there is `τ > 0` such that adding a centered `𝒪_s(θ)` term, `θ ≤ τ`, to an `N(v, l, c₁)`
variable (`v ≤ K`, `c₁ ≤ c`, `l ≤ L₀`) gives an `N(v, l/2, c₁ + c/16)` variable. -/
theorem exists_isNearGaussian_add_small_526 {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2) (L₀ : ℝ)
    {K cc : ℝ} (hK : 0 ≤ K) (hcc : 0 < cc) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X₁ X₂ : Ω → ℝ) (v c₁ l θ₁ : ℝ), 0 ≤ c₁ → c₁ ≤ cc → 0 < l → l ≤ L₀ → 0 < θ₁ →
      θ₁ ≤ τ → v ≤ K → 0 ≤ v → Measurable X₁ → IsNearGaussian P X₁ v l c₁ →
      OsBound P X₂ s θ₁ → OsBound P (fun a => -X₂ a) s θ₁ → ∫ a, X₂ a ∂P = 0 →
      IsNearGaussian P (fun a => X₁ a + X₂ a) v (l / 2) (c₁ + cc / 16) := by
  obtain ⟨C5, hC5, h530⟩ := lemma_5_30.{u} hs1 hs2 L₀
  set A : ℝ := 1 + K + cc with hAdef
  have hA : 0 < A := by linarith
  set τ : ℝ := min (1 / 4) ((cc / (16 * C5 * A)) ^ 2) with hτdef
  have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
  have hsmall : ∀ θ' : ℝ, 0 < θ' → θ' ≤ τ → ∀ c' : ℝ, 0 ≤ c' → c' ≤ cc →
      C5 * Real.sqrt θ' * (1 + K + c') ≤ cc / 16 := by
    intro θ' hθ' hθτ c' hc0 hc1
    have h1 : Real.sqrt θ' ≤ cc / (16 * C5 * A) := by
      calc Real.sqrt θ' ≤ Real.sqrt ((cc / (16 * C5 * A)) ^ 2) :=
            Real.sqrt_le_sqrt (hθτ.trans (min_le_right _ _))
        _ = cc / (16 * C5 * A) := Real.sqrt_sq (by positivity)
    calc C5 * Real.sqrt θ' * (1 + K + c') ≤ C5 * (cc / (16 * C5 * A)) * A := by
          gcongr
          linarith
      _ = cc / 16 := by field_simp [hC5.ne', hA.ne']
  refine ⟨τ, hτ, ?_⟩
  intro Ω _ P _ X₁ X₂ v c₁ l θ₁ hc₀ hc₁ hl hlL hθ₁ hθτ hvK hv0 hX₁ h1 h2 h3 h4
  have hθ4 : θ₁ ≤ 1 / 4 := hθτ.trans (min_le_left _ _)
  have hsq : Real.sqrt θ₁ ≤ 1 / 2 := by
    calc Real.sqrt θ₁ ≤ Real.sqrt ((1 / 2) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  have h1' : IsNearGaussian P X₁ (Real.sqrt v ^ 2) l c₁ := by rwa [Real.sq_sqrt hv0]
  have h := h530 P X₁ X₂ (Real.sqrt v) c₁ l θ₁ hc₀ hlL hθ₁ (by linarith) hX₁ h1' h2 h3 h4
  rw [Real.sq_sqrt hv0] at h
  refine h.mono (by nlinarith [Real.sqrt_nonneg θ₁]) ?_
  have hle : C5 * Real.sqrt θ₁ * (1 + v + c₁) ≤ C5 * Real.sqrt θ₁ * (1 + K + c₁) := by
    have := Real.sqrt_nonneg θ₁
    gcongr
  linarith [hsmall θ₁ hθ₁ hθτ c₁ hc₀ hc₁]

variable {d : ℕ} {Λ δ γ α σ θ C₀ : ℝ}

/-- **Remark 5.31 on the cubes, uniformly in the combination** (erratum E-5.26-S2): one variance
`σ(λ)²` per combination `λ ∈ [-1, 1]^B`, bounded by some `K`, such that for every `λ₂` and `c > 0`
the blocks `r^{-d/2} ∫_{□_r(z)} Σ_k λ_k J̄₁^{(δ)}(·, r^η)` are `N(σ(λ)², λ₂, c)` for all large `r`,
uniformly in `z` and `λ`: a finite net `-1 + 2j/M`, Lemma 5.29 (i) for the block of
`(M/2)(λ - λ')` and Lemma 5.30. -/
theorem exists_isNearGaussian_comboBlock_uniform_526 {s η : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hw : BlockWindow d s δ γ η) {C' : ℝ} (hc : LocalizationConstants d δ γ α σ θ C₀ C')
    (P : Measure (CoefficientField d Λ)) (hP : LawHypotheses P)
    (W : LocalizedFamily d Λ δ γ α σ θ C₀) (hW : IsLocalization P s δ γ α σ θ C₀ C' W)
    {n : ℕ} (p q : Fin n → Vec d) (hp : ∀ k, euclideanNorm (p k) < 1)
    (hq : ∀ k, euclideanNorm (q k) < 1) :
    ∃ (ς : (Fin n → ℝ) → ℝ) (K : ℝ), 0 ≤ K ∧ (∀ e : Fin n → ℝ, (∀ k, |e k| ≤ 1) → ς e ^ 2 ≤ K) ∧
      ∀ L cc : ℝ, 0 < cc → ∀ᶠ R in atTop, ∀ (z : Vec d) (e : Fin n → ℝ), (∀ k, |e k| ≤ 1) →
        IsNearGaussian P (comboBlock P W η e p q R z) (ς e ^ 2) L cc := by
  have := hP.1
  have hs1 : 1 < s := hw.1
  have hs2 : s ≤ 2 := hw.2.1.le
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨-, -, -, hσc, -, hθc, -, hC₀c, -⟩ := id hc
  have hη0 : 0 < η := by linarith [hw.2.2.2.2.2.1]
  have hη1 : η < 1 := hw.2.2.2.2.2.2.2.trans (inv_lt_one_of_one_lt₀ (by linarith [hw.2.2.1]))
  obtain ⟨Cc, hCc, hcube⟩ := exists_osBound_abs_comboIntegral_cube hd hΛ hw hc
  obtain ⟨C9, hC9, hA9⟩ := exists_centeredOsBound_of_osBound_abs hs1 hs2
  -- one variance per combination
  have hex : ∀ e : Fin n → ℝ, ∃ ς : ℝ, (∀ k, |e k| ≤ 1) → ∀ L c' : ℝ, 0 < c' →
      ∀ᶠ r in atTop, ∀ z, IsNearGaussian P (comboBlock P W η e p q r z) (ς ^ 2) L c' := by
    intro e
    by_cases he : ∀ k, |e k| ≤ 1
    · obtain ⟨ς, hς⟩ := exists_isNearGaussian_comboBlock_526 hd hΛ hw hc P hP W hW e p q he hp hq
      exact ⟨ς, fun _ => hς⟩
    · exact ⟨0, fun h => absurd h he⟩
  choose ς hς using hex
  -- basic facts on the blocks
  have hRη : ∀ᶠ R : ℝ in atTop, 2 ≤ R ^ η := (tendsto_rpow_atTop hη0).eventually_ge_atTop 2
  have hR1 : ∀ᶠ R : ℝ in atTop, 1 ≤ R := eventually_ge_atTop 1
  have hI0 : ∀ (t : ℝ) (e : Fin n → ℝ) (S : Set (Vec d)), MeasurableSet S → volume S < ⊤ →
      ∫ a, comboIntegral P W t e p q S a ∂P = 0 := fun t e S hSm hS =>
    integral_comboIntegral hΛ0 hσc hθc hC₀c W P t e p q hSm hS
  have hmB : ∀ R z (e : Fin n → ℝ), Measurable (comboBlock P W η e p q R z) := fun R z e =>
    measurable_comboBlock hΛ0 hσc hθc hC₀c W P η e p q R z
  have hmeanB : ∀ R z (e : Fin n → ℝ), ∫ a, comboBlock P W η e p q R z a ∂P = 0 := by
    intro R z e
    unfold comboBlock
    rw [integral_const_mul, hI0 _ e _ (measurableSet_cube z R) (volume_cube_lt_top z R), mul_zero]
  have hRηR : ∀ R : ℝ, 1 ≤ R → R ^ η ≤ R := fun R hR => by
    simpa using Real.rpow_le_rpow_of_exponent_le hR hη1.le
  have hblock : ∀ R : ℝ, 1 ≤ R → 2 ≤ R ^ η → ∀ z (e : Fin n → ℝ), (∀ k, |e k| ≤ 1) →
      OsBound P (fun a => |comboBlock P W η e p q R z a|) s ((n + 1) * Cc) :=
    fun R hR hRe z e he => hcube P hP W hW e p q he hp hq R (R ^ η) hR hRe le_rfl (hRηR R hR) z
  -- the variances are bounded on the cube
  set Θ₀ : ℝ := C9 * ((n + 1) * Cc) with hΘ₀
  set K : ℝ := 2 + 2 * Θ₀ ^ 2 with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hK : ∀ e : Fin n → ℝ, (∀ k, |e k| ≤ 1) → ς e ^ 2 ≤ K := by
    intro e he
    obtain ⟨R, hR⟩ := ((hς e he 1 1 one_pos).and (hR1.and hRη)).exists
    have hcb : CenteredOsBound P (comboBlock P W η e p q R 0) s Θ₀ :=
      hA9 P _ _ (hmB R 0 e) (hblock R hR.2.1 hR.2.2 0 e he) (hmeanB R 0 e)
    have := (hR.1 0).le_of_centeredOsBound_526 one_pos hcb
    linarith
  refine ⟨ς, K, hK0, hK, fun L cc hcc => ?_⟩
  -- Lemma 5.30, in the form used below
  set L₀ : ℝ := 2 * max L 1 with hL₀def
  have hL₀ : 0 < L₀ := by positivity
  obtain ⟨τ, hτ, step⟩ := exists_isNearGaussian_add_small_526.{0} hs1 hs2 L₀ hK0 hcc
  -- the net
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * ((n + 1) * Cc) / τ)
  have hM0 : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
  have hM2 : (0 : ℝ) < 2 / M := div_pos two_pos hM0
  set θ₁ : ℝ := 2 / M * ((n + 1) * Cc) with hθ₁def
  have hθ₁ : 0 < θ₁ := mul_pos hM2 (by positivity)
  have hθ₁τ : θ₁ ≤ τ := by
    rw [hθ₁def, div_mul_eq_mul_div, div_le_iff₀ hM0]
    rw [div_lt_iff₀ hτ] at hM
    linarith
  obtain ⟨net, hnetdef⟩ : ∃ net : (Fin n → Fin (M + 1)) → Fin n → ℝ,
      ∀ j k, net j k = -1 + 2 * ((j k : ℕ) : ℝ) / M :=
    ⟨fun j k => -1 + 2 * ((j k : ℕ) : ℝ) / M, fun _ _ => rfl⟩
  have hnet : ∀ j k, |net j k| ≤ 1 := by
    intro j k
    have hj : ((j k : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.1 (j k).isLt
    have hj0 : (0 : ℝ) ≤ (j k : ℕ) := Nat.cast_nonneg _
    have h2 : 2 * ((j k : ℕ) : ℝ) / M ≤ 2 := by
      rw [div_le_iff₀ hM0]
      linarith
    have h3 : 0 ≤ 2 * ((j k : ℕ) : ℝ) / M := by positivity
    rw [hnetdef, abs_le]
    constructor <;> linarith
  obtain ⟨idx, hidxdef⟩ : ∃ idx : (Fin n → ℝ) → Fin n → Fin (M + 1),
      ∀ e k, ((idx e k : ℕ) : ℝ) = (min ⌊(e k + 1) * M / 2⌋₊ M : ℕ) :=
    ⟨fun e k => ⟨min ⌊(e k + 1) * M / 2⌋₊ M, Nat.lt_succ_of_le (min_le_right _ _)⟩,
      fun _ _ => rfl⟩
  have happrox : ∀ e : Fin n → ℝ, (∀ k, |e k| ≤ 1) →
      ∀ k, |(M : ℝ) / 2 * (e k - net (idx e) k)| ≤ 1 := by
    intro e he k
    have hek := abs_le.1 (he k)
    have hx0 : 0 ≤ (e k + 1) * M / 2 := by
      have : 0 ≤ e k + 1 := by linarith
      positivity
    have hxM : (e k + 1) * M / 2 ≤ ((M : ℕ) : ℝ) := by
      rw [div_le_iff₀ two_pos]
      nlinarith [hek.2]
    have hidx : ((idx e k : ℕ) : ℝ) = (⌊(e k + 1) * M / 2⌋₊ : ℝ) := by
      rw [hidxdef, min_eq_left (Nat.floor_le_of_le hxM)]
    have e1 : (M : ℝ) / 2 * (e k - net (idx e) k) =
        (e k + 1) * M / 2 - (⌊(e k + 1) * M / 2⌋₊ : ℝ) := by
      rw [hnetdef, hidx]
      field_simp
      ring
    rw [e1, abs_le]
    constructor
    · linarith [Nat.floor_le hx0]
    · linarith [Nat.lt_floor_add_one ((e k + 1) * M / 2)]
  -- the net points, then every combination
  have hnetNG : ∀ᶠ R in atTop, ∀ j : Fin n → Fin (M + 1), ∀ z,
      IsNearGaussian P (comboBlock P W η (net j) p q R z) (ς (net j) ^ 2) L₀ (cc / 16) :=
    Filter.eventually_all.2 fun j => hς (net j) (hnet j) L₀ (cc / 16) (by positivity)
  have hstep1 : ∀ᶠ R in atTop, ∀ z (e : Fin n → ℝ), (∀ k, |e k| ≤ 1) →
      IsNearGaussian P (comboBlock P W η e p q R z) (ς (net (idx e)) ^ 2) (L₀ / 2)
        (cc / 16 + cc / 16) := by
    filter_upwards [hnetNG, hR1, hRη] with R hN hR hRe z e he
    set e' := net (idx e) with he'
    set D : Fin n → ℝ := fun k => (M : ℝ) / 2 * (e k - e' k) with hDdef
    have hD : ∀ k, |D k| ≤ 1 := happrox e he
    have hdec : ∀ a, comboBlock P W η e p q R z a =
        comboBlock P W η e' p q R z a + 2 / M * comboBlock P W η D p q R z a := by
      intro a
      have hMM : (2 : ℝ) / M * (M / 2) = 1 := by field_simp
      have hsub : e - e' = fun k => 2 / M * D k := by
        funext k
        simp only [Pi.sub_apply, hDdef]
        rw [← mul_assoc, hMM, one_mul]
      unfold comboBlock
      rw [comboIntegral_eq_add_sub_526 P W _ e e', hsub, comboIntegral_const_mul_526]
      ring
    have hX₂ : OsBound P (fun a => |2 / M * comboBlock P W η D p q R z a|) s θ₁ := by
      have h := (hblock R hR hRe z D hD).const_mul hM2
      simpa only [abs_mul, abs_of_pos hM2, hθ₁def] using h
    have hm2 : Measurable fun a => 2 / M * comboBlock P W η D p q R z a :=
      (hmB R z D).const_mul _
    have h := step P (comboBlock P W η e' p q R z)
      (fun a => 2 / M * comboBlock P W η D p q R z a)
      (ς e' ^ 2) (cc / 16) L₀ θ₁ (by positivity) (by linarith) hL₀ le_rfl hθ₁ hθ₁τ
      (hK e' (hnet _)) (sq_nonneg _) (hmB R z e') (hN (idx e) z)
      (hX₂.of_le hm2 fun a => le_abs_self _) (hX₂.of_le hm2.neg fun a => neg_le_abs _)
      (by simp only [integral_const_mul, hmeanB, mul_zero])
    beta_reduce at h
    have e2 : (fun a => comboBlock P W η e' p q R z a + 2 / M * comboBlock P W η D p q R z a) =
        comboBlock P W η e p q R z := funext fun a => (hdec a).symm
    rwa [e2] at h
  -- the variances of nearby combinations are close
  have hvar : ∀ e : Fin n → ℝ, (∀ k, |e k| ≤ 1) →
      |ς e ^ 2 - ς (net (idx e)) ^ 2| ≤ 2 * (cc / 16 + (cc / 16 + cc / 16)) := by
    intro e he
    obtain ⟨R, h1, h2⟩ := (hstep1.and (hς e he (L₀ / 2) (cc / 16) (by positivity))).exists
    exact (h2 0).abs_sub_variance_le (h1 0 e he) (by positivity)
  filter_upwards [hstep1] with R h z e he
  have e1 : ς (net (idx e)) ^ 2 = ς e ^ 2 + (ς (net (idx e)) ^ 2 - ς e ^ 2) := by ring
  have h' := h z e he
  rw [e1] at h'
  refine h'.of_add_variance.mono ?_ ?_
  · have : L ≤ max L 1 := le_max_left _ _
    rw [hL₀def]
    linarith
  · have := hvar e he
    rw [abs_sub_comm] at this
    linarith

/-- Departure from the printed proof (erratum E-5.26-S2): Remark 5.31 (pp. 230–231) is used in the proof of
Theorem 5.26 (p. 233) for one combination `λ`; with the vector weights of the erratum the
combination `λ = (g_b(z, r))_b` varies with the cell, and the remark is needed uniformly over
`λ ∈ [-1, 1]^B`: a finite net, Lemma 5.29 (i) for the block of `λ - λ'` and Lemma 5.30
(`exists_isNearGaussian_comboBlock_uniform_526`).

**Remark 5.31, uniformly** in `z`, in the combination `λ ∈ [-1, 1]^B`, in the scale
`t ∈ [R^η, R^b]` (`b < 1`) and in the set `S`, `□_{R - R^β}(z) ⊆ S ⊆ □_R(z)` (`β < 1`): there is
`σ(λ)` such that, for every `λ₂` and `c > 0`, for all large `R`,
`R^{-d/2} ∫_S Σ_k λ_k J̄₁^{(δ)}(·, t, p_k, q_k) = N(σ(λ)², λ₂, c)`. The scale is changed by
Lemma 5.29 (iii) and the set by Lemma 5.29 (ii), each with Lemma 5.30. In the proof of
Theorem 5.26, `R = r^κ`, `t = r^{η₁} = R^{η₁/κ}` and `S` is the trimmed cube; `b(1 + δ) ≤ β` is
(5.121). -/
theorem remark_5_31_uniform_526 {s η b β : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hw : BlockWindow d s δ γ η) (hb : η ≤ b) (hb1 : b < 1) (hbβ : b * (1 + δ) ≤ β)
    (hβ1 : β < 1) {C' : ℝ} (hc : LocalizationConstants d δ γ α σ θ C₀ C')
    (P : Measure (CoefficientField d Λ)) (hP : LawHypotheses P)
    (W : LocalizedFamily d Λ δ γ α σ θ C₀) (hW : IsLocalization P s δ γ α σ θ C₀ C' W)
    {n : ℕ} (p q : Fin n → Vec d) (hp : ∀ k, euclideanNorm (p k) < 1)
    (hq : ∀ k, euclideanNorm (q k) < 1) :
    ∃ ς : (Fin n → ℝ) → ℝ, ∀ L cc : ℝ, 0 < cc → ∀ᶠ R in atTop, ∀ t : ℝ, R ^ η ≤ t →
      t ≤ R ^ b → ∀ (z : Vec d) (S : Set (Vec d)), MeasurableSet S →
      cube z (R - R ^ β) ⊆ S → S ⊆ cube z R → ∀ e : Fin n → ℝ, (∀ k, |e k| ≤ 1) →
        IsNearGaussian P (fun a => R ^ (-(d : ℝ) / 2) * comboIntegral P W t e p q S a)
          (ς e ^ 2) L cc := by
  have := hP.1
  have hs1 : 1 < s := hw.1
  have hs2 : s ≤ 2 := hw.2.1.le
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨-, -, -, hσc, -, hθc, -, hC₀c, -⟩ := id hc
  have hη0 : 0 < η := by linarith [hw.2.2.2.2.2.1]
  have hη1 : η < 1 := lt_of_le_of_lt hb hb1
  have hβ0 : 0 ≤ β := le_trans (mul_nonneg (by linarith) (by linarith [hw.2.2.1])) hbβ
  obtain ⟨ς, K, hK0, hK, hN⟩ :=
    exists_isNearGaussian_comboBlock_uniform_526 hd hΛ hw hc P hP W hW p q hp hq
  refine ⟨ς, fun L cc hcc => ?_⟩
  set L₀ : ℝ := 4 * max L 1 with hL₀def
  have hL₀ : 0 < L₀ := by positivity
  obtain ⟨τ, hτ, step⟩ := exists_isNearGaussian_add_small_526.{0} hs1 hs2 L₀ hK0 hcc
  obtain ⟨Ch, ε, hCh, hε, hchange⟩ := exists_osBound_abs_comboIntegral_change hd hΛ hw hb hb1 hc
  obtain ⟨Cf, hCf, hframe⟩ := exists_smallCentered_comboIntegral_frame hd hΛ hw hβ0 hβ1.le hc
  have hRη : ∀ᶠ R : ℝ in atTop, 2 ≤ R ^ η := (tendsto_rpow_atTop hη0).eventually_ge_atTop 2
  have hR1 : ∀ᶠ R : ℝ in atTop, 1 ≤ R := eventually_ge_atTop 1
  have hIint : ∀ (t : ℝ) (e : Fin n → ℝ) (S : Set (Vec d)), MeasurableSet S → volume S < ⊤ →
      Integrable (comboIntegral P W t e p q S) P := fun t e S hSm hS => by
    unfold comboIntegral
    exact integrable_finsetSum _ fun k _ =>
      (integrable_setIntegral_centeredJ1 hΛ0 hσc hθc hC₀c W P t (p k) (q k) hSm hS).const_mul _
  have hI0 : ∀ (t : ℝ) (e : Fin n → ℝ) (S : Set (Vec d)), MeasurableSet S → volume S < ⊤ →
      ∫ a, comboIntegral P W t e p q S a ∂P = 0 := fun t e S hSm hS =>
    integral_comboIntegral hΛ0 hσc hθc hC₀c W P t e p q hSm hS
  have hIm : ∀ (t : ℝ) (e : Fin n → ℝ) (S : Set (Vec d)), MeasurableSet S →
      Measurable (comboIntegral P W t e p q S) := fun t e S hSm =>
    measurable_comboIntegral hΛ0 hσc hθc hC₀c W P t e p q hSm
  have hmB : ∀ R z (e : Fin n → ℝ), Measurable (comboBlock P W η e p q R z) := fun R z e =>
    measurable_comboBlock hΛ0 hσc hθc hC₀c W P η e p q R z
  have hmeanB : ∀ R z (e : Fin n → ℝ), ∫ a, comboBlock P W η e p q R z a ∂P = 0 := by
    intro R z e
    unfold comboBlock
    rw [integral_const_mul, hI0 _ e _ (measurableSet_cube z R) (volume_cube_lt_top z R), mul_zero]
  -- the errors of the scale (Lemma 5.29 (iii)) and of the set (Lemma 5.29 (ii)) are small
  have hθ₂ : ∀ᶠ R : ℝ in atTop, (n + 1) * (Ch * R ^ (-ε)) < τ := by
    have h : Tendsto (fun R : ℝ => (n + 1) * (Ch * R ^ (-ε))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hε).const_mul Ch).const_mul ((n : ℝ) + 1)
    exact h.eventually (gt_mem_nhds hτ)
  have hθ₃ : ∀ᶠ R : ℝ in atTop, (n + 1) * Cf * R ^ (-((1 - β) / 2)) < τ := by
    have h : Tendsto (fun R : ℝ => (n + 1) * Cf * R ^ (-((1 - β) / 2))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < (1 - β) / 2)).const_mul
        (((n : ℝ) + 1) * Cf)
    exact h.eventually (gt_mem_nhds hτ)
  filter_upwards [hN L₀ (5 * cc / 16) (by positivity), hR1, hRη, hθ₂, hθ₃] with R h1 hR hRe hθ2
    hθ3 t ht1 ht2 z S hSm hS1 hS2 e he
  have hR0 : 0 < R := by linarith
  have ht0 : 2 ≤ t := hRe.trans ht1
  -- (ii) from `R^η` to `t` on the cube
  set D : CoefficientField d Λ → ℝ := fun a =>
    R ^ (-(d : ℝ) / 2) * comboIntegral P W t e p q (cube z R) a - comboBlock P W η e p q R z a
    with hDdef
  have hDm : Measurable D := ((hIm t e _ (measurableSet_cube z R)).const_mul _).sub (hmB R z e)
  have hD : OsBound P (fun a => |D a|) s ((n + 1) * (Ch * R ^ (-ε))) :=
    hchange P hP W hW e p q he hp hq R t hR hRe ht1 ht2 z
  have hD0 : ∫ a, D a ∂P = 0 := by
    show ∫ a, (R ^ (-(d : ℝ) / 2) * comboIntegral P W t e p q (cube z R) a -
      comboBlock P W η e p q R z a) ∂P = 0
    have hB : Integrable (comboBlock P W η e p q R z) P := by
      unfold comboBlock
      exact (hIint _ e _ (measurableSet_cube z R) (volume_cube_lt_top z R)).const_mul _
    rw [integral_sub ((hIint t e _ (measurableSet_cube z R) (volume_cube_lt_top z R)).const_mul _)
      hB, integral_const_mul, hI0 t e _ (measurableSet_cube z R) (volume_cube_lt_top z R),
      hmeanB, mul_zero, sub_zero]
  have hθ2pos : 0 < (n + 1) * (Ch * R ^ (-ε)) := by
    have := Real.rpow_pos_of_pos hR0 (-ε)
    positivity
  have h2 := step P (comboBlock P W η e p q R z) D (ς e ^ 2) (5 * cc / 16) L₀ _
    (by positivity) (by linarith) hL₀ le_rfl hθ2pos hθ2.le (hK e he)
    (sq_nonneg _) (hmB R z e) (h1 z e he) (hD.of_le hDm fun a => le_abs_self _)
    (hD.of_le hDm.neg fun a => neg_le_abs _) hD0
  have e2 : (fun a => comboBlock P W η e p q R z a + D a) =
      fun a => R ^ (-(d : ℝ) / 2) * comboIntegral P W t e p q (cube z R) a :=
    funext fun a => by simp only [hDdef]; ring
  beta_reduce at h2
  rw [e2] at h2
  -- (iii) from the cube to `S`
  have hβη : R ^ (β * η) ≤ t := by
    exact le_trans (Real.rpow_le_rpow_of_exponent_le hR (mul_le_of_le_one_left hη0.le hβ1.le))
      ht1
  have hβδ : t ≤ R ^ (β / (1 + δ)) := by
    refine ht2.trans (Real.rpow_le_rpow_of_exponent_le hR ?_)
    rw [le_div_iff₀ (by linarith [hw.2.2.1])]
    exact hbβ
  have hF := hframe P hP W hW e p q he hp hq R t hR ht0 hβη hβδ z S hSm hS1
  set F : CoefficientField d Λ → ℝ := fun a =>
    R ^ (-(d : ℝ) / 2) * comboIntegral P W t e p q (cube z R \ S) a with hFdef
  have hθ3pos : 0 < (n + 1) * Cf * R ^ (-((1 - β) / 2)) := by
    have := Real.rpow_pos_of_pos hR0 (-((1 - β) / 2))
    positivity
  have hnegneg : OsBound P (fun a => -(-F a)) s ((n + 1) * Cf * R ^ (-((1 - β) / 2))) := by
    simpa only [neg_neg] using hF.1
  have hF0 : ∫ a, -F a ∂P = 0 := by
    rw [integral_neg, neg_eq_zero]
    exact hF.2.2
  have h3 := step P (fun a => R ^ (-(d : ℝ) / 2) * comboIntegral P W t e p q (cube z R) a)
    (fun a => -F a) (ς e ^ 2) (5 * cc / 16 + cc / 16) (L₀ / 2) _ (by positivity)
    (by linarith) (by positivity) (by linarith) hθ3pos hθ3.le (hK e he) (sq_nonneg _)
    ((hIm t e _ (measurableSet_cube z R)).const_mul _) h2 hF.2.1 hnegneg hF0
  have e3 : (fun a => R ^ (-(d : ℝ) / 2) * comboIntegral P W t e p q (cube z R) a + -F a) =
      fun a => R ^ (-(d : ℝ) / 2) * comboIntegral P W t e p q S a := by
    funext a
    simp only [hFdef]
    rw [comboIntegral_eq_add_diff hΛ0 hσc hθc hC₀c W P t e p q (measurableSet_cube z R) hSm hS2
      (volume_cube_lt_top z R) a]
    ring
  beta_reduce at h3
  rw [e3] at h3
  refine h3.mono ?_ (by linarith)
  have : L ≤ max L 1 := le_max_left _ _
  rw [hL₀def]
  linarith

end Main

end QSH
