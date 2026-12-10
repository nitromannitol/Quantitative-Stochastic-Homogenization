import QuantitativeStochasticHomogenization.Ch05.Sec04.Proposition525InductionStationarity

/-!
# Proposition 5.25: Step 1 of the proof

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 5.25, Step 1, (5.108): for every large `r` there is `σ²(r) ∈ [0, C₀]` with
`r^{-d/2} ∫_{□_r(z)} J̄₁^{(δ)}(·, r^{η₁}) = N(σ²(r), λ₁, Cλ₁ + Cr^{-ε})` for every `z` and every
small `λ₁`.

* `comboBlock_add_latticeShift`: the `ℤ^d`-stationarity of the blocks, from the translation
  covariance of the localized energy and (P1);
* `IsNearGaussian.comp_measurePreserving`: the notation `N(σ², λ, c)` only depends on the law;
* the block at `z = 0` is `N(E[Y²], λ, Cλ)` by Lemmas 5.27 and 5.29 (i);
* for `z ∈ [0, 1)^d` the blocks at `z` and `0` differ by two frames of width `2`, which are
  small centered errors by Lemma 5.29 (ii) (`exists_smallCentered_comboIntegral_frame`), and
  Lemma 5.30 applies.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

noncomputable section

namespace QSH

/-! ### Step 1 -/

section StepOne

variable {d : ℕ} {Λ δ γ α σ θ C₀ : ℝ}

/-- `x² ≤ exp(2|x|)`. -/
private lemma sq_le_exp_two_abs (x : ℝ) : x ^ 2 ≤ Real.exp (2 * |x|) := by
  have h := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ 2 * |x|)
  have h2 : (2 * |x|) ^ 2 / 2 = 2 * x ^ 2 := by rw [mul_pow, sq_abs]; ring
  have := abs_nonneg x
  have := sq_nonneg x
  linarith

/-- `r^{d/2} (C r^{-d/2}) = C`. -/
private lemma rpow_half_mul_rpow_neg_half {r : ℝ} (hr : 0 < r) (C : ℝ) :
    r ^ ((d : ℝ) / 2) * (C * r ^ (-(d : ℝ) / 2)) = C := by
  rw [mul_left_comm, ← Real.rpow_add hr, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring,
    Real.rpow_zero, mul_one]

/-- **The block at the origin** is `O_s((n + 1) C)` by Lemma 5.29 (i): the bound of the block
of (5.106) uniformly in the scale. -/
private theorem osBound_abs_comboBlock_zero {s η : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hw : BlockWindow d s δ γ η) {C' : ℝ} (hc : LocalizationConstants d δ γ α σ θ C₀ C') :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ W : LocalizedFamily d Λ δ γ α σ θ C₀, IsLocalization P s δ γ α σ θ C₀ C' W →
      ∀ {n : ℕ} (c : Fin n → ℝ) (p q : Fin n → Vec d), (∀ k, |c k| ≤ 1) →
      (∀ k, euclideanNorm (p k) < 1) → (∀ k, euclideanNorm (q k) < 1) →
      ∀ r : ℝ, 1 ≤ r → 2 ≤ r ^ η →
      OsBound P (fun a => |comboBlock P W η c p q r 0 a|) s ((n + 1) * C) := by
  obtain ⟨C, hC, hCLT⟩ := blockCLT_holds d hd Λ s δ γ η hΛ hw α σ θ C₀ C' hc
  refine ⟨C, hC, fun P hP W hW n c p q hc1 hp hq r hr hrη => ?_⟩
  have := hP.1
  obtain ⟨-, -, -, hσ', -, hθ', -, hC₀', -⟩ := hc
  have hΛ0 : 0 ≤ Λ := by linarith
  have hr0 : 0 < r := by linarith
  have hη1 : η ≤ 1 := by
    obtain ⟨-, -, hδ, -, -, -, -, hη2⟩ := hw
    have : (1 + δ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have hrηr : r ^ η ≤ r := by
    simpa using Real.rpow_le_rpow_of_exponent_le hr hη1
  have hk : ∀ k, OsBound P (fun a => |r ^ ((d : ℝ) / 2) * centeredBlock P (familyJ1 W) a 0 r
      (r ^ η) (fun _ => 1) (p k) (q k)|) s C := by
    intro k
    have h := (hCLT P hP W hW r (r ^ η) hr hrη le_rfl hrηr 0 (p k) (q k) (hp k) (hq k)
      (fun _ => 1) measurable_const (by simp)).const_mul (Real.rpow_pos_of_pos hr0 ((d : ℝ) / 2))
    rw [rpow_half_mul_rpow_neg_half hr0] at h
    simpa only [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr0 ((d : ℝ) / 2))] using h
  have hsum : ∀ a, comboBlock P W η c p q r 0 a = ∑ k, c k * (r ^ ((d : ℝ) / 2) *
      centeredBlock P (familyJ1 W) a 0 r (r ^ η) (fun _ => 1) (p k) (q k)) := by
    intro a
    unfold comboBlock comboIntegral centeredBlock
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [one_mul]
    have e : r ^ (-(d : ℝ) / 2) = r ^ ((d : ℝ) / 2) * r ^ (-(d : ℝ)) := by
      rw [← Real.rpow_add hr0]
      congr 1
      ring
    rw [e]
    unfold centeredJ1
    ring
  have hm : Measurable (comboBlock P W η c p q r 0) :=
    (measurable_comboIntegral hΛ0 hσ' hθ' hC₀' W P _ c p q (measurableSet_cube 0 r)).const_mul _
  exact osBound_abs_sum_mul (P := P) (hw.1.le) hC hc1 hk hm hsum

/-- **Lemma 5.27 at the origin**: a centered `Y` with `|Y| ≤ O_s(θ)`, `s ≥ 1`, satisfies
`Y = N(E[Y²], λ, M³ C λ)` for `λ ≤ 1/M`, `M = 2(2e - 1)θ`, with `E[Y²] ≤ 2M²`. -/
private theorem exists_isNearGaussian_of_osBound :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Y : Ω → ℝ) (s θ : ℝ), 1 ≤ s → Measurable Y → OsBound P (fun ω => |Y ω|) s θ →
      ∫ ω, Y ω ∂P = 0 → ∃ σ' : ℝ, σ' ^ 2 ≤ 2 * (2 * ((2 * Real.exp 1 - 1) * θ)) ^ 2 ∧
        ∀ L, 0 < L → L ≤ 1 / (2 * ((2 * Real.exp 1 - 1) * θ)) →
          IsNearGaussian P Y (σ' ^ 2) L ((2 * ((2 * Real.exp 1 - 1) * θ)) ^ 3 * C * L) := by
  obtain ⟨C, hC, h27⟩ := lemma_5_27.{0}
  refine ⟨C, hC, fun P _ Y s θ hs hY hb h0 => ?_⟩
  have hθ := hb.scale_pos
  have he : 0 < 2 * Real.exp 1 - 1 := by
    have := Real.add_one_le_exp 1
    linarith
  have h1 := hb.mono_exponent one_pos hs
  rw [inv_one, Real.rpow_one] at h1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (2 * Real.exp 1 - 1) * θ := ⟨_, rfl⟩
  rw [← hT] at h1 ⊢
  have hT0 : 0 < T := by rw [hT]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * T := ⟨_, rfl⟩
  rw [← hM]
  have hM0 : 0 < M := by rw [hM]; positivity
  obtain ⟨hint, hle⟩ := h1.integrable_exp_and_integral_le_two fun ω => abs_nonneg _
  have e2 : ∀ ω, 2 * |Y ω / M| = T⁻¹ * |Y ω| := by
    intro ω
    rw [abs_div, abs_of_pos hM0, hM]
    field_simp
  have hX : Measurable fun ω => Y ω / M := hY.div_const M
  have hint' : Integrable (fun ω => Real.exp (2 * |Y ω / M|)) P := by simpa only [e2] using hint
  have hle' : ∫ ω, Real.exp (2 * |Y ω / M|) ∂P ≤ 2 := by simpa only [e2] using hle
  have h0' : ∫ ω, Y ω / M ∂P = 0 := by rw [integral_div, h0, zero_div]
  have hN := h27 P (fun ω => Y ω / M) hX hint' hle' h0'
  have hv0 : 0 ≤ ∫ ω, (Y ω / M) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have hv2 : ∫ ω, (Y ω / M) ^ 2 ∂P ≤ 2 :=
    (integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _) hint'
      (Eventually.of_forall fun ω => sq_le_exp_two_abs _)).trans hle'
  refine ⟨M * Real.sqrt (∫ ω, (Y ω / M) ^ 2 ∂P), ?_, fun L hL hLM => ?_⟩
  · rw [mul_pow, Real.sq_sqrt hv0]
    have := mul_le_mul_of_nonneg_left hv2 (sq_nonneg M)
    linarith
  · have hML : M * L ≤ 1 := by
      rw [le_div_iff₀ hM0] at hLM
      linarith
    have h := (hN (M * L) (by positivity) hML).const_mul M
    rw [abs_of_pos hM0, mul_div_cancel_left₀ L hM0.ne'] at h
    have e3 : (fun ω => M * (Y ω / M)) = Y := by
      funext ω
      field_simp
    rw [e3] at h
    rw [mul_pow, Real.sq_sqrt hv0]
    convert h using 1
    ring

/-- The cubes `□_{r - r^β}(z')` and `□_{r - r^β}(0)` lie in `□_r(z') ∩ □_r(0)` for
`z' ∈ [0, 1)^d` and `r^β ≥ 2`. -/
private lemma cube_sub_subset_inter {z' : Vec d} (hz : ∀ i, 0 ≤ z' i ∧ z' i < 1) {r b : ℝ}
    (hb : 2 ≤ b) :
    cube z' (r - b) ⊆ cube z' r ∩ cube 0 r ∧ cube 0 (r - b) ⊆ cube z' r ∩ cube 0 r := by
  refine ⟨fun x hx => ⟨fun i => ?_, fun i => ?_⟩, fun x hx => ⟨fun i => ?_, fun i => ?_⟩⟩
  · have h := abs_lt.mp (hx i)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · have h := abs_lt.mp (hx i)
    have := hz i
    simp only [Pi.zero_apply, sub_zero]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · have h := abs_lt.mp (hx i)
    have := hz i
    simp only [Pi.zero_apply, sub_zero] at h
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · have h := abs_lt.mp (hx i)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- **Step 1 of the proof of Proposition 5.25, (5.108)**: for the combination of `n` localized
energies with `|c_k| ≤ 1` and `|p_k|, |q_k| < 1`, there are `C, ε, C₀, λ₀` such that, for every
large `r`, there is `σ` with `σ² ≤ C₀` and `r^{-d/2} ∫_{□_r(z)} J̄₁^{(δ)}(·, r^η) =
N(σ², λ₁, Cλ₁ + Cr^{-ε})` for every `z` and `λ₁ ∈ (0, λ₀]`. -/
theorem exists_isNearGaussian_comboBlock_stepOne {s η : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hw : BlockWindow d s δ γ η) {C' : ℝ} (hc : LocalizationConstants d δ γ α σ θ C₀ C')
    (n : ℕ) :
    ∃ C ε D l₀ : ℝ, 0 < C ∧ 0 < ε ∧ 0 < l₀ ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ W : LocalizedFamily d Λ δ γ α σ θ C₀, IsLocalization P s δ γ α σ θ C₀ C' W →
      ∀ (c : Fin n → ℝ) (p q : Fin n → Vec d), (∀ k, |c k| ≤ 1) →
      (∀ k, euclideanNorm (p k) < 1) → (∀ k, euclideanNorm (q k) < 1) →
      ∀ᶠ r in atTop, ∃ σ' : ℝ, σ' ^ 2 ≤ D ∧ ∀ l, 0 < l → l ≤ l₀ → ∀ z,
        IsNearGaussian P (comboBlock P W η c p q r z) (σ' ^ 2) l (C * l + C * r ^ (-ε)) := by
  obtain ⟨hs1, hs2', hδ, -, -, hη12, -, hη2⟩ := id hw
  have hs2 : s ≤ 2 := hs2'.le
  have hη0 : 0 < η := by linarith
  have h1δ : 0 < 1 + δ := by linarith
  have hηδ : η * (1 + δ) < 1 := by
    have := mul_lt_mul_of_pos_right hη2 h1δ
    rwa [inv_mul_cancel₀ h1δ.ne'] at this
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (1 + η * (1 + δ)) / 2 := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hβ1 : β < 1 := by rw [hβ]; linarith
  have hηβ : η * (1 + δ) ≤ β := by rw [hβ]; linarith
  obtain ⟨CB, hCB, hB⟩ := osBound_abs_comboBlock_zero hd hΛ hw hc
  obtain ⟨Cfr, hCfr, hFR⟩ := exists_smallCentered_comboIntegral_frame hd hΛ hw hβ0.le hβ1.le hc
  obtain ⟨C27, hC27, h27⟩ := exists_isNearGaussian_of_osBound
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * ((2 * Real.exp 1 - 1) * ((n + 1) * CB)) := ⟨_, rfl⟩
  have he : 0 < 2 * Real.exp 1 - 1 := by
    have := Real.add_one_le_exp 1
    linarith
  have hM0 : 0 < M := by rw [hM]; positivity
  obtain ⟨K, hK, h30⟩ := lemma_5_30.{0} hs1 hs2 (1 / M)
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ, Cf = 2 * ((n + 1) * Cfr) := ⟨_, rfl⟩
  have hCf0 : 0 < Cf := by rw [hCf]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (1 - β) / 4 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; linarith
  refine ⟨2 * M ^ 3 * C27 + K * (2 + 2 * M ^ 2) * Real.sqrt Cf, ε, 2 * M ^ 2,
    min (1 / (2 * M)) (1 / (2 * M ^ 3 * C27)), by positivity, hε0,
    lt_min (by positivity) (by positivity), fun P hP W hW c p q hc1 hp hq => ?_⟩
  have := hP.1
  obtain ⟨-, -, -, hσ', -, hθ', -, hC₀', -⟩ := hc
  have hΛ0 : 0 ≤ Λ := by linarith
  have hYm : ∀ r z, Measurable (comboBlock P W η c p q r z) := fun r z =>
    (measurable_comboIntegral hΛ0 hσ' hθ' hC₀' W P _ c p q (measurableSet_cube z r)).const_mul _
  have hlim : Tendsto (fun r : ℝ => Cf * r ^ (-((1 - β) / 2))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < (1 - β) / 2)).const_mul Cf
  filter_upwards [eventually_ge_atTop 1, (tendsto_rpow_atTop hη0).eventually_ge_atTop 2,
    (tendsto_rpow_atTop hβ0).eventually_ge_atTop 2,
    hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with r hr1 hrη hrβ hrθ
  have hr0 : 0 < r := by linarith
  have hrθ' : Cf * r ^ (-((1 - β) / 2)) ≤ 1 / 4 := hrθ
  -- the block at the origin
  have hb0 := hB P hP W hW c p q hc1 hp hq r hr1 hrη
  have hmean : ∀ z, ∫ a, comboBlock P W η c p q r z a ∂P = 0 := fun z => by
    unfold comboBlock
    rw [integral_const_mul, integral_comboIntegral hΛ0 hσ' hθ' hC₀' W P _ c p q
      (measurableSet_cube z r) (volume_cube_lt_top z r), mul_zero]
  obtain ⟨σ', hσD, hσN⟩ := h27 P _ s _ hs1.le (hYm r 0) hb0 (hmean 0)
  rw [← hM] at hσD hσN
  refine ⟨σ', hσD, fun l hl hll z => ?_⟩
  have hl1 : 2 * l ≤ 1 / M := by
    have h := hll.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h
    rw [le_div_iff₀ hM0]
    linarith
  have hlc : 2 * M ^ 3 * C27 * l ≤ 1 := by
    have h := hll.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hY0 := hσN (2 * l) (by positivity) hl1
  -- the decomposition `z = k + z'`, `z' ∈ [0, 1)^d`
  obtain ⟨k, hk⟩ : ∃ k : LatticeIndex d, k = fun i => ⌊z i⌋ := ⟨_, rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z' : Vec d, z' = z - latticeShift k := ⟨_, rfl⟩
  have hzz : z = latticeShift k + z' := by rw [hz']; abel
  have hz'i : ∀ i, 0 ≤ z' i ∧ z' i < 1 := fun i => by
    have e : z' i = z i - ⌊z i⌋ := by simp [hz', hk, latticeShift]
    rw [e]
    exact ⟨by linarith [Int.floor_le (z i)], by linarith [Int.lt_floor_add_one (z i)]⟩
  -- the two frames
  set S' := cube z' r ∩ cube 0 r with hS'
  have hS'm : MeasurableSet S' := (measurableSet_cube z' r).inter (measurableSet_cube 0 r)
  obtain ⟨hsub1, hsub2⟩ := cube_sub_subset_inter hz'i (r := r) hrβ
  have hβη : r ^ (β * η) ≤ r ^ η :=
    Real.rpow_le_rpow_of_exponent_le hr1 (mul_le_of_le_one_left hη0.le hβ1.le)
  have hηβ' : r ^ η ≤ r ^ (β / (1 + δ)) :=
    Real.rpow_le_rpow_of_exponent_le hr1 ((le_div_iff₀ h1δ).2 hηβ)
  have hE1 := hFR P hP W hW c p q hc1 hp hq r (r ^ η) hr1 hrη hβη hηβ' z' S' hS'm hsub1
  have hE2 := hFR P hP W hW c p q hc1 hp hq r (r ^ η) hr1 hrη hβη hηβ' 0 S' hS'm hsub2
  have hE := SmallCentered.sub hs1.le hE1 hE2
  have hθe : (n + 1) * Cfr * r ^ (-((1 - β) / 2)) + (n + 1) * Cfr * r ^ (-((1 - β) / 2)) =
      Cf * r ^ (-((1 - β) / 2)) := by rw [hCf]; ring
  rw [hθe] at hE
  have hdec : ∀ a, comboBlock P W η c p q r z' a = comboBlock P W η c p q r 0 a +
      (r ^ (-(d : ℝ) / 2) * comboIntegral P W (r ^ η) c p q (cube z' r \ S') a -
        r ^ (-(d : ℝ) / 2) * comboIntegral P W (r ^ η) c p q (cube 0 r \ S') a) := by
    intro a
    unfold comboBlock
    rw [comboIntegral_eq_add_diff hΛ0 hσ' hθ' hC₀' W P _ c p q (measurableSet_cube z' r) hS'm
      Set.inter_subset_left (volume_cube_lt_top z' r) a,
      comboIntegral_eq_add_diff hΛ0 hσ' hθ' hC₀' W P _ c p q (measurableSet_cube 0 r) hS'm
      Set.inter_subset_right (volume_cube_lt_top 0 r) a]
    ring
  -- Lemma 5.30
  have hθpos : 0 < Cf * r ^ (-((1 - β) / 2)) := by positivity
  have hc0 : 0 ≤ M ^ 3 * C27 * (2 * l) := by positivity
  have hN : IsNearGaussian P (comboBlock P W η c p q r z') (σ' ^ 2)
      ((1 - Real.sqrt (Cf * r ^ (-((1 - β) / 2)))) * (2 * l))
      (M ^ 3 * C27 * (2 * l) + K * Real.sqrt (Cf * r ^ (-((1 - β) / 2))) *
        (1 + σ' ^ 2 + M ^ 3 * C27 * (2 * l))) := by
    have h := h30 P (comboBlock P W η c p q r 0) _ σ' _ (2 * l) _ hc0 hl1 hθpos (by linarith)
      (hYm r 0) hY0 hE.1 hE.2.1 hE.2.2
    convert h using 1
    funext a
    exact hdec a
  -- stationarity
  have hT : MeasurePreserving (translate (latticeShift k)) P P :=
    ⟨measurable_translateCoefficient _, hP.2.1 k⟩
  have hNz : IsNearGaussian P (comboBlock P W η c p q r z) (σ' ^ 2)
      ((1 - Real.sqrt (Cf * r ^ (-((1 - β) / 2)))) * (2 * l))
      (M ^ 3 * C27 * (2 * l) + K * Real.sqrt (Cf * r ^ (-((1 - β) / 2))) *
        (1 + σ' ^ 2 + M ^ 3 * C27 * (2 * l))) := by
    convert hN.comp_measurePreserving hT (hYm r z') using 1
    funext a
    rw [hzz, comboBlock_add_latticeShift hΛ0 hσ' hθ' hC₀' W hP]
  -- the parameters
  have hsq : Real.sqrt (Cf * r ^ (-((1 - β) / 2))) = Real.sqrt Cf * r ^ (-ε) := by
    rw [Real.sqrt_mul hCf0.le, Real.sqrt_eq_rpow (r ^ _), ← Real.rpow_mul hr0.le, hε]
    congr 2
    ring
  have hsq2 : Real.sqrt (Cf * r ^ (-((1 - β) / 2))) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hrθ'
  rw [hsq] at hNz hsq2
  refine hNz.mono ?_ ?_
  · have := mul_le_mul_of_nonneg_right hsq2 hl.le
    linarith
  · have hσ0 : 0 ≤ σ' ^ 2 := sq_nonneg σ'
    have hKr : 0 ≤ K * (Real.sqrt Cf * r ^ (-ε)) := by positivity
    have e6 : K * (Real.sqrt Cf * r ^ (-ε)) * (1 + σ' ^ 2 + M ^ 3 * C27 * (2 * l)) ≤
        K * (Real.sqrt Cf * r ^ (-ε)) * (2 + 2 * M ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hKr
    have e7 : 0 ≤ K * (2 + 2 * M ^ 2) * Real.sqrt Cf * l := by positivity
    have e8 : 0 ≤ 2 * M ^ 3 * C27 * r ^ (-ε) := by positivity
    have e9 : K * (Real.sqrt Cf * r ^ (-ε)) * (2 + 2 * M ^ 2) =
        K * (2 + 2 * M ^ 2) * Real.sqrt Cf * r ^ (-ε) := by ring
    linarith

end StepOne

end QSH
