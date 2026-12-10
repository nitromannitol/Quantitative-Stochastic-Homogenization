import QuantitativeStochasticHomogenization.Ch05.Sec04.Proposition525InductionDecomposition
import QuantitativeStochasticHomogenization.Ch05.Sec04.Proposition525InductionInitialization

/-!
# Proposition 5.25: the statement (5.106) for the blocks of a finite combination

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 5.25, Steps 1-4. For a finite combination `∑ₖ cₖ J̄₁^{(δ)}(·, pₖ, qₖ)` with
`|cₖ| ≤ 1` and `|pₖ|, |qₖ| < 1`, the blocks `r^{-d/2} ∫_{□_r(z)} ∑ₖ cₖ J̄₁^{(δ)}(·, r^{η₁}, pₖ, qₖ)`
satisfy (5.106): for every `λ₂ > 0` and `c > 0` there is `σ` with
`r^{-d/2} ∫_{□_r(z)} … = N(σ², λ₂, c)` for all large `r`, uniformly in `z`.

* `exists_blockDecomposition_comboBlock_double`: the decomposition (5.116)-(5.117) of Step 3
  (`□_{2r}` into `2^d` cubes `□_r`), with the errors `C r^{-ε}`;
* `exists_blockDecomposition_comboBlock_window`: the decomposition of Step 2 (`□_R`,
  `R ∈ [r₀^γ/2, r₀^γ]`, into `⌊R/r₀⌋^d` cubes of side close to `r₀`), with `γ > 1` chosen as in
  (5.110);
* `eventually_isNearGaussian_comboBlock`: (5.106), from Step 1
  (`exists_isNearGaussian_comboBlock_stepOne`), the initialization of Step 2
  (`nearGaussianWindow_initialization`) and the induction of Steps 3-4
  (`eventually_isNearGaussian_of_scale_induction`).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ δ γ α σ θ C₀ : ℝ}

/-- `C r^a ≤ r^b` for all large `r` when `a < b`. -/
private theorem eventually_const_mul_rpow_le {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ r : ℝ in atTop, C * r ^ a ≤ r ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop C,
    eventually_gt_atTop 0] with r hr hr0
  calc C * r ^ a ≤ r ^ (b - a) * r ^ a :=
        mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hr0.le a)
    _ = r ^ b := by rw [← Real.rpow_add hr0, sub_add_cancel]

/-- In the window of Lemma 5.29, `η (1 + δ) < 1`. -/
theorem BlockWindow.mul_one_add_lt_one {s η : ℝ} (hw : BlockWindow d s δ γ η) :
    η * (1 + δ) < 1 := by
  have hδ : 0 < 1 + δ := by linarith [hw.2.2.1]
  have h := mul_lt_mul_of_pos_right hw.2.2.2.2.2.2.2 hδ
  rwa [inv_mul_cancel₀ hδ.ne'] at h

/-- **The decomposition (5.116)-(5.117) of Step 3**: for `r` large, the block of the scale `2r` is
`2^{-d/2}` times the sum of `2^d` independent blocks, each close to the block of the scale `r`, up
to errors `O_s((n + 1) C r^{-ε})`. -/
theorem exists_blockDecomposition_comboBlock_double {s η : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hw : BlockWindow d s δ γ η) {C' : ℝ} (hc : LocalizationConstants d δ γ α σ θ C₀ C') :
    ∃ C ε R₀ : ℝ, 0 < C ∧ 0 < ε ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ W : LocalizedFamily d Λ δ γ α σ θ C₀, IsLocalization P s δ γ α σ θ C₀ C' W →
      ∀ {n : ℕ} (c : Fin n → ℝ) (p q : Fin n → Vec d), (∀ k, |c k| ≤ 1) →
      (∀ k, euclideanNorm (p k) < 1) → (∀ k, euclideanNorm (q k) < 1) →
      ∀ r, R₀ ≤ r → ∀ z : Vec d, BlockDecomposition P (comboBlock P W η c p q) (2 ^ d) s
        ((n + 1) * C * r ^ (-ε)) (2 * r) r z := by
  have hη : 0 < η := by linarith [hw.2.2.2.2.2.1]
  have hδ1 : 0 < 1 + δ := by linarith [hw.2.2.1]
  have ha1 := hw.mul_one_add_lt_one
  obtain ⟨a, hadef⟩ : ∃ a, a = η * (1 + δ) := ⟨_, rfl⟩
  rw [← hadef] at ha1
  have ha0 : 0 < a := by rw [hadef]; positivity
  obtain ⟨β, hβdef⟩ : ∃ β, β = (1 + a) / 2 := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by rw [hβdef]; linarith
  have hβ1 : β ≤ 1 := by rw [hβdef]; linarith
  have hηa : η < a := by
    rw [hadef]
    have := mul_lt_mul_of_pos_left (by linarith [hw.2.2.1] : (1 : ℝ) < 1 + δ) hη
    linarith
  have hb : η ≤ (1 + η) / 2 := by linarith
  have hb1 : (1 + η) / 2 < 1 := by linarith
  obtain ⟨K, ε, hK, hε, hD⟩ := exists_blockDecomposition_comboBlock hd hΛ hw hβ0 hβ1 hβ0 hβ1
    hb hb1 hc
  have hβδ : η < β / (1 + δ) := by
    rw [lt_div_iff₀ hδ1, ← hadef]
    linarith
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
    (((tendsto_rpow_atTop hη).eventually_ge_atTop 2).and
    ((eventually_const_mul_rpow_le (by linarith : η < (1 + η) / 2) (2 ^ η)).and
    ((eventually_const_mul_rpow_le hβδ (2 ^ η)).and
    (eventually_const_mul_rpow_le (by linarith : a < β) (4 * 2 ^ a + 4))))))
  refine ⟨K * (Real.sqrt (2 ^ d) + 3), min ((1 - β) / 2) ε, R₀, by positivity,
    lt_min (by linarith) hε, fun P hP W hW n c p q hc1 hp hq r hr z => ?_⟩
  obtain ⟨hr1, hr2, hr4, hr7, hr8⟩ := hR₀ r hr
  have hr0 : 0 < r := by linarith
  have e2r : (2 * r) ^ η = 2 ^ η * r ^ η := Real.mul_rpow (by norm_num) hr0.le
  have hrη : r ^ η ≤ (2 * r) ^ η := Real.rpow_le_rpow hr0.le (by linarith) hη.le
  have hrβη : r ^ (β * η) ≤ (2 * r) ^ η :=
    (Real.rpow_le_rpow_of_exponent_le hr1 (mul_le_of_le_one_left hη.le hβ1)).trans hrη
  have htw : 2 * trimWidth δ ((2 * r) ^ η) ≤ r ^ β := by
    have e : ((2 * r) ^ η) ^ (1 + δ) = 2 ^ a * r ^ a := by
      rw [← Real.rpow_mul (by positivity), ← hadef, Real.mul_rpow (by norm_num) hr0.le]
    have h1 : 1 ≤ r ^ a := Real.one_le_rpow hr1 ha0.le
    simp only [trimWidth, localizationOuterRadius, e]
    linarith
  have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have hBD := hD P hP W hW c p q hc1 hp hq r r 2 (by norm_num) hr1 hr2 (by rw [h2]; exact hrη)
    (by rw [h2, e2r]; exact hr4) le_rfl (by rw [h2]; exact hrβη) (by rw [h2, e2r]; exact hr7)
    (by rw [h2]; exact htw) (by rw [h2]; exact hrβη) (by rw [h2, e2r]; exact hr7)
    (by rw [sub_self]; positivity) z
  rw [h2] at hBD
  refine hBD.mono ?_
  have hx : r ^ (-((1 - β) / 2)) ≤ r ^ (-min ((1 - β) / 2) ε) :=
    Real.rpow_le_rpow_of_exponent_le hr1 (neg_le_neg (min_le_left _ _))
  have hy : r ^ (-ε) ≤ r ^ (-min ((1 - β) / 2) ε) :=
    Real.rpow_le_rpow_of_exponent_le hr1 (neg_le_neg (min_le_right _ _))
  have hM := Real.rpow_nonneg hr0.le (-min ((1 - β) / 2) ε)
  have hn : (0 : ℝ) ≤ n + 1 := by positivity
  have hS := Real.sqrt_nonneg ((2 : ℝ) ^ d)
  have k1 := mul_le_mul_of_nonneg_left hx (mul_nonneg (mul_nonneg hn hK.le) hS)
  have k2 := mul_le_mul_of_nonneg_left hx (mul_nonneg hn hK.le)
  have k3 := mul_le_mul_of_nonneg_left hy (mul_nonneg hn hK.le)
  have k4 := mul_nonneg (mul_nonneg hn hK.le) hM
  rw [sub_self, zero_div, add_zero]
  linarith

/-- **The decomposition of Step 2**: there is `γ > 1` such that, for `r₀` large and
`R ∈ [r₀^γ/2, r₀^γ]`, the block of the scale `R` is `m^{-1/2}` times the sum of `m = ⌊R/r₀⌋^d`
independent blocks, each close to a block of the scale `r₀`, up to errors
`O_s((n + 1) C r₀^{-ε})`. -/
theorem exists_blockDecomposition_comboBlock_window {s η : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hw : BlockWindow d s δ γ η) {C' : ℝ} (hc : LocalizationConstants d δ γ α σ θ C₀ C') :
    ∃ C ε γ' R₀ : ℝ, 0 < C ∧ 0 < ε ∧ 1 < γ' ∧ ∀ P : Measure (CoefficientField d Λ),
      LawHypotheses P → ∀ W : LocalizedFamily d Λ δ γ α σ θ C₀,
      IsLocalization P s δ γ α σ θ C₀ C' W →
      ∀ {n : ℕ} (c : Fin n → ℝ) (p q : Fin n → Vec d), (∀ k, |c k| ≤ 1) →
      (∀ k, euclideanNorm (p k) < 1) → (∀ k, euclideanNorm (q k) < 1) →
      ∀ r₀, R₀ ≤ r₀ → ∀ R ∈ Set.Icc (r₀ ^ γ' / 2) (r₀ ^ γ'), ∀ z : Vec d,
        ∃ m : ℕ, 1 ≤ m ∧ BlockDecomposition P (comboBlock P W η c p q) m s
          ((n + 1) * C * r₀ ^ (-ε)) R r₀ z := by
  have hη : 0 < η := by linarith [hw.2.2.2.2.2.1]
  have hδ1 : 0 < 1 + δ := by linarith [hw.2.2.1]
  have ha1 := hw.mul_one_add_lt_one
  obtain ⟨a, hadef⟩ : ∃ a, a = η * (1 + δ) := ⟨_, rfl⟩
  rw [← hadef] at ha1
  have ha0 : 0 < a := by rw [hadef]; positivity
  have hηa : η < a := by
    rw [hadef]
    have := mul_lt_mul_of_pos_left (by linarith [hw.2.2.1] : (1 : ℝ) < 1 + δ) hη
    linarith
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  -- the exponents: `γ = 1 + g`, `b = γη`, `β_A = (1 + γa)/2`, `β_B = 1 - g/2`
  obtain ⟨g, hgdef⟩ : ∃ g, g = (1 - a) / (8 * d) := ⟨_, rfl⟩
  have h8d : (0 : ℝ) < 8 * d := by linarith
  have hg0 : 0 < g := by rw [hgdef]; exact div_pos (by linarith) h8d
  have hgd : g * d = (1 - a) / 8 := by
    rw [hgdef, div_mul_eq_mul_div, div_eq_div_iff h8d.ne' (by norm_num)]
    ring
  have hg16 : g ≤ (1 - a) / 16 := by
    have := mul_le_mul_of_nonneg_left hd2 hg0.le
    linarith
  obtain ⟨x, hxdef⟩ : ∃ x, x = (1 + g) * a := ⟨_, rfl⟩
  have hga : g * a ≤ g := mul_le_of_le_one_right hg0.le ha1.le
  have hx1 : x ≤ a + g := by rw [hxdef]; linarith
  have hx0 : 0 < x := by rw [hxdef]; positivity
  obtain ⟨βA, hβAdef⟩ : ∃ βA, βA = (1 + x) / 2 := ⟨_, rfl⟩
  obtain ⟨βB, hβBdef⟩ : ∃ βB, βB = 1 - g / 2 := ⟨_, rfl⟩
  have hβA0 : 0 ≤ βA := by rw [hβAdef]; linarith
  have hβA1 : βA ≤ 1 := by rw [hβAdef]; linarith
  have hβB0 : 0 ≤ βB := by rw [hβBdef]; linarith
  have hβB1 : βB ≤ 1 := by rw [hβBdef]; linarith
  have hb : η ≤ (1 + g) * η := by nlinarith
  have hb1 : (1 + g) * η < 1 := by
    have := mul_lt_mul_of_pos_left hηa (by linarith : (0 : ℝ) < 1 + g)
    rw [← hxdef] at this
    linarith
  obtain ⟨K, ε, hK, hε, hD⟩ := exists_blockDecomposition_comboBlock hd hΛ hw hβA0 hβA1 hβB0
    hβB1 hb hb1 hc
  have hηδ : ∀ β, x ≤ β → (1 + g) * η ≤ β / (1 + δ) := fun β hβ => by
    rw [le_div_iff₀ hδ1, show (1 + g) * η * (1 + δ) = x by rw [hxdef, hadef]; ring]
    exact hβ
  have hAδ := hηδ βA (by rw [hβAdef]; linarith)
  have hBδ := hηδ βB (by rw [hβBdef]; linarith)
  obtain ⟨e1, he1def⟩ : ∃ e1, e1 = (1 - βA) / 2 - g * d / 2 := ⟨_, rfl⟩
  have he1 : 0 < e1 := by rw [he1def, hgd, hβAdef]; linarith
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
    (((tendsto_rpow_atTop hη).eventually_ge_atTop 2).and
    (((tendsto_rpow_atTop hg0).eventually_ge_atTop 4).and
    ((eventually_const_mul_rpow_le (by rw [hβBdef]; linarith : 1 - g < βB) 4).and
    (eventually_const_mul_rpow_le (by rw [hβAdef]; linarith : x < βA) 8)))))
  obtain ⟨εs, hεsdef⟩ : ∃ εs, εs = min (min e1 ((1 - βB) / 2)) (min ε g) := ⟨_, rfl⟩
  have hεs : 0 < εs := by
    rw [hεsdef]
    exact lt_min (lt_min he1 (by rw [hβBdef]; linarith)) (lt_min hε hg0)
  refine ⟨7 * K, εs, 1 + g, R₀, by positivity, hεs, by linarith, fun P hP W hW n c p q hc1 hp hq
    r₀ hr₀ R hR z => ?_⟩
  obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ := hR₀ r₀ hr₀
  have hr0 : 0 < r₀ := by linarith
  have hpow : r₀ ^ (1 + g) = r₀ * r₀ ^ g := by rw [Real.rpow_add hr0, Real.rpow_one]
  have hrg : 0 < r₀ ^ g := Real.rpow_pos_of_pos hr0 g
  have h2R : 2 * r₀ ≤ R := by
    have := mul_le_mul_of_nonneg_left hr3 hr0.le
    linarith [hR.1]
  have hR0 : 0 < R := by linarith
  -- the number of tiles per side
  obtain ⟨N, hNdef⟩ : ∃ N, N = ⌊R / r₀⌋₊ := ⟨_, rfl⟩
  have hN1 : (N : ℝ) ≤ R / r₀ := by rw [hNdef]; exact Nat.floor_le (by positivity)
  have hN2 : R / r₀ < N + 1 := by rw [hNdef]; exact Nat.lt_floor_add_one _
  have hRr : r₀ ^ g / 2 ≤ R / r₀ := by
    rw [le_div_iff₀ hr0]
    nlinarith [hR.1]
  have hR2 : 2 ≤ R / r₀ := by rw [le_div_iff₀ hr0]; linarith
  have hNlow : r₀ ^ g / 4 ≤ N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hNpos : 0 < N := by exact_mod_cast hN0
  have hN1' : (1 : ℝ) ≤ N := by linarith
  have hNR : (N : ℝ) * (R / N) = R := mul_div_cancel₀ R hN0.ne'
  have hρr : r₀ ≤ R / N := by
    rw [le_div_iff₀ hN0]
    have h := (le_div_iff₀ hr0).mp hN1
    linarith
  have hρ0 : 0 < R / N := by linarith
  have hρ1 : 1 ≤ R / N := by linarith
  have hρR : R / N ≤ R := div_le_self hR0.le hN1'
  have hdiff1 : R / N - r₀ ≤ r₀ / N := by
    rw [sub_le_iff_le_add, div_le_iff₀ hN0, add_mul, div_mul_cancel₀ r₀ hN0.ne']
    rw [div_lt_iff₀ hr0] at hN2
    linarith
  have hdiff2 : r₀ / N ≤ 4 * r₀ ^ (1 - g) := by
    calc r₀ / N ≤ r₀ / (r₀ ^ g / 4) := div_le_div_of_nonneg_left hr0.le (by positivity) hNlow
      _ = 4 * r₀ ^ (1 - g) := by
        rw [div_div_eq_mul_div, Real.rpow_sub hr0, Real.rpow_one]
        ring
  -- the heat scale `R^η`
  have hRle : R ≤ r₀ ^ (1 + g) := hR.2
  have F1 : r₀ ^ η ≤ R ^ η := Real.rpow_le_rpow hr0.le (by linarith) hη.le
  have F2 : R ^ η ≤ r₀ ^ ((1 + g) * η) := by
    rw [Real.rpow_mul hr0.le]
    exact Real.rpow_le_rpow hR0.le hRle hη.le
  have F3 : ∀ β, 0 ≤ β → β ≤ 1 → (R / N) ^ (β * η) ≤ R ^ η := fun β _ hβ1 =>
    (Real.rpow_le_rpow_of_exponent_le hρ1 (mul_le_of_le_one_left hη.le hβ1)).trans
      (Real.rpow_le_rpow hρ0.le hρR hη.le)
  have F4 : ∀ β, 0 ≤ β → (1 + g) * η ≤ β / (1 + δ) → R ^ η ≤ (R / N) ^ (β / (1 + δ)) :=
    fun β hβ0 hβ => F2.trans ((Real.rpow_le_rpow_of_exponent_le hr1 hβ).trans
      (Real.rpow_le_rpow hr0.le hρr (div_nonneg hβ0 hδ1.le)))
  have F5 : 2 * trimWidth δ (R ^ η) ≤ (R / N) ^ βA := by
    have e : (R ^ η) ^ (1 + δ) = R ^ a := by rw [← Real.rpow_mul hR0.le, ← hadef]
    have h1 : R ^ a ≤ r₀ ^ x := by
      rw [hxdef, Real.rpow_mul hr0.le]
      exact Real.rpow_le_rpow hR0.le hRle ha0.le
    have h2 : 1 ≤ r₀ ^ x := Real.one_le_rpow hr1 hx0.le
    have h3 : r₀ ^ βA ≤ (R / N) ^ βA := Real.rpow_le_rpow hr0.le hρr hβA0
    simp only [trimWidth, localizationOuterRadius, e]
    linarith
  have F6 : R / N - r₀ ≤ (R / N) ^ βB :=
    hdiff1.trans (hdiff2.trans (hr4.trans (Real.rpow_le_rpow hr0.le hρr hβB0)))
  have hBD := hD P hP W hW c p q hc1 hp hq r₀ (R / N) N hNpos hr1 hr2 (by rw [hNR]; exact F1)
    (by rw [hNR]; exact F2) hρr (by rw [hNR]; exact F3 βA hβA0 hβA1)
    (by rw [hNR]; exact F4 βA hβA0 hAδ) (by rw [hNR]; exact F5)
    (by rw [hNR]; exact F3 βB hβB0 hβB1) (by rw [hNR]; exact F4 βB hβB0 hBδ) F6 z
  rw [hNR] at hBD
  refine ⟨N ^ d, Nat.one_le_pow _ _ hNpos, hBD.mono ?_⟩
  -- the error
  have hM := Real.rpow_nonneg hr0.le (-εs)
  have hle : ∀ e, εs ≤ e → r₀ ^ (-e) ≤ r₀ ^ (-εs) := fun e he =>
    Real.rpow_le_rpow_of_exponent_le hr1 (neg_le_neg he)
  have T1 : Real.sqrt ((N : ℝ) ^ d) * (R / N) ^ (-((1 - βA) / 2)) ≤ r₀ ^ (-εs) := by
    have hNg : (N : ℝ) ≤ r₀ ^ g := by
      have : R / r₀ ≤ r₀ ^ g := by
        rw [div_le_iff₀ hr0, mul_comm, ← hpow]
        exact hRle
      linarith
    have hs : Real.sqrt ((N : ℝ) ^ d) ≤ r₀ ^ (g * d / 2) := by
      rw [show g * d / 2 = (g * d) * (1 / 2) by ring, Real.rpow_mul hr0.le,
        Real.rpow_mul_natCast hr0.le, ← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt (pow_le_pow_left₀ hN0.le hNg d)
    have hρs : (R / N) ^ (-((1 - βA) / 2)) ≤ r₀ ^ (-((1 - βA) / 2)) :=
      Real.rpow_le_rpow_of_nonpos hr0 hρr (by rw [hβAdef]; linarith)
    calc Real.sqrt ((N : ℝ) ^ d) * (R / N) ^ (-((1 - βA) / 2))
        ≤ r₀ ^ (g * d / 2) * r₀ ^ (-((1 - βA) / 2)) :=
          mul_le_mul hs hρs (Real.rpow_nonneg hρ0.le _) (Real.rpow_nonneg hr0.le _)
      _ = r₀ ^ (-e1) := by rw [← Real.rpow_add hr0, he1def]; congr 1; ring
      _ ≤ r₀ ^ (-εs) := hle e1 (by rw [hεsdef]; exact (min_le_left _ _).trans (min_le_left _ _))
  have T2 : (R / N) ^ (-((1 - βB) / 2)) ≤ r₀ ^ (-εs) :=
    (Real.rpow_le_rpow_of_nonpos hr0 hρr (by rw [hβBdef]; linarith)).trans
      (hle _ (by rw [hεsdef]; exact (min_le_left _ _).trans (min_le_right _ _)))
  have T3 : r₀ ^ (-ε) ≤ r₀ ^ (-εs) :=
    hle ε (by rw [hεsdef]; exact (min_le_right _ _).trans (min_le_left _ _))
  have T4 : (R / N - r₀) / r₀ ≤ 4 * r₀ ^ (-εs) := by
    have hg : r₀ ^ (-g) ≤ r₀ ^ (-εs) :=
      hle g (by rw [hεsdef]; exact (min_le_right _ _).trans (min_le_right _ _))
    have e : 4 * r₀ ^ (1 - g) / r₀ = 4 * r₀ ^ (-g) := by
      have hr0' := hr0.ne'
      have hrg' := hrg.ne'
      rw [Real.rpow_sub hr0, Real.rpow_one, Real.rpow_neg hr0.le]
      field_simp
    calc (R / N - r₀) / r₀ ≤ 4 * r₀ ^ (1 - g) / r₀ :=
          div_le_div_of_nonneg_right (hdiff1.trans hdiff2) hr0.le
      _ = 4 * r₀ ^ (-g) := e
      _ ≤ 4 * r₀ ^ (-εs) := by linarith
  have hn : (0 : ℝ) ≤ (n + 1) * K := mul_nonneg (by positivity) hK.le
  have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add T1 T2) T3) T4) hn
  linarith

/-- **Proposition 5.25, (5.106) for the blocks of a finite combination**: under (P1)-(P2), for a
localization `W` of the energy, coefficients `|cₖ| ≤ 1` and `|pₖ|, |qₖ| < 1`, for every `λ₂` and
every `c > 0` there is `σ` such that, for all large `r` and every `z`,
`r^{-d/2} ∫_{□_r(z)} ∑ₖ cₖ J̄₁^{(δ)}(·, r^{η₁}, pₖ, qₖ) = N(σ², λ₂, c)`. -/
theorem eventually_isNearGaussian_comboBlock {s η : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hw : BlockWindow d s δ γ η) {C' : ℝ} (hc : LocalizationConstants d δ γ α σ θ C₀ C')
    (P : Measure (CoefficientField d Λ)) (hP : LawHypotheses P)
    (W : LocalizedFamily d Λ δ γ α σ θ C₀) (hW : IsLocalization P s δ γ α σ θ C₀ C' W)
    {n : ℕ} (c : Fin n → ℝ) (p q : Fin n → Vec d) (hc1 : ∀ k, |c k| ≤ 1)
    (hp : ∀ k, euclideanNorm (p k) < 1) (hq : ∀ k, euclideanNorm (q k) < 1) :
    ∀ L c' : ℝ, 0 < c' → ∃ σ' : ℝ, ∀ᶠ r in atTop, ∀ z,
      IsNearGaussian P (comboBlock P W η c p q r z) (σ' ^ 2) L c' := by
  have := hP.1
  have hs1 : 1 < s := hw.1
  have hs2 : s ≤ 2 := hw.2.1.le
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨-, -, -, hσ', -, hθ', -, hC₀', -⟩ := id hc
  have hY : ∀ r z, Measurable (comboBlock P W η c p q r z) := fun r z =>
    measurable_comboBlock hΛ0 hσ' hθ' hC₀' W P η c p q r z
  -- Step 1
  obtain ⟨C1, ε1, D, l₀, hC1, hε1, hl₀, h1⟩ := exists_isNearGaussian_comboBlock_stepOne hd hΛ hw
    hc n
  -- Step 2
  obtain ⟨C2, ε2, γ', R₂, hC2, hε2, hγ', h2⟩ :=
    exists_blockDecomposition_comboBlock_window hd hΛ hw hc
  have hinit := nearGaussianWindow_initialization hs1 hs2 hY
    ⟨C1, ε1, D, l₀, hC1, hε1, hl₀, h1 P hP W hW c p q hc1 hp hq⟩
    ⟨(n + 1) * C2, ε2, γ', by positivity, hε2, hγ',
      eventually_atTop.mpr ⟨R₂, fun r₀ hr₀ => h2 P hP W hW c p q hc1 hp hq r₀ hr₀⟩⟩
  -- Steps 3 and 4
  obtain ⟨C3, ε3, R₃, hC3, hε3, h3⟩ := exists_blockDecomposition_comboBlock_double hd hΛ hw hc
  exact eventually_isNearGaussian_of_scale_induction hs1 hs2 hY
    (Nat.le_self_pow (by omega) 2)
    ⟨(n + 1) * C3, ε3, R₃, by positivity, hε3, fun r hr z => h3 P hP W hW c p q hc1 hp hq r hr z⟩
    hinit

end QSH
