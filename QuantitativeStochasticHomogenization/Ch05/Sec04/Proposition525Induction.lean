import QuantitativeStochasticHomogenization.Ch05.Sec04.NearGaussianAlgebra

/-!
# Proposition 5.25: the induction over scales, Steps 3 and 4

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 5.25, Steps 3 and 4, (5.107) and (5.115)-(5.117), and the conclusion (5.106).

The renormalization argument is stated here for an abstract family of centered blocks `Y r z`
(in the proof, `Y r z = r^{-d/2} ∫_{□_r(z)} J̄₁^{(δ)}(·, r^{η₁})`, (5.105)-(5.106)), indexed by the
scale `r` and the center `z`:

* `NearGaussianWindow P Y r₁ σ² λ₁ c` is the statement `A(r₁, σ², λ₁, c)` of (5.107): every block
  at a scale `r ∈ [r₁/2, r₁]` is `N(σ², λ₁, c)`;
* `BlockDecomposition P Y m s θ R r z` is the decomposition (5.116)-(5.117) of the block `Y R z`
  into `m^{-1/2}` times the sum of `m` independent variables (the integrals over the trimmed
  cubes), each within a centered `O_s(θ)` of a block of scale `r`, with a centered `O_s(θ)` error;
* `isNearGaussian_of_blockDecomposition` is one renormalization step: Lemma 5.30, then
  Lemma 5.28, then Lemma 5.30 again; `nearGaussianWindow_double_le` is the induction step (5.115);
* `eventually_isNearGaussian_of_scale_induction` is Step 4: from the initialization of Step 2
  ((5.109): `A(r₁, σ², λ₁, Cλ₁ + C r₁^{-ε})` for every large `r₁`, every small `λ₁` and some
  `σ² ≤ C₀`) and the decomposition with errors `C r^{-ε}`, for every `λ₂` and `c > 0` there is `σ`
  with every block of every large scale `N(σ², λ₂, c)`, which is (5.106).

The window `[r₁/2, r₁]` is doubled to `[r₁, 2r₁]` at each step, so the windows cover all large
scales. The parameter `λ₁` grows by the factor `√m (1 - θ^{1/2})² > 1` at each step (`m ≥ 2`,
`θ^{1/2} ≤ 1/8`) until it reaches `λ₂`, and the errors `θ_k = C (2^k r₁/2)^{-ε}` are summable, so
that `c` increases by at most `C r₁^{-ε/2}` in total.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

noncomputable section

namespace QSH

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]

/-- **A small centered error**: `X ≤ O_s(θ)`, `-X ≤ O_s(θ)` and `E[X] = 0`, the hypothesis on the
perturbation `X₂` in Lemma 5.30. -/
def SmallCentered (P : Measure Ω) (X : Ω → ℝ) (s θ : ℝ) : Prop :=
  OsBound P X s θ ∧ OsBound P (fun ω => -X ω) s θ ∧ ∫ ω, X ω ∂P = 0

theorem SmallCentered.mono {P : Measure Ω} {X : Ω → ℝ} {s θ θ' : ℝ}
    (h : SmallCentered P X s θ) (hθ : θ ≤ θ') : SmallCentered P X s θ' :=
  ⟨h.1.mono_scale hθ, h.2.1.mono_scale hθ, h.2.2⟩

/-- **The statement `A(r₁, σ², λ₁, c)` of (5.107)**: for every scale `r ∈ [r₁/2, r₁]` and every
center `z`, the block `Y r z` is `N(σ², λ₁, c)`. -/
def NearGaussianWindow {Z : Type v} (P : Measure Ω) (Y : ℝ → Z → Ω → ℝ) (r₁ w l c : ℝ) :
    Prop :=
  ∀ r ∈ Set.Icc (r₁ / 2) r₁, ∀ z, IsNearGaussian P (Y r z) w l c

theorem NearGaussianWindow.mono {Z : Type v} {P : Measure Ω} {Y : ℝ → Z → Ω → ℝ}
    {r₁ w l c l' c' : ℝ} (h : NearGaussianWindow P Y r₁ w l c) (hl : l' ≤ l) (hc : c ≤ c') :
    NearGaussianWindow P Y r₁ w l' c' := fun r hr z => (h r hr z).mono hl hc

/-- **The decomposition (5.116)-(5.117)** of the block `Y R z` into `m` blocks of scale `r`: there
are `m` independent measurable variables `T i` (the integrals over the trimmed cubes, normalized),
each within a small centered error `O_s(θ)` of a block `Y r (w i)` of scale `r`, and the block
`Y R z` is within a small centered error `O_s(θ)` of `m^{-1/2} ∑ T i`. In Step 3, `R = 2r` and
`m = 2^d`; in Step 2, `r = r₀` and `m` is the number of cubes of side about `r₀` in `□_R`. -/
def BlockDecomposition {Z : Type v} (P : Measure Ω) (Y : ℝ → Z → Ω → ℝ) (m : ℕ) (s θ R r : ℝ)
    (z : Z) : Prop :=
  ∃ (T : Fin m → Ω → ℝ) (w : Fin m → Z), iIndepFun T P ∧ (∀ i, Measurable (T i)) ∧
    (∀ i, SmallCentered P (fun ω => T i ω - Y r (w i) ω) s θ) ∧
    SmallCentered P (fun ω => Y R z ω - (Real.sqrt m)⁻¹ * ∑ i, T i ω) s θ

theorem BlockDecomposition.mono {Z : Type v} {P : Measure Ω} {Y : ℝ → Z → Ω → ℝ} {m : ℕ}
    {s θ θ' R r : ℝ} {z : Z} (h : BlockDecomposition P Y m s θ R r z) (hθ : θ ≤ θ') :
    BlockDecomposition P Y m s θ' R r z := by
  obtain ⟨T, w, hind, hTm, hT, hE⟩ := h
  exact ⟨T, w, hind, hTm, fun i => (hT i).mono hθ, hE.mono hθ⟩

/-- **One renormalization step** of the proof of Proposition 5.25 ((5.111) and (5.115)): fix `λ₂`;
there is `K` such that, if every block of scale `r` is `N(σ², λ₁, c)` with `λ₁ ≤ λ₂`, and `Y R z`
decomposes into `m` blocks of scale `r` with errors `O_s(θ)`, `θ ≤ 1/2`, then `Y R z` is
`N(σ², (1 - θ^{1/2}) min(λ₂, √m (1 - θ^{1/2}) λ₁), c₂)` with `c₁ = c + Kθ^{1/2}(1 + σ² + c)` and
`c₂ = c₁ + Kθ^{1/2}(1 + σ² + c₁)`: Lemma 5.30 for each trimmed block, Lemma 5.28 for their
normalized sum, and Lemma 5.30 for `Y R z`. -/
theorem isNearGaussian_of_blockDecomposition {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2) (l₂ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P : Measure Ω) [IsProbabilityMeasure P] {Z : Type v}
      (Y : ℝ → Z → Ω → ℝ) (m : ℕ) (σ l c θ R r : ℝ) (z : Z), (∀ r z, Measurable (Y r z)) →
      0 ≤ c → l ≤ l₂ → 0 < θ → θ ≤ 1 / 2 → BlockDecomposition P Y m s θ R r z →
      (∀ w, IsNearGaussian P (Y r w) (σ ^ 2) l c) →
      IsNearGaussian P (Y R z) (σ ^ 2)
        ((1 - Real.sqrt θ) * min l₂ (Real.sqrt m * ((1 - Real.sqrt θ) * l)))
        ((c + K * Real.sqrt θ * (1 + σ ^ 2 + c)) +
          K * Real.sqrt θ * (1 + σ ^ 2 + (c + K * Real.sqrt θ * (1 + σ ^ 2 + c)))) := by
  obtain ⟨K, hK, h30⟩ := lemma_5_30.{u} hs1 hs2 l₂
  refine ⟨K, hK, fun P _ Z Y m σ l c θ R r z hY hc hl hθ hθ2 hdec hA => ?_⟩
  obtain ⟨T, w, hind, hTm, hTs, hE⟩ := hdec
  have hT : ∀ i, IsNearGaussian P (T i) (σ ^ 2) ((1 - Real.sqrt θ) * l)
      (c + K * Real.sqrt θ * (1 + σ ^ 2 + c)) := by
    intro i
    have h := h30 P (Y r (w i)) (fun ω => T i ω - Y r (w i) ω) σ c l θ hc hl hθ hθ2
      (hY _ _) (hA (w i)) (hTs i).1 (hTs i).2.1 (hTs i).2.2
    have e : (fun ω => Y r (w i) ω + (T i ω - Y r (w i) ω)) = T i := by
      funext ω
      ring
    rwa [e] at h
  have hS := (lemma_5_28 hind hTm hT).mono (min_le_right l₂ _) le_rfl
  have hc₁ : 0 ≤ c + K * Real.sqrt θ * (1 + σ ^ 2 + c) := by positivity
  have hSm : Measurable fun ω => (Real.sqrt m)⁻¹ * ∑ i, T i ω :=
    (Finset.measurable_sum _ fun i _ => hTm i).const_mul _
  have h := h30 P (fun ω => (Real.sqrt m)⁻¹ * ∑ i, T i ω)
    (fun ω => Y R z ω - (Real.sqrt m)⁻¹ * ∑ i, T i ω) σ _ _ θ hc₁ (min_le_left _ _)
    hθ hθ2 hSm hS hE.1 hE.2.1 hE.2.2
  have e : (fun ω => (Real.sqrt m)⁻¹ * ∑ i, T i ω +
      (Y R z ω - (Real.sqrt m)⁻¹ * ∑ i, T i ω)) = Y R z := by
    funext ω
    ring
  rwa [e] at h

/-- The growth factor of `λ₁` per step: `√2 (7/8)² > 1`. -/
private lemma one_lt_sqrt_two_mul : 1 < Real.sqrt 2 * (7 / 8) ^ 2 := by
  have h : (64 / 49 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-- **One renormalization step with explicit parameters**: if `θ^{1/2} ≤ 1/8`,
`Kθ^{1/2}(2 + D) ≤ 1`, `σ² ≤ D`, `c ≤ 1` and `m ≥ 1`, then the blocks of scale `r` being
`N(σ², λ₁, c)` and the decomposition of `Y R z` give
`Y R z = N(σ², (7/8) min(λ₂, √m (7/8) λ₁), c + K(5 + 2D)θ^{1/2})`. -/
theorem isNearGaussian_of_blockDecomposition_le {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2) (l₂ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P : Measure Ω) [IsProbabilityMeasure P] {Z : Type v}
      (Y : ℝ → Z → Ω → ℝ) (m : ℕ) (σ l c θ R r D : ℝ) (z : Z), (∀ r z, Measurable (Y r z)) →
      1 ≤ m → 0 ≤ l → l ≤ l₂ → 0 ≤ c → c ≤ 1 → σ ^ 2 ≤ D → 0 < θ → Real.sqrt θ ≤ 1 / 8 →
      K * Real.sqrt θ * (2 + D) ≤ 1 → BlockDecomposition P Y m s θ R r z →
      (∀ w, IsNearGaussian P (Y r w) (σ ^ 2) l c) →
      IsNearGaussian P (Y R z) (σ ^ 2) (7 / 8 * min l₂ (Real.sqrt m * (7 / 8) * l))
        (c + K * (5 + 2 * D) * Real.sqrt θ) := by
  obtain ⟨K, hK, h⟩ := isNearGaussian_of_blockDecomposition.{u, v} (Ω := Ω) hs1 hs2 l₂
  refine ⟨K, hK, fun P _ Z Y m σ l c θ R r D z hY hm hl0 hl hc0 hc1 hσD hθ hθ8 hKθ hdec hA => ?_⟩
  have h0 := Real.sqrt_nonneg θ
  have hθ2 : θ ≤ 1 / 2 := by
    have e := Real.mul_self_sqrt hθ.le
    have := mul_le_mul hθ8 hθ8 h0 (by norm_num)
    linarith
  refine (h P Y m σ l c θ R r z hY hc0 hl hθ hθ2 hdec hA).mono ?_ ?_
  · have h78 : 7 / 8 ≤ 1 - Real.sqrt θ := by linarith
    have hm0 : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
    refine mul_le_mul h78 (min_le_min le_rfl ?_)
      (le_min (hl0.trans hl) (by positivity)) (by linarith)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h78 hl0) hm0
  · have hKt : 0 ≤ K * Real.sqrt θ := mul_nonneg hK.le h0
    have hσ0 : 0 ≤ σ ^ 2 := sq_nonneg σ
    have e1 : K * Real.sqrt θ * (1 + σ ^ 2 + c) ≤ K * Real.sqrt θ * (2 + D) :=
      mul_le_mul_of_nonneg_left (by linarith) hKt
    have e2 : K * Real.sqrt θ * (1 + σ ^ 2 + (c + K * Real.sqrt θ * (1 + σ ^ 2 + c))) ≤
        K * Real.sqrt θ * (3 + D) := mul_le_mul_of_nonneg_left (by linarith) hKt
    have e3 : K * Real.sqrt θ * (2 + D) + K * Real.sqrt θ * (3 + D) =
        K * (5 + 2 * D) * Real.sqrt θ := by ring
    linarith

/-- **The induction step (5.115) with explicit parameters**: under the hypotheses of
`isNearGaussian_of_blockDecomposition_le` with `m ≥ 2`, `A(r₁, σ², λ₁, c)` and the decomposition
of the blocks of the scales `2r`, `r ∈ [r₁/2, r₁]`, into `m` blocks of scale `r` give
`A(2r₁, σ², min((7/8)λ₂, √2 (7/8)² λ₁), c + K(5 + 2D)θ^{1/2})`. -/
theorem nearGaussianWindow_double_le {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2) (l₂ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P : Measure Ω) [IsProbabilityMeasure P] {Z : Type v}
      (Y : ℝ → Z → Ω → ℝ) (m : ℕ) (σ l c θ r₁ D : ℝ), (∀ r z, Measurable (Y r z)) →
      2 ≤ m → 0 ≤ l → l ≤ l₂ → 0 ≤ c → c ≤ 1 → σ ^ 2 ≤ D → 0 < θ → Real.sqrt θ ≤ 1 / 8 →
      K * Real.sqrt θ * (2 + D) ≤ 1 →
      (∀ r ∈ Set.Icc (r₁ / 2) r₁, ∀ z, BlockDecomposition P Y m s θ (2 * r) r z) →
      NearGaussianWindow P Y r₁ (σ ^ 2) l c →
      NearGaussianWindow P Y (2 * r₁) (σ ^ 2) (min (7 / 8 * l₂) (Real.sqrt 2 * (7 / 8) ^ 2 * l))
        (c + K * (5 + 2 * D) * Real.sqrt θ) := by
  obtain ⟨K, hK, h⟩ := isNearGaussian_of_blockDecomposition_le.{u, v} (Ω := Ω) hs1 hs2 l₂
  refine ⟨K, hK, fun P _ Z Y m σ l c θ r₁ D hY hm hl0 hl hc0 hc1 hσD hθ hθ8 hKθ hdec hA => ?_⟩
  intro R hR z
  have hR' : R / 2 ∈ Set.Icc (r₁ / 2) r₁ := by
    constructor <;> linarith [hR.1, hR.2]
  have hres := h P Y m σ l c θ R (R / 2) D z hY (by omega) hl0 hl hc0 hc1 hσD hθ hθ8 hKθ
    (by simpa only [show 2 * (R / 2) = R by ring] using hdec (R / 2) hR' z) (hA _ hR')
  refine hres.mono ?_ le_rfl
  have hm2 : Real.sqrt 2 ≤ Real.sqrt m := Real.sqrt_le_sqrt (by exact_mod_cast hm)
  calc min (7 / 8 * l₂) (Real.sqrt 2 * (7 / 8) ^ 2 * l)
      = 7 / 8 * min l₂ (Real.sqrt 2 * (7 / 8) * l) := by
        rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 7 / 8)]
        congr 1
        ring
    _ ≤ 7 / 8 * min l₂ (Real.sqrt m * (7 / 8) * l) := by
        refine mul_le_mul_of_nonneg_left (min_le_min le_rfl ?_) (by norm_num)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm2 (by norm_num)) hl0

/-- `√(θ₀ (q^k)²) = θ₀^{1/2} q^k`. -/
private lemma sqrt_mul_pow_sq {θ₀ q : ℝ} (hθ₀ : 0 ≤ θ₀) (hq : 0 ≤ q) (k : ℕ) :
    Real.sqrt (θ₀ * (q ^ k) ^ 2) = Real.sqrt θ₀ * q ^ k := by
  rw [Real.sqrt_mul hθ₀, Real.sqrt_sq (pow_nonneg hq k)]

/-- `∑_{j<k} q^j ≤ 1/(1 - q)` for `0 ≤ q < 1`. -/
private lemma geom_sum_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, q ^ j ≤ 1 / (1 - q) := by
  rw [geom_sum_eq hq1.ne]
  have e : (q ^ k - 1) / (q - 1) = (1 - q ^ k) / (1 - q) := by
    rw [← neg_sub, ← neg_sub 1 q, neg_div_neg_eq]
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 k]) (by linarith)

/-- **The iteration of Step 4** over the windows `[2^k r₁/2, 2^k r₁]`, for an abstract monotone
statement `Win R λ c` (in the proof, `A(R, σ², λ, c)`) and decomposition `Dec θ R`, with the errors
`θ_k = θ₀ q^{2k}`: `λ` is multiplied by `g` at each step until it reaches `(7/8)λ₂`, and `c`
increases by `Bθ₀^{1/2} q^k`, hence stays below `c₀ + Bθ₀^{1/2}/(1 - q)`. -/
private theorem window_iterate {Win : ℝ → ℝ → ℝ → Prop} {Dec : ℝ → ℝ → Prop}
    {l₂ g K D B q θ₀ r₁ lam c₀ cmax : ℝ}
    (hmono : ∀ R l l' c c', l' ≤ l → c ≤ c' → Win R l c → Win R l' c')
    (hstep : ∀ R l c θ, 0 ≤ l → l ≤ l₂ → 0 ≤ c → c ≤ 1 → 0 < θ → Real.sqrt θ ≤ 1 / 8 →
      K * Real.sqrt θ * (2 + D) ≤ 1 → Dec θ R → Win R l c →
      Win (2 * R) (min (7 / 8 * l₂) (g * l)) (c + B * Real.sqrt θ))
    (hl₂ : 0 ≤ l₂) (hlam : 0 ≤ lam) (hg : 1 ≤ g) (hq0 : 0 < q) (hq1 : q < 1) (hθ₀ : 0 < θ₀)
    (hθ₀8 : Real.sqrt θ₀ ≤ 1 / 8) (hK : 0 ≤ K) (hD : 0 ≤ D) (hKθ : K * Real.sqrt θ₀ * (2 + D) ≤ 1)
    (hB : 0 ≤ B) (hc₀ : 0 ≤ c₀) (hsum : c₀ + B * Real.sqrt θ₀ / (1 - q) ≤ cmax) (hcmax : cmax ≤ 1)
    (hdec : ∀ k : ℕ, Dec (θ₀ * (q ^ k) ^ 2) (2 ^ k * r₁)) (h0 : Win r₁ (min (7 / 8 * l₂) lam) c₀)
    (k : ℕ) : Win (2 ^ k * r₁) (min (7 / 8 * l₂) (lam * g ^ k)) cmax := by
  have hs0 := Real.sqrt_nonneg θ₀
  have hck : ∀ k : ℕ, c₀ + B * Real.sqrt θ₀ * ∑ j ∈ Finset.range k, q ^ j ≤ cmax := fun k => by
    have h1 := mul_le_mul_of_nonneg_left (geom_sum_le hq0.le hq1 k) (mul_nonneg hB hs0)
    have e : B * Real.sqrt θ₀ * (1 / (1 - q)) = B * Real.sqrt θ₀ / (1 - q) := by ring
    linarith
  have hck0 : ∀ k : ℕ, 0 ≤ c₀ + B * Real.sqrt θ₀ * ∑ j ∈ Finset.range k, q ^ j := fun k =>
    add_nonneg hc₀ (mul_nonneg (mul_nonneg hB hs0)
      (Finset.sum_nonneg fun j _ => pow_nonneg hq0.le j))
  have hwin : ∀ k : ℕ, Win (2 ^ k * r₁) (min (7 / 8 * l₂) (lam * g ^ k))
      (c₀ + B * Real.sqrt θ₀ * ∑ j ∈ Finset.range k, q ^ j) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have hqk : q ^ k ≤ 1 := pow_le_one₀ hq0.le hq1.le
      have hst : Real.sqrt θ₀ * q ^ k ≤ Real.sqrt θ₀ := mul_le_of_le_one_right hs0 hqk
      have hnext := hstep (2 ^ k * r₁) _ _ (θ₀ * (q ^ k) ^ 2)
        (le_min (by positivity) (mul_nonneg hlam (by positivity)))
        ((min_le_left _ _).trans (by linarith)) (hck0 k) ((hck k).trans hcmax)
        (by positivity) (by rw [sqrt_mul_pow_sq hθ₀.le hq0.le]; linarith)
        (by
          rw [sqrt_mul_pow_sq hθ₀.le hq0.le]
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hst hK)
            (by linarith : (0 : ℝ) ≤ 2 + D)
          linarith)
        (hdec k) ih
      rw [show 2 * (2 ^ k * r₁) = 2 ^ (k + 1) * r₁ by ring, sqrt_mul_pow_sq hθ₀.le hq0.le]
        at hnext
      refine hmono _ _ _ _ _ ?_ ?_ hnext
      · refine le_min (min_le_left _ _) ?_
        rw [mul_min_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ g)]
        refine min_le_min ?_ (le_of_eq (by rw [pow_succ]; ring))
        exact le_mul_of_one_le_left (by positivity) hg
      · rw [Finset.sum_range_succ]
        exact le_of_eq (by ring)
  exact hmono _ _ _ _ _ le_rfl (hck k) (hwin k)

/-- Every scale `r ≥ 2^K r₁/2` lies in a window `[2^k r₁/2, 2^k r₁]` with `k ≥ K`. -/
private theorem exists_dyadic_window {r₁ r : ℝ} (hr₁ : 0 < r₁) (K : ℕ) (hr : 2 ^ K * r₁ / 2 ≤ r) :
    ∃ k : ℕ, K ≤ k ∧ r ∈ Set.Icc (2 ^ k * r₁ / 2) (2 ^ k * r₁) := by
  have hb : 0 < 2 ^ K * r₁ / 2 := by positivity
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := r / (2 ^ K * r₁ / 2)) (y := (2 : ℝ))
    ((one_le_div hb).2 hr) one_lt_two
  rw [le_div_iff₀ hb] at hn1
  rw [div_lt_iff₀ hb] at hn2
  refine ⟨K + n, Nat.le_add_right K n, ?_, ?_⟩
  · calc 2 ^ (K + n) * r₁ / 2 = 2 ^ n * (2 ^ K * r₁ / 2) := by rw [pow_add]; ring
      _ ≤ r := hn1
  · calc r ≤ 2 ^ (n + 1) * (2 ^ K * r₁ / 2) := hn2.le
      _ = 2 ^ (K + n) * r₁ := by rw [pow_add, pow_succ]; ring

/-- `C (2^k r₁/2)^{-ε} = C (r₁/2)^{-ε} ((2^{-ε/2})^k)²`. -/
private lemma rpow_dyadic_eq {C ε r₁ : ℝ} (hr₁ : 0 < r₁) (k : ℕ) :
    C * (2 ^ k * r₁ / 2) ^ (-ε) = C * (r₁ / 2) ^ (-ε) * (((2 : ℝ) ^ (-(ε / 2))) ^ k) ^ 2 := by
  have h2 : ((2 : ℝ) ^ k) ^ (-ε) = (((2 : ℝ) ^ (-(ε / 2))) ^ k) ^ 2 := by
    rw [← pow_mul, ← Real.rpow_natCast ((2 : ℝ) ^ (-(ε / 2))), ← Real.rpow_natCast (2 : ℝ) k,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  rw [show (2 : ℝ) ^ k * r₁ / 2 = 2 ^ k * (r₁ / 2) by ring,
    Real.mul_rpow (by positivity) (by positivity), h2]
  ring

/-- **Step 4 of the proof of Proposition 5.25, the conclusion (5.106)**: let `m ≥ 2`, assume the
decomposition (5.116)-(5.117) of the blocks of every large scale `2r` with errors `C r^{-ε}`, and
the initialization (5.109) of Step 2: for every large `r₁` there is `σ` with `σ² ≤ C₀` such that,
for every small `λ₁ > 0`, `A(r₁, σ², λ₁, Cλ₁ + Cr₁^{-ε})` holds. Then, for every `λ₂` and `c > 0`,
there is `σ` such that every block of every large scale is `N(σ², λ₂, c)`.

Proof: choose `λ₁` with `Cλ₁ ≤ c/4` and `r₁` large, and iterate the induction step (5.115) over
the windows `[2^k r₁/2, 2^k r₁]` (`window_iterate`); the errors `θ_k = C(2^k r₁/2)^{-ε}` have
`θ_k^{1/2} = θ₀^{1/2} q^k` with `q = 2^{-ε/2} < 1`, and `λ₁` is multiplied by `√2 (7/8)² > 1` at
each step until it reaches `(7/8)·2 max(λ₂, 1) ≥ λ₂`. -/
theorem eventually_isNearGaussian_of_scale_induction {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2)
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Type v} {Y : ℝ → Z → Ω → ℝ}
    (hY : ∀ r z, Measurable (Y r z)) {m : ℕ} (hm : 2 ≤ m)
    (hdec : ∃ C ε R₀ : ℝ, 0 < C ∧ 0 < ε ∧
      ∀ r, R₀ ≤ r → ∀ z, BlockDecomposition P Y m s (C * r ^ (-ε)) (2 * r) r z)
    (hinit : ∃ C ε C₀ l₀ : ℝ, 0 < C ∧ 0 < ε ∧ 0 < l₀ ∧ ∀ᶠ r₁ in atTop, ∃ σ : ℝ, σ ^ 2 ≤ C₀ ∧
      ∀ l, 0 < l → l ≤ l₀ → NearGaussianWindow P Y r₁ (σ ^ 2) l (C * l + C * r₁ ^ (-ε))) :
    ∀ L c : ℝ, 0 < c → ∃ σ : ℝ, ∀ᶠ r in atTop, ∀ z, IsNearGaussian P (Y r z) (σ ^ 2) L c := by
  obtain ⟨CD, ε, RD, hCD, hε, hdec⟩ := hdec
  obtain ⟨CI, εI, C₀, l₀, hCI, hεI, hl₀, hinit⟩ := hinit
  intro L c hc
  obtain ⟨l₂, hl₂⟩ : ∃ l₂ : ℝ, l₂ = 2 * max L 1 := ⟨_, rfl⟩
  have hl₂0 : 0 < l₂ := by rw [hl₂]; positivity
  have hLl₂ : L ≤ 7 / 8 * l₂ := by
    have := le_max_left L 1
    have := le_max_right L 1
    rw [hl₂]
    linarith
  obtain ⟨K, hK, hstep⟩ := nearGaussianWindow_double_le.{u, v} (Ω := Ω) hs1 hs2 l₂
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = min c 1 := ⟨_, rfl⟩
  have hc'0 : 0 < c' := by rw [hc']; exact lt_min hc one_pos
  have hc'c : c' ≤ c := by rw [hc']; exact min_le_left _ _
  have hc'1 : c' ≤ 1 := by rw [hc']; exact min_le_right _ _
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = max C₀ 0 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; exact le_max_right _ _
  have hC₀D : C₀ ≤ D := by rw [hD]; exact le_max_left _ _
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = K * (5 + 2 * D) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (2 : ℝ) ^ (-(ε / 2)) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq1 : q < 1 := by rw [hq]; exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1q : 0 < 1 - q := by linarith
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = min (7 / 8 * l₂) (min l₀ (c' / (4 * CI))) := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by
    rw [hlam]; exact lt_min (by positivity) (lt_min hl₀ (by positivity))
  have hlaml₂ : lam ≤ 7 / 8 * l₂ := by rw [hlam]; exact min_le_left _ _
  have hlaml₀ : lam ≤ l₀ := by rw [hlam]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hlamc : CI * lam ≤ c' / 4 := by
    have h1 : lam ≤ c' / (4 * CI) := by
      rw [hlam]; exact (min_le_right _ _).trans (min_le_right _ _)
    calc CI * lam ≤ CI * (c' / (4 * CI)) := mul_le_mul_of_nonneg_left h1 hCI.le
      _ = c' / 4 := by field_simp
  obtain ⟨η, hη⟩ : ∃ η : ℝ,
      η = min (1 / 8) (min (1 / (K * (2 + D) + 1)) (c' * (1 - q) / (2 * (B + 1)))) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]; exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hη8 : η ≤ 1 / 8 := by rw [hη]; exact min_le_left _ _
  have hηK : K * η * (2 + D) ≤ 1 := by
    have h1 : η ≤ 1 / (K * (2 + D) + 1) := by
      rw [hη]; exact (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    have e : η * (K * (2 + D) + 1) = K * η * (2 + D) + η := by ring
    linarith
  have hηB : B * η / (1 - q) ≤ c' / 2 := by
    have h1 : η ≤ c' * (1 - q) / (2 * (B + 1)) := by
      rw [hη]; exact (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ h1q]
    have e : η * (2 * (B + 1)) = 2 * (B * η) + 2 * η := by ring
    have e' : c' / 2 * (1 - q) = c' * (1 - q) / 2 := by ring
    linarith
  -- the choice of `r₁`
  have hθlim : Tendsto (fun r₁ : ℝ => Real.sqrt (CD * (r₁ / 2) ^ (-ε))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r₁ : ℝ => (r₁ / 2) ^ (-ε)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hε).comp (tendsto_id.atTop_div_const two_pos)
    have h2 : Tendsto (fun r₁ : ℝ => CD * (r₁ / 2) ^ (-ε)) atTop (𝓝 0) := by
      simpa using h1.const_mul CD
    have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
    rw [Real.sqrt_zero] at h3
    exact h3
  have hIlim : Tendsto (fun r₁ : ℝ => CI * r₁ ^ (-εI)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hεI).const_mul CI
  obtain ⟨r₁, hr₁init, hr₁pos, hr₁D, hr₁I, hr₁θ⟩ := (hinit.and ((eventually_gt_atTop 0).and
    ((eventually_ge_atTop (2 * RD)).and
      ((hIlim.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < c' / 4))).and
        (hθlim.eventually (Iic_mem_nhds hη0)))))).exists
  have hr₁I' : CI * r₁ ^ (-εI) ≤ c' / 4 := hr₁I
  have hr₁θ' : Real.sqrt (CD * (r₁ / 2) ^ (-ε)) ≤ η := hr₁θ
  obtain ⟨σ, hσC, hσinit⟩ := hr₁init
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : ℝ, θ₀ = CD * (r₁ / 2) ^ (-ε) := ⟨_, rfl⟩
  rw [← hθ₀] at hr₁θ'
  have hθ₀0 : 0 < θ₀ := by rw [hθ₀]; positivity
  have hs0 := Real.sqrt_nonneg θ₀
  -- the iteration
  have hwin := window_iterate (Win := fun R l c => NearGaussianWindow P Y R (σ ^ 2) l c)
    (Dec := fun θ R => ∀ r ∈ Set.Icc (R / 2) R, ∀ z, BlockDecomposition P Y m s θ (2 * r) r z)
    (l₂ := l₂) (g := Real.sqrt 2 * (7 / 8) ^ 2) (K := K) (D := D) (B := B) (q := q) (θ₀ := θ₀)
    (r₁ := r₁) (lam := lam) (c₀ := CI * lam + CI * r₁ ^ (-εI)) (cmax := c')
    (fun R l l' c c' hl hc h => h.mono hl hc)
    (fun R l c θ hl0 hl hc0 hc1 hθ hθ8 hKθ hdR hW => by
      rw [hB]
      exact hstep P Y m σ l c θ R D hY hm hl0 hl hc0 hc1 (hσC.trans hC₀D) hθ hθ8 hKθ hdR hW)
    hl₂0.le hlam0.le one_lt_sqrt_two_mul.le hq0 hq1 hθ₀0 (hr₁θ'.trans hη8) hK.le hD0
    (by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr₁θ' hK.le)
        (by linarith : (0 : ℝ) ≤ 2 + D)
      linarith)
    hB0 (by positivity)
    (by
      have h1 : B * Real.sqrt θ₀ / (1 - q) ≤ B * η / (1 - q) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr₁θ' hB0) h1q.le
      linarith)
    hc'1
    (by
      intro k r hr z
      have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have hrR : RD ≤ r := by
        have := mul_le_mul_of_nonneg_right h2k hr₁pos.le
        linarith [hr.1]
      refine (hdec r hrR z).mono ?_
      rw [hθ₀, hq, ← rpow_dyadic_eq hr₁pos k]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hr.1 (by linarith)) hCD.le)
    (by
      rw [min_eq_right hlaml₂]
      exact hσinit lam hlam0 hlaml₀)
  -- the conclusion
  have hg1 := one_lt_sqrt_two_mul
  obtain ⟨K₀, hK₀⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hg1).eventually_ge_atTop
    (7 / 8 * l₂ / lam)).exists
  have hlkL : ∀ k, K₀ ≤ k → L ≤ min (7 / 8 * l₂) (lam * (Real.sqrt 2 * (7 / 8) ^ 2) ^ k) := by
    intro k hk
    refine le_min hLl₂ ?_
    have h1 := pow_le_pow_right₀ hg1.le hk
    rw [div_le_iff₀ hlam0] at hK₀
    have h2 := mul_le_mul_of_nonneg_left h1 hlam0.le
    linarith
  refine ⟨σ, ?_⟩
  filter_upwards [eventually_ge_atTop (2 ^ K₀ * r₁ / 2)] with r hr z
  obtain ⟨k, hk, hrk⟩ := exists_dyadic_window hr₁pos K₀ hr
  exact (hwin k r hrk z).mono (hlkL k hk) hc'c

end QSH
