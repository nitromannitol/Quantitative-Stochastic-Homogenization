import QuantitativeStochasticHomogenization.Ch09.Sec02.DuhamelStatement
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp

/-!
# Lemma 9.19, setup: the modification `K̃` of (9.83) and its two-scale coefficients

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Lemma 9.19, AKM.txt 23666–23729. "To define K̃, we first modify K close to terminal time
t + s by defining, for each z ∈ Rd,
K̄(z) = Q(t + s, x, y) + ∇x Q(t + s, x, y) · (z − x) + ∑_{k=1}^d (φ_{e_k}(z) − (φ_{e_k} ∗ Φ(t + s, ·))(y)) ∂_{x_k}Q(t + s, x, y).
For t′ ∈ [t, t + s] and z ∈ Rd we define τ(t′) := 1 ∧ (t + s − 1 − t′) ∨ 0 and
K̃(t′, z) := τ(t′)K(t′, z, y) + (1 − τ(t′))K̄(z).
Notice that (9.83) is indeed satisfied, so that (9.84) is valid."

Contents:
* `cutoff t s` (the book's `τ`, see the filled gap below) and its right derivative `cutoffDeriv`;
* `terminalExpansion` (the book's `K̄`) and its coefficients `terminalCoeffA`, `terminalCoeffB`
  in the two-scale class `A + ∑_k B_k φ_{e_k}`;
* `combo` (the book's `K̃` coefficient by coefficient) and `comboTime` (its time density);
* `isTwoScaleCoefficients_combo`: the coefficients of `K̃` are in the two-scale class of
  `duhamelTwoScale_statement` (b20) when those of `K` are (and are differentiable in time);
* the endpoint values (9.83).

Filled gap (ruling L919-tau, lead answer to the c95 scout, question 3): (9.83) degenerates for
`s < 2`. The printed `τ(t) = 1 ∧ (s − 1)` is `< 1` for `s ∈ [1, 2)`, so `K̃(t, ·) = K(t, ·, y)`
fails. For `s ≥ 2` we take the book's `τ`; for `s ∈ [1, 2)` we take `τ ≡ 1`, so `K̃ = K` (no
cut-off), and the whole interval `[t, t + s]`, of length `≤ 2`, is estimated as in Step 2.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace Lemma919

variable {d : ℕ}

/-! ## The cut-off `τ` -/

/-- **The cut-off `τ` of (9.83)**, `τ(t′) = 1 ∧ (t + s − 1 − t′) ∨ 0` for `s ≥ 2`, and `τ ≡ 1`
for `s < 2` (filled gap L919-tau: (9.83) degenerates for `s < 2`). -/
def cutoff (t s t' : ℝ) : ℝ :=
  if 2 ≤ s then min 1 (max (t + s - 1 - t') 0) else 1

/-- **The right derivative of `τ`**: `−1` on `[t + s − 2, t + s − 1)` (for `s ≥ 2`), `0`
elsewhere. -/
def cutoffDeriv (t s t' : ℝ) : ℝ :=
  if 2 ≤ s ∧ t + s - 2 ≤ t' ∧ t' < t + s - 1 then -1 else 0

theorem cutoff_mem_Icc (t s t' : ℝ) : cutoff t s t' ∈ Icc (0 : ℝ) 1 := by
  unfold cutoff
  split_ifs
  · exact ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩
  · exact ⟨zero_le_one, le_rfl⟩

theorem abs_cutoffDeriv_le (t s t' : ℝ) : |cutoffDeriv t s t'| ≤ 1 := by
  unfold cutoffDeriv
  split_ifs <;> simp

theorem continuous_cutoff (t s : ℝ) : Continuous (cutoff t s) := by
  unfold cutoff
  split_ifs
  · exact continuous_const.min ((continuous_const.sub continuous_id).max continuous_const)
  · exact continuous_const

theorem measurable_cutoffDeriv (t s : ℝ) : Measurable (cutoffDeriv t s) := by
  unfold cutoffDeriv
  by_cases hs : 2 ≤ s
  · have hm : MeasurableSet {t' : ℝ | t + s - 2 ≤ t' ∧ t' < t + s - 1} :=
      measurableSet_Ici.inter measurableSet_Iio
    simp only [hs, true_and]
    exact Measurable.ite hm measurable_const measurable_const
  · simp only [hs, false_and, ↓reduceIte]
    exact measurable_const

/-- `τ(t) = 1` (the first half of (9.83)), for every `s`. -/
theorem cutoff_left (t s : ℝ) : cutoff t s t = 1 := by
  unfold cutoff
  split_ifs with h2
  · exact min_eq_left (le_max_of_le_left (by linarith))
  · rfl

/-- `τ(t + s) = 0` for `s ≥ 2` (the second half of (9.83)). -/
theorem cutoff_right {t s : ℝ} (hs : 2 ≤ s) : cutoff t s (t + s) = 0 := by
  unfold cutoff
  rw [ite_eq_left hs, max_eq_right (by linarith), min_eq_right zero_le_one]

/-- `τ` has the right derivative `cutoffDeriv` at every point. -/
theorem hasDerivWithinAt_cutoff (t s r : ℝ) :
    HasDerivWithinAt (cutoff t s) (cutoffDeriv t s r) (Ioi r) r := by
  by_cases hs : 2 ≤ s
  · set c := t + s - 1
    have hτ : ∀ u, cutoff t s u = min 1 (max (c - u) 0) := fun u => by
      simp only [cutoff, ite_eq_left hs, c]
    rcases lt_or_ge r (c - 1) with h1 | h1
    · -- `τ = 1` near `r`
      have hd : cutoffDeriv t s r = 0 := by
        simp only [cutoffDeriv, c] at h1 ⊢
        rw [ite_eq_right_iff]
        intro h
        linarith [h.2.1]
      rw [hd]
      refine (hasDerivWithinAt_const r (Ioi r) (1 : ℝ)).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h1)] with u hu
        rw [hτ, max_eq_left (by simp only [mem_Iio] at hu; linarith),
          min_eq_left (by simp only [mem_Iio] at hu; linarith)]
      · rw [hτ, max_eq_left (by linarith), min_eq_left (by linarith)]
    · rcases lt_or_ge r c with h2 | h2
      · -- `τ = c − u` on `[r, c)`
        have hd : cutoffDeriv t s r = -1 := by
          simp only [cutoffDeriv, c] at h1 h2 ⊢
          rw [ite_eq_left ⟨hs, by linarith, h2⟩]
        rw [hd]
        have hlin : HasDerivWithinAt (fun u : ℝ => c - u) (-1) (Ioi r) r := by
          simpa using ((hasDerivAt_id r).const_sub c).hasDerivWithinAt
        refine hlin.congr_of_eventuallyEq ?_ ?_
        · have hmem : Ioo r c ∈ 𝓝[>] r := Ioo_mem_nhdsGT h2
          filter_upwards [hmem] with u hu
          rw [hτ, max_eq_left (by linarith [hu.2]), min_eq_right (by linarith [hu.1])]
        · rw [hτ, max_eq_left (by linarith), min_eq_right (by linarith)]
      · -- `τ = 0` on `[c, ∞)`
        have hd : cutoffDeriv t s r = 0 := by
          simp only [cutoffDeriv, c] at h2 ⊢
          rw [ite_eq_right_iff]
          intro h
          linarith [h.2.2]
        rw [hd]
        refine (hasDerivWithinAt_const r (Ioi r) (0 : ℝ)).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with u hu
          simp only [mem_Ioi] at hu
          rw [hτ, max_eq_right (by linarith), min_eq_right zero_le_one]
        · rw [hτ, max_eq_right (by linarith), min_eq_right zero_le_one]
  · have hd : cutoffDeriv t s r = 0 := by
      simp only [cutoffDeriv]
      rw [ite_eq_right_iff]
      intro h
      exact absurd h.1 hs
    have hτ : cutoff t s = fun _ => (1 : ℝ) := funext fun u => by simp [cutoff, hs]
    rw [hd, hτ]
    exact hasDerivWithinAt_const r (Ioi r) (1 : ℝ)

/-! ## The combination `K̃ = τK + (1 − τ)K̄`, coefficient by coefficient -/

/-- **A coefficient of `K̃`**: `τ(t′)F(t′, z) + (1 − τ(t′))F̄(z)`. -/
def combo (τ : ℝ → ℝ) (F : ℝ → Vec d → ℝ) (Fbar : Vec d → ℝ) (t' : ℝ) (z : Vec d) : ℝ :=
  τ t' * F t' z + (1 - τ t') * Fbar z

/-- **Its time density**: `τ′(t′)(F(t′, z) − F̄(z)) + τ(t′)F′(t′, z)`. -/
def comboTime (τ τ' : ℝ → ℝ) (F F' : ℝ → Vec d → ℝ) (Fbar : Vec d → ℝ) (t' : ℝ)
    (z : Vec d) : ℝ :=
  τ' t' * (F t' z - Fbar z) + τ t' * F' t' z

/-- The two-scale function of the combined coefficients is the combination of the two-scale
functions: `K̃ = τK + (1 − τ)K̄`. -/
theorem twoScaleClass_combo (τ : ℝ → ℝ) (A : ℝ → Vec d → ℝ) (B : Fin d → ℝ → Vec d → ℝ)
    (a0 : Vec d → ℝ) (b0 : Fin d → Vec d → ℝ) (φ : Fin d → Vec d → ℝ) (t' : ℝ) (z : Vec d) :
    twoScaleClass (combo τ A a0) (fun k => combo τ (B k) (b0 k)) φ t' z =
      τ t' * twoScaleClass A B φ t' z +
        (1 - τ t') * twoScaleClass (fun _ => a0) (fun k _ => b0 k) φ t' z := by
  unfold twoScaleClass combo
  rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, add_add_add_comm,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  ring

/-- The gradient of `c₁f + c₂g` for differentiable `f`, `g`. -/
theorem gradient_const_mul_add {f g : Vec d → ℝ} {z : Vec d} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (c₁ c₂ : ℝ) :
    gradient (fun w => c₁ * f w + c₂ * g w) z = c₁ • gradient f z + c₂ • gradient g z := by
  funext i
  simp only [gradient, coordinateDerivative, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [fderiv_fun_add ((hf.const_mul c₁)) (hg.const_mul c₂), fderiv_const_mul hf,
    fderiv_const_mul hg]
  simp

theorem continuous_gradient_of_contDiff {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (gradient f) := by
  have h := hf.continuous_fderiv one_ne_zero
  exact continuous_pi fun i => (h.clm_apply continuous_const)

/-- **One coefficient of `K̃` is absolutely continuous in time**, with density `comboTime`, on
`[t₀, t₁]`, when `F` is continuous on `[t₀, t₁]` and differentiable on `(t₀, t₁)` with a bounded
measurable derivative `F′` (fundamental theorem of calculus with right derivatives: `τ` is only
piecewise affine). -/
theorem combo_absCont {τ τ' : ℝ → ℝ} (hτ : Continuous τ)
    (hτd : ∀ r, HasDerivWithinAt τ (τ' r) (Ioi r) r) (hτ'm : Measurable τ')
    (hτb : ∀ r, τ r ∈ Icc (0 : ℝ) 1) (hτ'b : ∀ r, |τ' r| ≤ 1)
    {t₀ t₁ : ℝ} {F F' : ℝ → Vec d → ℝ} {Fbar : Vec d → ℝ} (z : Vec d)
    (hFc : ContinuousOn (fun r => F r z) (Icc t₀ t₁))
    (hFd : ∀ r ∈ Ioo t₀ t₁, HasDerivAt (fun r => F r z) (F' r z) r)
    (hFm : Measurable (fun r => F r z)) (hF'm : Measurable (fun r => F' r z))
    {M : ℝ} (hM : ∀ r ∈ Icc t₀ t₁, |F r z| + |F' r z| ≤ M) :
    ∀ t' ∈ Icc t₀ t₁, combo τ F Fbar t' z =
      combo τ F Fbar t₀ z + ∫ r in t₀..t', comboTime τ τ' F F' Fbar r z := by
  intro t' ht'
  have hsub : Icc t₀ t' ⊆ Icc t₀ t₁ := Icc_subset_Icc_right ht'.2
  have hcont : ContinuousOn (fun r => combo τ F Fbar r z) (Icc t₀ t') := by
    unfold combo
    exact ((hτ.continuousOn.mul (hFc.mono hsub)).add
      ((continuous_const.sub hτ).continuousOn.mul continuousOn_const))
  have hderiv : ∀ r ∈ Ioo t₀ t', HasDerivWithinAt (fun r => combo τ F Fbar r z)
      (comboTime τ τ' F F' Fbar r z) (Ioi r) r := by
    intro r hr
    have hr' : r ∈ Ioo t₀ t₁ := ⟨hr.1, lt_of_lt_of_le hr.2 ht'.2⟩
    have h1 := (hτd r).mul (hFd r hr').hasDerivWithinAt
    have h2 := ((hasDerivWithinAt_const r (Ioi r) (1 : ℝ)).sub (hτd r)).mul_const (Fbar z)
    unfold combo comboTime
    convert h1.add h2 using 1
    ring
  have hint : IntervalIntegrable (fun r => comboTime τ τ' F F' Fbar r z) volume t₀ t' := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht'.1]
    refine Measure.integrableOn_of_bounded (M := M + |Fbar z|) measure_Icc_lt_top.ne ?_ ?_
    · unfold comboTime
      exact ((hτ'm.mul (hFm.sub measurable_const)).add
        (hτ.measurable.mul hF'm)).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun r hr => ?_)
      have hb := hM r (hsub hr)
      have h0 := hτb r
      have h1 := hτ'b r
      unfold comboTime
      rw [Real.norm_eq_abs]
      calc |τ' r * (F r z - Fbar z) + τ r * F' r z|
          ≤ |τ' r| * (|F r z| + |Fbar z|) + |τ r| * |F' r z| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul]
            gcongr
            exact abs_sub _ _
        _ ≤ 1 * (|F r z| + |Fbar z|) + 1 * |F' r z| := by
            gcongr
            rw [abs_of_nonneg h0.1]
            exact h0.2
        _ ≤ M + |Fbar z| := by linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht'.1 hcont hderiv hint]
  ring

/-- The pointwise growth of the combined coefficients: with `τ ∈ [0, 1]` and `|τ′| ≤ 1`,
`|τF + (1 − τ)f| + |τ∇F + (1 − τ)∇f| + |τ′(F − f) + τF′| ≤ 2(|F| + |∇F| + |F′|) + 2(|f| + |∇f|)`. -/
theorem combo_growth_pt {τv τ'v F f F' : ℝ} {gF gf : Vec d} (hτ : τv ∈ Icc (0 : ℝ) 1)
    (hτ' : |τ'v| ≤ 1) :
    |τv * F + (1 - τv) * f| + euclideanNorm (τv • gF + (1 - τv) • gf) +
        |τ'v * (F - f) + τv * F'| ≤
      2 * (|F| + euclideanNorm gF + |F'|) + 2 * (|f| + euclideanNorm gf) := by
  have h0 : |τv| ≤ 1 := by rw [abs_of_nonneg hτ.1]; exact hτ.2
  have h1 : |1 - τv| ≤ 1 := by rw [abs_of_nonneg (by linarith [hτ.2])]; linarith [hτ.1]
  have hnF : 0 ≤ euclideanNorm gF := Real.sqrt_nonneg _
  have hnf : 0 ≤ euclideanNorm gf := Real.sqrt_nonneg _
  have e1 : |τv * F + (1 - τv) * f| ≤ |F| + |f| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul_of_nonneg_right h0 (abs_nonneg F)
    have := mul_le_mul_of_nonneg_right h1 (abs_nonneg f)
    linarith
  have e2 : euclideanNorm (τv • gF + (1 - τv) • gf) ≤ euclideanNorm gF + euclideanNorm gf := by
    refine (euclideanNorm_add_le _ _).trans ?_
    rw [euclideanNorm_smul_abs, euclideanNorm_smul_abs]
    have := mul_le_mul_of_nonneg_right h0 hnF
    have := mul_le_mul_of_nonneg_right h1 hnf
    linarith
  have e3 : |τ'v * (F - f) + τv * F'| ≤ |F| + |f| + |F'| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul_of_nonneg_right hτ' (abs_nonneg (F - f))
    have := mul_le_mul_of_nonneg_right h0 (abs_nonneg F')
    have := abs_sub F f
    linarith
  nlinarith [abs_nonneg F, abs_nonneg f, abs_nonneg F']

/-- `M w^N ≤ |M| w^{N + N₀}` for `w ≥ 1`. -/
theorem mul_pow_le_abs_mul_pow_add {M w : ℝ} (hw : 1 ≤ w) (N N₀ : ℕ) :
    M * w ^ N ≤ |M| * w ^ (N + N₀) := by
  have hpos : 0 ≤ w ^ N := pow_nonneg (by linarith) N
  calc M * w ^ N ≤ |M| * w ^ N := mul_le_mul_of_nonneg_right (le_abs_self M) hpos
    _ ≤ |M| * w ^ (N + N₀) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (Nat.le_add_right N N₀)) (abs_nonneg M)

/-- **The coefficients of `K̃` are in the two-scale class** (`IsTwoScaleCoefficients` of b20):
if `A, B_k` (the coefficients of `K`) are in the class on `[t₀, t₁]`, differentiable in time on
`(t₀, t₁)` with derivatives `A′, B′_k` and jointly measurable, and `a₀, b₀_k` (the coefficients
of `K̄`, independent of time) are `C¹` with polynomial growth of the function and its gradient,
then `τA + (1 − τ)a₀`, `τB_k + (1 − τ)b₀_k` are in the class with the densities `comboTime`, for
every continuous `τ` with values in `[0, 1]` and a measurable right derivative `τ′`, `|τ′| ≤ 1`. -/
theorem isTwoScaleCoefficients_combo {t₀ t₁ : ℝ} {τ τ' : ℝ → ℝ} (hτ : Continuous τ)
    (hτd : ∀ r, HasDerivWithinAt τ (τ' r) (Ioi r) r) (hτ'm : Measurable τ')
    (hτb : ∀ r, τ r ∈ Icc (0 : ℝ) 1) (hτ'b : ∀ r, |τ' r| ≤ 1)
    {A A' : ℝ → Vec d → ℝ} {B B' : Fin d → ℝ → Vec d → ℝ}
    (hK : IsTwoScaleCoefficients t₀ t₁ A A' B B')
    (hAd : ∀ z, ∀ r ∈ Ioo t₀ t₁, HasDerivAt (fun r => A r z) (A' r z) r)
    (hBd : ∀ k z, ∀ r ∈ Ioo t₀ t₁, HasDerivAt (fun r => B k r z) (B' k r z) r)
    (hAm : Measurable (fun p : ℝ × Vec d => A p.1 p.2))
    (hBm : ∀ k, Measurable (fun p : ℝ × Vec d => B k p.1 p.2))
    {a₀ : Vec d → ℝ} {b₀ : Fin d → Vec d → ℝ} (ha₀ : ContDiff ℝ 1 a₀)
    (hb₀ : ∀ k, ContDiff ℝ 1 (b₀ k))
    (hgrowth₀ : ∃ M : ℝ, ∃ N : ℕ, ∀ z, |a₀ z| + euclideanNorm (gradient a₀ z) ≤
      M * (1 + euclideanNorm z) ^ N ∧
        ∀ k, |b₀ k z| + euclideanNorm (gradient (b₀ k) z) ≤ M * (1 + euclideanNorm z) ^ N) :
    IsTwoScaleCoefficients t₀ t₁ (combo τ A a₀) (comboTime τ τ' A A' a₀)
      (fun k => combo τ (B k) (b₀ k)) (fun k => comboTime τ τ' (B k) (B' k) (b₀ k)) := by
  -- the gradient of a combined coefficient, at times of `[t₀, t₁]`
  have hgrad : ∀ {F : ℝ → Vec d → ℝ} {f : Vec d → ℝ}, (∀ t' ∈ Icc t₀ t₁, ContDiff ℝ 1 (F t')) →
      ContDiff ℝ 1 f → ∀ t' ∈ Icc t₀ t₁, ∀ z,
        gradient (combo τ F f t') z = τ t' • gradient (F t') z + (1 - τ t') • gradient f z :=
    fun hF hf t' ht' z => gradient_const_mul_add
      ((hF t' ht').differentiable one_ne_zero z) (hf.differentiable one_ne_zero z) _ _
  have hcont : ∀ {F : ℝ → Vec d → ℝ} {f : Vec d → ℝ}, (∀ t' ∈ Icc t₀ t₁, ContDiff ℝ 1 (F t')) →
      ContDiff ℝ 1 f →
      ContinuousOn (fun p : ℝ × Vec d => F p.1 p.2) (Icc t₀ t₁ ×ˢ univ) →
      ContinuousOn (fun p : ℝ × Vec d => gradient (F p.1) p.2) (Icc t₀ t₁ ×ˢ univ) →
      ContinuousOn (fun p : ℝ × Vec d => combo τ F f p.1 p.2) (Icc t₀ t₁ ×ˢ univ) ∧
        ContinuousOn (fun p : ℝ × Vec d => gradient (combo τ F f p.1) p.2)
          (Icc t₀ t₁ ×ˢ univ) := by
    intro F f hF hf hFc hFg
    have hτc : Continuous fun p : ℝ × Vec d => τ p.1 := hτ.comp continuous_fst
    refine ⟨?_, ?_⟩
    · unfold combo
      exact (hτc.continuousOn.mul hFc).add
        ((continuous_const.sub hτc).continuousOn.mul (hf.continuous.comp continuous_snd).continuousOn)
    · refine ContinuousOn.congr (f := fun p : ℝ × Vec d =>
        τ p.1 • gradient (F p.1) p.2 + (1 - τ p.1) • gradient f p.2) ?_ ?_
      · exact (hτc.continuousOn.smul hFg).add ((continuous_const.sub hτc).continuousOn.smul
          ((continuous_gradient_of_contDiff hf).comp continuous_snd).continuousOn)
      · intro p hp
        exact hgrad hF hf p.1 hp.1 p.2
  have hAc1 : ∀ t' ∈ Icc t₀ t₁, ContDiff ℝ 1 (A t') := fun t' ht' => (hK.contDiff t' ht').1
  have hBc1 : ∀ k, ∀ t' ∈ Icc t₀ t₁, ContDiff ℝ 1 (B k t') :=
    fun k t' ht' => (hK.contDiff t' ht').2 k
  have hslice : ∀ {F : ℝ → Vec d → ℝ}, ContinuousOn (fun p : ℝ × Vec d => F p.1 p.2)
      (Icc t₀ t₁ ×ˢ univ) → ∀ z, ContinuousOn (fun r => F r z) (Icc t₀ t₁) :=
    fun hFc z => hFc.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun r hr => ⟨hr, mem_univ _⟩)
  obtain ⟨M, N, hMN⟩ := hK.growth
  obtain ⟨M₀, N₀, h₀⟩ := hgrowth₀
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t' ht'
    exact ⟨(contDiff_const.mul (hAc1 t' ht')).add (contDiff_const.mul ha₀),
      fun k => (contDiff_const.mul (hBc1 k t' ht')).add (contDiff_const.mul (hb₀ k))⟩
  · obtain ⟨hA, hAg, hB⟩ := hK.continuousOn
    exact ⟨(hcont hAc1 ha₀ hA hAg).1, (hcont hAc1 ha₀ hA hAg).2,
      fun k => hcont (hBc1 k) (hb₀ k) (hB k).1 (hB k).2⟩
  · unfold comboTime
    refine ⟨((hτ'm.comp measurable_fst).mul
      (hAm.sub (ha₀.continuous.measurable.comp measurable_snd))).add
        ((hτ.measurable.comp measurable_fst).mul hK.measurable_time.1), fun k => ?_⟩
    exact ((hτ'm.comp measurable_fst).mul
      ((hBm k).sub ((hb₀ k).continuous.measurable.comp measurable_snd))).add
        ((hτ.measurable.comp measurable_fst).mul (hK.measurable_time.2 k))
  · intro z t' ht'
    have hnz : ∀ r ∈ Icc t₀ t₁, 0 ≤ euclideanNorm (gradient (A r) z) ∧
        ∀ k, 0 ≤ euclideanNorm (gradient (B k r) z) :=
      fun _ _ => ⟨Real.sqrt_nonneg _, fun _ => Real.sqrt_nonneg _⟩
    refine ⟨combo_absCont hτ hτd hτ'm hτb hτ'b z (hslice hK.continuousOn.1 z) (hAd z)
      (hAm.comp (measurable_id.prodMk measurable_const))
      (hK.measurable_time.1.comp (measurable_id.prodMk measurable_const))
      (M := M * (1 + euclideanNorm z) ^ N)
      (fun r hr => by linarith [(hMN r hr z).1, (hnz r hr).1]) t' ht', fun k => ?_⟩
    exact combo_absCont hτ hτd hτ'm hτb hτ'b z (hslice (hK.continuousOn.2.2 k).1 z) (hBd k z)
      ((hBm k).comp (measurable_id.prodMk measurable_const))
      ((hK.measurable_time.2 k).comp (measurable_id.prodMk measurable_const))
      (M := M * (1 + euclideanNorm z) ^ N)
      (fun r hr => by linarith [(hMN r hr z).2 k, (hnz r hr).2 k]) t' ht'
  · refine ⟨2 * (|M| + |M₀|), N + N₀, fun t' ht' z => ?_⟩
    have hz0 : 0 ≤ euclideanNorm z := Real.sqrt_nonneg _
    have hw : 1 ≤ 1 + euclideanNorm z := by linarith
    have hM := mul_pow_le_abs_mul_pow_add (M := M) hw N N₀
    have hM₀ := mul_pow_le_abs_mul_pow_add (M := M₀) hw N₀ N
    rw [add_comm N₀ N] at hM₀
    refine ⟨?_, fun k => ?_⟩
    · rw [hgrad hAc1 ha₀ t' ht' z]
      have := combo_growth_pt (F := A t' z) (f := a₀ z) (F' := A' t' z)
        (gF := gradient (A t') z) (gf := gradient a₀ z) (hτb t') (hτ'b t')
      unfold combo comboTime
      nlinarith [(hMN t' ht' z).1, (h₀ z).1]
    · rw [hgrad (hBc1 k) (hb₀ k) t' ht' z]
      have := combo_growth_pt (F := B k t' z) (f := b₀ k z) (F' := B' k t' z)
        (gF := gradient (B k t') z) (gf := gradient (b₀ k) z) (hτb t') (hτ'b t')
      unfold combo comboTime
      nlinarith [(hMN t' ht' z).2 k, (h₀ z).2 k]

end Lemma919

end QSH
