import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Terminal

/-!
# Lemma 9.19, setup (eighth part): (9.85)

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, p. 382: "Notice that (9.83) is indeed
satisfied, so that (9.84) is valid. Since K̄(·) is independent of t′ and ∇z · a∇z K̄(z) = 0 by the
equation for the first-order correctors, we have that
∫_t^{t+s} ∫_{Rd} (∂t − ∇z · a∇z) K̃(t′, z) P(t + s − t′, x, z) dz dt′
  ⩽ ∫_t^{t+s−1} ∫_{Rd} (∂t − ∇z · a∇z) K(t′, z, y) P(t + s − t′, x, z) dz dt′
  + ∫_{t+s−2}^{t+s−1} ∫_{Rd} (K(t′, z, y) − K̄(z)) P(t + s − t′, x, z) dz dt′. (9.85)"

The display is read with absolute values (the left side is the quantity bounded in (9.82)), and
the absolute values on the right are inside the time integrals:
`|∫_t^{t+s} ∫ (∂t − ∇z · a∇z) K̃ P dz dt′|
  ≤ ∫_t^{t+s−1} |∫ (∂t − ∇z · a∇z) K(t′, z, y) P dz| dt′ + ∫_{t+s−2}^{t+s−1} |∫ (K(t′, z, y) − K̄(z)) P dz| dt′`.
The integrand of `K̃` is `τ(t′)` times the integrand of `K`, plus `τ′(t′)(K − K̄)P`, plus
`(1 − τ(t′))` times the flux term of `K̄`, which vanishes; `τ ∈ [0, 1]`, `τ = 0` after `t + s − 1`,
and `τ′ = −1` on `[t + s − 2, t + s − 1)`, `0` elsewhere. Step 1 of the book bounds the first
integrand pointwise in `t′`, and Step 2 the second.

Contents:
* `classIntegrand`: the integrand of (9.84) (weak form) for a function of the two-scale class;
* `twoScaleClassTime_combo`, `twoScaleClassGrad_combo`, `classIntegrand_combo`: the integrand for
  `K̃` is `τ · (integrand for K) + τ′ (K − K̄)P + (1 − τ) · (integrand for K̄)`;
* `isTwoScaleCoefficients_const`: `K̄` (time-independent coefficients) is in the class;
* `display_9_85_of`: (9.85) at one coefficient field, from the conclusions of `duhamelTwoScale_statement` for `K`, `K̃`, `K̄`
  and the vanishing of the flux term of `K̄` at almost every time;
* `ae_terminal_classIntegrand_eq_zero`: that vanishing, almost surely, for every `s > 0`;
* `display_9_85`: (9.85) almost surely, for `s ≥ 2` (for `s ∈ [1, 2)`: erratum L919-tau,
  `Lemma919Short.lean`).
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

namespace Lemma919

variable {d : ℕ}

/-- **The integrand of (9.84)** for `W = A + ∑_k B_k φ_k` of the two-scale class, in the weak form
of `duhamelTwoScale_statement`: `∂ₜW(t′, z) P(T − t′, x, z) + a(z)∇W(t′, z) · ∇zP(T − t′, x, z)`. -/
def classIntegrand {Λ : ℝ} (a : CoefficientField d Λ) (G : ℝ → Vec d → Vec d → ℝ)
    (DyG : ℝ → Vec d → Vec d → Vec d) (φ : Fin d → Vec d → ℝ) (Dφ : Fin d → Vec d → Vec d)
    (A A' : ℝ → Vec d → ℝ) (B B' : Fin d → ℝ → Vec d → ℝ) (T : ℝ) (x : Vec d) (t' : ℝ)
    (z : Vec d) : ℝ :=
  twoScaleClassTime A' B' φ t' z * G (T - t') x z +
    dot ((a z).mulVec (twoScaleClassGrad A B φ Dφ t' z)) (DyG (T - t') x z)

theorem dot_smul_add_smul (c₁ c₂ : ℝ) (u v w : Vec d) :
    dot (c₁ • u + c₂ • v) w = c₁ * dot u w + c₂ * dot v w := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc]

/-- **The time density of `K̃`**: `∂ₜK̃ = τ′(K − K̄) + τ∂ₜK`. -/
theorem twoScaleClassTime_combo (τ τ' : ℝ → ℝ) (A A' : ℝ → Vec d → ℝ)
    (B B' : Fin d → ℝ → Vec d → ℝ) (a₀ : Vec d → ℝ) (b₀ : Fin d → Vec d → ℝ)
    (φ : Fin d → Vec d → ℝ) (t' : ℝ) (z : Vec d) :
    twoScaleClassTime (comboTime τ τ' A A' a₀) (fun k => comboTime τ τ' (B k) (B' k) (b₀ k)) φ
        t' z =
      τ' t' * (twoScaleClass A B φ t' z - twoScaleClass (fun _ => a₀) (fun k _ => b₀ k) φ t' z) +
        τ t' * twoScaleClassTime A' B' φ t' z := by
  unfold twoScaleClassTime twoScaleClass comboTime
  have h1 : ∑ k, (τ' t' * (B k t' z - b₀ k z) + τ t' * B' k t' z) * φ k z =
      τ' t' * (∑ k, B k t' z * φ k z - ∑ k, b₀ k z * φ k z) +
        τ t' * ∑ k, B' k t' z * φ k z := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h1]
  ring

/-- **The gradient of `K̃`**: `∇K̃ = τ∇K + (1 − τ)∇K̄`, for coefficients differentiable at `z`. -/
theorem twoScaleClassGrad_combo (τ : ℝ → ℝ) (A : ℝ → Vec d → ℝ) (B : Fin d → ℝ → Vec d → ℝ)
    (a₀ : Vec d → ℝ) (b₀ : Fin d → Vec d → ℝ) (φ : Fin d → Vec d → ℝ)
    (Dφ : Fin d → Vec d → Vec d) (t' : ℝ) (z : Vec d) (hA : DifferentiableAt ℝ (A t') z)
    (hB : ∀ k, DifferentiableAt ℝ (B k t') z) (ha : DifferentiableAt ℝ a₀ z)
    (hb : ∀ k, DifferentiableAt ℝ (b₀ k) z) :
    twoScaleClassGrad (combo τ A a₀) (fun k => combo τ (B k) (b₀ k)) φ Dφ t' z =
      τ t' • twoScaleClassGrad A B φ Dφ t' z +
        (1 - τ t') • twoScaleClassGrad (fun _ => a₀) (fun k _ => b₀ k) φ Dφ t' z := by
  have gA : gradient (combo τ A a₀ t') z =
      τ t' • gradient (A t') z + (1 - τ t') • gradient a₀ z :=
    gradient_const_mul_add hA ha _ _
  have gB : ∀ k, gradient (combo τ (B k) (b₀ k) t') z =
      τ t' • gradient (B k t') z + (1 - τ t') • gradient (b₀ k) z := fun k =>
    gradient_const_mul_add (hB k) (hb k) _ _
  unfold twoScaleClassGrad
  rw [gA]
  simp only [gB]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, combo]
  have hs : ∑ k, (φ k z * (τ t' * gradient (B k t') z i + (1 - τ t') * gradient (b₀ k) z i) +
        (τ t' * B k t' z + (1 - τ t') * b₀ k z) * Dφ k z i) =
      τ t' * ∑ k, (φ k z * gradient (B k t') z i + B k t' z * Dφ k z i) +
        (1 - τ t') * ∑ k, (φ k z * gradient (b₀ k) z i + b₀ k z * Dφ k z i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hs]
  ring

/-- **The integrand of (9.84) for `K̃`** is `τ` times the integrand for `K`, plus `τ′(K − K̄)P`, plus
`(1 − τ)` times the integrand for `K̄` (whose coefficients do not depend on time). -/
theorem classIntegrand_combo {Λ : ℝ} (a : CoefficientField d Λ) (G : ℝ → Vec d → Vec d → ℝ)
    (DyG : ℝ → Vec d → Vec d → Vec d) (φ : Fin d → Vec d → ℝ) (Dφ : Fin d → Vec d → Vec d)
    (τ τ' : ℝ → ℝ) (A A' : ℝ → Vec d → ℝ) (B B' : Fin d → ℝ → Vec d → ℝ) (a₀ : Vec d → ℝ)
    (b₀ : Fin d → Vec d → ℝ) (T : ℝ) (x : Vec d) (t' : ℝ) (z : Vec d)
    (hA : DifferentiableAt ℝ (A t') z) (hB : ∀ k, DifferentiableAt ℝ (B k t') z)
    (ha : DifferentiableAt ℝ a₀ z) (hb : ∀ k, DifferentiableAt ℝ (b₀ k) z) :
    classIntegrand a G DyG φ Dφ (combo τ A a₀) (comboTime τ τ' A A' a₀)
        (fun k => combo τ (B k) (b₀ k)) (fun k => comboTime τ τ' (B k) (B' k) (b₀ k)) T x t' z =
      τ t' * classIntegrand a G DyG φ Dφ A A' B B' T x t' z +
        τ' t' * ((twoScaleClass A B φ t' z -
          twoScaleClass (fun _ => a₀) (fun k _ => b₀ k) φ t' z) * G (T - t') x z) +
        (1 - τ t') * classIntegrand a G DyG φ Dφ (fun _ => a₀) (fun _ _ => 0)
          (fun k _ => b₀ k) (fun _ _ _ => 0) T x t' z := by
  unfold classIntegrand
  rw [twoScaleClassTime_combo, twoScaleClassGrad_combo τ A B a₀ b₀ φ Dφ t' z hA hB ha hb,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dot_smul_add_smul]
  have h0 : twoScaleClassTime (fun _ _ => (0 : ℝ)) (fun _ _ _ => (0 : ℝ)) φ t' z = 0 := by
    simp [twoScaleClassTime]
  rw [h0]
  ring

/-- **`K̄` is of the two-scale class**: time-independent coefficients, `C¹` with polynomial growth,
time densities `0`. -/
theorem isTwoScaleCoefficients_const {t₀ t₁ : ℝ} {a₀ : Vec d → ℝ} {b₀ : Fin d → Vec d → ℝ}
    (ha₀ : ContDiff ℝ 1 a₀) (hb₀ : ∀ k, ContDiff ℝ 1 (b₀ k))
    (hg : ∃ M : ℝ, ∃ N : ℕ, ∀ z, |a₀ z| + euclideanNorm (gradient a₀ z) ≤
      M * (1 + euclideanNorm z) ^ N ∧
        ∀ k, |b₀ k z| + euclideanNorm (gradient (b₀ k) z) ≤ M * (1 + euclideanNorm z) ^ N) :
    IsTwoScaleCoefficients t₀ t₁ (fun _ => a₀) (fun _ _ => 0) (fun k _ => b₀ k)
      (fun _ _ _ => 0) where
  contDiff := fun _ _ => ⟨ha₀, hb₀⟩
  continuousOn := ⟨(ha₀.continuous.comp continuous_snd).continuousOn,
    ((continuous_gradient_of_contDiff ha₀).comp continuous_snd).continuousOn,
    fun k => ⟨((hb₀ k).continuous.comp continuous_snd).continuousOn,
      ((continuous_gradient_of_contDiff (hb₀ k)).comp continuous_snd).continuousOn⟩⟩
  measurable_time := ⟨measurable_const, fun _ => measurable_const⟩
  absCont := fun _ _ _ => ⟨by simp, fun _ => by simp⟩
  growth := by
    obtain ⟨M, N, h⟩ := hg
    exact ⟨M, N, fun _ _ z => ⟨by simpa using (h z).1, fun k => by simpa using (h z).2 k⟩⟩

theorem cutoff_eq_zero {t s r : ℝ} (hr : t + s - 1 ≤ r) : cutoff t s r = 0 := by
  unfold cutoff
  rw [max_eq_right (by linarith), min_eq_right zero_le_one]

theorem cutoffDeriv_eq_zero_of_lt {t s r : ℝ} (hr : r < t + s - 2) : cutoffDeriv t s r = 0 := by
  unfold cutoffDeriv
  split_ifs with h
  · linarith [h.1]
  · rfl

theorem cutoffDeriv_eq_zero_of_ge {t s r : ℝ} (hr : t + s - 1 ≤ r) : cutoffDeriv t s r = 0 := by
  unfold cutoffDeriv
  split_ifs with h
  · linarith [h.2]
  · rfl

theorem cutoffDeriv_eq_neg_one {t s r : ℝ} (h1 : t + s - 2 ≤ r)
    (h2 : r < t + s - 1) : cutoffDeriv t s r = -1 := by
  unfold cutoffDeriv
  rw [ite_eq_left ⟨h1, h2⟩]

theorem ae_ne_real (c : ℝ) : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ c := by
  rw [ae_iff]
  simp

/-- **(9.85)**, p. 382, at one coefficient field, for `s ≥ 2` (for `s ∈ [1, 2)`:
erratum L919-tau, `Lemma919Short.lean`). Hypotheses: the conclusions of `duhamelTwoScale_statement` for the coefficients of
`K` (clamped to
`[t, t + s]`), of `K̃` and of `K̄`; the coefficients of `K` and `K̄` differentiable in space; and the
flux term of `K̄` vanishing at almost every time (`ae_integral_flux_greenGradY_eq_zero`).
Conclusion, with `T = t + s`:
`|∫_t^T ∫ (integrand of K̃)| ≤ ∫_t^{T−1} |∫ (integrand of K)| dt′
  + ∫_{T−2}^{T−1} |∫ (K(t′, z) − K̄(z)) P(T − t′, x, z) dz| dt′`. -/
theorem display_9_85_of {Λ : ℝ} (a : CoefficientField d Λ) (G : ℝ → Vec d → Vec d → ℝ)
    (DyG : ℝ → Vec d → Vec d → Vec d) (φ : Fin d → Vec d → ℝ) (Dφ : Fin d → Vec d → Vec d)
    {KA KA' : ℝ → Vec d → ℝ} {KB KB' : Fin d → ℝ → Vec d → ℝ} {a₀ : Vec d → ℝ}
    {b₀ : Fin d → Vec d → ℝ} {t s : ℝ} (x : Vec d) (hs : 2 ≤ s)
    (hdiff : ∀ t' ∈ Icc t (t + s), ∀ z,
      DifferentiableAt ℝ (KA t') z ∧ ∀ k, DifferentiableAt ℝ (KB k t') z)
    (ha₀ : Differentiable ℝ a₀) (hb₀ : ∀ k, Differentiable ℝ (b₀ k))
    (hK : (∀ t' ∈ Ico t (t + s),
        Integrable (classIntegrand a G DyG φ Dφ KA KA' KB KB' (t + s) x t')) ∧
      IntervalIntegrable (fun t' => ∫ z, classIntegrand a G DyG φ Dφ KA KA' KB KB' (t + s) x t' z)
        volume t (t + s))
    (hKt : (∀ t' ∈ Ico t (t + s), Integrable (classIntegrand a G DyG φ Dφ
        (combo (cutoff t s) KA a₀) (comboTime (cutoff t s) (cutoffDeriv t s) KA KA' a₀)
        (fun k => combo (cutoff t s) (KB k) (b₀ k))
        (fun k => comboTime (cutoff t s) (cutoffDeriv t s) (KB k) (KB' k) (b₀ k)) (t + s) x t')) ∧
      IntervalIntegrable (fun t' => ∫ z, classIntegrand a G DyG φ Dφ
        (combo (cutoff t s) KA a₀) (comboTime (cutoff t s) (cutoffDeriv t s) KA KA' a₀)
        (fun k => combo (cutoff t s) (KB k) (b₀ k))
        (fun k => comboTime (cutoff t s) (cutoffDeriv t s) (KB k) (KB' k) (b₀ k)) (t + s) x t' z)
        volume t (t + s))
    (hKb : ∀ t' ∈ Ico t (t + s), Integrable (classIntegrand a G DyG φ Dφ (fun _ => a₀)
      (fun _ _ => 0) (fun k _ => b₀ k) (fun _ _ _ => 0) (t + s) x t'))
    (hzero : ∀ᵐ t' ∂(volume : Measure ℝ), t' ∈ Ioo t (t + s) →
      ∫ z, classIntegrand a G DyG φ Dφ (fun _ => a₀) (fun _ _ => 0) (fun k _ => b₀ k)
        (fun _ _ _ => 0) (t + s) x t' z = 0) :
    |∫ t' in t..(t + s), ∫ z, classIntegrand a G DyG φ Dφ
        (combo (cutoff t s) KA a₀) (comboTime (cutoff t s) (cutoffDeriv t s) KA KA' a₀)
        (fun k => combo (cutoff t s) (KB k) (b₀ k))
        (fun k => comboTime (cutoff t s) (cutoffDeriv t s) (KB k) (KB' k) (b₀ k)) (t + s) x t' z| ≤
      (∫ t' in t..(t + s - 1),
        |∫ z, classIntegrand a G DyG φ Dφ KA KA' KB KB' (t + s) x t' z|) +
      ∫ t' in (t + s - 2)..(t + s - 1), |∫ z, (twoScaleClass KA KB φ t' z -
        twoScaleClass (fun _ => a₀) (fun k _ => b₀ k) φ t' z) * G (t + s - t') x z| := by
  set T := t + s with hT
  set τ := cutoff t s
  set τ' := cutoffDeriv t s
  set It : ℝ → ℝ := fun t' => ∫ z, classIntegrand a G DyG φ Dφ
    (combo τ KA a₀) (comboTime τ τ' KA KA' a₀) (fun k => combo τ (KB k) (b₀ k))
    (fun k => comboTime τ τ' (KB k) (KB' k) (b₀ k)) T x t' z with hIt
  set F : ℝ → ℝ := fun t' => ∫ z, classIntegrand a G DyG φ Dφ KA KA' KB KB' T x t' z with hF
  set D : ℝ → ℝ := fun t' => ∫ z, (twoScaleClass KA KB φ t' z -
    twoScaleClass (fun _ => a₀) (fun k _ => b₀ k) φ t' z) * G (T - t') x z with hD
  set Fb : ℝ → ℝ := fun t' => ∫ z, classIntegrand a G DyG φ Dφ (fun _ => a₀) (fun _ _ => 0)
    (fun k _ => b₀ k) (fun _ _ _ => 0) T x t' z with hFb
  have htT : t ≤ T := by linarith
  -- Step 1: the integrand of `K̃` at each time of `[t, T)`
  have hstep : ∀ t' ∈ Ico t T, It t' = τ t' * F t' + τ' t' * D t' + (1 - τ t') * Fb t' := by
    intro t' ht'
    have hI := Ico_subset_Icc_self ht'
    have hpt : ∀ z, classIntegrand a G DyG φ Dφ
        (combo τ KA a₀) (comboTime τ τ' KA KA' a₀) (fun k => combo τ (KB k) (b₀ k))
        (fun k => comboTime τ τ' (KB k) (KB' k) (b₀ k)) T x t' z =
          τ t' * classIntegrand a G DyG φ Dφ KA KA' KB KB' T x t' z +
          τ' t' * ((twoScaleClass KA KB φ t' z -
            twoScaleClass (fun _ => a₀) (fun k _ => b₀ k) φ t' z) * G (T - t') x z) +
          (1 - τ t') * classIntegrand a G DyG φ Dφ (fun _ => a₀) (fun _ _ => 0)
            (fun k _ => b₀ k) (fun _ _ _ => 0) T x t' z := fun z =>
      classIntegrand_combo a G DyG φ Dφ τ τ' KA KA' KB KB' a₀ b₀ T x t' z
        (hdiff t' hI z).1 (hdiff t' hI z).2 (ha₀ z) (fun k => hb₀ k z)
    have i1 := (hK.1 t' ht').const_mul (τ t')
    have i3 := (hKb t' ht').const_mul (1 - τ t')
    have i2 : Integrable (fun z => τ' t' * ((twoScaleClass KA KB φ t' z -
        twoScaleClass (fun _ => a₀) (fun k _ => b₀ k) φ t' z) * G (T - t') x z)) := by
      refine ((hKt.1 t' ht').sub (i1.add i3)).congr (Eventually.of_forall fun z => ?_)
      simp only [Pi.sub_apply, Pi.add_apply, hpt z]
      ring
    simp only [hIt, hF, hD, hFb]
    have i12 := i1.add i2
    rw [Pi.add_def] at i12
    rw [integral_congr_ae (Eventually.of_forall hpt), integral_add i12 i3,
      integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul]
  -- Step 2: almost everywhere on `(t, T]`, the term of `K̄` drops
  have hae : ∀ᵐ t' ∂(volume : Measure ℝ), t' ∈ Ioc t T → It t' = τ t' * F t' + τ' t' * D t' := by
    filter_upwards [hzero, ae_ne_real T] with t' h0 hne ht'
    have h1 : t' ∈ Ico t T := ⟨ht'.1.le, lt_of_le_of_ne ht'.2 hne⟩
    have h0' : Fb t' = 0 := h0 ⟨ht'.1, h1.2⟩
    rw [hstep t' h1, h0', mul_zero, add_zero]
  -- integrability
  have hFi : IntervalIntegrable F volume t T := hK.2
  have hτF : IntervalIntegrable (fun t' => τ t' * F t') volume t T :=
    hFi.continuousOn_mul (continuous_cutoff t s).continuousOn
  have hIti : IntervalIntegrable It volume t T := hKt.2
  have hτ'D : IntervalIntegrable (fun t' => τ' t' * D t') volume t T := by
    refine (hIti.sub hτF).congr_ae ?_
    rw [uIoc_of_le htT, EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hae] with t' h ht'
    simp only [h ht']
    ring
  have hsplit : (∫ t' in t..T, It t') = (∫ t' in t..T, τ t' * F t') + ∫ t' in t..T, τ' t' * D t' := by
    rw [← intervalIntegral.integral_add hτF hτ'D]
    exact intervalIntegral.integral_congr_ae' (by
      filter_upwards [hae] with t' h ht'
      exact h ht') (Eventually.of_forall fun t' ht' => by exfalso; linarith [ht'.1, ht'.2])
  have hT1 : t ≤ T - 1 := by linarith
  have hsub : ∀ {u v : ℝ}, t ≤ u → u ≤ v → v ≤ T → uIcc u v ⊆ uIcc t T := fun h1 h2 h3 => by
    rw [uIcc_of_le h2, uIcc_of_le htT]
    exact Icc_subset_Icc h1 h3
  have hτ1 : ∀ r, |τ r| ≤ 1 := fun r => by
    have h := cutoff_mem_Icc t s r
    rw [abs_of_nonneg h.1]
    exact h.2
  have partA : |∫ t' in t..T, τ t' * F t'| ≤ ∫ t' in t..(T - 1), |F t'| := by
    have hA1 := hτF.abs.mono_set (hsub le_rfl hT1 (by linarith))
    have hA2 := hτF.abs.mono_set (hsub hT1 (by linarith) le_rfl)
    calc |∫ t' in t..T, τ t' * F t'| ≤ ∫ t' in t..T, |τ t' * F t'| :=
          intervalIntegral.abs_integral_le_integral_abs htT
      _ = (∫ t' in t..(T - 1), |τ t' * F t'|) + ∫ t' in (T - 1)..T, |τ t' * F t'| :=
          (intervalIntegral.integral_add_adjacent_intervals hA1 hA2).symm
      _ ≤ (∫ t' in t..(T - 1), |F t'|) + ∫ _ in (T - 1)..T, (0 : ℝ) := by
          refine add_le_add ?_ ?_
          · refine intervalIntegral.integral_mono_on hT1 hA1
              (hFi.abs.mono_set (hsub le_rfl hT1 (by linarith))) fun r _ => ?_
            rw [abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (hτ1 r)
          · refine intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) hA2
              intervalIntegrable_const fun r hr => ?_
            rw [show τ r = 0 from cutoff_eq_zero (by linarith [hr.1]), zero_mul, abs_zero]
      _ = ∫ t' in t..(T - 1), |F t'| := by simp
  have partB : |∫ t' in t..T, τ' t' * D t'| ≤ ∫ t' in (T - 2)..(T - 1), |D t'| := by
    have hT2 : t ≤ T - 2 := by linarith
    have hB1 := hτ'D.abs.mono_set (hsub le_rfl hT2 (by linarith))
    have hB2 := hτ'D.abs.mono_set (hsub (u := T - 2) (v := T - 1) hT2 (by linarith) (by linarith))
    have hB3 := hτ'D.abs.mono_set (hsub hT1 (by linarith) le_rfl)
    have hDi : IntervalIntegrable (fun t' => |D t'|) volume (T - 2) (T - 1) := by
      refine hB2.congr_uIoo fun r hr => ?_
      rw [uIoo_of_le (by linarith)] at hr
      simp only
      rw [show τ' r = -1 from cutoffDeriv_eq_neg_one (by linarith [hr.1]) (by linarith [hr.2]),
        neg_one_mul, abs_neg]
    calc |∫ t' in t..T, τ' t' * D t'| ≤ ∫ t' in t..T, |τ' t' * D t'| :=
          intervalIntegral.abs_integral_le_integral_abs htT
      _ = (∫ t' in t..(T - 2), |τ' t' * D t'|) + (∫ t' in (T - 2)..(T - 1), |τ' t' * D t'|) +
            ∫ t' in (T - 1)..T, |τ' t' * D t'| := by
          rw [intervalIntegral.integral_add_adjacent_intervals hB1 hB2,
            intervalIntegral.integral_add_adjacent_intervals (hB1.trans hB2) hB3]
      _ ≤ (∫ _ in t..(T - 2), (0 : ℝ)) + (∫ t' in (T - 2)..(T - 1), |D t'|) +
            ∫ _ in (T - 1)..T, (0 : ℝ) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · refine intervalIntegral.integral_mono_on_of_le_Ioo hT2 hB1
              intervalIntegrable_const fun r hr => ?_
            rw [show τ' r = 0 from cutoffDeriv_eq_zero_of_lt (by linarith [hr.2]), zero_mul,
              abs_zero]
          · refine intervalIntegral.integral_mono_on (by linarith) hB2 hDi fun r _ => ?_
            rw [abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (abs_cutoffDeriv_le t s r)
          · refine intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) hB3
              intervalIntegrable_const fun r hr => ?_
            rw [show τ' r = 0 from cutoffDeriv_eq_zero_of_ge (by linarith [hr.1]), zero_mul,
              abs_zero]
      _ = ∫ t' in (T - 2)..(T - 1), |D t'| := by simp
  have key : |∫ t' in t..T, It t'| ≤ (∫ t' in t..(T - 1), |F t'|) +
      ∫ t' in (T - 2)..(T - 1), |D t'| := by
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add partA partB)
  exact key

/-- **(E.7) against a standard Gaussian**: with the constant of Proposition E.1 at `α = 1/(2Λ)`,
`|P(r, x, z)| ≤ C Φ(2Λr, x − z)` for every Green function of every coefficient field. -/
theorem green_le_heatKernel {Λ : ℝ} (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d), IsParabolicGreenFunction a P DxP DyP →
      ∀ r : ℝ, 0 < r → ∀ x z : Vec d,
        |P r x z| ≤ C * euclideanHeatKernel (2 * Λ * r) (x - z) := by
  obtain ⟨CA, hCA⟩ := Lemma918Bridges.green_gaussian_bound hE1
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  set α : ℝ := (2 * Λ)⁻¹ with hα
  have hα0 : 0 < α := by positivity
  have hα1 : α < Λ⁻¹ := inv_strictAnti₀ hΛ0 (by linarith)
  refine ⟨CA α * (8 * Real.pi * Λ) ^ ((d : ℝ) / 2), fun a P DxP DyP hP r hr x z => ?_⟩
  refine (hCA a P DxP DyP hP α hα0 hα1 r hr x z).trans (le_of_eq ?_)
  unfold euclideanHeatKernel
  have e1 : (4 * Real.pi * (2 * Λ * r)) ^ (-(d : ℝ) / 2) =
      (8 * Real.pi * Λ) ^ (-(d : ℝ) / 2) * r ^ (-(d : ℝ) / 2) := by
    rw [show 4 * Real.pi * (2 * Λ * r) = (8 * Real.pi * Λ) * r by ring,
      Real.mul_rpow (by positivity) hr.le]
  have e2 : -(α * euclideanSq (x - z)) / (4 * r) = -euclideanSq (x - z) / (4 * (2 * Λ * r)) := by
    rw [hα]
    field_simp
  have e3 : (8 * Real.pi * Λ) ^ ((d : ℝ) / 2) * (8 * Real.pi * Λ) ^ (-(d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity), show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring,
      Real.rpow_zero]
  rw [e1, e2]
  calc CA α * (r ^ (-(d : ℝ) / 2) * Real.exp (-euclideanSq (x - z) / (4 * (2 * Λ * r))))
      = CA α * (r ^ (-(d : ℝ) / 2) * Real.exp (-euclideanSq (x - z) / (4 * (2 * Λ * r)))) *
          ((8 * Real.pi * Λ) ^ ((d : ℝ) / 2) * (8 * Real.pi * Λ) ^ (-(d : ℝ) / 2)) := by
        rw [e3, mul_one]
    _ = _ := by ring

/-- **The flux term of `K̄` vanishes at almost every time** (p. 382: "K̄(·) is
independent of t′ and ∇z · a∇z K̄(z) = 0 by the equation for the first-order correctors"),
almost surely: for continuous potentials, all `x`, `y`, `0 < t`, `0 < s`, the integrand of `duhamelTwoScale_statement`
for `K̄` (time densities `0`) has space integral `0` at almost every `t′ ∈ (t, t + s)`. Filled gap
`∫ a∇K̄ · ∇zP = 0` (`ae_integral_flux_greenGradY_eq_zero`). Used by `display_9_85` (`s ≥ 2`) and
by `display_9_85_short` (`s ∈ [1, 2)`). -/
theorem ae_terminal_classIntegrand_eq_zero (hb20 : duhamelTwoScale_statement) {d : ℕ} (hd : 2 ≤ d)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hE1 : propositionE1_statement d Λ) (P : Measure (CoefficientField d Λ))
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
    (φ : (k : Fin d) → Corrector P (unitVector k)) (hG : IsGreenFunctionData P G DxG DyG) :
    ∀ᵐ a ∂P, (∀ k : Fin d, Continuous ((φ k).potential a)) → ∀ y x : Vec d, ∀ t s : ℝ, 0 < t →
      0 < s → ∀ᵐ t' ∂(volume : Measure ℝ), t' ∈ Ioo t (t + s) →
      ∫ z, classIntegrand a (G a) (DyG a) (fun k => (φ k).potential a) (fun k => (φ k).grad a)
        (fun _ => terminalCoeffA (homogenizedMatrix P) (G a) (fun k => (φ k).potential a)
          (t + s) x y) (fun _ _ => 0)
        (fun k _ => terminalCoeffB (homogenizedMatrix P) (G a) (t + s) x y k) (fun _ _ _ => 0)
        (t + s) x t' z = 0 := by
  obtain ⟨CG, hCG⟩ := green_le_heatKernel hE1 hΛ
  filter_upwards [hb20 d hd Λ hΛ P G DxG DyG φ hG,
    ae_all_iff.2 fun k => (φ k).ae_heatCalculusData hΛ,
    ae_all_iff.2 fun k => (φ k).harmonic,
    ae_all_iff.2 fun k => (φ k).locally_square_integrable]
    with a hD hH hharm hloc hcont y x t s ht hs0
  obtain ⟨ha₀, hb₀, hg₀⟩ := terminalCoeff_hyps (homogenizedMatrix P) (G a)
    (fun k => (φ k).potential a) (t + s) x y
  have hKb := isTwoScaleCoefficients_const (t₀ := t) (t₁ := t + s) ha₀ hb₀ hg₀
  have bKb := hD hcont t s ht hs0 x _ _ _ _ hKb
  set b : Fin d → ℝ := fun k => terminalCoeffB (homogenizedMatrix P) (G a) (t + s) x y k x
    with hb
  have hq := hasWeakDivergence_terminalFlux (fun k => (φ k).grad a) a b hharm
  have hqL := memLp_terminalFlux (fun k => (φ k).grad a) hΛ a b (fun k R hR => (hloc k R hR).2)
  have hfill := ae_integral_flux_greenGradY_eq_zero (hG.family.green a)
    (hG.family.sliceGradY a) x hq hqL
  have hfill' := (Measure.measurePreserving_sub_left volume (t + s)).quasiMeasurePreserving.ae
    hfill
  filter_upwards [hfill'] with t' h ht'
  have hr : 0 < t + s - t' := by linarith [ht'.2]
  have hpt : ∀ z, classIntegrand a (G a) (DyG a) (fun k => (φ k).potential a)
      (fun k => (φ k).grad a)
      (fun _ => terminalCoeffA (homogenizedMatrix P) (G a) (fun k => (φ k).potential a)
        (t + s) x y) (fun _ _ => 0)
      (fun k _ => terminalCoeffB (homogenizedMatrix P) (G a) (t + s) x y k) (fun _ _ _ => 0)
      (t + s) x t' z =
        dot ((a z).mulVec (∑ k, b k • (unitVector k + (φ k).grad a z)))
          (DyG a (t + s - t') x z) := fun z => by
    simp only [classIntegrand, terminalGrad_eq]
    simp [twoScaleClassTime, hb]
  rw [integral_congr_ae (Eventually.of_forall hpt)]
  refine h hr ?_ ?_
  · exact (bKb.1 t' ⟨ht'.1.le, ht'.2⟩).congr (Eventually.of_forall hpt)
  · intro k
    exact integrable_green_mul_terminalFlux (fun k => (φ k).grad a) a b hH x
      (Lemma918Bridges.green_continuous_snd (hG.family.green a) hr x)
      (by positivity : (0 : ℝ) < 2 * Λ * (t + s - t'))
      (fun z => hCG a (G a) (DxG a) (DyG a) (hG.family.green a) _ hr x z) k

/-- **(9.85)**, p. 382, almost surely, in the objects of `lemma_9_19_statement`: for
continuous potentials, every `y` at which `t ↦ m(t, y)` is differentiable at positive times,
`0 < t`, `s ≥ 2` with `∂ₜm(·, y)` bounded on `[t, t + s]` (by (9.63)), and every `x`,
`|∫_t^{t+s} ∫ (∂t − ∇z · a∇z)K(t′, z, y) P(t + s − t′, x, z) dz dt′|
  ≤ ∫_t^{t+s−1} |∫ (∂t − ∇z · a∇z)K(t′, z, y) P(t + s − t′, x, z) dz| dt′
  + ∫_{t+s−2}^{t+s−1} |∫ (K(t′, z, y) − K̄(z)) P(t + s − t′, x, z) dz| dt′`,
with `K̄ = terminalExpansion` and the space integrals in the weak form of the statement. The left
side is that of (9.85) by (9.84) (`duhamel_9_84`). Inputs: `duhamelTwoScale_statement` (for `K`, `K̃` and `K̄`), the
Gaussian bound (E.7) (Proposition E.1), and the filled gap `∫ a∇K̄ · ∇zP = 0`
(`ae_integral_flux_greenGradY_eq_zero`). -/
theorem display_9_85 (hb20 : duhamelTwoScale_statement) {d : ℕ} (hd : 2 ≤ d) {Λ : ℝ}
    (hΛ : 1 ≤ Λ) (hE1 : propositionE1_statement d Λ) (P : Measure (CoefficientField d Λ))
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
    (φ : (k : Fin d) → Corrector P (unitVector k)) (hG : IsGreenFunctionData P G DxG DyG)
    (hsymm : (homogenizedMatrix P).transpose = homogenizedMatrix P)
    (hA : HomogenizedMatrixBounds (homogenizedMatrix P) Λ) :
    ∀ᵐ a ∂P, (∀ k : Fin d, Continuous ((φ k).potential a)) → ∀ y : Vec d,
      (∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment (G a) τ y) t) →
      ∀ t s : ℝ, 0 < t → 2 ≤ s → ∀ M : ℝ,
      (∀ r ∈ Icc t (t + s), euclideanNorm (deriv (fun τ => greenFirstMoment (G a) τ y) r) ≤ M) →
      ∀ x : Vec d,
        |∫ t' in t..(t + s), ∫ z,
            (deriv (fun τ => twoScaleFirstMoment (homogenizedMatrix P) (G a)
                (fun k => (φ k).potential a) τ z y) t' * G a (t + s - t') x z +
              dot ((a z).mulVec (twoScaleFirstMomentGrad (homogenizedMatrix P) (G a)
                  (fun k => (φ k).potential a) (fun k => (φ k).grad a) t' z y))
                (DyG a (t + s - t') x z))| ≤
          (∫ t' in t..(t + s - 1), |∫ z,
            (deriv (fun τ => twoScaleFirstMoment (homogenizedMatrix P) (G a)
                (fun k => (φ k).potential a) τ z y) t' * G a (t + s - t') x z +
              dot ((a z).mulVec (twoScaleFirstMomentGrad (homogenizedMatrix P) (G a)
                  (fun k => (φ k).potential a) (fun k => (φ k).grad a) t' z y))
                (DyG a (t + s - t') x z))|) +
          ∫ t' in (t + s - 2)..(t + s - 1), |∫ z,
            (twoScaleFirstMoment (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) t' z y -
              terminalExpansion (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) (t + s)
                x y z) * G a (t + s - t') x z| := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  filter_upwards [hb20 d hd Λ hΛ P G DxG DyG φ hG,
    ae_all_iff.2 fun k => (φ k).ae_heatCalculusData hΛ,
    duhamel_9_84 hb20 hd hΛ P G DxG DyG φ hG hsymm hA,
    ae_terminal_classIntegrand_eq_zero hb20 hd hΛ hE1 P G DxG DyG φ hG]
    with a hD hH h84 hz0 hcont y hm t s ht hs M hmb x
  have hs0 : 0 < s := by linarith
  have hts : t ≤ t + s := by linarith
  have hh := fun k => (hasDerivAt_correctorHeatAverage (hH k) y).1
  have hh' := fun k => (hasDerivAt_correctorHeatAverage (hH k) y).2
  have hK := kernel_isTwoScaleCoefficients (A := homogenizedMatrix P) (G := G a)
    (φ := fun k => (φ k).potential a) (y := y)
    (h' := fun k r => heatAverageTimeDeriv ((φ k).potential a) r y) hsymm hA hΛ0 hm
    (fun k r hr => hh k r hr) (fun k r hr => hh' k r hr) ht hts hmb
  have hC := combo_isTwoScaleCoefficients (A := homogenizedMatrix P) (G := G a)
    (φ := fun k => (φ k).potential a) (y := y)
    (h' := fun k r => heatAverageTimeDeriv ((φ k).potential a) r y) hsymm hA hΛ0 hm
    (fun k r hr => hh k r hr) (fun k r hr => hh' k r hr) ht hts hmb t s (t + s) x
  obtain ⟨ha₀, hb₀, hg₀⟩ := terminalCoeff_hyps (homogenizedMatrix P) (G a)
    (fun k => (φ k).potential a) (t + s) x y
  have hKb := isTwoScaleCoefficients_const (t₀ := t) (t₁ := t + s) ha₀ hb₀ hg₀
  have bK := hD hcont t s ht hs0 x _ _ _ _ hK
  have bC := hD hcont t s ht hs0 x _ _ _ _ hC
  have bKb := hD hcont t s ht hs0 x _ _ _ _ hKb
  have hzero := hz0 hcont y x t s ht hs0
  have main := display_9_85_of a (G a) (DyG a) (fun k => (φ k).potential a)
    (fun k => (φ k).grad a) x hs
    (fun t' ht' z => ⟨((hK.contDiff t' ht').1.differentiable one_ne_zero) z,
      fun k => ((hK.contDiff t' ht').2 k).differentiable one_ne_zero z⟩)
    (ha₀.differentiable one_ne_zero) (fun k => (hb₀ k).differentiable one_ne_zero)
    ⟨bK.1, bK.2.1⟩ ⟨bC.1, bC.2.1⟩ bKb.1 hzero
  have hc : ∀ r ∈ Icc t (t + s), clampTime t (t + s) r = r := fun r hr => clampTime_of_mem hr
  rw [← (h84 hcont y hm t s ht hs M hmb x).2.2]
  refine main.trans (le_of_eq ?_)
  congr 1
  · refine intervalIntegral.integral_congr fun t' ht' => ?_
    rw [uIcc_of_le (by linarith)] at ht'
    have ht'' : t' ∈ Icc t (t + s) := ⟨ht'.1, by linarith [ht'.2]⟩
    have ht'0 : 0 < t' := lt_of_lt_of_le ht ht''.1
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [classIntegrand]
    rw [deriv_twoScaleFirstMoment (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) y hm
        (fun k r hr => hh k r hr) ht'0 z,
      twoScaleFirstMomentGrad_eq (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) y
        (fun k => (φ k).grad a) ht'0 z]
    simp only [twoScaleClassTime, twoScaleClassGrad, hc t' ht'']
  · refine intervalIntegral.integral_congr fun t' ht' => ?_
    rw [uIcc_of_le (by linarith)] at ht'
    have ht'' : t' ∈ Icc t (t + s) := ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    beta_reduce
    rw [kernel_eq_twoScaleClass, terminalExpansion_eq_twoScaleClass _ _ _ _ _ _ t']
    simp only [twoScaleClass, hc t' ht'']

end Lemma919

end QSH
