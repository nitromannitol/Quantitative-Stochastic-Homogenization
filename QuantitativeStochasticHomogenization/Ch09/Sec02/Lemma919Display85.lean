import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Terminal

/-!
# Lemma 9.19, setup (eighth part): (9.85)

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, AKM.txt 23716-23729: "Notice that (9.83) is indeed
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
* `display_9_85_of`: (9.85) at one coefficient field, from the conclusions of b20 for `K`, `K̃`, `K̄`
  and the vanishing of the flux term of `K̄` at almost every time.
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

theorem cutoff_eq_zero {t s r : ℝ} (hs : 2 ≤ s) (hr : t + s - 1 ≤ r) : cutoff t s r = 0 := by
  unfold cutoff
  rw [ite_eq_left hs, max_eq_right (by linarith), min_eq_right zero_le_one]

theorem cutoffDeriv_eq_zero_of_lt {t s r : ℝ} (hr : r < t + s - 2) : cutoffDeriv t s r = 0 := by
  unfold cutoffDeriv
  split_ifs with h
  · linarith [h.2.1]
  · rfl

theorem cutoffDeriv_eq_zero_of_ge {t s r : ℝ} (hr : t + s - 1 ≤ r) : cutoffDeriv t s r = 0 := by
  unfold cutoffDeriv
  split_ifs with h
  · linarith [h.2.2]
  · rfl

theorem cutoffDeriv_eq_neg_one {t s r : ℝ} (hs : 2 ≤ s) (h1 : t + s - 2 ≤ r)
    (h2 : r < t + s - 1) : cutoffDeriv t s r = -1 := by
  unfold cutoffDeriv
  rw [ite_eq_left ⟨hs, h1, h2⟩]

theorem ae_ne_real (c : ℝ) : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ c := by
  rw [ae_iff]
  simp

/-- **(9.85)**, AKM.txt 23716-23729, at one coefficient field, for `s ≥ 2` (for `s < 2`, `K̃ = K`:
filled gap L919-tau). Hypotheses: the conclusions of b20 for the coefficients of `K` (clamped to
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
            rw [show τ r = 0 from cutoff_eq_zero hs (by linarith [hr.1]), zero_mul, abs_zero]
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
      rw [show τ' r = -1 from cutoffDeriv_eq_neg_one hs (by linarith [hr.1]) (by linarith [hr.2]),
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

end Lemma919

end QSH
