import QuantitativeStochasticHomogenization.Ch06.Sec04.FluxCorrectorStep6
import QuantitativeStochasticHomogenization.Ch06.Sec04.FluxCorrectorStepsRandom
import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427

/-!
# Proposition 6.2, (6.16): sums of the flux-corrector terms in Step 7

The local terms are measurable with respect to their adapted annuli. For the
centered sum, the separated-sum estimate applies using the uniform bound on the
flux pairing from Step 2 and the error from Step 6. That error decays geometrically
and controls both the expectation difference and the sum of absolute differences.
-/

open MeasureTheory Set Filter
open scoped ContDiff Matrix

noncomputable section

namespace QSH

/-- Departure from the printed proof (erratum E-4.27-S6): item 10 in the S_e form. Step 7, (4.168), for the
`S_k^S` (mirror of `p427_step7_sum_of_sk`; core `osBound_sum_sub_integral_of_separated` and
`separatedByUnit_p427AdaptedAnnulus` reused, measurability `p616_measurable_fluxSk`). -/
theorem p616_step7_sum_of_sk :
  ∀ Λ s : ℝ, 1 < s → s < 2 → ∀ (η : ℝ → ℝ) (a b : ℝ), ContDiff ℝ ∞ η →
    (∀ v, v < a → η v = 0) → (∀ v, b ≤ v → η v = 0) → ∀ (K : ℝ) (m : ℕ),
    (1 / 8 + (2 ^ m)⁻¹) ^ 2 ≤ a → b ≤ (2 - (2 ^ m)⁻¹) ^ 2 → ∀ δ Ck : ℝ, 0 < δ → 0 < Ck →
    ∀ Jδ : CoefficientField 2 Λ → Vec 2 → ℝ → Vec 2 → Vec 2 → ℝ, P616JointClause δ Jδ →
    P616SkLaw s K η b m δ Ck Jδ →
    ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P → ∀ (H : HomogenizationData P)
        (e : Vec 2), euclideanNorm e = 1 → ∀ (φ : Corrector P e) (S : FluxCorrector φ)
        (Q : Mat 2), IsUnit Q.det → 1 ≤ |Q.det| →
        (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) → ‖p427MulVecCLM Q⁻¹‖ ≤ K →
        (∀ v, euclideanNorm (Q⁻¹ *ᵥ v) ≤ euclideanNorm v) → ∀ θ : ℝ, 0 < θ →
        (∀ ρ : ℝ, 2 ^ m ≤ ρ → AEOsBound P (fun w =>
          |∫ x, p427Cutoff Q (fun v => η (v / ρ ^ 2)) x *
            dot (H.homogenized *ᵥ gradient (p427Green Q) x) (S.grad w 0 1 x)|) s θ) →
        ∀ (r R : ℝ) (k₀ n : ℕ), 1 ≤ r → 2 * r ≤ R → 2 ^ m ≤ r * 2 ^ k₀ → 0 < n →
        (2 : ℝ) ^ (n - 1) * r ≤ R →
        OsBound P (fun w => ∑ k ∈ Finset.range n,
            (p616FluxStepS Jδ H.homogenized Q η b δ m e r (k₀ + k) w -
              ∫ w', p616FluxStepS Jδ H.homogenized Q η b δ m e r (k₀ + k) w' ∂P)) s
          (C * (θ + 1) * Real.sqrt (Real.log (R / r) / Real.log 2)) ∧
        OsBound P (fun w => -∑ k ∈ Finset.range n,
            (p616FluxStepS Jδ H.homogenized Q η b δ m e r (k₀ + k) w -
              ∫ w', p616FluxStepS Jδ H.homogenized Q η b δ m e r (k₀ + k) w' ∂P)) s
          (C * (θ + 1) * Real.sqrt (Real.log (R / r) / Real.log 2)) := by
  intro Λ s hs1 hs2 η a b hη h0 h1 K m ham hbm δ Ck hδ hCk Jδ hJ hsk
  obtain ⟨C₁, hC₁, hsum⟩ := osBound_sum_sub_integral_of_separated hs1 hs2.le
  refine ⟨C₁ * Real.sqrt 5 * (Ck + 1), by positivity, ?_⟩
  intro P hP H e he φ S Q hQ hQ1 hQK hQiK hQc θ hθ hY r R k₀ n hr hrR hk₀ hn hnR
  have := hP.1
  have hr0 : 0 < r := one_pos.trans_le hr
  set X : ℕ → CoefficientField 2 Λ → ℝ :=
    fun k => p616FluxStepS Jδ H.homogenized Q η b δ m e r (k₀ + k) with hX
  have hXloc : ∀ k, Measurable[localSigma (p427AdaptedAnnulus Q r (k₀ + k))] (X k) := fun k =>
    p616_measurable_fluxSk Λ δ hδ Jδ hJ H.homogenized e η a b hη h0 h1 m ham hbm Q hQc r hr0 (k₀ + k)
  have hXm : ∀ k, Measurable (X k) := fun k => (hXloc k).mono (localSigma_le _) le_rfl
  have hXos : ∀ k, OsBound P (fun w => |X k w|) s (Ck + θ) := by
    intro k
    set ρ : ℝ := r * 2 ^ (k₀ + k) with hρ
    have hρm : (2 : ℝ) ^ m ≤ ρ := by
      refine hk₀.trans (mul_le_mul_of_nonneg_left ?_ hr0.le)
      exact pow_le_pow_right₀ one_le_two (Nat.le_add_right _ _)
    have hρ1 : 1 ≤ ρ := (one_le_pow₀ one_le_two).trans hρm
    have hpow : ρ ^ (-(δ / 2) / (1 + δ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hρ1
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    have h1' := (hsk P hP H e he φ S Q hQ hQ1 hQK hQiK ρ hρm).add (hY ρ hρm) hs1.le
    have h2 : AEOsBound P (fun w => |X k w|) s (Ck * ρ ^ (-(δ / 2) / (1 + δ)) + θ) :=
      h1'.of_le_ae (hXm k).abs.aemeasurable (Filter.Eventually.of_forall fun w => by
        simp only [hX, p616FluxStepS]
        have key : ∀ x y : ℝ, |x| ≤ |x - y| + |y| := fun x y => by
          simpa only [sub_add_cancel] using abs_add_le (x - y) y
        exact key _ _)
    have h3 := h2.mono_scale (by nlinarith : Ck * ρ ^ (-(δ / 2) / (1 + δ)) + θ ≤ Ck + θ)
    exact ⟨(hXm k).abs, h3.2⟩
  have hsep : ∀ k l, k + 5 ≤ l →
      SeparatedByUnit (p427AdaptedAnnulus Q r (k₀ + k)) (p427AdaptedAnnulus Q r (k₀ + l)) :=
    fun k l hkl => separatedByUnit_p427AdaptedAnnulus hQc hr (by omega)
  obtain ⟨hA, hB⟩ := hsum P localSigma hP.hasUnitRange monotone_localSigma 5 n (by norm_num) hn
    (fun k => p427AdaptedAnnulus Q r (k₀ + k))
    (fun k => measurableSet_p427AdaptedAnnulus Q r (k₀ + k)) hsep X (Ck + θ) hXm hXloc hXos
    r R hr0 hrR hnR
  have hle : C₁ * Real.sqrt 5 * (Ck + θ) * Real.sqrt (Real.log (R / r) / Real.log 2) ≤
      C₁ * Real.sqrt 5 * (Ck + 1) * (θ + 1) * Real.sqrt (Real.log (R / r) / Real.log 2) := by
    have hc : 0 ≤ C₁ * Real.sqrt 5 := by positivity
    have hq : 0 ≤ Real.sqrt (Real.log (R / r) / Real.log 2) := Real.sqrt_nonneg _
    have hk : Ck + θ ≤ (Ck + 1) * (θ + 1) := by nlinarith
    calc C₁ * Real.sqrt 5 * (Ck + θ) * Real.sqrt (Real.log (R / r) / Real.log 2)
        = (C₁ * Real.sqrt 5) * Real.sqrt (Real.log (R / r) / Real.log 2) * (Ck + θ) := by ring
      _ ≤ (C₁ * Real.sqrt 5) * Real.sqrt (Real.log (R / r) / Real.log 2) *
          ((Ck + 1) * (θ + 1)) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = _ := by ring
  have e5 : ((5 : ℕ) : ℝ) = 5 := by norm_num
  rw [e5] at hA hB
  exact ⟨hA.mono_scale hle, hB.mono_scale hle⟩

/-- Departure from the printed proof (erratum E-4.27-S6): item 10 in the S_e form. The expectations in Step 7
(p. 188), the part from (4.163^ā): `Σ_{k<n} (E S_{k₀+k}^S − E Y_{k₀+k}^S)` bounded by
`C` (mirror of `p427_step7_expectation_sum_sub_of_sk`; integrability of `Y^S` from
`p616_step2_term`, measurability from `FluxCorrector.measurable_grad`). -/
theorem p616_step7_expectation_sum_sub_of_sk :
  ∀ Λ : ℝ, 1 < Λ → ∀ s : ℝ, 1 ≤ s → s < 2 → ∀ (η : ℝ → ℝ) (a b : ℝ), 0 < a →
    ContDiff ℝ ∞ η → (∀ v, v < a → η v = 0) → (∀ v, b ≤ v → η v = 0) → ∀ (K : ℝ) (m : ℕ),
    (1 / 8 + (2 ^ m)⁻¹) ^ 2 ≤ a → b ≤ (2 - (2 ^ m)⁻¹) ^ 2 → ∀ δ Ck : ℝ, 0 < δ → 0 < Ck →
    ∀ Jδ : CoefficientField 2 Λ → Vec 2 → ℝ → Vec 2 → Vec 2 → ℝ, P616JointClause δ Jδ →
    P616SkLaw s K η b m δ Ck Jδ →
    ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P → ∀ (H : HomogenizationData P)
        (e : Vec 2), euclideanNorm e = 1 → ∀ (φ : Corrector P e) (S : FluxCorrector φ)
        (Q : Mat 2), IsUnit Q.det → 1 ≤ |Q.det| →
        (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) → ‖p427MulVecCLM Q⁻¹‖ ≤ K →
        (∀ v, euclideanNorm (Q⁻¹ *ᵥ v) ≤ euclideanNorm v) →
        ∀ (r : ℝ) (k₀ n : ℕ), 1 ≤ r → 2 ^ m ≤ r * 2 ^ k₀ →
        |∑ k ∈ Finset.range n,
            ((∫ w, p616FluxStepS Jδ H.homogenized Q η b δ m e r (k₀ + k) w ∂P) -
              ∫ w, (∫ x, p427Cutoff Q (fun v => η (v / (r * 2 ^ (k₀ + k)) ^ 2)) x *
                dot (H.homogenized *ᵥ gradient (p427Green Q) x) (S.grad w 0 1 x)) ∂P)| ≤ C := by
  intro Λ hΛ s hs1 hs2 η a b ha hη h0 h1 K m ham hbm δ Ck hδ hCk Jδ hJ hsk
  obtain ⟨θ, -, hY⟩ := p616_step2_term Λ hΛ s (by linarith) hs2 η a b ha hη h0 h1 K
  set q : ℝ := -(δ / 2) / (1 + δ) with hq
  have hq0 : q < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  set t : ℝ := (2 : ℝ) ^ q with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hq0
  refine ⟨2 * Ck / (1 - t), div_pos (by positivity) (by linarith), ?_⟩
  intro P hP H e he φ S Q hQ hQ1 hQK hQiK hQc r k₀ n hr hk₀
  have := hP.1
  have hr0 : 0 < r := one_pos.trans_le hr
  have hterm : ∀ k : ℕ, |(∫ w, p616FluxStepS Jδ H.homogenized Q η b δ m e r (k₀ + k) w ∂P) -
      ∫ w, (∫ x, p427Cutoff Q (fun v => η (v / (r * 2 ^ (k₀ + k)) ^ 2)) x *
        dot (H.homogenized *ᵥ gradient (p427Green Q) x)
          (S.grad w 0 1 x)) ∂P| ≤ 2 * Ck * t ^ k := by
    intro k
    set ρ : ℝ := r * 2 ^ (k₀ + k) with hρ
    have hρm : (2 : ℝ) ^ m ≤ ρ := hk₀.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ one_le_two (Nat.le_add_right _ _)) hr0.le)
    have hρ1 : 1 ≤ ρ := (one_le_pow₀ one_le_two).trans hρm
    set X := p616FluxStepS Jδ H.homogenized Q η b δ m e r (k₀ + k) with hX
    set Yv : CoefficientField 2 Λ → ℝ := fun w =>
      ∫ x, p427Cutoff Q (fun v => η (v / ρ ^ 2)) x *
        dot (H.homogenized *ᵥ gradient (p427Green Q) x)
          (S.grad w 0 1 x) with hYv
    have hXm : Measurable X :=
      (p616_measurable_fluxSk Λ δ hδ Jδ hJ H.homogenized e η a b hη h0 h1 m ham hbm Q hQc r hr0 (k₀ + k)).mono
        (localSigma_le _) le_rfl
    have hYm : Measurable Yv :=
      p427_measurable_integral_dot_of_field (S.measurable_grad 0 1)
        (c := p427Cutoff Q _) (p427_measurable_cutoff Q
          (hη.comp (contDiff_id.div_const _))) (p427_measurable_mulVec_gradient _ _)
    have hD : AEOsBound P (fun w => |X w - Yv w|) s (Ck * ρ ^ q) :=
      hsk P hP H e he φ S Q hQ hQ1 hQK hQiK ρ hρm
    obtain ⟨hDi, hDle⟩ := p427_aeOsBound_integrable_and_integral_le hD hs1
      (Filter.Eventually.of_forall fun w => abs_nonneg (X w - Yv w))
    obtain ⟨hYi, -⟩ := p427_aeOsBound_integrable_and_integral_le
      (hY P hP H e he φ S Q hQ hQ1 hQK hQiK ρ hρ1) hs1
      (Filter.Eventually.of_forall fun w => abs_nonneg (Yv w))
    have hYi' : Integrable Yv P := (integrable_norm_iff hYm.aestronglyMeasurable).mp
      (by simpa only [Real.norm_eq_abs] using hYi)
    have hDi' : Integrable (fun w => X w - Yv w) P :=
      (integrable_norm_iff (hXm.sub hYm).aestronglyMeasurable).mp
        (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using hDi)
    have hXi : Integrable X P := (hDi'.add hYi').congr
      (Filter.Eventually.of_forall fun w => sub_add_cancel (X w) (Yv w))
    -- `ρ^q ≤ t^k`, since `ρ ≥ 2^k`
    have h2k : (2 : ℝ) ^ k ≤ ρ := by
      have h1k : 1 ≤ r * 2 ^ k₀ := (one_le_pow₀ one_le_two).trans hk₀
      calc (2 : ℝ) ^ k = 1 * 2 ^ k := (one_mul _).symm
        _ ≤ (r * 2 ^ k₀) * 2 ^ k := mul_le_mul_of_nonneg_right h1k (by positivity)
        _ = ρ := by rw [hρ, pow_add]; ring
    have hρt : ρ ^ q ≤ t ^ k := by
      have := Real.rpow_le_rpow_of_nonpos (by positivity) h2k hq0.le
      refine this.trans (le_of_eq ?_)
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_mul zero_le_two, mul_comm]
    calc |(∫ w, X w ∂P) - ∫ w, Yv w ∂P| = |∫ w, (X w - Yv w) ∂P| := by
          rw [integral_sub hXi hYi']
      _ ≤ ∫ w, |X w - Yv w| ∂P := abs_integral_le_integral_abs
      _ ≤ 2 * (Ck * ρ ^ q) := hDle
      _ ≤ 2 * Ck * t ^ k := by nlinarith
  calc _ ≤ ∑ k ∈ Finset.range n, |(∫ w, p616FluxStepS Jδ H.homogenized Q η b δ m e r (k₀ + k) w ∂P) -
        ∫ w, (∫ x, p427Cutoff Q (fun v => η (v / (r * 2 ^ (k₀ + k)) ^ 2)) x *
          dot (H.homogenized *ᵥ gradient (p427Green Q) x)
            (S.grad w 0 1 x)) ∂P| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range n, 2 * Ck * t ^ k := Finset.sum_le_sum fun k _ => hterm k
    _ = 2 * Ck * ∑ k ∈ Finset.Ico 0 n, t ^ k := by
        rw [← Finset.mul_sum, Finset.range_eq_Ico]
    _ ≤ 2 * Ck * (t ^ 0 / (1 - t)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one ht0 ht1) (by positivity)
    _ = 2 * Ck / (1 - t) := by rw [pow_zero]; ring

/-- Departure from the printed proof (erratum E-4.27-S6): item 10 in the S_e form. The random half of (4.167)
from (4.163^ā): `Σ_{k<n} |S_{k₀+k}^S − Y_{k₀+k}^S| = O_s(C)` uniformly in `r, k₀, n` (mirror of
`p427_step7_abs_sub_sum_of_sk`). -/
theorem p616_step7_abs_sub_sum_of_sk :
  ∀ Λ s : ℝ, 1 ≤ s → ∀ (η : ℝ → ℝ) (a b : ℝ), ContDiff ℝ ∞ η →
    (∀ v, v < a → η v = 0) → (∀ v, b ≤ v → η v = 0) → ∀ (K : ℝ) (m : ℕ),
    (1 / 8 + (2 ^ m)⁻¹) ^ 2 ≤ a → b ≤ (2 - (2 ^ m)⁻¹) ^ 2 → ∀ δ Ck : ℝ, 0 < δ → 0 < Ck →
    ∀ Jδ : CoefficientField 2 Λ → Vec 2 → ℝ → Vec 2 → Vec 2 → ℝ, P616JointClause δ Jδ →
    P616SkLaw s K η b m δ Ck Jδ →
    ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P → ∀ (H : HomogenizationData P)
        (e : Vec 2), euclideanNorm e = 1 → ∀ (φ : Corrector P e) (S : FluxCorrector φ)
        (Q : Mat 2), IsUnit Q.det → 1 ≤ |Q.det| →
        (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) → ‖p427MulVecCLM Q⁻¹‖ ≤ K →
        (∀ v, euclideanNorm (Q⁻¹ *ᵥ v) ≤ euclideanNorm v) →
        ∀ (r : ℝ) (k₀ n : ℕ), 1 ≤ r → 2 ^ m ≤ r * 2 ^ k₀ →
        AEOsBound P (fun w => ∑ k ∈ Finset.range n,
          |p616FluxStepS Jδ H.homogenized Q η b δ m e r (k₀ + k) w -
            ∫ x, p427Cutoff Q (fun v => η (v / (r * 2 ^ (k₀ + k)) ^ 2)) x *
            dot (H.homogenized *ᵥ gradient (p427Green Q) x) (S.grad w 0 1 x)|) s C := by
  intro Λ s hs1 η a b hη h0 h1 K m ham hbm δ Ck hδ hCk Jδ hJ hsk
  set q : ℝ := -(δ / 2) / (1 + δ) with hq
  have hq0 : q < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  set t : ℝ := (2 : ℝ) ^ q with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hq0
  refine ⟨Ck / (1 - t), div_pos hCk (by linarith), ?_⟩
  intro P hP H e he φ S Q hQ hQ1 hQK hQiK hQc r k₀ n hr hk₀
  have := hP.1
  have hr0 : 0 < r := one_pos.trans_le hr
  set D : ℕ → CoefficientField 2 Λ → ℝ := fun k w =>
    |p616FluxStepS Jδ H.homogenized Q η b δ m e r (k₀ + k) w -
      ∫ x, p427Cutoff Q (fun v => η (v / (r * 2 ^ (k₀ + k)) ^ 2)) x *
        dot (H.homogenized *ᵥ gradient (p427Green Q) x)
          (S.grad w 0 1 x)| with hD
  have hterm : ∀ k ∈ Finset.range (n + 1), AEOsBound P (D k) s (Ck * t ^ k) := by
    intro k _
    set ρ : ℝ := r * 2 ^ (k₀ + k) with hρ
    have hρm : (2 : ℝ) ^ m ≤ ρ := hk₀.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ one_le_two (Nat.le_add_right _ _)) hr0.le)
    have h2k : (2 : ℝ) ^ k ≤ ρ := by
      have h1k : 1 ≤ r * 2 ^ k₀ := (one_le_pow₀ one_le_two).trans hk₀
      calc (2 : ℝ) ^ k = 1 * 2 ^ k := (one_mul _).symm
        _ ≤ (r * 2 ^ k₀) * 2 ^ k := mul_le_mul_of_nonneg_right h1k (by positivity)
        _ = ρ := by rw [hρ, pow_add]; ring
    have hρt : ρ ^ q ≤ t ^ k := by
      have := Real.rpow_le_rpow_of_nonpos (by positivity) h2k hq0.le
      refine this.trans (le_of_eq ?_)
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_mul zero_le_two, mul_comm]
    exact (hsk P hP H e he φ S Q hQ hQ1 hQK hQiK ρ hρm).mono_scale
      (mul_le_mul_of_nonneg_left hρt hCk.le)
  have hsum := aeOsBound_finset_sum (Finset.range (n + 1)) Finset.nonempty_range_add_one hs1 hterm
  have hDm : ∀ k, Measurable (D k) := fun k =>
    (((p616_measurable_fluxSk Λ δ hδ Jδ hJ H.homogenized e η a b hη h0 h1 m ham hbm Q hQc r hr0 (k₀ + k)).mono
      (localSigma_le _) le_rfl).sub
      (p427_measurable_integral_dot_of_field (S.measurable_grad 0 1)
        (c := p427Cutoff Q _) (p427_measurable_cutoff Q
          (hη.comp (contDiff_id.div_const _))) (p427_measurable_mulVec_gradient _ _))).abs
  have hle : ∑ k ∈ Finset.range (n + 1), Ck * t ^ k ≤ Ck / (1 - t) := by
    rw [← Finset.mul_sum, Finset.range_eq_Ico, div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ hCk.le
    simpa only [pow_zero] using geom_sum_Ico_le_of_lt_one ht0 ht1 (m := 0) (n := n + 1)
  refine (hsum.mono_scale hle).of_le_ae
    (Finset.measurable_sum _ fun k _ => hDm k).aemeasurable
    (Filter.Eventually.of_forall fun w => ?_)
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
    fun k _ _ => abs_nonneg _

end QSH
