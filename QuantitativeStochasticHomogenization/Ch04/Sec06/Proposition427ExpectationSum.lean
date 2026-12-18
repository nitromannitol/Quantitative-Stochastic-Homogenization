import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427StepsRandom
import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427Step4

/-!
# Proposition 4.27, Step 7: the expectations of the local terms, the part from (4.163^ā)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 4.27 (pp. 181–188), `d = 2`, Step 7, the bound of the expectations
`|Σ_{k ≤ k*} E S_k| ≤ C` (p. 188), for the local terms `S_k` of the gap erratum
E-4.27-S6 (`p427StepS`).

Departure from the printed proof (erratum E-4.27-S6), item 10: with the terms `S_k` of the erratum, the printed
chain `|Σ E S_k| ≤ C + |E[(φ_e ∗ Φ_r)(0) − (φ_e ∗ Φ_R)(0)]| ≤ C + C exp(−cr)` (by (4.167),
(4.150), (3.106)) splits into `Σ (E S_k − E Y_k)`, with `Y_k = ∫ η_k^ā ā∇G^ā · ∇φ_e` the `k`-th
term of (4.159^ā), and `Σ E Y_k`. This file proves the first part: by (4.163^ā)
(`p427_step6_sk_term`) `E|S_k − Y_k| ≤ 2C (r2^k)^{-δ₅}`, a geometric sum in `k`, so
`|Σ_{k<n} (E S_{k₀+k} − E Y_{k₀+k})| ≤ C` uniformly in `r`, `k₀`, `n`
(`p427_step7_expectation_sum_sub_of_sk`), and the random half of (4.167) from (4.163^ā),
`Σ_{k<n} |S_{k₀+k} − Y_{k₀+k}| = O_s(C)` (`p427_step7_abs_sub_sum_of_sk`). Both take the
`δ, C_k, J₁^{(δ)}` of (4.163^ā) as inputs, as `p427_step7_sum_of_sk` does, so that the assembly
uses one family `S_k`. The part `Σ E Y_k`, which needs (4.167^ā) and (3.106) in the
metric of `ā`, is open.
-/

open MeasureTheory
open scoped ContDiff Matrix

noncomputable section

namespace QSH

/-- The mean of an almost surely nonnegative `X ≤ O_s(θ)` with `s ≥ 1`: `X` is integrable with
`E X ≤ 2θ` (`OsBound.integrable_and_integral_le` for a measurable version). -/
theorem p427_aeOsBound_integrable_and_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {s θ : ℝ} (h : AEOsBound P X s θ) (hs : 1 ≤ s)
    (hX0 : ∀ᵐ u ∂P, 0 ≤ X u) : Integrable X P ∧ ∫ u, X u ∂P ≤ 2 * θ := by
  obtain ⟨Z, hXZ, hZ⟩ := h.exists_osBound
  have hZ' : OsBound P (fun u => max (Z u) 0) s θ := by
    refine ⟨hZ.1.max measurable_const, hZ.2.1, hZ.2.2.1, ?_⟩
    simpa only [max_assoc, max_self] using hZ.2.2.2
  have hae : X =ᵐ[P] fun u => max (Z u) 0 := by
    filter_upwards [hXZ, hX0] with u h1 h2
    rw [← h1, max_eq_left h2]
  obtain ⟨hi, hle⟩ := hZ'.integrable_and_integral_le hs fun u => le_max_right _ _
  exact ⟨hi.congr hae.symm, (integral_congr_ae hae).trans_le hle⟩

/-- Departure from the printed proof (erratum E-4.27-S6), item 10: the expectations in Step 7 (p. 188),
the part of `|Σ E S_k| ≤ C` that comes from (4.163^ā), for given `δ, C_k, J₁^{(δ)}` of (4.163^ā)
(`hJ`, `hsk` as in `p427_step7_sum_of_sk`), so that the `S_k` are those of every other Step 7
bound: `Σ_{k<n} (E S_{k₀+k} − E Y_{k₀+k})` is bounded by `C` uniformly in `r, k₀, n`
(geometric sum of `E|S_k − Y_k| ≤ 2C (r2^k)^{-δ₅}`). -/
theorem p427_step7_expectation_sum_sub_of_sk {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs1 : 1 ≤ s)
    (hs2 : s < 2)
    {η : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hη : ContDiff ℝ ∞ η) (h0 : ∀ v, v < a → η v = 0)
    (h1 : ∀ v, b ≤ v → η v = 0) (K : ℝ) (m : ℕ) (ham : (1 / 8 + (2 ^ m)⁻¹) ^ 2 ≤ a)
    (hbm : b ≤ (2 - (2 ^ m)⁻¹) ^ 2) {δ Ck : ℝ} (hδ : 0 < δ) (hCk : 0 < Ck)
    {Jδ : CoefficientField 2 Λ → Vec 2 → ℝ → Vec 2 → Vec 2 → ℝ}
    (hJ : ∀ (abar : Mat 2) (T : ℝ), 0 ≤ T → ∀ (U V : Set (Vec 2)), MeasurableSet U →
      (∀ x ∈ U, ball x (T ^ ((1 + δ) / 2)) ⊆ V) → ∀ i j : Fin 2,
      @Measurable (CoefficientField 2 Λ × Vec 2) ℝ
        (@Prod.instMeasurableSpace _ _ (localSigma V) _) _
        (fun w => U.indicator (fun x => p427LocalS Jδ abar w.1 x T i j) w.2))
    (hsk : ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P → ∀ (S : HomogenizationData P)
      (e : Vec 2), euclideanNorm e ≤ 1 → ∀ (Q : Mat 2), IsUnit Q.det → 1 ≤ |Q.det| →
      (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) → ‖p427MulVecCLM Q⁻¹‖ ≤ K →
      ∀ ρ : ℝ, 2 ^ m ≤ ρ →
      AEOsBound P (fun w => |p427Sk Jδ S.homogenized
          (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) (p427StepTime δ m ρ) e w -
        ∫ x, p427Cutoff Q (fun v => η (v / ρ ^ 2)) x *
          dot (S.homogenized *ᵥ gradient (p427Green Q) x)
            ((S.doubleHalf.corrector e).grad w x)|) s
        (Ck * ρ ^ (-(δ / 2) / (1 + δ)))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P → ∀ (S : HomogenizationData P)
        (e : Vec 2), euclideanNorm e ≤ 1 → ∀ (Q : Mat 2), IsUnit Q.det → 1 ≤ |Q.det| →
        (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) → ‖p427MulVecCLM Q⁻¹‖ ≤ K →
        (∀ v, euclideanNorm (Q⁻¹ *ᵥ v) ≤ euclideanNorm v) →
        ∀ (r : ℝ) (k₀ n : ℕ), 1 ≤ r → 2 ^ m ≤ r * 2 ^ k₀ →
        |∑ k ∈ Finset.range n,
            ((∫ w, p427StepS Jδ S.homogenized Q η b δ m e r (k₀ + k) w ∂P) -
              ∫ w, (∫ x, p427Cutoff Q (fun v => η (v / (r * 2 ^ (k₀ + k)) ^ 2)) x *
                dot (S.homogenized *ᵥ gradient (p427Green Q) x)
                  ((S.doubleHalf.corrector e).grad w x)) ∂P)| ≤ C := by
  obtain ⟨θ, -, hY⟩ := p427_step2_term hΛ (by linarith) hs2 ha hη h0 h1 K
  set q : ℝ := -(δ / 2) / (1 + δ) with hq
  have hq0 : q < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  set t : ℝ := (2 : ℝ) ^ q with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hq0
  refine ⟨2 * Ck / (1 - t), div_pos (by positivity) (by linarith), ?_⟩
  intro P hP S e he Q hQ hQ1 hQK hQiK hQc r k₀ n hr hk₀
  have := hP.1
  have hr0 : 0 < r := one_pos.trans_le hr
  have hterm : ∀ k : ℕ, |(∫ w, p427StepS Jδ S.homogenized Q η b δ m e r (k₀ + k) w ∂P) -
      ∫ w, (∫ x, p427Cutoff Q (fun v => η (v / (r * 2 ^ (k₀ + k)) ^ 2)) x *
        dot (S.homogenized *ᵥ gradient (p427Green Q) x)
          ((S.doubleHalf.corrector e).grad w x)) ∂P| ≤ 2 * Ck * t ^ k := by
    intro k
    set ρ : ℝ := r * 2 ^ (k₀ + k) with hρ
    have hρm : (2 : ℝ) ^ m ≤ ρ := hk₀.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ one_le_two (Nat.le_add_right _ _)) hr0.le)
    have hρ1 : 1 ≤ ρ := (one_le_pow₀ one_le_two).trans hρm
    set X := p427StepS Jδ S.homogenized Q η b δ m e r (k₀ + k) with hX
    set Yv : CoefficientField 2 Λ → ℝ := fun w =>
      ∫ x, p427Cutoff Q (fun v => η (v / ρ ^ 2)) x *
        dot (S.homogenized *ᵥ gradient (p427Green Q) x)
          ((S.doubleHalf.corrector e).grad w x) with hYv
    have hXm : Measurable X :=
      (p427_measurable_sk hδ hJ S.homogenized e hη h0 h1 m ham hbm hQc hr0 (k₀ + k)).mono
        (localSigma_le _) le_rfl
    have hYm : Measurable Yv :=
      p427_measurable_integral_dot (S.doubleHalf.corrector e)
        (c := p427Cutoff Q _) (p427_measurable_cutoff Q
          (hη.comp (contDiff_id.div_const _))) (p427_measurable_mulVec_gradient _ _)
    have hD : AEOsBound P (fun w => |X w - Yv w|) s (Ck * ρ ^ q) :=
      hsk P hP S e he Q hQ hQ1 hQK hQiK ρ hρm
    obtain ⟨hDi, hDle⟩ := p427_aeOsBound_integrable_and_integral_le hD hs1
      (Filter.Eventually.of_forall fun w => abs_nonneg (X w - Yv w))
    obtain ⟨hYi, -⟩ := p427_aeOsBound_integrable_and_integral_le
      (hY P hP S e he Q hQ hQ1 hQK hQiK ρ hρ1) hs1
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
  calc _ ≤ ∑ k ∈ Finset.range n, |(∫ w, p427StepS Jδ S.homogenized Q η b δ m e r (k₀ + k) w ∂P) -
        ∫ w, (∫ x, p427Cutoff Q (fun v => η (v / (r * 2 ^ (k₀ + k)) ^ 2)) x *
          dot (S.homogenized *ᵥ gradient (p427Green Q) x)
            ((S.doubleHalf.corrector e).grad w x)) ∂P| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range n, 2 * Ck * t ^ k := Finset.sum_le_sum fun k _ => hterm k
    _ = 2 * Ck * ∑ k ∈ Finset.Ico 0 n, t ^ k := by
        rw [← Finset.mul_sum, Finset.range_eq_Ico]
    _ ≤ 2 * Ck * (t ^ 0 / (1 - t)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one ht0 ht1) (by positivity)
    _ = 2 * Ck / (1 - t) := by rw [pow_zero]; ring

/-- Departure from the printed proof (erratum E-4.27-S6), item 10: the expectations in Step 7 (p. 188),
the part of `|Σ E S_k| ≤ C` that comes from (4.163^ā): `Σ_{k<n} (E S_{k₀+k} − E Y_{k₀+k})` is
bounded by `C` uniformly in `r, k₀, n` (geometric sum of `E|S_k − Y_k| ≤ 2C (r2^k)^{-δ₅}`).
The form with given `δ, C_k, J₁^{(δ)}` is `p427_step7_expectation_sum_sub_of_sk`. -/
theorem p427_step7_expectation_sum_sub {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2)
    {η : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hη : ContDiff ℝ ∞ η) (h0 : ∀ v, v < a → η v = 0)
    (h1 : ∀ v, b ≤ v → η v = 0) (K : ℝ) (m : ℕ) (ham : (1 / 8 + (2 ^ m)⁻¹) ^ 2 ≤ a)
    (hbm : b ≤ (2 - (2 ^ m)⁻¹) ^ 2) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∃ Jδ : CoefficientField 2 Λ → Vec 2 → ℝ → Vec 2 → Vec 2 → ℝ,
      ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P → ∀ (S : HomogenizationData P)
        (e : Vec 2), euclideanNorm e ≤ 1 → ∀ (Q : Mat 2), IsUnit Q.det → 1 ≤ |Q.det| →
        (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) → ‖p427MulVecCLM Q⁻¹‖ ≤ K →
        (∀ v, euclideanNorm (Q⁻¹ *ᵥ v) ≤ euclideanNorm v) →
        ∀ (r : ℝ) (k₀ n : ℕ), 1 ≤ r → 2 ^ m ≤ r * 2 ^ k₀ →
        |∑ k ∈ Finset.range n,
            ((∫ w, p427StepS Jδ S.homogenized Q η b δ m e r (k₀ + k) w ∂P) -
              ∫ w, (∫ x, p427Cutoff Q (fun v => η (v / (r * 2 ^ (k₀ + k)) ^ 2)) x *
                dot (S.homogenized *ᵥ gradient (p427Green Q) x)
                  ((S.doubleHalf.corrector e).grad w x)) ∂P)| ≤ C := by
  obtain ⟨δ, Ck, hδ, -, hCk, Jδ, hJ, hsk⟩ := p427_step6_sk_term hΛ hs1.le hs2 ha hη h0 h1 K m
  obtain ⟨C, hC, h⟩ := p427_step7_expectation_sum_sub_of_sk hΛ hs1.le hs2 ha hη h0 h1 K m ham hbm
    hδ hCk hJ hsk
  exact ⟨δ, C, hδ, hC, Jδ, h⟩

/-- Departure from the printed proof (erratum E-4.27-S6), item 10: **the random half of (4.167), from (4.163^ā)**
(p. 187, "(4.159) and (4.163)"), for given `δ, C_k, J₁^{(δ)}` of (4.163^ā) (`hJ`, `hsk` as in
`p427_step7_sum_of_sk`): `Σ_{k<n} |S_{k₀+k} − Y_{k₀+k}| = O_s(C)` uniformly in `r, k₀, n`, with
`Y_k = ∫ η_k^ā ā∇G^ā · ∇φ_e` the `k`-th term of (4.159^ā). Proof: `|S_k − Y_k| = O_s(C_k ρ_k^q)`,
`q = −(δ/2)/(1+δ)`, at `ρ_k = r2^{k₀+k} ≥ 2^k`, so `ρ_k^q ≤ (2^q)^k`; sum (A.4) over `k ≤ n`. -/
theorem p427_step7_abs_sub_sum_of_sk {Λ : ℝ} {s : ℝ} (hs1 : 1 ≤ s)
    {η : ℝ → ℝ} {a b : ℝ} (hη : ContDiff ℝ ∞ η) (h0 : ∀ v, v < a → η v = 0)
    (h1 : ∀ v, b ≤ v → η v = 0) (K : ℝ) (m : ℕ) (ham : (1 / 8 + (2 ^ m)⁻¹) ^ 2 ≤ a)
    (hbm : b ≤ (2 - (2 ^ m)⁻¹) ^ 2) {δ Ck : ℝ} (hδ : 0 < δ) (hCk : 0 < Ck)
    {Jδ : CoefficientField 2 Λ → Vec 2 → ℝ → Vec 2 → Vec 2 → ℝ}
    (hJ : ∀ (abar : Mat 2) (T : ℝ), 0 ≤ T → ∀ (U V : Set (Vec 2)), MeasurableSet U →
      (∀ x ∈ U, ball x (T ^ ((1 + δ) / 2)) ⊆ V) → ∀ i j : Fin 2,
      @Measurable (CoefficientField 2 Λ × Vec 2) ℝ
        (@Prod.instMeasurableSpace _ _ (localSigma V) _) _
        (fun w => U.indicator (fun x => p427LocalS Jδ abar w.1 x T i j) w.2))
    (hsk : ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P → ∀ (S : HomogenizationData P)
      (e : Vec 2), euclideanNorm e ≤ 1 → ∀ (Q : Mat 2), IsUnit Q.det → 1 ≤ |Q.det| →
      (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) → ‖p427MulVecCLM Q⁻¹‖ ≤ K →
      ∀ ρ : ℝ, 2 ^ m ≤ ρ →
      AEOsBound P (fun w => |p427Sk Jδ S.homogenized
          (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) (p427StepTime δ m ρ) e w -
        ∫ x, p427Cutoff Q (fun v => η (v / ρ ^ 2)) x *
          dot (S.homogenized *ᵥ gradient (p427Green Q) x)
            ((S.doubleHalf.corrector e).grad w x)|) s
        (Ck * ρ ^ (-(δ / 2) / (1 + δ)))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P → ∀ (S : HomogenizationData P)
        (e : Vec 2), euclideanNorm e ≤ 1 → ∀ (Q : Mat 2), IsUnit Q.det → 1 ≤ |Q.det| →
        (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) → ‖p427MulVecCLM Q⁻¹‖ ≤ K →
        (∀ v, euclideanNorm (Q⁻¹ *ᵥ v) ≤ euclideanNorm v) →
        ∀ (r : ℝ) (k₀ n : ℕ), 1 ≤ r → 2 ^ m ≤ r * 2 ^ k₀ →
        AEOsBound P (fun w => ∑ k ∈ Finset.range n,
          |p427StepS Jδ S.homogenized Q η b δ m e r (k₀ + k) w -
            ∫ x, p427Cutoff Q (fun v => η (v / (r * 2 ^ (k₀ + k)) ^ 2)) x *
            dot (S.homogenized *ᵥ gradient (p427Green Q) x)
              ((S.doubleHalf.corrector e).grad w x)|) s C := by
  set q : ℝ := -(δ / 2) / (1 + δ) with hq
  have hq0 : q < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  set t : ℝ := (2 : ℝ) ^ q with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hq0
  refine ⟨Ck / (1 - t), div_pos hCk (by linarith), ?_⟩
  intro P hP S e he Q hQ hQ1 hQK hQiK hQc r k₀ n hr hk₀
  have := hP.1
  have hr0 : 0 < r := one_pos.trans_le hr
  set D : ℕ → CoefficientField 2 Λ → ℝ := fun k w =>
    |p427StepS Jδ S.homogenized Q η b δ m e r (k₀ + k) w -
      ∫ x, p427Cutoff Q (fun v => η (v / (r * 2 ^ (k₀ + k)) ^ 2)) x *
        dot (S.homogenized *ᵥ gradient (p427Green Q) x)
          ((S.doubleHalf.corrector e).grad w x)| with hD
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
    exact (hsk P hP S e he Q hQ hQ1 hQK hQiK ρ hρm).mono_scale
      (mul_le_mul_of_nonneg_left hρt hCk.le)
  have hsum := aeOsBound_finset_sum (Finset.range (n + 1)) Finset.nonempty_range_add_one hs1 hterm
  have hDm : ∀ k, Measurable (D k) := fun k =>
    (((p427_measurable_sk hδ hJ S.homogenized e hη h0 h1 m ham hbm hQc hr0 (k₀ + k)).mono
      (localSigma_le _) le_rfl).sub
      (p427_measurable_integral_dot (S.doubleHalf.corrector e)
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
