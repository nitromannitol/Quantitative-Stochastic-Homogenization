import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427Step6

/-!
# Proposition 4.27, Step 7 of the gap erratum: the sum of the local terms `S_k`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 4.27 (pp. 181–188), `d = 2`, Step 7 (pp. 187–188), (4.168), for the
local terms `S_k` of the gap erratum E-4.27-S6 (item 10).

Departure from the printed proof (erratum E-4.27-S6), item 10: Step 7 as printed, for the terms
`S_k = −∫ ∇Ψ_k · S(T_k, ·)e` of item 9 (`p427Sk`) in place of the printed
`S_k = −Σ_j ∫_{A_k} ∂_jG J₁^{(δ₂)}(T_k, x, e, e_j)`. The printed argument is unchanged:

* `S_k = O_s(C)`: the book has it from (4.154) and (4.163); here from (4.163^ā)
  (`p427_step6_sk_term`, `|S_k − Y_k| = O_s(C (r2^k)^{-δ₅}) ≤ O_s(C)`) and the bound
  `Y_k = O_s(θ)` of the `k`-th term of (4.159^ā) (the input `hY`, (4.154) in the metric of `ā`);
* `S_k` is `F(Ã_k)`-measurable with `Ã_k` the annulus `r2^{k−3} ≤ |Q⁻¹x| ≤ r2^{k+1}`
  (`p427_measurable_sk`), and the annuli are at distance `≥ 2` for `|k − l| ≥ 5` when `ā ≥ I`
  (`separatedByUnit_p427AdaptedAnnulus`), the printed "independent for `|k − l| ≥ 5`";
* Lemma A.9 and Lemma A.12 on the five subsequences (`osBound_sum_sub_integral_of_separated`).

The time `T_k = (r2^{k−m})^{2/(1+δ)}` is `≥ 1` only for `r2^k ≥ 2^m`, where Step 5 applies. The sum here starts at any such index `k₀` (e.g. the first); the at most `m`
terms below the first one are left to the assembly, which bounds them by `O_s(C)` each.

Main results: `p427_step7_sum_of_sk` (for given `δ, C_k, J₁^{(δ)}` of (4.163^ā)) and its
corollary `p427_step7_sum`.
-/

open MeasureTheory
open scoped ContDiff Matrix

noncomputable section

namespace QSH

/-- Departure from the printed proof (erratum E-4.27-S6), item 10: the `k`-th local term
`S_k = −∫ ∇Ψ_k · S(T_k, ·)e` of Step 7 at the scale `ρ = r2^k`, with
`T_k = (r2^{k−m})^{2/(1+δ)}` (`p427Sk`, `p427StepTime`). -/
def p427StepS {Λ : ℝ} (Jδ : CoefficientField 2 Λ → Vec 2 → ℝ → Vec 2 → Vec 2 → ℝ)
    (abar Q : Mat 2) (η : ℝ → ℝ) (b δ : ℝ) (m : ℕ) (e : Vec 2) (r : ℝ) (k : ℕ) :
    CoefficientField 2 Λ → ℝ :=
  p427Sk Jδ abar (p427Psi Q (fun v => η (v / (r * 2 ^ k) ^ 2)) ((r * 2 ^ k) ^ 2 * b))
    (p427StepTime δ m (r * 2 ^ k)) e

/-- Departure from the printed proof (erratum E-4.27-S6), item 10: **Step 7, (4.168), for the local terms**
(pp. 187–188), for given `δ, C_k, J₁^{(δ)}` of (4.163^ā) (`p427_step6_sk_term`: the joint
measurability `hJ` and the bound `hsk` of `|S_k − Y_k|`), so that the assembly uses one family
`S_k` in every Step 7 bound. Let `s ∈ (1, 2)`, `η` a smooth profile vanishing on
`(-∞, a)` and `[b, ∞)`, and `m` with `(1/8 + 2^{-m})² ≤ a`, `b ≤ (2 − 2^{-m})²`. There is `C` such
that, under the hypotheses of `p427_step7_sum`,
`±Σ_{k<n} (S_{k₀+k} − E S_{k₀+k}) = O_s(C (θ + 1) (log(R/r)/log 2)^{1/2})`. -/
theorem p427_step7_sum_of_sk {Λ : ℝ} {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2)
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
        (∀ v, euclideanNorm (Q⁻¹ *ᵥ v) ≤ euclideanNorm v) → ∀ θ : ℝ, 0 < θ →
        (∀ ρ : ℝ, 2 ^ m ≤ ρ → AEOsBound P (fun w =>
          |∫ x, p427Cutoff Q (fun v => η (v / ρ ^ 2)) x *
            dot (S.homogenized *ᵥ gradient (p427Green Q) x)
              ((S.doubleHalf.corrector e).grad w x)|) s θ) →
        ∀ (r R : ℝ) (k₀ n : ℕ), 1 ≤ r → 2 * r ≤ R → 2 ^ m ≤ r * 2 ^ k₀ → 0 < n →
        (2 : ℝ) ^ (n - 1) * r ≤ R →
        OsBound P (fun w => ∑ k ∈ Finset.range n,
            (p427StepS Jδ S.homogenized Q η b δ m e r (k₀ + k) w -
              ∫ w', p427StepS Jδ S.homogenized Q η b δ m e r (k₀ + k) w' ∂P)) s
          (C * (θ + 1) * Real.sqrt (Real.log (R / r) / Real.log 2)) ∧
        OsBound P (fun w => -∑ k ∈ Finset.range n,
            (p427StepS Jδ S.homogenized Q η b δ m e r (k₀ + k) w -
              ∫ w', p427StepS Jδ S.homogenized Q η b δ m e r (k₀ + k) w' ∂P)) s
          (C * (θ + 1) * Real.sqrt (Real.log (R / r) / Real.log 2)) := by
  obtain ⟨C₁, hC₁, hsum⟩ := osBound_sum_sub_integral_of_separated hs1 hs2.le
  refine ⟨C₁ * Real.sqrt 5 * (Ck + 1), by positivity, ?_⟩
  intro P hP S e he Q hQ hQ1 hQK hQiK hQc θ hθ hY r R k₀ n hr hrR hk₀ hn hnR
  have := hP.1
  have hr0 : 0 < r := one_pos.trans_le hr
  set X : ℕ → CoefficientField 2 Λ → ℝ :=
    fun k => p427StepS Jδ S.homogenized Q η b δ m e r (k₀ + k) with hX
  have hXloc : ∀ k, Measurable[localSigma (p427AdaptedAnnulus Q r (k₀ + k))] (X k) := fun k =>
    p427_measurable_sk hδ hJ S.homogenized e hη h0 h1 m ham hbm hQc hr0 (k₀ + k)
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
    have h1' := (hsk P hP S e he Q hQ hQ1 hQK hQiK ρ hρm).add (hY ρ hρm) hs1.le
    have h2 : AEOsBound P (fun w => |X k w|) s (Ck * ρ ^ (-(δ / 2) / (1 + δ)) + θ) :=
      h1'.of_le_ae (hXm k).abs.aemeasurable (Filter.Eventually.of_forall fun w => by
        simp only [hX, p427StepS]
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

/-- Departure from the printed proof (erratum E-4.27-S6), item 10: **Step 7, (4.168), for the local terms**
(pp. 187–188). Let `s ∈ (1, 2)`, `η` a smooth profile vanishing on `(-∞, a)` and `[b, ∞)`, and
`m` with `(1/8 + 2^{-m})² ≤ a`, `b ≤ (2 − 2^{-m})²` (so that `B_{r2^{k−m}}` of the support of
`∇Ψ_k` lies in `Ã_k`). There are `δ, C` and the localized `J₁^{(δ)}` such that, for the
correctors of `S.doubleHalf`, `|e| ≤ 1`, `Q` with `|Qv| ≤ K|v|`, `‖Q⁻¹‖ ≤ K`, `|det Q| ≥ 1` and
`|Q⁻¹v| ≤ |v|` (`ā ≥ I`), if the `k`-th term `Y_k = ∫ η_k^ā ā∇G^ā · ∇φ_e` of (4.159^ā) is
`O_s(θ)` at every real scale `ρ ≥ 2^m` ((4.154) in the metric of `ā`), then for `r ≥ 1`,
`2r ≤ R`, any index `k₀` (e.g. the first) with `r2^{k₀} ≥ 2^m` and `n` scales with
`2^{n−1}r ≤ R`,
`Σ_{k<n} (S_{k₀+k} − E S_{k₀+k}) = O_s(C (θ + 1) (log(R/r)/log 2)^{1/2})`. -/
theorem p427_step7_sum {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2)
    {η : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hη : ContDiff ℝ ∞ η) (h0 : ∀ v, v < a → η v = 0)
    (h1 : ∀ v, b ≤ v → η v = 0) (K : ℝ) (m : ℕ) (ham : (1 / 8 + (2 ^ m)⁻¹) ^ 2 ≤ a)
    (hbm : b ≤ (2 - (2 ^ m)⁻¹) ^ 2) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∃ Jδ : CoefficientField 2 Λ → Vec 2 → ℝ → Vec 2 → Vec 2 → ℝ,
      ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P → ∀ (S : HomogenizationData P)
        (e : Vec 2), euclideanNorm e ≤ 1 → ∀ (Q : Mat 2), IsUnit Q.det → 1 ≤ |Q.det| →
        (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) → ‖p427MulVecCLM Q⁻¹‖ ≤ K →
        (∀ v, euclideanNorm (Q⁻¹ *ᵥ v) ≤ euclideanNorm v) → ∀ θ : ℝ, 0 < θ →
        (∀ ρ : ℝ, 2 ^ m ≤ ρ → AEOsBound P (fun w =>
          |∫ x, p427Cutoff Q (fun v => η (v / ρ ^ 2)) x *
            dot (S.homogenized *ᵥ gradient (p427Green Q) x)
              ((S.doubleHalf.corrector e).grad w x)|) s θ) →
        ∀ (r R : ℝ) (k₀ n : ℕ), 1 ≤ r → 2 * r ≤ R → 2 ^ m ≤ r * 2 ^ k₀ → 0 < n →
        (2 : ℝ) ^ (n - 1) * r ≤ R →
        OsBound P (fun w => ∑ k ∈ Finset.range n,
            (p427StepS Jδ S.homogenized Q η b δ m e r (k₀ + k) w -
              ∫ w', p427StepS Jδ S.homogenized Q η b δ m e r (k₀ + k) w' ∂P)) s
          (C * (θ + 1) * Real.sqrt (Real.log (R / r) / Real.log 2)) ∧
        OsBound P (fun w => -∑ k ∈ Finset.range n,
            (p427StepS Jδ S.homogenized Q η b δ m e r (k₀ + k) w -
              ∫ w', p427StepS Jδ S.homogenized Q η b δ m e r (k₀ + k) w' ∂P)) s
          (C * (θ + 1) * Real.sqrt (Real.log (R / r) / Real.log 2)) := by
  obtain ⟨δ, Ck, hδ, -, hCk, Jδ, hJ, hsk⟩ :=
    p427_step6_sk_term hΛ hs1.le hs2 ha hη h0 h1 K m
  obtain ⟨C, hC, h⟩ := p427_step7_sum_of_sk hs1 hs2 hη h0 h1 K m ham hbm hδ hCk hJ hsk
  exact ⟨δ, C, hδ, hC, Jδ, h⟩

end QSH
