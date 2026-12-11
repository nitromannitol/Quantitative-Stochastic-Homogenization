import QuantitativeStochasticHomogenization.Ch09.Sec01.Theorem91Of
import QuantitativeStochasticHomogenization.Ch09.Sec01.SemigroupRegularityIdentity
import QuantitativeStochasticHomogenization.Ch04.Sec03.TrialGapCore
import QuantitativeStochasticHomogenization.Ch02.Sec03.HomogenizedInverse
import QuantitativeStochasticHomogenization.Ch09.HomogenizedKernel

/-!
# Lemma 9.5 from Lemmas 9.2 and 9.6

`lemma_9_5_of`: printed step proved; inputs open (b16: `semigroupSolution_regular_statement`,
obligation card c54; Proposition E.1; Lemmas 9.2 and 9.6). The proof follows AKM.txt 22076–22155.

## ROUTE TABLE

Each row: book step (AKM.txt) — Lean — status.

* `S'(T, K, σ)`: `u(t, x) = O_σ(K t^{-1/2-d/4})` on `[1, T]` (22076–22080) — the claim `hall` —
  as printed.
* (9.29), first equality `u(2t, x) = ∫ u(t, y) P(t, x, y) dy` (22094–22106) —
  `SemigroupRegularity.semigroupSolution_semigroup` (Proposition E.1) — **filled gap**: the book
  states it without proof.
* (9.29), second equality: the split at `P̄(t, x - y)` (22094–22106) — `integral_sub` with
  `integrable_green_snd`, `integrable_homogenizedHeatKernel` and the bound of Lemma 9.2 —
  integrability supplied.
* `∫ u(t, y) P̄(t, x - y) dy = O_σ(K t^{-1/2-d/4})` from `S(T, K, σ)` (22108–22115) — the
  hypothesis `semigroupAverageBound` at `s = t` — as printed.
* `|u(t, z)| ≤ C t^{-1/2} ∧ O_σ(K' t^{-1/2-d/4})` by Lemma 9.2 and `S'` (22117–22123) —
  `lemma_9_2_statement` at every `z` (continuity from b16, `abs_le_of_essSup_le`) — as printed.
* Lemma 9.6 (22125–22132) — `lemma_9_6_statement` at `s = t` — as printed.
* combining, choice of `T₀` with `C T₀^{-δ(2-σ)} ≤ 1/2` (22134–22149) — `aeOsBound_add_two_mul`
  (the sum at every exponent), `hstep` — as printed.
* Step 2: `K₀` from Lemma 9.2, recursion of (9.28) (22150–22155) — `hbase` (the deterministic
  bound and `osBound_of_le_const`), the induction `hall` — as printed.

The constant `K' := 2 C₀ K + K₀` of Step 2 is kept fixed along the recursion, as in the book; it
also dominates the constant of Lemma 9.2, which (9.26) of Lemma 9.6 needs.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- The sum of two `O_s` bounds at every exponent `s > 0`, with the constant `2 · 2^{1/s}`
(the almost sure form of `osBound_add_le_sum`). -/
theorem aeOsBound_add_two_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}
    {s θ₁ θ₂ : ℝ} (hX : AEOsBound P X s θ₁) (hY : AEOsBound P Y s θ₂) :
    AEOsBound P (fun ω => X ω + Y ω) s (2 * (2 : ℝ) ^ s⁻¹ * (θ₁ + θ₂)) := by
  obtain ⟨X', hXX', hX'⟩ := hX.exists_osBound
  obtain ⟨Y', hYY', hY'⟩ := hY.exists_osBound
  refine (osBound_add_le_sum hX' hY').aeOsBound_of_ae_eq ?_
  filter_upwards [hXX', hYY'] with ω h1 h2
  rw [h1, h2]

/-- The solution (9.2) at a fixed `(t, x)` is measurable in the coefficient field. -/
theorem measurable_semigroupSolution_coefficient {P : Measure (CoefficientField d Λ)}
    {g : CoefficientField d Λ → Vec d → Vec d} {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hD : IsSemigroupDecayData P g G DxG DyG) (t : ℝ) (x : Vec d) :
    Measurable (fun a => semigroupSolution g DyG a t x) := by
  have hg : Measurable (fun p : CoefficientField d Λ × Vec d => g p.1 p.2) := hD.stationary.1
  have hDy : Measurable (fun p : CoefficientField d Λ × Vec d => DyG p.1 t x p.2) := by
    have h1 : Measurable (fun p : CoefficientField d Λ × Vec d =>
        ((p.1, t, x, p.2) : CoefficientField d Λ × ℝ × Vec d × Vec d)) :=
      measurable_fst.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_snd))
    have h2 := hD.measurable_gradY.comp h1
    simpa only [Function.comp_def] using h2
  have hdot : Measurable (fun p : CoefficientField d Λ × Vec d =>
      dot (g p.1 p.2) (DyG p.1 t x p.2)) := by
    simp only [dot]
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp hg).mul ((measurable_pi_apply i).comp hDy)
  show Measurable (fun a => -∫ y, dot (g a y) (DyG a t x y))
  exact (hdot.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.neg

/-- **Lemma 9.5 from Lemmas 9.2 and 9.6**, AKM.txt 22014–22018 and 22076–22155: printed step
proved; inputs open (b16: `semigroupSolution_regular_statement`, obligation card c54; Proposition
E.1, for the first equality of (9.29), a filled gap; Lemmas 9.2 and 9.6). -/
theorem lemma_9_5_of
    (hreg : ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → semigroupSolution_regular_statement d Λ)
    (hE1 : ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → propositionE1_statement d Λ)
    (h92 : lemma_9_2_statement) (h96 : lemma_9_6_statement) : lemma_9_5_statement := by
  intro d hd Λ hΛ σ hσ
  obtain ⟨hσ0, hσ2⟩ := hσ
  obtain ⟨C2, hC2⟩ := h92 d hd Λ hΛ
  obtain ⟨δ, hδ, hC6'⟩ := h96 d hd Λ hΛ
  obtain ⟨C6, hC6⟩ := hC6' σ ⟨hσ0, hσ2⟩
  set ε := δ * (2 - σ) with hεdef
  have hε : 0 < ε := mul_pos hδ (by linarith)
  set C2p := max C2 0 with hC2pdef
  have hC2p : 0 ≤ C2p := le_max_right _ _
  set C6p := max C6 1 with hC6pdef
  have hC6p : 0 < C6p := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨C0, hC0def⟩ : ∃ C0 : ℝ, C0 = 2 * (2 : ℝ) ^ σ⁻¹ * (2 : ℝ) ^ ((1 / 2 : ℝ) + (d : ℝ) / 4) :=
    ⟨_, rfl⟩
  have h2s : 1 ≤ (2 : ℝ) ^ σ⁻¹ := Real.one_le_rpow (by norm_num) (inv_nonneg.2 hσ0.le)
  have h2e : 1 ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) + (d : ℝ) / 4) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hC01 : 1 ≤ C0 := by
    rw [hC0def]
    nlinarith [mul_le_mul h2s h2e zero_le_one (by linarith)]
  have hC0 : 0 < C0 := by linarith
  -- Step 1: the time `T₀ ≥ 2` with `C₀ C₆ (T₀/2)^{-δ(2-σ)} ≤ 1/2`
  obtain ⟨T0, hT02, hT0⟩ : ∃ T0 : ℝ, 2 ≤ T0 ∧ C0 * C6p * (T0 / 2) ^ (-ε) ≤ 1 / 2 := by
    have hX : 0 < 2 * C0 * C6p := by positivity
    set R := max 1 ((2 * C0 * C6p) ^ ε⁻¹) with hR
    have hR1 : 1 ≤ R := le_max_left _ _
    refine ⟨2 * R, by linarith, ?_⟩
    rw [mul_div_cancel_left₀ _ two_ne_zero]
    have hpos : 0 < (2 * C0 * C6p) ^ ε⁻¹ := Real.rpow_pos_of_pos hX _
    have h1 : R ^ (-ε) ≤ ((2 * C0 * C6p) ^ ε⁻¹) ^ (-ε) :=
      Real.rpow_le_rpow_of_nonpos hpos (le_max_right _ _) (by linarith)
    have h2 : ((2 * C0 * C6p) ^ ε⁻¹) ^ (-ε) = (2 * C0 * C6p)⁻¹ := by
      rw [← Real.rpow_mul hX.le, mul_neg, inv_mul_cancel₀ hε.ne', Real.rpow_neg_one]
    rw [h2] at h1
    calc C0 * C6p * R ^ (-ε) ≤ C0 * C6p * (2 * C0 * C6p)⁻¹ :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / 2 := by field_simp
  have hT0pos : 0 < T0 := by linarith
  -- Step 2: the constant `K₀` of the base case, from the deterministic bound of Lemma 9.2
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hLg : 0 < Real.log 2 ^ σ⁻¹ := Real.rpow_pos_of_pos hl _
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = (C2p * T0 ^ ((d : ℝ) / 4) + 1) / Real.log 2 ^ σ⁻¹ := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hBdef]
    have := Real.rpow_nonneg hT0pos.le ((d : ℝ) / 4)
    exact div_nonneg (by positivity) hLg.le
  refine ⟨2 * C0 + B + C2p, ?_⟩
  intro P g G DxG DyG hD T K hT hK hS t ht x
  have : IsProbabilityMeasure P := hD.law.1
  obtain ⟨Du, hDu, hsol, hcont⟩ := hreg d hd Λ hΛ P g G DxG DyG hD
  -- the bound of Lemma 9.2 at every point
  have h50 : ∀ a τ y, 0 < τ → |semigroupSolution g DyG a τ y| ≤ C2p * τ ^ (-(1 / 2 : ℝ)) := by
    intro a τ y hτ
    have h0 : 0 ≤ τ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hτ.le _
    refine abs_le_of_essSup_le (hcont a τ hτ) (by positivity) ?_ y
    exact ((hC2 P g G DxG DyG Du hD hDu hsol a τ hτ).1).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) h0))
  have hmeas : ∀ τ y, Measurable (fun a => |semigroupSolution g DyG a τ y|) := fun τ y =>
    continuous_abs.measurable.comp (measurable_semigroupSolution_coefficient hD τ y)
  have hsymm : (homogenizedMatrix P).transpose = homogenizedMatrix P :=
    homogenizedMatrix_transpose hD.law (by linarith)
  have hAb : HomogenizedMatrixBounds (homogenizedMatrix P) Λ := fun ξ =>
    ⟨euclideanSq_le_dot_homogenizedMatrix hD.law (by linarith) ξ,
      (homogenizedMatrix_dot_bounds hD.law (by linarith) ξ).2⟩
  set Ks := 2 * C0 * K + B + C2p with hKs
  have hC0K : 0 ≤ C0 * K := by positivity
  have hKs1 : 1 ≤ Ks := by nlinarith
  have hKs0 : 0 ≤ Ks := by linarith
  have hC2Ks : C2p ≤ Ks := by linarith
  have hBKs : B ≤ Ks := by linarith
  have hsplit : ∀ τ : ℝ, 0 < τ →
      τ ^ (-(1 / 2 : ℝ)) = τ ^ ((d : ℝ) / 4) * τ ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) := by
    intro τ hτ
    rw [← Real.rpow_add hτ]
    congr 1
    ring
  -- the base case: `S'(T₀, K', σ)`
  have hbase : ∀ τ ∈ Icc (1 : ℝ) T0, ∀ y : Vec d,
      AEOsBound P (fun a => |semigroupSolution g DyG a τ y|) σ
        (Ks * τ ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4)) := by
    rintro τ ⟨hτ1, hτT⟩ y
    have hτ0 : 0 < τ := by linarith
    have hq : 0 < τ ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) := Real.rpow_pos_of_pos hτ0 _
    have hTd : τ ^ ((d : ℝ) / 4) ≤ T0 ^ ((d : ℝ) / 4) :=
      Real.rpow_le_rpow hτ0.le hτT (by positivity)
    have hT0d : 0 ≤ T0 ^ ((d : ℝ) / 4) := Real.rpow_nonneg hT0pos.le _
    have hle : ∀ a, |semigroupSolution g DyG a τ y| ≤
        (C2p * T0 ^ ((d : ℝ) / 4) + 1) * τ ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) := by
      intro a
      refine (h50 a τ y hτ0).trans ?_
      rw [hsplit τ hτ0]
      calc C2p * (τ ^ ((d : ℝ) / 4) * τ ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4))
          ≤ C2p * (T0 ^ ((d : ℝ) / 4) * τ ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTd hq.le) hC2p
        _ ≤ (C2p * T0 ^ ((d : ℝ) / 4) + 1) * τ ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) := by nlinarith
    have hc : 0 < (C2p * T0 ^ ((d : ℝ) / 4) + 1) * τ ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) :=
      mul_pos (by positivity) hq
    have hos := osBound_of_le_const (P := P) (hmeas τ y) hσ0 hc (Eventually.of_forall hle)
    refine (hos.aeOsBound_of_ae_eq (EventuallyEq.refl _ _)).mono_scale ?_
    rw [mul_div_right_comm, ← hBdef]
    exact mul_le_mul_of_nonneg_right hBKs hq.le
  -- Step 1, (9.28): `S(T, K, σ)` and `S'(τ, K', σ)` give the bound at `2τ`, for `T₀/2 ≤ τ ≤ T`
  have hstep : ∀ τ : ℝ, T0 / 2 ≤ τ → τ ≤ T → 1 ≤ τ →
      (∀ y, AEOsBound P (fun a => |semigroupSolution g DyG a τ y|) σ
        (Ks * τ ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4))) →
      ∀ y, AEOsBound P (fun a => |semigroupSolution g DyG a (2 * τ) y|) σ
        (Ks * (2 * τ) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4)) := by
    intro τ hτT0 hτT hτ1 hIH y
    have hτ0 : 0 < τ := by linarith
    -- (9.26) at time `τ`, with the constant `K'`
    have h26 : ∀ z : Vec d,
        (∀ᵐ a ∂P, |semigroupSolution g DyG a τ z| ≤ Ks * τ ^ (-(1 / 2 : ℝ))) ∧
          AEOsBound P (fun a => |semigroupSolution g DyG a τ z|) σ
            (Ks * τ ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4)) := fun z =>
      ⟨Eventually.of_forall fun a => (h50 a τ z hτ0).trans
        (mul_le_mul_of_nonneg_right hC2Ks (Real.rpow_nonneg hτ0.le _)), hIH z⟩
    have h96τ := hC6 P g G DxG DyG hD Ks τ hKs1 hτ1 h26 τ le_rfl y
    have hSτ := hS τ ⟨hτ1, hτT⟩ τ le_rfl y
    have hsum := aeOsBound_add_two_mul hSτ h96τ
    -- (9.29): the semigroup identity and the split at `P̄(τ, y - z)`
    have hle : ∀ a, |semigroupSolution g DyG a (2 * τ) y| ≤
        |∫ z, semigroupSolution g DyG a τ z *
            homogenizedHeatKernel (homogenizedMatrix P) τ (y - z)| +
          |∫ z, semigroupSolution g DyG a τ z *
            (G a τ y z - homogenizedHeatKernel (homogenizedMatrix P) τ (y - z))| := by
      intro a
      have hid := SemigroupRegularity.semigroupSolution_semigroup (hE1 d hd Λ hΛ) hD a hτ0
        (by linarith : τ < 2 * τ) y
      rw [show 2 * τ - τ = τ by ring] at hid
      have hbd : ∀ᵐ z ∂(volume : Measure (Vec d)),
          ‖semigroupSolution g DyG a τ z‖ ≤ C2p * τ ^ (-(1 / 2 : ℝ)) :=
        Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact h50 a τ z hτ0
      have hum := (hcont a τ hτ0).aestronglyMeasurable (μ := volume)
      have hint2 : Integrable (fun z => semigroupSolution g DyG a τ z * G a τ y z) :=
        (SemigroupRegularity.integrable_green_snd (hD.green a) hτ0 y).bdd_mul hum hbd
      have hint1 : Integrable (fun z => semigroupSolution g DyG a τ z *
          homogenizedHeatKernel (homogenizedMatrix P) τ (y - z)) :=
        ((integrable_homogenizedHeatKernel hsymm hAb hτ0).comp_sub_left y).bdd_mul hum hbd
      have h3 : (fun z => semigroupSolution g DyG a τ z *
          (G a τ y z - homogenizedHeatKernel (homogenizedMatrix P) τ (y - z))) =
          fun z => semigroupSolution g DyG a τ z * G a τ y z -
            semigroupSolution g DyG a τ z *
              homogenizedHeatKernel (homogenizedMatrix P) τ (y - z) :=
        funext fun z => mul_sub _ _ _
      have h4 : (fun z => G a τ y z * semigroupSolution g DyG a τ z) =
          fun z => semigroupSolution g DyG a τ z * G a τ y z :=
        funext fun z => mul_comm _ _
      rw [hid, h3, integral_sub hint2 hint1, h4]
      calc |∫ z, semigroupSolution g DyG a τ z * G a τ y z|
          = |(∫ z, semigroupSolution g DyG a τ z *
                homogenizedHeatKernel (homogenizedMatrix P) τ (y - z)) +
              ((∫ z, semigroupSolution g DyG a τ z * G a τ y z) -
                ∫ z, semigroupSolution g DyG a τ z *
                  homogenizedHeatKernel (homogenizedMatrix P) τ (y - z))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    refine (hsum.of_le_ae (hmeas _ y).aemeasurable (Eventually.of_forall hle)).mono_scale ?_
    -- the constants: `C₀ K + C₀ C₆ τ^{-δ(2-σ)} K' ≤ K'`
    have hτε : τ ^ (-ε) ≤ (T0 / 2) ^ (-ε) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hτT0 (by linarith)
    have hτε0 : 0 ≤ τ ^ (-ε) := Real.rpow_nonneg hτ0.le _
    have h6 : C6 * τ ^ (-ε) ≤ C6p * (T0 / 2) ^ (-ε) :=
      (mul_le_mul_of_nonneg_right (le_max_left C6 1) hτε0).trans
        (mul_le_mul_of_nonneg_left hτε hC6p.le)
    have h7 : C0 * (C6 * τ ^ (-ε)) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left h6 hC0.le).trans (by rw [← mul_assoc]; exact hT0)
    have hkey : C0 * (C6 * τ ^ (-ε)) * Ks ≤ Ks / 2 := by
      calc C0 * (C6 * τ ^ (-ε)) * Ks ≤ 1 / 2 * Ks := mul_le_mul_of_nonneg_right h7 hKs0
        _ = Ks / 2 := by ring
    have hC0K' : C0 * K ≤ Ks / 2 := by rw [hKs]; linarith
    have hQ : 0 < (2 * τ) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) := Real.rpow_pos_of_pos (by linarith) _
    have hq2 : τ ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) =
        (2 : ℝ) ^ ((1 / 2 : ℝ) + (d : ℝ) / 4) * (2 * τ) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) := by
      rw [Real.mul_rpow (by norm_num) hτ0.le, ← mul_assoc, ← Real.rpow_add (by norm_num),
        show (1 / 2 : ℝ) + (d : ℝ) / 4 + (-(1 / 2 : ℝ) - (d : ℝ) / 4) = 0 by ring,
        Real.rpow_zero, one_mul]
    rw [hq2]
    have heq : 2 * (2 : ℝ) ^ σ⁻¹ *
        (K * ((2 : ℝ) ^ ((1 / 2 : ℝ) + (d : ℝ) / 4) * (2 * τ) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4)) +
          C6 * τ ^ (-ε) * Ks *
            ((2 : ℝ) ^ ((1 / 2 : ℝ) + (d : ℝ) / 4) * (2 * τ) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4))) =
        (C0 * K + C0 * (C6 * τ ^ (-ε)) * Ks) * (2 * τ) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) := by
      rw [hC0def]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (by linarith) hQ.le
  -- the recursion: `S'(min(T₀ 2ⁿ, 2T), K', σ)` for every `n`
  have hall : ∀ n : ℕ, ∀ τ : ℝ, 1 ≤ τ → τ ≤ 2 * T → τ ≤ T0 * 2 ^ n → ∀ y : Vec d,
      AEOsBound P (fun a => |semigroupSolution g DyG a τ y|) σ
        (Ks * τ ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4)) := by
    intro n
    induction n with
    | zero =>
      intro τ h1 _ h3 y
      exact hbase τ ⟨h1, by simpa using h3⟩ y
    | succ n ih =>
      intro τ h1 h2 h3 y
      by_cases hτn : τ ≤ T0 * 2 ^ n
      · exact ih τ h1 h2 hτn y
      · rw [not_le] at hτn
        have hT0n : T0 ≤ T0 * 2 ^ n :=
          le_mul_of_one_le_right hT0pos.le (one_le_pow₀ (by norm_num))
        rw [pow_succ] at h3
        have h := hstep (τ / 2) (by linarith) (by linarith) (by linarith)
          (fun z => ih (τ / 2) (by linarith) (by linarith) (by linarith) z) y
        rwa [show 2 * (τ / 2) = τ by ring] at h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * T / T0) (by norm_num : (1 : ℝ) < 2)
  have htn : t ≤ T0 * 2 ^ n := by
    have := (div_lt_iff₀ hT0pos).1 hn
    linarith [ht.2]
  refine (hall n t ht.1 ht.2 htn x).mono_scale ?_
  have h1 := mul_le_mul_of_nonneg_left hK hB0
  have h2 := mul_le_mul_of_nonneg_left hK hC2p
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith [ht.1]) _)
  rw [hKs]
  nlinarith

end QSH
