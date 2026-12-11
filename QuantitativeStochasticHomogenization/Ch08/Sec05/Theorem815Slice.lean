import QuantitativeStochasticHomogenization.Ch08.Sec05.GreenSliceLargeRadius

/-!
# Theorem 8.15, (8.51) and (8.52): the gradient of the Green function in time slices

(8.51) for `r ∈ [X(x), √t/8]` by the printed display (AKM 20097-20131) with Remark 8.8
(`green_slice_small`), for `r ∈ [√t/8, √t]` by the deterministic bound of erratum 8.5-c (ii)
(`green_slice_large`), and (8.52) by the symmetry (E.3) (AKM 20132-20133):
`theorem_8_15_first_second`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

section Green

variable {Λ : ℝ} {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
  {DxP DyP : ℝ → Vec d → Vec d → Vec d} {DDP : ℝ → Vec d → Vec d → Mat d}

/-- **(8.51) for `r ∈ [X(x), √t/8]`**, by the printed display (AKM 20099-20131) with Remark 8.8:
Lemma 8.2 at the centre `(t + δ, x)` (slice ≤ cylinder), Lemma 8.1 for `P - c` (gradient ≤
oscillation), Theorem 8.7 from `4r` up to `√t/2` (the hypothesis `ParabolicLipschitzEstimateAbove`),
and the Nash–Aronson bound (8.47) on `Q_{√t/2}(t + δ, x)`; the exact time `t` by
`green_slice_le_of_ae_of_grad`. Only the first clause of `IsParabolicGreenRegular` is used (the
weak `x`-gradient at every time). -/
theorem green_slice_small_of_grad {C₁ C₂ CL K α α₁ ε : ℝ} (h81 : CentredLemma81 d Λ C₁)
    (h82 : CentredLemma82 d Λ C₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hCL : 0 ≤ CL) (hK : 0 ≤ K)
    (hα : 0 ≤ α) (hε : 0 < ε) (hεα : α * (1 + ε) ^ 2 ≤ α₁)
    (hP : IsParabolicGreenFunction a P DxP DyP)
    (hRx : ∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y))
    (hNA : NashAronsonUpperBound P α₁ K) {X : Vec d → ℝ}
    (hX : ParabolicLipschitzEstimateAbove a X CL) {x y : Vec d} {t r : ℝ} (ht : 0 < t)
    (hr : 0 < r) (hXr : X x ≤ r) (hr8 : r ≤ Real.sqrt t / 8) :
    (∀ i, MemLp (fun x' => DxP t x' y i) 2 (volume.restrict (ball x r))) ∧
      vectorRms volume (ball x r) (fun x' => DxP t x' y) ≤
        8 * C₁ * C₂ * CL * (K * envelopeConst d α ε *
          (t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t)))) /
          Real.sqrt t := by
  set M := K * envelopeConst d α ε *
    (t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t))) with hMdef
  have hM : 0 ≤ M := by rw [hMdef]; unfold envelopeConst; positivity
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hr2 : r ^ 2 ≤ t / 64 := by
    have := pow_le_pow_left₀ hr.le hr8 2
    rw [div_pow, hsq] at this
    linarith
  set δ := min (ε * t) (r ^ 2) with hδdef
  have hδ : 0 < δ := lt_min (mul_pos hε ht) (pow_pos hr 2)
  have hδt : δ ≤ ε * t := min_le_left _ _
  have hδr : δ ≤ r ^ 2 := min_le_right _ _
  set t₀ := t + δ with ht₀
  set R := Real.sqrt t / 2 with hRdef
  have hR0 : 0 < R := by positivity
  have hR2 : R ^ 2 = t / 4 := by rw [hRdef, div_pow, hsq]; norm_num
  have h4r : 2 * (2 * r) ≤ R := by rw [hRdef]; linarith
  -- the envelope on `Q_R(t₀, x)`
  have hsup : ∀ z ∈ backwardCylinder x t₀ R, |P z.2 z.1 y| ≤ M := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := hz
    have hz1' : euclideanNorm (z.1 - x) < R := hz1
    refine green_abs_le_envelope hNA hK hα hε hεα ht ?_ ?_ ?_
    · have := hz2.1
      linarith
    · have := hz2.2
      linarith
    · rw [hRdef] at hz1'
      have : 0 ≤ (d : ℝ) * Real.sqrt t := mul_nonneg (Nat.cast_nonneg d) hst.le
      have e : ((d : ℝ) + 1) * Real.sqrt t = d * Real.sqrt t + Real.sqrt t := by ring
      linarith
  -- Theorem 8.7 from `4r` to `R`
  obtain ⟨uR, huR1, huR2⟩ := exists_green_cylinder hP y x R (T₀ := t₀ - R ^ 2) (T₁ := t₀)
    (by linarith) (by linarith) Ioo_subset_Icc_self
  have h87 := hX x t₀ R (hXr.trans (by linarith)) uR huR2 (2 * (2 * r)) (by positivity)
    (hXr.trans (by linarith)) h4r
  have hB : scalarRms volume (backwardCylinder x t₀ R)
      (fun z => uR.toFun z - ⨍ w in backwardCylinder x t₀ R, uR.toFun w) ≤ 2 * M :=
    scalarRms_sub_average_le hM fun z hz => by
      rw [(huR1 z hz).1]
      exact hsup z hz
  set A := scalarRms volume (backwardCylinder x t₀ (2 * (2 * r)))
    (fun z => uR.toFun z - ⨍ w in backwardCylinder x t₀ (2 * (2 * r)), uR.toFun w) with hAdef
  have hA : A ≤ 2 * (2 * r) * (CL / R * (2 * M)) := by
    have h1 : 1 / (2 * (2 * r)) * A ≤ CL / R * (2 * M) :=
      h87.trans (mul_le_mul_of_nonneg_left hB (by positivity))
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at h1
    linarith
  -- Lemma 8.1 for `P - c` at radius `2r`
  have hQ4 : backwardCylinder x t₀ (2 * (2 * r)) ⊆ backwardCylinder x t₀ R := by
    refine prod_mono (fun w hw => lt_of_lt_of_le hw h4r) (Ioo_subset_Ioo_left ?_)
    have := pow_le_pow_left₀ (by positivity) h4r 2
    linarith
  have h16 : (2 * (2 * r)) ^ 2 = 16 * r ^ 2 := by ring
  have h4 : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
  have hr2p : 0 < r ^ 2 := pow_pos hr 2
  obtain ⟨u₁, hu₁1, hu₁2⟩ := exists_green_cylinder hP y x (2 * (2 * r))
    (T₀ := t₀ - (2 * (2 * r)) ^ 2) (T₁ := t₀) (by linarith) (by linarith) Ioc_subset_Icc_self
  have hfin : volume (ball x (2 * (2 * r)) ×ˢ Ioc (t₀ - (2 * (2 * r)) ^ 2) t₀) ≠ ⊤ :=
    volume_ball_prod_ne_top x _ (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  set c := ⨍ w in backwardCylinder x t₀ (2 * (2 * r)), uR.toFun w
  set w := subConstParH1Fin (measurableSet_ball' x _) hfin u₁ c
  have h1 := vectorRms_grad_le_of_centredLemma81 h81 hC₁ a x t₀ (2 * r) (by positivity) w
    (isParabolicSolution_subConstParH1Fin _ hfin hu₁2 c)
  have hwA : scalarRms volume (backwardCylinder x t₀ (2 * (2 * r))) w.toFun = A := by
    refine scalarRms_congr_on (measurableSet_backwardCylinder _ _ _) fun z hz => ?_
    rw [subConstParH1Fin_toFun, (hu₁1 z ⟨hz.1, Ioo_subset_Ioc_self hz.2⟩).1, (huR1 z (hQ4 hz)).1]
  rw [hwA] at h1
  -- Lemma 8.2 at radius `r`
  obtain ⟨u₂, hu₂1, hu₂2⟩ := exists_green_cylinder hP y x (2 * r)
    (T₀ := t₀ - (2 * r) ^ 2) (T₁ := t₀) (by linarith) (by linarith) Ioc_subset_Icc_self
  have h2 := h82 a x t₀ r hr u₂ hu₂2
  have hgrad : vectorRms volume (backwardCylinder x t₀ (2 * r)) u₂.grad =
      vectorRms volume (backwardCylinder x t₀ (2 * r)) w.grad := by
    refine vectorRms_congr_on (measurableSet_backwardCylinder _ _ _) fun z hz => ?_
    have hz1 : z.1 ∈ ball x (2 * (2 * r)) := ball_subset_ball_t815 (by linarith) hz.1
    have hz2 : z.2 ∈ Ioc (t₀ - (2 * (2 * r)) ^ 2) t₀ :=
      ⟨by linarith [hz.2.1], hz.2.2.le⟩
    rw [subConstParH1Fin_grad, (hu₂1 z ⟨hz.1, Ioo_subset_Ioc_self hz.2⟩).2, (hu₁1 z ⟨hz1, hz2⟩).2]
  set m := C₂ * (C₁ * (2 * r)⁻¹ * (2 * (2 * r) * (CL / R * (2 * M)))) with hmdef
  have hm : 0 ≤ m := by
    rw [hmdef]
    have := inv_nonneg.2 (show (0 : ℝ) ≤ 2 * r by positivity)
    positivity
  have hsub : Ioo t (t + δ) ⊆ Ioc (t₀ - r ^ 2) t₀ := fun τ hτ =>
    ⟨by linarith [hτ.1], hτ.2.le⟩
  have hae : ∀ᵐ τ ∂(volume.restrict (Ioo t (t + δ))),
      vectorRms volume (ball x r) (fun x' => DxP τ x' y) ≤ m := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h2,
      ae_restrict_mem measurableSet_Ioo] with τ hτ hτm
    have hball : ∀ x' ∈ ball x r, DxP τ x' y = u₂.grad (x', τ) := fun x' hx' =>
      ((hu₂1 (x', τ) ⟨ball_subset_ball_t815 (by linarith) hx',
        ⟨by linarith [hτm.1], by linarith [hτm.2]⟩⟩).2).symm
    rw [vectorRms_congr_on (measurableSet_ball' x r) hball]
    refine hτ.trans (mul_le_mul_of_nonneg_left ?_ hC₂)
    rw [hgrad]
    refine h1.trans (mul_le_mul_of_nonneg_left hA ?_)
    have := inv_nonneg.2 (show (0 : ℝ) ≤ 2 * r by positivity)
    positivity
  have key := green_slice_le_of_ae_of_grad hP hRx y x (isOpen_ball x r) subset_rfl
    (volume_ball_pos x hr).ne' ht hδ hm hae
  refine ⟨key.1, key.2.trans (le_of_eq ?_)⟩
  rw [hmdef, hRdef]
  field_simp
  ring

/-- **(8.51) for `r ∈ [X(x), √t/8]`** under `IsParabolicGreenRegular` (`green_slice_small_of_grad`
with its first clause). -/
theorem green_slice_small {C₁ C₂ CL K α α₁ ε : ℝ} (h81 : CentredLemma81 d Λ C₁)
    (h82 : CentredLemma82 d Λ C₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hCL : 0 ≤ CL) (hK : 0 ≤ K)
    (hα : 0 ≤ α) (hε : 0 < ε) (hεα : α * (1 + ε) ^ 2 ≤ α₁)
    (hP : IsParabolicGreenFunction a P DxP DyP) (hR : IsParabolicGreenRegular a P DxP DyP DDP)
    (hNA : NashAronsonUpperBound P α₁ K) {X : Vec d → ℝ}
    (hX : ParabolicLipschitzEstimateAbove a X CL) {x y : Vec d} {t r : ℝ} (ht : 0 < t)
    (hr : 0 < r) (hXr : X x ≤ r) (hr8 : r ≤ Real.sqrt t / 8) :
    (∀ i, MemLp (fun x' => DxP t x' y i) 2 (volume.restrict (ball x r))) ∧
      vectorRms volume (ball x r) (fun x' => DxP t x' y) ≤
        8 * C₁ * C₂ * CL * (K * envelopeConst d α ε *
          (t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t)))) /
          Real.sqrt t :=
  green_slice_small_of_grad h81 h82 hC₁ hC₂ hCL hK hα hε hεα hP hR.1 hNA hX ht hr hXr hr8

end Green

/-! ## (8.51) and (8.52) from Lemmas 8.1 and 8.2 at a general centre -/

/-- **Theorem 8.15, (8.51)** with the weak `x`-gradient at every time as the only regularity of
`P` (the first clause of `IsParabolicGreenRegular`; the other two clauses enter only (8.52) and
(8.53)), from the statements of Lemmas 8.1 and 8.2 at a general centre with constants `C₁`, `C₂`.
The constant is that of `theorem_8_15_first_second_of_centred`.

ROUTE DEVIATION (erratum 8.5-c, as in `theorem_8_15_first_second_of_centred`): the radii
`r ∈ [√t/8, √t]` by the approved deterministic replacement `green_slice_large_of_grad`; the radii
`r ∈ [X(x), √t/8]` by the printed display (`green_slice_small_of_grad`, AKM 20097-20131). -/
theorem theorem_8_15_first_of_centred {Λ α α₁ K CL C₁ C₂ : ℝ} (hd : 2 ≤ d)
    (hα : 0 < α) (hαα : α < α₁) (hK : 0 < K) (hCL : 0 < CL) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (h81 : CentredLemma81 d Λ C₁) (h82 : CentredLemma82 d Λ C₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP →
      (∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y)) →
      NashAronsonUpperBound P α₁ K → (∀ x, 1 ≤ X x) → ParabolicLipschitzEstimateAbove a X CL →
      (∀ (x y : Vec d) (t : ℝ), 0 < t → X x ≤ Real.sqrt t →
        ∀ r : ℝ, X x ≤ r → r ≤ Real.sqrt t →
          MemLp (fun x' => DxP t x' y) 2 (volume.restrict (ball x r)) ∧
          setMeanLpNorm volume (ball x r) 2 (fun x' => euclideanNorm (DxP t x' y)) ≤
            ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1 / 2) *
              Real.exp (-(α * euclideanSq (x - y)) / (4 * t)))) := by
  have hd0 : 0 < d := by omega
  set ε := min 1 ((α₁ - α) / (3 * α)) with hεdef
  have hε : 0 < ε := lt_min one_pos (div_pos (by linarith) (by positivity))
  have hεα : α * (1 + ε) ^ 2 ≤ α₁ := by
    have h1 : ε ≤ 1 := min_le_left _ _
    have h2 : ε ≤ (α₁ - α) / (3 * α) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hα.le hε.le)]
  set N : ℝ := Real.sqrt ((16 * d + 1) ^ d) with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hG0 : 0 < envelopeConst d α ε := by unfold envelopeConst; positivity
  set C := (8 * C₁ * C₂ * CL + N * (4 * C₁ * C₂)) * (K * envelopeConst d α ε) + 1 with hCdef
  have hC : 0 < C := by rw [hCdef]; positivity
  refine ⟨C, hC, fun a P DxP DyP X hP hRx hNA hX1 hX => ?_⟩
  intro x y t ht _ r hXr hr
  have hr0 : 0 < r := lt_of_lt_of_le one_pos ((hX1 x).trans hXr)
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  set E := t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t)) with hE
  have hE0 : 0 ≤ E := by positivity
  have hrhs : C * t ^ (-(d : ℝ) / 2 - 1 / 2) *
      Real.exp (-(α * euclideanSq (x - y)) / (4 * t)) = C * (E / Real.sqrt t) := by
    rw [hE, Real.rpow_sub ht, Real.sqrt_eq_rpow]
    ring
  have hbase : 0 ≤ E / Real.sqrt t := by positivity
  have hcases : (∀ i, MemLp (fun x' => DxP t x' y i) 2 (volume.restrict (ball x r))) ∧
      vectorRms volume (ball x r) (fun x' => DxP t x' y) ≤ C * (E / Real.sqrt t) := by
    by_cases hr8 : r ≤ Real.sqrt t / 8
    · obtain ⟨h1, h2⟩ := green_slice_small_of_grad h81 h82 hC₁.le hC₂.le hCL.le hK.le hα.le hε
        hεα hP hRx hNA hX ht hr0 hXr hr8
      refine ⟨h1, h2.trans ?_⟩
      rw [← hE]
      have : 8 * C₁ * C₂ * CL * (K * envelopeConst d α ε * E) / Real.sqrt t =
          (8 * C₁ * C₂ * CL) * (K * envelopeConst d α ε) * (E / Real.sqrt t) := by ring
      rw [this, hCdef]
      have : 0 ≤ N * (4 * C₁ * C₂) * (K * envelopeConst d α ε) * (E / Real.sqrt t) := by
        positivity
      have e : ((8 * C₁ * C₂ * CL + N * (4 * C₁ * C₂)) * (K * envelopeConst d α ε) + 1) *
          (E / Real.sqrt t) = 8 * C₁ * C₂ * CL * (K * envelopeConst d α ε) * (E / Real.sqrt t) +
          N * (4 * C₁ * C₂) * (K * envelopeConst d α ε) * (E / Real.sqrt t) +
          E / Real.sqrt t := by ring
      rw [e]
      linarith
    · obtain ⟨h1, h2⟩ := green_slice_large_of_grad hd0 h81 h82 hC₁.le hC₂.le hK.le hα.le hε hεα
        hP hRx hNA ht (le_of_lt (not_le.1 hr8)) hr
      refine ⟨h1, h2.trans ?_⟩
      rw [← hE, ← hN]
      have : N * (4 * C₁ * C₂ * (K * envelopeConst d α ε * E) / Real.sqrt t) =
          (N * (4 * C₁ * C₂)) * (K * envelopeConst d α ε) * (E / Real.sqrt t) := by ring
      rw [this, hCdef]
      have : 0 ≤ 8 * C₁ * C₂ * CL * (K * envelopeConst d α ε) * (E / Real.sqrt t) := by
        positivity
      have e : ((8 * C₁ * C₂ * CL + N * (4 * C₁ * C₂)) * (K * envelopeConst d α ε) + 1) *
          (E / Real.sqrt t) = 8 * C₁ * C₂ * CL * (K * envelopeConst d α ε) * (E / Real.sqrt t) +
          N * (4 * C₁ * C₂) * (K * envelopeConst d α ε) * (E / Real.sqrt t) +
          E / Real.sqrt t := by ring
      rw [e]
      linarith
  refine ⟨memLp_pi_iff.2 hcases.1, ?_⟩
  rw [setMeanLpNorm_eq_ofReal_vectorRms (volume_ball_pos x hr0).ne' hcases.1, hrhs]
  exact ENNReal.ofReal_le_ofReal hcases.2

/-- **Theorem 8.15, (8.51) and (8.52)**, from the statements of Lemmas 8.1 and 8.2 at a general
centre (task M3) with constants `C₁`, `C₂`. The constant
`C = (8 C₁ C₂ CL + 4 (16d + 1)^{d/2} C₁ C₂) K 2^{d/2} e^{α(1 + 1/ε)(d + 1)²/4} + 1`, with
`ε = min(1, (α₁ - α)/(3α))`, depends on `(α, α₁, K, CL, d, Λ)` only (through `C₁`, `C₂`).

ROUTE DEVIATION (erratum 8.5-c): AKM 20015-20017 claim (8.51) for every `r ∈ [X(x), √t]` when
`√t ≥ X(x)`, but the display of the proof (20090-20111) covers only `r ≤ ½√(t - s)` and needs
`½√t ≥ X(x)`. The radii `r ∈ [√t/8, √t]` (including the case `X(x) ≤ √t < 8X(x)`) are proved by the
approved deterministic replacement `green_slice_large` (covering by `C(d)` balls of radius `√t/8`,
Lemmas 8.2, 8.1 and (8.47) on each); the radii `r ∈ [X(x), √t/8]` follow the printed display
(`green_slice_small`). The slice at the exact time `t` (8.5-c (i), a fill) is
`green_slice_le_of_ae`. (8.52) is (8.51) at `(y, x)` with the symmetry (E.3), as printed (20132). -/
theorem theorem_8_15_first_second_of_centred_of_grad {Λ α α₁ K CL C₁ C₂ : ℝ} (hd : 2 ≤ d)
    (hα : 0 < α) (hαα : α < α₁) (hK : 0 < K) (hCL : 0 < CL) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (h81 : CentredLemma81 d Λ C₁) (h82 : CentredLemma82 d Λ C₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP →
      (∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y)) →
      (∀ t x, 0 < t → HasWeakGradient univ (fun y => P t x y) (fun y => DyP t x y)) →
      NashAronsonUpperBound P α₁ K → (∀ x, 1 ≤ X x) → ParabolicLipschitzEstimateAbove a X CL →
      (∀ (x y : Vec d) (t : ℝ), 0 < t → X x ≤ Real.sqrt t →
        ∀ r : ℝ, X x ≤ r → r ≤ Real.sqrt t →
          MemLp (fun x' => DxP t x' y) 2 (volume.restrict (ball x r)) ∧
          setMeanLpNorm volume (ball x r) 2 (fun x' => euclideanNorm (DxP t x' y)) ≤
            ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1 / 2) *
              Real.exp (-(α * euclideanSq (x - y)) / (4 * t)))) ∧
      (∀ (x y : Vec d) (t : ℝ), 0 < t → X y ≤ Real.sqrt t →
        ∀ r : ℝ, X y ≤ r → r ≤ Real.sqrt t →
          MemLp (fun y' => DyP t x y') 2 (volume.restrict (ball y r)) ∧
          setMeanLpNorm volume (ball y r) 2 (fun y' => euclideanNorm (DyP t x y')) ≤
            ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1 / 2) *
              Real.exp (-(α * euclideanSq (x - y)) / (4 * t)))) := by
  obtain ⟨C, hC, hfirst⟩ := theorem_8_15_first_of_centred hd hα hαα hK hCL hC₁ hC₂ h81 h82
  refine ⟨C, hC, fun a P DxP DyP X hP hDx hDy hNA hX1 hX => ?_⟩
  have first := hfirst a P DxP DyP X hP hDx hNA hX1 hX
  refine ⟨first, fun x y t ht hXt r hXr hr => ?_⟩
  obtain ⟨h1, h2⟩ := first y x t ht hXt r hXr hr
  have hw : HasWeakGradient univ (fun y' => P t x y') (fun y' => DxP t y' x) := by
    have h := hDx t x ht
    have e : (fun y' => P t y' x) = fun y' => P t x y' := funext fun y' => hP.symm t ht y' x
    rwa [e] at h
  have heq : ∀ᵐ y', DxP t y' x = DyP t x y' := by
    filter_upwards [HasWeakGradient.ae_eq isOpen_univ hw (hDy t x ht)] with y' hy'
    exact hy' (mem_univ _)
  have heqU : (fun y' => DxP t y' x) =ᵐ[volume.restrict (ball y r)] fun y' => DyP t x y' :=
    ae_restrict_of_ae heq
  refine ⟨h1.ae_eq heqU, ?_⟩
  have hn : (fun y' => euclideanNorm (DxP t y' x)) =ᵐ[((volume (ball y r))⁻¹ •
      volume.restrict (ball y r))] fun y' => euclideanNorm (DyP t x y') :=
    Measure.ae_smul_measure (heqU.mono fun y' hy' => by simp only [hy']) _
  unfold setMeanLpNorm at h2 ⊢
  rw [← eLpNorm_congr_ae hn]
  rwa [euclideanSq_sub_comm y x] at h2

/-- `theorem_8_15_first_second_of_centred_of_grad` under `IsParabolicGreenRegular` (its first two
clauses). -/
theorem theorem_8_15_first_second_of_centred {Λ α α₁ K CL C₁ C₂ : ℝ} (hd : 2 ≤ d)
    (hα : 0 < α) (hαα : α < α₁) (hK : 0 < K) (hCL : 0 < CL) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (h81 : CentredLemma81 d Λ C₁) (h82 : CentredLemma82 d Λ C₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenRegular a P DxP DyP DDP →
      NashAronsonUpperBound P α₁ K → (∀ x, 1 ≤ X x) → ParabolicLipschitzEstimateAbove a X CL →
      (∀ (x y : Vec d) (t : ℝ), 0 < t → X x ≤ Real.sqrt t →
        ∀ r : ℝ, X x ≤ r → r ≤ Real.sqrt t →
          MemLp (fun x' => DxP t x' y) 2 (volume.restrict (ball x r)) ∧
          setMeanLpNorm volume (ball x r) 2 (fun x' => euclideanNorm (DxP t x' y)) ≤
            ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1 / 2) *
              Real.exp (-(α * euclideanSq (x - y)) / (4 * t)))) ∧
      (∀ (x y : Vec d) (t : ℝ), 0 < t → X y ≤ Real.sqrt t →
        ∀ r : ℝ, X y ≤ r → r ≤ Real.sqrt t →
          MemLp (fun y' => DyP t x y') 2 (volume.restrict (ball y r)) ∧
          setMeanLpNorm volume (ball y r) 2 (fun y' => euclideanNorm (DyP t x y')) ≤
            ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1 / 2) *
              Real.exp (-(α * euclideanSq (x - y)) / (4 * t)))) := by
  obtain ⟨C, hC, h⟩ := theorem_8_15_first_second_of_centred_of_grad (Λ := Λ) (α := α) (α₁ := α₁)
    (K := K) (CL := CL) (C₁ := C₁) (C₂ := C₂) hd hα hαα hK hCL hC₁ hC₂ h81 h82
  exact ⟨C, hC, fun a P DxP DyP _ X hP hR => h a P DxP DyP X hP hR.1 hR.2.1⟩

/-- **Theorem 8.15, (8.51) and (8.52)** (the first two conjuncts of `theorem_8_15_statement`), with
Lemmas 8.1 and 8.2 at a general centre (`lemma_8_1_at`, `lemma_8_2_at`); see
`theorem_8_15_first_second_of_centred` for the route and erratum 8.5-c. -/
theorem theorem_8_15_first_second_of_grad (d : ℕ) (Λ α α₁ K CL : ℝ) (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    (hα : 0 < α) (hαα : α < α₁) (hK : 0 < K) (hCL : 0 < CL) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP →
      (∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y)) →
      (∀ t x, 0 < t → HasWeakGradient univ (fun y => P t x y) (fun y => DyP t x y)) →
      NashAronsonUpperBound P α₁ K → (∀ x, 1 ≤ X x) → ParabolicLipschitzEstimateAbove a X CL →
      (∀ (x y : Vec d) (t : ℝ), 0 < t → X x ≤ Real.sqrt t →
        ∀ r : ℝ, X x ≤ r → r ≤ Real.sqrt t →
          MemLp (fun x' => DxP t x' y) 2 (volume.restrict (ball x r)) ∧
          setMeanLpNorm volume (ball x r) 2 (fun x' => euclideanNorm (DxP t x' y)) ≤
            ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1 / 2) *
              Real.exp (-(α * euclideanSq (x - y)) / (4 * t)))) ∧
      (∀ (x y : Vec d) (t : ℝ), 0 < t → X y ≤ Real.sqrt t →
        ∀ r : ℝ, X y ≤ r → r ≤ Real.sqrt t →
          MemLp (fun y' => DyP t x y') 2 (volume.restrict (ball y r)) ∧
          setMeanLpNorm volume (ball y r) 2 (fun y' => euclideanNorm (DyP t x y')) ≤
            ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1 / 2) *
              Real.exp (-(α * euclideanSq (x - y)) / (4 * t)))) := by
  obtain ⟨C₁, hC₁, h81⟩ := lemma_8_1_at (d := d) hΛ (by omega)
  obtain ⟨C₂, hC₂, h82⟩ := lemma_8_2_at d Λ
  exact theorem_8_15_first_second_of_centred_of_grad hd hα hαα hK hCL hC₁ hC₂ h81 h82

/-- `theorem_8_15_first_second_of_grad` under `IsParabolicGreenRegular` (its first two clauses). -/
theorem theorem_8_15_first_second (d : ℕ) (Λ α α₁ K CL : ℝ) (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    (hα : 0 < α) (hαα : α < α₁) (hK : 0 < K) (hCL : 0 < CL) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenRegular a P DxP DyP DDP →
      NashAronsonUpperBound P α₁ K → (∀ x, 1 ≤ X x) → ParabolicLipschitzEstimateAbove a X CL →
      (∀ (x y : Vec d) (t : ℝ), 0 < t → X x ≤ Real.sqrt t →
        ∀ r : ℝ, X x ≤ r → r ≤ Real.sqrt t →
          MemLp (fun x' => DxP t x' y) 2 (volume.restrict (ball x r)) ∧
          setMeanLpNorm volume (ball x r) 2 (fun x' => euclideanNorm (DxP t x' y)) ≤
            ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1 / 2) *
              Real.exp (-(α * euclideanSq (x - y)) / (4 * t)))) ∧
      (∀ (x y : Vec d) (t : ℝ), 0 < t → X y ≤ Real.sqrt t →
        ∀ r : ℝ, X y ≤ r → r ≤ Real.sqrt t →
          MemLp (fun y' => DyP t x y') 2 (volume.restrict (ball y r)) ∧
          setMeanLpNorm volume (ball y r) 2 (fun y' => euclideanNorm (DyP t x y')) ≤
            ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1 / 2) *
              Real.exp (-(α * euclideanSq (x - y)) / (4 * t)))) := by
  obtain ⟨C, hC, h⟩ := theorem_8_15_first_second_of_grad d Λ α α₁ K CL hd hΛ hα hαα hK hCL
  exact ⟨C, hC, fun a P DxP DyP _ X hP hR => h a P DxP DyP X hP hR.1 hR.2.1⟩

/-- **Theorem 8.15, (8.51)** with the weak `x`-gradient at every time as the only regularity of
`P`, with Lemmas 8.1 and 8.2 at a general centre (`lemma_8_1_at`, `lemma_8_2_at`); see
`theorem_8_15_first_of_centred`. -/
theorem theorem_8_15_first (d : ℕ) (Λ α α₁ K CL : ℝ) (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    (hα : 0 < α) (hαα : α < α₁) (hK : 0 < K) (hCL : 0 < CL) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP →
      (∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y)) →
      NashAronsonUpperBound P α₁ K → (∀ x, 1 ≤ X x) → ParabolicLipschitzEstimateAbove a X CL →
      (∀ (x y : Vec d) (t : ℝ), 0 < t → X x ≤ Real.sqrt t →
        ∀ r : ℝ, X x ≤ r → r ≤ Real.sqrt t →
          MemLp (fun x' => DxP t x' y) 2 (volume.restrict (ball x r)) ∧
          setMeanLpNorm volume (ball x r) 2 (fun x' => euclideanNorm (DxP t x' y)) ≤
            ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1 / 2) *
              Real.exp (-(α * euclideanSq (x - y)) / (4 * t)))) := by
  obtain ⟨C₁, hC₁, h81⟩ := lemma_8_1_at (d := d) hΛ (by omega)
  obtain ⟨C₂, hC₂, h82⟩ := lemma_8_2_at d Λ
  exact theorem_8_15_first_of_centred hd hα hαα hK hCL hC₁ hC₂ h81 h82

end QSH
