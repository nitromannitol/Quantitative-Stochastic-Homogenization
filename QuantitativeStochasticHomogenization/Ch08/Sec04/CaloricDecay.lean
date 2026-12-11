import QuantitativeStochasticHomogenization.Ch08.Sec04.Statements
import QuantitativeStochasticHomogenization.Ch08.Sec03.Lemma811Assembly
import QuantitativeStochasticHomogenization.Ch08.Sec03.CylinderOscillation

/-!
# Section 8.4: the decay estimates (3.50) and (3.51) on parabolic cylinders

Armstrong–Kuusi–Mourrat, Theorem 8.12, AKM.txt 19806-19814: the proof "is almost the same as that
of Theorem 3.8 … With Lemma 8.11 in hand, we just need to replace balls by parabolic cylinders".
The model is the beginning of the proofs of (3.46)-(3.49), AKM.txt 6029-6044: "Proposition 3.2 and
Lemma 3.6 yield the existence of `θ(s, k, d, Λ) ∈ (0, 1)` such that, for every `r ≥ r₀`,
`u ∈ A(B_r)`, `k ∈ ℕ`, (3.50) `E_k(θr) ≤ ¼ θ^{1-δ/2} E_k(r) + C r^{-(k+δ)} ‖u‖_{L̲²(B_r)}` and
(3.51) `E_{k+1}(θr) ≤ ¼ θ^{1-δ/2} E_{k+1}(r) + C r^{-(k+1+δ)} ‖u‖_{L̲²(B_r)}`", with one `θ` for
both estimates.

Here, for one coefficient field `a` (deterministic form): the caloric approximation (the parabolic
Proposition 3.2, Theorem 8.3) is the hypothesis `CaloricApproximationHyp A u δ K r₀ R` of
Lemma 8.11 above the scale `r₀`, and Lemma 8.11 replaces Lemma 3.6. The estimates are multiplied
by `(θ r)^k` and `(θ r)^{k+1}`: the distance is `caloricFlatness A k u`, the book's `E_k` times
`r^k`.

One `θ` for `k` and `k + 1`: the proof of Lemma 8.11 (that of Lemma 3.6, AKM 5646-5672) works for
every `θ` below the threshold `min(¼, B^{-2/α})` chosen there (`lemma_8_11_small_ratio`, the same
steps as `lemma_8_11`, for every such `θ`), so the minimum of the thresholds for `k` and `k + 1`
serves both.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The cylinder oscillation `‖u - (u)_{Q_r}‖_{L̲²(Q_r)}` is at most `‖u‖_{L̲²(Q_r)}` (the mean
minimizes the distance to constants). -/
theorem cylinderOscillation_le_scalarRms {r : ℝ} (hr : 0 < r) {u : Vec d × ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (parabolicCylinder d r))) :
    cylinderOscillation u r ≤ scalarRms volume (parabolicCylinder d r) u := by
  have hp := volume_real_parabolicCylinder_pos (d := d) hr
  have h0 : volume (parabolicCylinder d r) ≠ 0 := by
    intro h; simp [measureReal_def, h] at hp
  have htop : volume (parabolicCylinder d r) ≠ ⊤ := by
    intro h; simp [measureReal_def, h] at hp
  have : IsFiniteMeasure (volume.restrict (parabolicCylinder d r)) :=
    isFiniteMeasure_restrict.mpr htop
  have hμ : (volume.restrict (parabolicCylinder d r)).real univ ≠ 0 := by
    rw [measureReal_def, Measure.restrict_apply_univ]
    exact ENNReal.toReal_ne_zero.mpr ⟨h0, htop⟩
  unfold cylinderOscillation scalarRms
  apply Real.sqrt_le_sqrt
  have h1 := average_sq_sub_const _ hμ hu (⨍ y in parabolicCylinder d r, u y)
  rw [h1]
  nlinarith [sq_nonneg (⨍ y in parabolicCylinder d r, u y)]

/-- **Lemma 8.11 for every ratio below a threshold** (AKM 19740-19762; the proof of Lemma 3.6,
AKM 5646-5672, on parabolic cylinders): the steps of `lemma_8_11` (the improvement step
`exists_caloricPoly_improvement`, (8.34), the infimum over `p ∈ Ā_k`), for every
`θ ≤ θ₀ = min(¼, B^{-2/α})`, `B = 4 (C₁ + 1) 2^{k+1} 2^{(d+2)/2}`: the contraction factor
`C₁ (2θ)^{k+1} 2^{(d+2)/2}` is at most `¼ θ^{k+1-α/2}` for each such `θ`. -/
theorem lemma_8_11_small_ratio {Λ : ℝ} (hΛ : 1 ≤ Λ) {α : ℝ} (hα : 0 < α) (k : ℕ) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 4 ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ K X R : ℝ, 1 ≤ X → ∀ u : Vec d × ℝ → ℝ,
      MemLp u 2 (volume.restrict (parabolicCylinder d R)) →
      CaloricApproximationHyp A u α K X R →
      ∀ r : ℝ, X ≤ r → r ≤ R →
        caloricFlatness A k u (θ * r) ≤
          1 / 4 * θ ^ ((k : ℝ) + 1 - α / 2) * caloricFlatness A k u r +
            C * K * r ^ (-α) * cylinderOscillation u r := by
  obtain ⟨C₁, hC₁, himp⟩ := exists_caloricPoly_improvement (d := d) caloricPolys_subWeakSolution
    (caloricPolyApproximation_unconditional hΛ k)
  set s₂ : ℝ := Real.sqrt (2 ^ (d + 2)) with hs₂
  have hs₂0 : 0 ≤ s₂ := Real.sqrt_nonneg _
  set B : ℝ := 4 * (C₁ + 1) * 2 ^ (k + 1) * s₂ with hB
  have hs₂1 : 1 ≤ s₂ := by
    rw [hs₂, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (one_le_pow₀ (by norm_num))
  have hB0 : 0 < B := by positivity
  refine ⟨min (1 / 4) (B ^ (-(2 / α))), lt_min (by norm_num) (Real.rpow_pos_of_pos hB0 _),
    min_le_left _ _, fun θ hθ0 hθθ₀ => ?_⟩
  have hθ4 : θ ≤ 1 / 4 := hθθ₀.trans (min_le_left _ _)
  have hθB : θ ≤ B ^ (-(2 / α)) := hθθ₀.trans (min_le_right _ _)
  set C : ℝ := Real.sqrt ((1 / (2 * θ)) ^ (d + 2)) + C₁ * (2 * θ) ^ (k + 1) with hCdef
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, ?_⟩
  -- the contraction factor
  set a : ℝ := C₁ * (2 * θ) ^ (k + 1) * s₂ with ha
  have ha0 : 0 ≤ a := by positivity
  have hpow : θ ^ (α / 2) ≤ B⁻¹ := by
    have h1 : θ ^ (α / 2) ≤ (B ^ (-(2 / α))) ^ (α / 2) :=
      Real.rpow_le_rpow hθ0.le hθB (by positivity)
    rw [← Real.rpow_mul hB0.le] at h1
    have e : -(2 / α) * (α / 2) = -1 := by field_simp
    rwa [e, Real.rpow_neg_one] at h1
  have hθpos : 0 < θ ^ (α / 2) := Real.rpow_pos_of_pos hθ0 _
  have hrpow : θ ^ ((k : ℝ) + 1 - α / 2) = θ ^ (k + 1) / θ ^ (α / 2) := by
    rw [Real.rpow_sub hθ0, show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hale : a ≤ 1 / 4 * θ ^ ((k : ℝ) + 1 - α / 2) := by
    rw [hrpow, ha, mul_pow]
    have hBθ : B * θ ^ (α / 2) ≤ 1 := by
      calc B * θ ^ (α / 2) ≤ B * B⁻¹ := mul_le_mul_of_nonneg_left hpow hB0.le
        _ = 1 := mul_inv_cancel₀ hB0.ne'
    rw [← mul_div_assoc, le_div_iff₀ hθpos]
    have hθk : 0 ≤ θ ^ (k + 1) := pow_nonneg hθ0.le _
    have : C₁ * 2 ^ (k + 1) * s₂ * θ ^ (α / 2) ≤ 1 / 4 := by
      have h2 : C₁ * 2 ^ (k + 1) * s₂ ≤ B / 4 := by rw [hB]; nlinarith
      calc C₁ * 2 ^ (k + 1) * s₂ * θ ^ (α / 2) ≤ B / 4 * θ ^ (α / 2) :=
            mul_le_mul_of_nonneg_right h2 hθpos.le
        _ = (B * θ ^ (α / 2)) / 4 := by ring
        _ ≤ 1 / 4 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right this hθk]
  intro A hsym hA K X R hX u hu hyp r hXr hrR
  have hr : 0 < r := by linarith
  obtain ⟨w, hw, hη⟩ := hyp r hXr hrR
  have hur : MemLp u 2 (volume.restrict (parabolicCylinder d r)) :=
    hu.mono_measure (Measure.restrict_mono (parabolicCylinder_subset hr.le hrR) le_rfl)
  set η := scalarRms volume (parabolicCylinder d (r / 2)) (fun z => u z - w.toFun z) with hηdef
  have key : ∀ p : caloricPolys A k, caloricFlatness A k u (θ * r) - C * η ≤
      a * scalarRms volume (parabolicCylinder d r) (fun z => u z - (p : Vec d × ℝ → ℝ) z) := by
    intro p
    obtain ⟨p', hp', h1⟩ := himp A hsym hA θ hθ0 hθ4 r hr u hur w hw p.1 p.2
    have h2 := caloricFlatness_le u (θ * r) hp'
    rw [← hηdef] at h1
    linarith
  have : Nonempty (caloricPolys A k) := ⟨⟨_, zero_mem_caloricPolys A k⟩⟩
  have hinf : caloricFlatness A k u (θ * r) - C * η ≤ a * caloricFlatness A k u r := by
    unfold caloricFlatness
    rw [Real.mul_iInf_of_nonneg ha0]
    exact le_ciInf key
  have hF0 := caloricFlatness_nonneg A k u r
  have h3 : C * η ≤ C * (K * r ^ (-α) * cylinderOscillation u r) :=
    mul_le_mul_of_nonneg_left hη hC0
  have h4 : a * caloricFlatness A k u r ≤
      1 / 4 * θ ^ ((k : ℝ) + 1 - α / 2) * caloricFlatness A k u r :=
    mul_le_mul_of_nonneg_right hale hF0
  nlinarith

/-- **(3.50) and (3.51) on parabolic cylinders**, deterministic form, for `k ∈ ℕ` and an exponent
`δ > 0`: there are one `θ(δ, k, d, Λ) ∈ (0, ¼]` and `C(δ, k, d, Λ)` such that, for every
coefficient field `a`, every constant symmetric `A` with `1 ≤ A ≤ Λ`, every scale `r₀ ≥ 1`, every
`R` and every `u ∈ A(Q_R)` having the caloric approximations (8.34) with constant `K ≥ 0` at every
radius in `[r₀, R]`, for every `r ∈ [r₀, R]` and `j ∈ {k, k + 1}`,
`inf_{p ∈ Ā_j} ‖u - p‖_{L̲²(Q_{θr})} ≤ ¼ θ^{j+1-δ/2} inf_{p ∈ Ā_j} ‖u - p‖_{L̲²(Q_r)}
+ C K r^{-δ} ‖u‖_{L̲²(Q_r)}`.
Proof as printed: Lemma 8.11 (the parabolic Lemma 3.6) for `k` and for `k + 1` with one ratio
`θ`, then `‖u - (u)_{Q_r}‖ ≤ ‖u‖`. -/
theorem caloric_equation_350_351 {Λ : ℝ} (hΛ : 1 ≤ Λ) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ 0 ≤ C ∧
      ∀ (a : CoefficientField d Λ) (A : Mat d), A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ K r₀ R : ℝ, 0 ≤ K → 1 ≤ r₀ → ∀ u : Vec d × ℝ → ℝ, IsCaloricCylinder a R u →
      CaloricApproximationHyp A u δ K r₀ R →
      ∀ r : ℝ, r₀ ≤ r → r ≤ R →
        caloricFlatness A k u (θ * r) ≤
            1 / 4 * θ ^ ((k : ℝ) + 1 - δ / 2) * caloricFlatness A k u r +
              C * K * r ^ (-δ) * scalarRms volume (parabolicCylinder d r) u ∧
          caloricFlatness A (k + 1) u (θ * r) ≤
            1 / 4 * θ ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) * caloricFlatness A (k + 1) u r +
              C * K * r ^ (-δ) * scalarRms volume (parabolicCylinder d r) u := by
  obtain ⟨θ₁, hθ₁0, hθ₁4, h₁⟩ := lemma_8_11_small_ratio (d := d) hΛ hδ k
  obtain ⟨θ₂, hθ₂0, -, h₂⟩ := lemma_8_11_small_ratio (d := d) hΛ hδ (k + 1)
  set θ := min θ₁ θ₂ with hθ
  have hθ0 : 0 < θ := lt_min hθ₁0 hθ₂0
  obtain ⟨C₁, hC₁, h811₁⟩ := h₁ θ hθ0 (min_le_left _ _)
  obtain ⟨C₂, hC₂, h811₂⟩ := h₂ θ hθ0 (min_le_right _ _)
  refine ⟨θ, max C₁ C₂, hθ0, (min_le_left _ _).trans hθ₁4, hC₁.trans (le_max_left _ _),
    fun a A hA hAb K r₀ R hK hr₀ u hu happ r hr₀r hrR => ?_⟩
  have huR : MemLp u 2 (volume.restrict (parabolicCylinder d R)) := by
    obtain ⟨w, -, hw⟩ := hu
    exact w.memL2.ae_eq hw
  have hr : 0 < r := by linarith
  have hur : MemLp u 2 (volume.restrict (parabolicCylinder d r)) :=
    huR.mono_measure (Measure.restrict_mono (parabolicCylinder_subset hr.le hrR) le_rfl)
  have hosc := cylinderOscillation_le_scalarRms hr hur
  have hosc0 : 0 ≤ cylinderOscillation u r := Real.sqrt_nonneg _
  have hrδ : 0 ≤ r ^ (-δ) := Real.rpow_nonneg hr.le _
  have hterm : ∀ C' : ℝ, 0 ≤ C' → C' ≤ max C₁ C₂ →
      C' * K * r ^ (-δ) * cylinderOscillation u r ≤
        max C₁ C₂ * K * r ^ (-δ) * scalarRms volume (parabolicCylinder d r) u := fun C' hC' hle =>
    mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hK) hrδ) hosc hosc0
      (mul_nonneg (mul_nonneg (hC'.trans hle) hK) hrδ)
  refine ⟨(h811₁ A hA hAb K r₀ R hr₀ u huR happ r hr₀r hrR).trans
      (add_le_add le_rfl (hterm C₁ hC₁ (le_max_left _ _))), ?_⟩
  have h := h811₂ A hA hAb K r₀ R hr₀ u huR happ r hr₀r hrR
  exact h.trans (add_le_add le_rfl (hterm C₂ hC₂ (le_max_right _ _)))

end QSH
