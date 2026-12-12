import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma910Step2Sizes

/-!
# Lemma 9.10, Step 2: one family of cube sums

Armstrong–Kuusi–Mourrat, Lemma 9.10, proof, Step 2, AKM.txt 22755-22800: each family of cube
integrals (of `f(r, ·)` on the cubes of `rℤ^d`, of `g_k(r, ·)` on the cubes of `2^k rℤ^d`) is bounded
on each cube by a stochastic part and a deterministic part (the `L¹` norm over the cube of the
`L^∞` bound of Lemma 9.4), and Lemma A.12 sums them.

* `osBound_setIntegral_latticeCell_const`: the deterministic part `∫_{cell} F` as an `O_σ` bound.
* `exists_osBound_family_l910`: with `|∫_{cell j} H| ⩽ Z_j + ∫_{cell j} F`, `Z_j ⩽ O_σ(θ_j)`,
  `∑_{|j| ⩽ N} θ_j² ⩽ S′`: `|∫H − E∫H| ⩽ O_σ(C(S′^{1/2} + L^{d/2}‖F‖_{L²}))`, from
  `exists_osBound_integral_sub_of_local` (Lemma A.12 with the per-cube centring, Filled gap
  L910-S2d) and `sum_sq_setIntegral_latticeCell_le`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- `0 < ∫_{cell} F` for an integrable `F > 0`. -/
theorem setIntegral_latticeCell_pos {L : ℝ} (hL : 0 < L) (j : LatticeIndex d) {F : Vec d → ℝ}
    (hF : Integrable F) (hF0 : ∀ z, 0 < F z) : 0 < ∫ z in latticeCell L j, F z := by
  rw [integral_pos_iff_support_of_nonneg (fun z => (hF0 z).le) hF.integrableOn]
  have hs : Function.support F = univ := eq_univ_of_forall fun z => (hF0 z).ne'
  rw [hs, Measure.restrict_apply MeasurableSet.univ, univ_inter, volume_latticeCell hL j]
  exact ENNReal.ofReal_pos.2 (by positivity)

/-- The deterministic part `∫_{cell} F` is `O_σ((∫_{cell} F)/(log 2)^{1/σ})`. -/
theorem osBound_setIntegral_latticeCell_const {P : Measure (CoefficientField d Λ)}
    [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ) {L : ℝ} (hL : 0 < L) (j : LatticeIndex d)
    {F : Vec d → ℝ} (hF : Integrable F) (hF0 : ∀ z, 0 < F z) :
    OsBound P (fun _ => ∫ z in latticeCell L j, F z) σ
      ((∫ z in latticeCell L j, F z) / Real.log 2 ^ σ⁻¹) :=
  osBound_of_le_const measurable_const hσ (setIntegral_latticeCell_pos hL j hF hF0)
    (ae_of_all _ fun _ => le_rfl)

/-- **One family of cube sums** (Lemma A.12 with the per-cube centring, Filled gap L910-S2d): for a
density `H` with the locality of `exists_osBound_integral_sub_of_local` and, on each cell,
`|∫_{cell j} H| ⩽ Z_j + ∫_{cell j} F` with `Z_j ⩽ O_σ(θ_j)`, `∑_{|j| ⩽ N} θ_j² ⩽ S′` and `F > 0`
in `L¹ ∩ L²`: `|Y − E Y| ⩽ O_σ(C(S′^{1/2} + L^{d/2}‖F‖_{L²}))` for a version `Y` of `∫ H`. -/
theorem exists_osBound_family_l910 (hd : 0 < d) {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (CoefficientField d Λ)), LawHypotheses P →
      ∀ (H : CoefficientField d Λ → Vec d → ℝ) (Bd F : Vec d → ℝ) (R L S' : ℝ)
        (θ : LatticeIndex d → ℝ),
      (∀ a, Integrable (H a)) → Integrable Bd → (∀ z, 0 ≤ Bd z) →
      (∀ a, ∀ᵐ z ∂(volume : Measure (Vec d)), |H a z| ≤ Bd z) →
      0 ≤ R → 4 * (R + 1) ≤ L →
      (∀ (z' : Vec d) (ρ : ℝ), 0 < ρ → ∀ Q : Set (Vec d), MeasurableSet Q → Q ⊆ ball z' ρ →
        ∃ X : CoefficientField d Λ → ℝ, Measurable[localSigma (ball z' (ρ + R))] X ∧
          (fun a => ∫ z in Q, H a z) =ᵐ[P] X) →
      Integrable F → (Integrable fun z => F z ^ 2) → (∀ z, 0 < F z) →
      (∀ j, ∃ Z : CoefficientField d Λ → ℝ, OsBound P Z σ (θ j) ∧
        ∀ᵐ a ∂P, |∫ z in latticeCell L j, H a z| ≤ Z a + ∫ z in latticeCell L j, F z) →
      (∀ N : ℕ, ∑ j ∈ latticeBox d N, θ j ^ 2 ≤ S') →
      ∃ Y : CoefficientField d Λ → ℝ, Measurable Y ∧ (∀ᵐ a ∂P, Y a = ∫ z, H a z) ∧
        Integrable Y P ∧ OsBound P (fun a => |Y a - ∫ a', Y a' ∂P|) σ
          (C * (Real.sqrt S' + Real.sqrt (L ^ d) * Real.sqrt (∫ z, F z ^ 2))) := by
  obtain ⟨Ca, hCa, hA⟩ := exists_osBound_integral_sub_of_local (Λ := Λ) hd hσ1 hσ2
  have hσ0 : 0 < σ := by linarith
  set cσ : ℝ := (Real.log 2 ^ σ⁻¹)⁻¹ with hcσ
  have hcσ0 : 0 < cσ := by
    have := Real.log_pos one_lt_two
    positivity
  refine ⟨Ca * (Real.sqrt 2 * (1 + cσ)), by positivity, ?_⟩
  intro P hP H Bd F R L S' θ hHi hBi hB0 hHB hR hRL hloc hFi hF2 hF0 hcell hS
  have : IsProbabilityMeasure P := hP.1
  have hL : 0 < L := by linarith
  set θ' : LatticeIndex d → ℝ := fun j => θ j + cσ * ∫ z in latticeCell L j, F z with hθ'
  have hcell' : ∀ j, ∃ Y : CoefficientField d Λ → ℝ, OsBound P Y σ (θ' j) ∧
      ∀ᵐ a ∂P, |∫ z in latticeCell L j, H a z| ≤ Y a := by
    intro j
    obtain ⟨Z, hZ, hZle⟩ := hcell j
    have hc := osBound_setIntegral_latticeCell_const (P := P) hσ0 hL j hFi hF0
    refine ⟨fun a => Z a + ∫ z in latticeCell L j, F z, ?_, hZle⟩
    have h := osBound_add hZ hc hσ1.le
    convert h using 2
    rw [hcσ, div_eq_mul_inv, mul_comm]
  have hS0 : 0 ≤ S' := (Finset.sum_nonneg fun j _ => sq_nonneg (θ j)).trans (hS 0)
  have hF20 : 0 ≤ ∫ z, F z ^ 2 := integral_nonneg fun z => sq_nonneg _
  set S : ℝ := 2 * S' + 2 * cσ ^ 2 * (L ^ d * ∫ z, F z ^ 2) with hSdef
  have hSb : ∀ N : ℕ, ∑ j ∈ latticeBox d N, θ' j ^ 2 ≤ S := by
    intro N
    have h1 : ∀ j, θ' j ^ 2 ≤ 2 * θ j ^ 2 + 2 * cσ ^ 2 * (∫ z in latticeCell L j, F z) ^ 2 :=
      fun j => by
        simp only [hθ']
        nlinarith [sq_nonneg (θ j - cσ * ∫ z in latticeCell L j, F z)]
    calc ∑ j ∈ latticeBox d N, θ' j ^ 2
        ≤ ∑ j ∈ latticeBox d N, (2 * θ j ^ 2 + 2 * cσ ^ 2 * (∫ z in latticeCell L j, F z) ^ 2) :=
          Finset.sum_le_sum fun j _ => h1 j
      _ = 2 * ∑ j ∈ latticeBox d N, θ j ^ 2 +
            2 * cσ ^ 2 * ∑ j ∈ latticeBox d N, (∫ z in latticeCell L j, F z) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ S := by
          rw [hSdef]
          gcongr
          · exact hS N
          · exact sum_sq_setIntegral_latticeCell_le hL hFi hF2 _
  obtain ⟨Y, hYm, hYe, hYi, hYos⟩ := hA P hP H Bd R L S θ' hHi hBi hB0 hHB hR hRL hloc hcell' hSb
  refine ⟨Y, hYm, hYe, hYi, hYos.mono_scale ?_⟩
  have hLd : 0 ≤ L ^ d := by positivity
  have hsq : Real.sqrt S ≤ Real.sqrt 2 * (Real.sqrt S' + cσ * (Real.sqrt (L ^ d) *
      Real.sqrt (∫ z, F z ^ 2))) := by
    rw [Real.sqrt_le_left (by positivity)]
    have e1 : Real.sqrt S' ^ 2 = S' := Real.sq_sqrt hS0
    have e2 : (Real.sqrt (L ^ d) * Real.sqrt (∫ z, F z ^ 2)) ^ 2 = L ^ d * ∫ z, F z ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hLd, Real.sq_sqrt hF20]
    have e3 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [hSdef, mul_pow, e3, add_sq, mul_pow, e1, e2]
    have : 0 ≤ Real.sqrt S' * (cσ * (Real.sqrt (L ^ d) * Real.sqrt (∫ z, F z ^ 2))) := by
      positivity
    nlinarith
  calc Ca * Real.sqrt S ≤ Ca * (Real.sqrt 2 * (Real.sqrt S' + cσ * (Real.sqrt (L ^ d) *
        Real.sqrt (∫ z, F z ^ 2)))) := mul_le_mul_of_nonneg_left hsq hCa.le
    _ ≤ Ca * (Real.sqrt 2 * (1 + cσ)) *
        (Real.sqrt S' + Real.sqrt (L ^ d) * Real.sqrt (∫ z, F z ^ 2)) := by
      have h0 : 0 ≤ Real.sqrt (L ^ d) * Real.sqrt (∫ z, F z ^ 2) := by positivity
      have h1 : 0 ≤ Real.sqrt S' := Real.sqrt_nonneg _
      have h2 : 0 ≤ Ca * Real.sqrt 2 := by positivity
      nlinarith [mul_nonneg h2 (mul_nonneg hcσ0.le h1), mul_nonneg h2 h0]

end QSH
