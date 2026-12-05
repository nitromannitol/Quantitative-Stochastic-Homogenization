import QuantitativeStochasticHomogenization.Ch11.Sec02.Quantities
import QuantitativeStochasticHomogenization.Ch11.Sec04.TranslatedLemma113

/-!
# The corrector and patch flux terms of the two-scale expansion

Armstrong–Kuusi–Mourrat, Chapter 11, proof of Theorem 11.10, Step 5: the corrector term
`ε Σₙ ‖vₙ - pₙ · y‖` and the patch flux term, both controlled by Lemma 1.13 on the translated
cubes `3^k n + □_{k+2}` in terms of the normalized `Ĥ⁻¹` norms of `Gₙ - pₙ`.

* `exists_corrector_term_le`: the sum of the two terms is at most `C (3^k ε)^{d/2 + 1} Σₙ eₙ`.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem integral_sq_translate_eq (y : Vec d) (m : ℕ) (f : Vec d → ℝ) :
    ∫ x in {x | x - y ∈ triadicCube d m}, f x ^ 2 =
      ((3 : ℝ) ^ m) ^ d * scalarRms volume {x | x - y ∈ triadicCube d m} f ^ 2 := by
  have hnn : 0 ≤ ⨍ x in {x | x - y ∈ triadicCube d m}, f x ^ 2 := by
    rw [setAverage_eq]
    exact smul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (setIntegral_nonneg_of_ae_restrict (Filter.Eventually.of_forall fun x => sq_nonneg _))
  have hV : volume.real {x | x - y ∈ triadicCube d m} = ((3 : ℝ) ^ m) ^ d := by
    rw [volumeReal_preimage_sub, volumeReal_triadicCube]
  have hpos : (0 : ℝ) < ((3 : ℝ) ^ m) ^ d := by positivity
  rw [scalarRms, Real.sq_sqrt hnn, setAverage_eq, hV, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hpos.ne', one_mul]

private theorem term_le_aux (ε c r s : ℝ) (hε : 0 ≤ ε) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hsr : s ≤ c * r) :
    ε ^ (d + 2) * (c ^ d * s ^ 2) ≤ (ε * c) ^ (d + 2) * r ^ 2 := by
  calc ε ^ (d + 2) * (c ^ d * s ^ 2) ≤ ε ^ (d + 2) * (c ^ d * (c * r) ^ 2) := by gcongr
    _ = (ε * c) ^ (d + 2) * r ^ 2 := by ring

/-- **The corrector and patch flux terms at scale `ε`** (Step 5 of the proof of Theorem 11.10):
for unit-scale minimizers `(vₙ, Gₙ)` of `μ(3^k n + □_{k+2}, pₙ)`, if the normalized `Ĥ⁻¹` norm
`3^{-(k+2)} ‖Gₙ - pₙ‖` is at most `eₙ` and `0 ≤ bₙ ≤ 3^{k+2} eₙ`, then by Lemma 1.13 the corrector
and patch flux terms of the two-scale expansion at scale `ε` are at most
`C (3^k ε)^{d/2 + 1} Σₙ eₙ`. -/
theorem exists_corrector_term_le [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ {Λ K : ℝ} (L : Lagrangian d Λ K) (ε : ℝ), 0 < ε → ∀ (k : ℕ)
      (S : Finset (LatticeIndex d)) (p : LatticeIndex d → Vec d)
      (v : LatticeIndex d → Vec d → ℝ) (G : LatticeIndex d → Vec d → Vec d),
      (∀ n ∈ S, L.IsMinimizer {y | y - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)}
        (p n) (v n) (G n)) →
      ∀ (e b : LatticeIndex d → ℝ), (∀ n ∈ S, 0 ≤ b n ∧ b n ≤ (3 : ℝ) ^ (k + 2) * e n) →
      (∀ n ∈ S, ENNReal.ofReal (((3 : ℝ) ^ (k + 2))⁻¹) *
          vectorHatNegativeSobolevNorm
            {y | y - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)}
            (fun y => G n y - p n) ≤ ENNReal.ofReal (e n)) →
      Real.sqrt (∑ n ∈ S, ε ^ (d + 2) *
          ∫ y in {y | y - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)},
            (v n y - dot (p n) y) ^ 2) +
        Real.sqrt (∑ n ∈ S, ε ^ (d + 2) * (volume (triadicCube d (k + 2))).toReal * b n ^ 2) ≤
      C * ((3 : ℝ) ^ k * ε) ^ ((d : ℝ) / 2 + 1) * ∑ n ∈ S, e n := by
  obtain ⟨C₁, hC₁, h13⟩ := lemma_1_13_translate (d := d)
  refine ⟨2 * (C₁ + 1) * 9 ^ ((d : ℝ) / 2 + 1), by positivity, ?_⟩
  intro Λ K L ε hε k S p v G hmin e b hb hG
  have hc : (0 : ℝ) < (3 : ℝ) ^ (k + 2) := by positivity
  have he : ∀ n ∈ S, 0 ≤ e n := fun n hn =>
    (mul_nonneg_iff_of_pos_left hc).1 ((hb n hn).1.trans (hb n hn).2)
  set ρ : ℝ := (3 : ℝ) ^ k * ε with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hεc : ε * (3 : ℝ) ^ (k + 2) = 9 * ρ := by rw [hρ]; ring
  have hK : 0 < C₁ + 1 := by linarith
  have hscal : ∀ n ∈ S, scalarRms volume
      {y | y - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)}
      (fun y => v n y - dot (p n) y) ≤ (3 : ℝ) ^ (k + 2) * (C₁ * e n) := by
    intro n hn
    have hH := (h13 (k + 2) (latticeShift ((3 ^ k : ℤ) • n)) (fun y => v n y - dot (p n) y)
      (fun y => G n y - p n)).2 (hmin n hn).1
    have hV : vectorHatNegativeSobolevNorm
        {y | y - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)}
        (fun y => G n y - p n) ≤ ENNReal.ofReal ((3 : ℝ) ^ (k + 2) * e n) := by
      have h1 : ENNReal.ofReal ((3 : ℝ) ^ (k + 2)) * (ENNReal.ofReal (((3 : ℝ) ^ (k + 2))⁻¹) *
          vectorHatNegativeSobolevNorm
            {y | y - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)}
            (fun y => G n y - p n)) ≤
          ENNReal.ofReal ((3 : ℝ) ^ (k + 2)) * ENNReal.ofReal (e n) := by
        gcongr
        exact hG n hn
      rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one,
        one_mul, ← ENNReal.ofReal_mul hc.le] at h1
      exact h1
    have h2 : ENNReal.ofReal (scalarRms volume
        {y | y - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)}
        (fun y => v n y - dot (p n) y)) ≤
        ENNReal.ofReal C₁ * ENNReal.ofReal ((3 : ℝ) ^ (k + 2) * e n) :=
      hH.trans (by gcongr)
    rw [← ENNReal.ofReal_mul hC₁] at h2
    have h3 := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hC₁ (mul_nonneg hc.le (he n hn)))).1 h2
    linarith
  have hA : ∀ n ∈ S, ε ^ (d + 2) *
      ∫ y in {y | y - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)},
        (v n y - dot (p n) y) ^ 2 ≤ (9 * ρ) ^ (d + 2) * ((C₁ + 1) * e n) ^ 2 := by
    intro n hn
    rw [integral_sq_translate_eq]
    have := term_le_aux (d := d) ε ((3 : ℝ) ^ (k + 2)) ((C₁ + 1) * e n) _ hε.le hc.le
      (scalarRms_nonneg _ _)
      ((hscal n hn).trans (by
        have := he n hn
        nlinarith [mul_nonneg hc.le this]))
    rwa [hεc] at this
  have hB : ∀ n ∈ S, ε ^ (d + 2) * (volume (triadicCube d (k + 2))).toReal * b n ^ 2 ≤
      (9 * ρ) ^ (d + 2) * ((C₁ + 1) * e n) ^ 2 := by
    intro n hn
    have hvol : (volume (triadicCube d (k + 2))).toReal = ((3 : ℝ) ^ (k + 2)) ^ d :=
      volumeReal_triadicCube (k + 2)
    rw [hvol, mul_assoc]
    have := term_le_aux (d := d) ε ((3 : ℝ) ^ (k + 2)) (e n) (b n) hε.le hc.le
      (hb n hn).1 (hb n hn).2
    rw [hεc] at this
    refine this.trans ?_
    have := he n hn
    gcongr
    nlinarith
  have hM : 0 ≤ 9 * ρ := by positivity
  have hsq : Real.sqrt ((9 * ρ) ^ (d + 2) * (C₁ + 1) ^ 2) = (9 * ρ) ^ ((d : ℝ) / 2 + 1) *
      (C₁ + 1) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hK.le, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul hM]
    congr 2
    push_cast
    ring
  have hsum : Real.sqrt (∑ n ∈ S, e n ^ 2) ≤ ∑ n ∈ S, e n :=
    Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg he, Finset.sum_sq_le_sq_sum_of_nonneg he⟩
  have hbound : ∀ F : LatticeIndex d → ℝ,
      (∀ n ∈ S, F n ≤ (9 * ρ) ^ (d + 2) * ((C₁ + 1) * e n) ^ 2) →
      Real.sqrt (∑ n ∈ S, F n) ≤
        (9 * ρ) ^ ((d : ℝ) / 2 + 1) * (C₁ + 1) * ∑ n ∈ S, e n := by
    intro F hF
    have h1 : ∑ n ∈ S, F n ≤ (9 * ρ) ^ (d + 2) * (C₁ + 1) ^ 2 * ∑ n ∈ S, e n ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun n hn => (hF n hn).trans (le_of_eq (by ring))
    refine (Real.sqrt_le_sqrt h1).trans ?_
    rw [Real.sqrt_mul (by positivity), hsq]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have hfin := add_le_add (hbound _ hA) (hbound _ hB)
  refine hfin.trans (le_of_eq ?_)
  rw [Real.mul_rpow (by norm_num) hρ0]
  ring

end QSH
