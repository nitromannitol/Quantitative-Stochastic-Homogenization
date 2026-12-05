import QuantitativeStochasticHomogenization.Ch11.Sec04.TranslatedDeviation
import QuantitativeStochasticHomogenization.Ch11.Sec04.TranslatedLemma1111

/-!
# The random errors of (11.81) at one scale

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, proof of Theorem 11.10, Step 3, estimate (11.81).

The deviations of `μ` on `3^k n + □_{k+j}` (Theorem 11.4, `j < 3`), normalized by `(K + R)⁻¹`,
and the normalized negative norms of Lemma 11.11 on `3^k n + □_{k+2}`, summed over the patches
`n ∈ I`, exceed `C |I| (K + R) 3^{-kα(d-s)}` by at most `O₁(C |I| (K + R) 3^{-ks})`.

* `exists_osBound_patchError`: the combined `O₁` bound.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

private lemma inv_mul_mul_sq_mul_le {a C x y : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hxy : x ≤ y) :
    a⁻¹ * (C * a ^ 2 * x) ≤ C * a * y := by
  have : a⁻¹ * (C * a ^ 2 * x) = C * a * x := by field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left hxy (by positivity)

private lemma rpow_three_neg_le {x y : ℝ} (h : x ≤ y) : (3 : ℝ) ^ (-y) ≤ (3 : ℝ) ^ (-x) :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

private lemma mul_mul_le_mul_mul {k m α β δ : ℝ} (hk : 0 ≤ k) (hkm : k ≤ m) (hα : 0 ≤ α)
    (hαβ : α ≤ β) (hδ : 0 ≤ δ) : k * α * δ ≤ m * β * δ :=
  mul_le_mul_of_nonneg_right (mul_le_mul hkm hαβ hα (hk.trans hkm)) hδ

private lemma sum_le_card_mul {ι : Type*} (I : Finset ι) {f : ι → ℝ} {c : ℝ}
    (h : ∀ n ∈ I, f n ≤ c) : ∑ n ∈ I, f n ≤ I.card * c := by
  simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul I f c h

/-- **The random errors of (11.81) at one scale**: the sum over the patches `3^k n + □_{k+2}`,
`n ∈ I`, of the deviations of `μ` on `3^k n + □_{k+j}`, `j < 3`, normalized by `(K + R)⁻¹`, and of
the normalized negative norms of Lemma 11.11 on `3^k n + □_{k+2}`, exceeds
`C |I| (K + R) 3^{-kα(d-s)}` by at most `O₁(C |I| (K + R) 3^{-ks})`. The `ENNReal` negative-norm
quantities inside the `toReal` are moreover finite, so the `toReal` does not truncate them. -/
theorem exists_osBound_patchError [NeZero d] {Λ : ℝ} :
    ∃ α : ℝ, 0 < α ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ R : ℝ, 1 ≤ R → ∀ (k : ℕ) (I : Finset (LatticeIndex d)), I.Nonempty →
      ∀ (v : LatticeIndex d → Lagrangian d Λ K → Vec d → Vec d → ℝ)
        (g : LatticeIndex d → Lagrangian d Λ K → Vec d → Vec d → Vec d),
        (∀ n ∈ I, ∀ L : Lagrangian d Λ K, ∀ p ∈ originBall d R,
          L.IsMinimizer {x | x - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)} p
            (v n L p) (g n L p)) →
        (∀ n ∈ I, ∀ L : Lagrangian d Λ K,
          ENNReal.ofReal (((3 : ℝ) ^ (k + 2))⁻¹) *
            (⨆ p : originBall d R,
              (vectorHatNegativeSobolevNorm
                  {x | x - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)}
                  (fun x => g n L p x - p) +
                vectorHatNegativeSobolevNorm
                  {x | x - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)}
                  (fun x => L.flux (g n L p x) x - effFlux P p))) ≠ ⊤) ∧
        OsBound P (fun L : Lagrangian d Λ K =>
          (K + R)⁻¹ * (∑ j ∈ Finset.range 3, ∑ n ∈ I, muDeviation P R
              {x | x - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + j)} L) +
            (∑ n ∈ I, (ENNReal.ofReal (((3 : ℝ) ^ (k + 2))⁻¹) *
              (⨆ p : originBall d R,
                (vectorHatNegativeSobolevNorm
                    {x | x - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)}
                    (fun x => g n L p x - p) +
                  vectorHatNegativeSobolevNorm
                    {x | x - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)}
                    (fun x => L.flux (g n L p x) x - effFlux P p)))).toReal) -
            C * I.card * (K + R) * (3 : ℝ) ^ (-((k : ℝ) * α * ((d : ℝ) - s)))) 1
          (C * I.card * (K + R) * (3 : ℝ) ^ (-((k : ℝ) * s))) := by
  obtain ⟨α₁, hα₁, -, h1⟩ := exists_osBound_muDeviation_translate (d := d) (Λ := Λ)
  obtain ⟨α₂, hα₂, h2⟩ := lemma_11_11_translate (d := d) (Λ := Λ)
  refine ⟨min α₁ α₂, lt_min hα₁ hα₂, fun s hs hsd => ?_⟩
  obtain ⟨C₁, hC₁, h1'⟩ := h1 s hs hsd
  obtain ⟨C₂, hC₂, h2'⟩ := h2 s hs hsd
  refine ⟨3 * C₁ + C₂, by positivity, fun K hK P hP R hR k I hI v g hv => ?_⟩
  have := hP.1
  have hKR : 0 < K + R := by linarith
  have hδ : 0 ≤ (d : ℝ) - s := by linarith
  have hα0 : 0 < min α₁ α₂ := lt_min hα₁ hα₂
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set E : ℝ := (3 : ℝ) ^ (-((k : ℝ) * min α₁ α₂ * ((d : ℝ) - s))) with hE
  set F : ℝ := (3 : ℝ) ^ (-((k : ℝ) * s)) with hF
  have hE0 : 0 < E := by positivity
  have hF0 : 0 < F := by positivity
  have hcard : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
  -- the deviations
  have hA : ∀ j ∈ Finset.range 3, OsBound P (fun L : Lagrangian d Λ K =>
      ∑ n ∈ I, (muDeviation P R
        {x | x - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + j)} L -
      C₁ * (K + R) ^ 2 * (3 : ℝ) ^ (-(((k + j : ℕ) : ℝ) * α₁ * ((d : ℝ) - s))))) 1
      (∑ n ∈ I, C₁ * (K + R) ^ 2 * (3 : ℝ) ^ (-(((k + j : ℕ) : ℝ) * s))) := fun j _ =>
    osBound_finset_sum I hI le_rfl
      (fun n _ => h1' K hK P hP R hR (k + j) ((3 ^ k : ℤ) • n))
  have hA' := (osBound_finset_sum (Finset.range 3) ⟨0, by simp⟩ le_rfl hA).const_mul
    (inv_pos.2 hKR)
  -- the normalized negative norms
  have hB : ∀ n ∈ I, OsBound P (fun L : Lagrangian d Λ K =>
      (ENNReal.ofReal (((3 : ℝ) ^ (k + 2))⁻¹) *
        (⨆ p : originBall d R,
          (vectorHatNegativeSobolevNorm
              {x | x - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)}
              (fun x => g n L p x - p) +
            vectorHatNegativeSobolevNorm
              {x | x - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)}
              (fun x => L.flux (g n L p x) x - effFlux P p)))).toReal -
        C₂ * (K + R) * (3 : ℝ) ^ (-(((k + 2 : ℕ) : ℝ) * α₂ * ((d : ℝ) - s)))) 1
      (C₂ * (K + R) * (3 : ℝ) ^ (-(((k + 2 : ℕ) : ℝ) * s))) := fun n hn =>
    (h2' K hK P hP R hR (k + 2) ((3 ^ k : ℤ) • n) (v n) (g n) (hv n hn)).2
  have hB' := osBound_finset_sum I hI le_rfl hB
  have hAB := osBound_add hA' hB' le_rfl
  -- exponent comparisons
  have hEa : ∀ j ∈ Finset.range 3,
      (3 : ℝ) ^ (-(((k + j : ℕ) : ℝ) * α₁ * ((d : ℝ) - s))) ≤ E := by
    intro j _
    refine rpow_three_neg_le ?_
    exact mul_mul_le_mul_mul hk0 (show (k : ℝ) ≤ ((k + j : ℕ) : ℝ) by push_cast; linarith)
      hα0.le (min_le_left α₁ α₂) hδ
  have hEb : (3 : ℝ) ^ (-(((k + 2 : ℕ) : ℝ) * α₂ * ((d : ℝ) - s))) ≤ E := by
    refine rpow_three_neg_le ?_
    exact mul_mul_le_mul_mul hk0 (show (k : ℝ) ≤ ((k + 2 : ℕ) : ℝ) by push_cast; linarith)
      hα0.le (min_le_right α₁ α₂) hδ
  have hFa : ∀ j ∈ Finset.range 3, (3 : ℝ) ^ (-(((k + j : ℕ) : ℝ) * s)) ≤ F := by
    intro j _
    refine rpow_three_neg_le ?_
    have : (k : ℝ) ≤ ((k + j : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  have hFb : (3 : ℝ) ^ (-(((k + 2 : ℕ) : ℝ) * s)) ≤ F := by
    refine rpow_three_neg_le ?_
    have : (k : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  -- the deterministic parts
  have hdet : (K + R)⁻¹ * (∑ j ∈ Finset.range 3, ∑ n ∈ I,
        C₁ * (K + R) ^ 2 * (3 : ℝ) ^ (-(((k + j : ℕ) : ℝ) * α₁ * ((d : ℝ) - s)))) +
      ∑ n ∈ I, C₂ * (K + R) * (3 : ℝ) ^ (-(((k + 2 : ℕ) : ℝ) * α₂ * ((d : ℝ) - s))) ≤
      (3 * C₁ + C₂) * I.card * (K + R) * E := by
    have e1 : ∀ j ∈ Finset.range 3, (K + R)⁻¹ * ∑ n ∈ I,
        C₁ * (K + R) ^ 2 * (3 : ℝ) ^ (-(((k + j : ℕ) : ℝ) * α₁ * ((d : ℝ) - s))) ≤
        I.card * (C₁ * (K + R) * E) := by
      intro j hj
      rw [Finset.mul_sum]
      exact sum_le_card_mul I fun n _ =>
        inv_mul_mul_sq_mul_le hKR hC₁.le (hEa j hj)
    have e2 : ∑ n ∈ I, C₂ * (K + R) * (3 : ℝ) ^ (-(((k + 2 : ℕ) : ℝ) * α₂ * ((d : ℝ) - s))) ≤
        I.card * (C₂ * (K + R) * E) :=
      sum_le_card_mul I fun n _ => mul_le_mul_of_nonneg_left hEb (by positivity)
    have e3 : (K + R)⁻¹ * (∑ j ∈ Finset.range 3, ∑ n ∈ I,
        C₁ * (K + R) ^ 2 * (3 : ℝ) ^ (-(((k + j : ℕ) : ℝ) * α₁ * ((d : ℝ) - s)))) ≤
        3 * (I.card * (C₁ * (K + R) * E)) := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum e1).trans_eq (by simp)
    nlinarith
  -- the scales
  have hθ : (K + R)⁻¹ * (∑ j ∈ Finset.range 3, ∑ n ∈ I,
        C₁ * (K + R) ^ 2 * (3 : ℝ) ^ (-(((k + j : ℕ) : ℝ) * s))) +
      ∑ n ∈ I, C₂ * (K + R) * (3 : ℝ) ^ (-(((k + 2 : ℕ) : ℝ) * s)) ≤
      (3 * C₁ + C₂) * I.card * (K + R) * F := by
    have f1 : ∀ j ∈ Finset.range 3, (K + R)⁻¹ * ∑ n ∈ I,
        C₁ * (K + R) ^ 2 * (3 : ℝ) ^ (-(((k + j : ℕ) : ℝ) * s)) ≤
        I.card * (C₁ * (K + R) * F) := by
      intro j hj
      rw [Finset.mul_sum]
      exact sum_le_card_mul I fun n _ =>
        inv_mul_mul_sq_mul_le hKR hC₁.le (hFa j hj)
    have f2 : ∑ n ∈ I, C₂ * (K + R) * (3 : ℝ) ^ (-(((k + 2 : ℕ) : ℝ) * s)) ≤
        I.card * (C₂ * (K + R) * F) :=
      sum_le_card_mul I fun n _ => mul_le_mul_of_nonneg_left hFb (by positivity)
    have f3 : (K + R)⁻¹ * (∑ j ∈ Finset.range 3, ∑ n ∈ I,
        C₁ * (K + R) ^ 2 * (3 : ℝ) ^ (-(((k + j : ℕ) : ℝ) * s))) ≤
        3 * (I.card * (C₁ * (K + R) * F)) := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum f1).trans_eq (by simp)
    nlinarith
  refine ⟨fun n hn L =>
    (h2' K hK P hP R hR (k + 2) ((3 ^ k : ℤ) • n) (v n) (g n) (hv n hn)).1 L, ?_⟩
  refine (hAB.mono_scale hθ).of_le ?_ fun L => ?_
  · convert hAB.1.add_const ((K + R)⁻¹ * (∑ j ∈ Finset.range 3, ∑ n ∈ I,
        C₁ * (K + R) ^ 2 * (3 : ℝ) ^ (-(((k + j : ℕ) : ℝ) * α₁ * ((d : ℝ) - s)))) +
      ∑ n ∈ I, C₂ * (K + R) * (3 : ℝ) ^ (-(((k + 2 : ℕ) : ℝ) * α₂ * ((d : ℝ) - s))) -
      (3 * C₁ + C₂) * I.card * (K + R) * E) using 1
    funext L
    simp only [Finset.sum_sub_distrib]
    ring
  · simp only [Finset.sum_sub_distrib]
    linarith

end QSH
