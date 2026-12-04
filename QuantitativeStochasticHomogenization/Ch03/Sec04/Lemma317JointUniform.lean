import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma317JointRates

/-!
# Joint corrector rates with a uniform prefactor

A deterministic enlargement of the common scale absorbs the rate prefactors.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

/-- Joint corrector estimates with a rate prefactor independent of the moment parameter. -/
theorem lemma_3_17_joint_rates_uniform (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 < Λ) :
    ∃ β C : ℝ, 0 < β ∧ 0 < C ∧ ∀ s : ℝ, 0 < s → s < d →
      ∃ Cs : ℝ, 0 < Cs ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
      ∃ R : CoefficientField d Λ → ℝ, Measurable R ∧ OsBound P R s Cs ∧
        ∀ᵐ a ∂P, 1 ≤ R a ∧ ∀ r : ℝ, R a ≤ r → ∀ e : Vec d, euclideanNorm e = 1 →
          Real.sqrt (ballOscillation ((S.linearize.corrector e).potential a) r) ≤
            C * r ^ (1 - β * ((d : ℝ) - s)) ∧
          vectorHatNegativeSobolevNorm (ball 0 r) ((S.linearize.corrector e).grad a) ≤
            ENNReal.ofReal (C * r ^ (1 - β * ((d : ℝ) - s))) ∧
          vectorHatNegativeSobolevNorm (ball 0 r)
            (fun x => (a x).mulVec (e + (S.linearize.corrector e).grad a x) -
              (homogenizedMatrix P).mulVec e) ≤
            ENNReal.ofReal (C * r ^ (1 - β * ((d : ℝ) - s))) ∧
          negativeSobolevOneEndpointNorm (ball 0 r) (fun x =>
            (1 / 2 : ℝ) * dot (e + (S.linearize.corrector e).grad a x)
                ((a x).mulVec (e + (S.linearize.corrector e).grad a x)) -
              (1 / 2 : ℝ) * dot e ((homogenizedMatrix P).mulVec e)) ≤
            ENNReal.ofReal (C * r ^ (1 - β * ((d : ℝ) - s))) ∧
          Real.sqrt (⨍ x in ball 0 r, euclideanSq ((S.linearize.corrector e).grad a x)) ≤ C := by
  obtain ⟨β, hβ, hjoint⟩ := lemma_3_17_joint_rates d hd Λ hΛ
  obtain ⟨_, T, _, hT, hosc⟩ := lemma_3_17_oscillation_gradient d hd Λ hΛ
  let C := max T 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨β / 2, C, by positivity, hC, fun s hs hsd => ?_⟩
  obtain ⟨M, Cs₁, hM, hCs₁, hjoint⟩ := hjoint s hs hsd
  obtain ⟨Cs₂, hCs₂, hosc⟩ := hosc s hs hsd
  let p := β * ((d : ℝ) - s) / 2
  have hp : 0 < p := by dsimp [p]; positivity
  let A := (max 1 M) ^ (1 / p)
  have hA1 : 1 ≤ A := Real.one_le_rpow (le_max_left _ _) (by positivity)
  have hA : 0 < A := zero_lt_one.trans_le hA1
  have hAp : A ^ p = max 1 M := by
    dsimp [A]
    rw [← Real.rpow_mul (by positivity : 0 ≤ max (1 : ℝ) M),
      one_div_mul_cancel hp.ne', Real.rpow_one]
  refine ⟨A * ((2 : ℝ) ^ s⁻¹ * max Cs₁ Cs₂), by positivity, fun P hP S => ?_⟩
  obtain ⟨R₁, _, hR₁, hjoint⟩ := hjoint P hP S
  obtain ⟨R₂, _, hR₂, hosc⟩ := hosc P hP S
  let R := fun a => A * max (R₁ a) (R₂ a)
  have hR : OsBound P R s (A * ((2 : ℝ) ^ s⁻¹ * max Cs₁ Cs₂)) :=
    (osBound_max hR₁ hR₂).const_mul hA
  refine ⟨R, hR.1, hR, ?_⟩
  filter_upwards [hjoint, hosc] with a ha hb
  let Q := max (R₁ a) (R₂ a)
  have hQ1 : 1 ≤ Q := ha.1.trans (le_max_left _ _)
  have hQR : Q ≤ R a := by dsimp [R]; nlinarith
  have hR1 : 1 ≤ R a := hQ1.trans hQR
  refine ⟨hR1, fun r hr e he => ?_⟩
  have hr1 : 1 ≤ r := hR1.trans hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hAr : A ≤ r := (by dsimp [R]; nlinarith : A ≤ R a).trans hr
  have hMr : M ≤ r ^ p := by
    calc
      M ≤ max 1 M := le_max_right _ _
      _ = A ^ p := hAp.symm
      _ ≤ r ^ p := Real.rpow_le_rpow hA.le hAr hp.le
  have hsplit : r ^ (1 - β / 2 * ((d : ℝ) - s)) =
      r ^ (1 - β * ((d : ℝ) - s)) * r ^ p := by
    rw [← Real.rpow_add hr0]
    congr 1
    dsimp [p]
    ring
  have hrate : M * r ^ (1 - β * ((d : ℝ) - s)) ≤
      C * r ^ (1 - β / 2 * ((d : ℝ) - s)) := by
    have hpow : 0 ≤ r ^ (1 - β * ((d : ℝ) - s)) := Real.rpow_nonneg hr0.le _
    have hC1 : 1 ≤ C := le_max_right _ _
    rw [hsplit]
    nlinarith [mul_nonneg hpow (sub_nonneg.mpr hMr),
      mul_nonneg (mul_nonneg hpow (Real.rpow_nonneg hr0.le p)) (sub_nonneg.mpr hC1)]
  have h₁ : R₁ a ≤ r := (le_max_left (R₁ a) (R₂ a)).trans (hQR.trans hr)
  have h₂ : R₂ a ≤ r := (le_max_right (R₁ a) (R₂ a)).trans (hQR.trans hr)
  obtain ⟨ho, hg, hf, hn, _⟩ := ha.2 r h₁ e he
  have hgradient := (hb.2 e he r h₂).2
  exact ⟨ho.trans hrate, hg.trans (ENNReal.ofReal_le_ofReal hrate),
    hf.trans (ENNReal.ofReal_le_ofReal hrate), hn.trans (ENNReal.ofReal_le_ofReal hrate),
    hgradient.trans (le_max_left _ _)⟩

end QSH
