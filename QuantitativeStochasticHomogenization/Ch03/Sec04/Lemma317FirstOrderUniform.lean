import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma317FirstOrderScale

/-!
# A uniform first-order approximation prefactor

A deterministic enlargement of the common scale gives a unit approximation prefactor. This is a
form of `lemma_3_17_first_order_common_scale` for the library, not the book's Lemma 3.17.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

/-- The shared corrector and approximation scale has a unit approximation prefactor: a
corollary of `lemma_3_17_first_order_common_scale`, not the book's Lemma 3.17. -/
theorem lemma_3_17_first_order_common_scale_uniform (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 < Λ) :
    ∃ β C ε D : ℝ, 0 < β ∧ 0 < C ∧ 0 < ε ∧ 0 < D ∧ ∀ s : ℝ, 0 < s → s < d →
      ∃ δ Cs : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < Cs ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
      ∃ R Y : CoefficientField d Λ → ℝ, Measurable R ∧ OsBound P R s Cs ∧
        OsBound P Y (2 + ε) D ∧ ∀ᵐ a ∂P,
          (1 ≤ R a ∧ ∀ r : ℝ, R a ≤ r → ∀ e : Vec d, euclideanNorm e = 1 →
            ENNReal.ofReal (Real.sqrt (ballOscillation ((S.linearize.corrector e).potential a) r)) +
              vectorHatNegativeSobolevNorm (ball 0 r) ((S.linearize.corrector e).grad a) +
              vectorHatNegativeSobolevNorm (ball 0 r)
                (fun x => (a x).mulVec (e + (S.linearize.corrector e).grad a x) -
                  (homogenizedMatrix P).mulVec e) +
              negativeSobolevOneEndpointNorm (ball 0 r) (fun x =>
                (1 / 2 : ℝ) * dot (e + (S.linearize.corrector e).grad a x)
                    ((a x).mulVec (e + (S.linearize.corrector e).grad a x)) -
                  (1 / 2 : ℝ) * dot e ((homogenizedMatrix P).mulVec e)) ≤
              ENNReal.ofReal (C * r ^ (1 - β * ((d : ℝ) - s))) ∧
            Real.sqrt (⨍ x in ball 0 r, euclideanSq ((S.linearize.corrector e).grad a x)) ≤ C) ∧
          (∀ e : Vec d, euclideanNorm e = 1 →
            vectorRms volume (ball 0 1) ((S.linearize.corrector e).grad a) ≤ Y a) ∧
          ∀ u ∈ solutionGrowthSpace a 1, ∃ p ∈ harmonicPolys (homogenizedMatrix P) 1,
            ∀ r : ℝ, R a ≤ r → scalarRms volume (ball 0 r) (fun x => u x - p x) ≤
              r ^ (-δ) * scalarRms volume (ball 0 r) p := by
  obtain ⟨β, C, ε, D, hβ, hC, hε, hD, hcommon⟩ :=
    lemma_3_17_first_order_common_scale d hd Λ hΛ
  refine ⟨β, C, ε, D, hβ, hC, hε, hD, fun s hs hsd => ?_⟩
  obtain ⟨δ, A, Cs, hδ, hδhalf, hA, hCs, hcommon⟩ := hcommon s hs hsd
  let p := δ / 2
  have hp : 0 < p := by dsimp [p]; positivity
  let M := (max 1 A) ^ (1 / p)
  have hM1 : 1 ≤ M := Real.one_le_rpow (le_max_left _ _) (by positivity)
  have hM : 0 < M := zero_lt_one.trans_le hM1
  have hMp : M ^ p = max 1 A := by
    dsimp [M]
    rw [← Real.rpow_mul (by positivity : 0 ≤ max (1 : ℝ) A),
      one_div_mul_cancel hp.ne', Real.rpow_one]
  refine ⟨p, M * Cs, hp, ?_, by positivity, fun P hP S => ?_⟩
  · dsimp [p]; linarith
  obtain ⟨R, Y, hRm, hRos, hYos, hevent⟩ := hcommon P hP S
  let R' := fun a => M * R a
  have hR' : OsBound P R' s (M * Cs) := hRos.const_mul hM
  refine ⟨R', Y, hR'.1, hR', hYos, ?_⟩
  filter_upwards [hevent] with a ha
  have hRR' : R a ≤ R' a := by dsimp [R']; nlinarith [ha.1.1]
  have hR'1 : 1 ≤ R' a := ha.1.1.trans hRR'
  refine ⟨⟨hR'1, fun r hr e he => ha.1.2 r (hRR'.trans hr) e he⟩, ha.2.1, ?_⟩
  intro u hu
  obtain ⟨q, hq, happrox⟩ := ha.2.2 u hu
  refine ⟨q, hq, fun r hr => ?_⟩
  have hr1 : 1 ≤ r := hR'1.trans hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hMr : M ≤ r := (by dsimp [R']; nlinarith [ha.1.1] : M ≤ R' a).trans hr
  have hAr : A ≤ r ^ p := by
    calc
      A ≤ max 1 A := le_max_right _ _
      _ = M ^ p := hMp.symm
      _ ≤ r ^ p := Real.rpow_le_rpow hM.le hMr hp.le
  have hsplit : r ^ (-δ) * r ^ p = r ^ (-p) := by
    rw [← Real.rpow_add hr0]
    congr 1
    dsimp [p]
    ring
  have hrate : A * r ^ (-δ) ≤ r ^ (-p) := by
    rw [← hsplit]
    nlinarith [Real.rpow_nonneg hr0.le (-δ)]
  have hnorm : 0 ≤ scalarRms volume (ball 0 r) q := Real.sqrt_nonneg _
  calc
    _ ≤ A * r ^ (-δ) * scalarRms volume (ball 0 r) q :=
      happrox r (hRR'.trans hr)
    _ ≤ r ^ (-p) * scalarRms volume (ball 0 r) q := mul_le_mul_of_nonneg_right hrate hnorm

end QSH
