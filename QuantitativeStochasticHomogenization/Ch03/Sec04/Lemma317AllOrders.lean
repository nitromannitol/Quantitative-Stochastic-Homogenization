import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma317Endpoint
import QuantitativeStochasticHomogenization.Ch03.Sec04.Theorem38Endpoint

/-!
# Lemma 3.17 with the common scale of every order in Theorem 3.8

Lemma 3.17 (p. 100) uses the scale of Theorem 3.8. Its proof also
uses the approximation from Proposition 3.2.
The maximum of their two scales preserves the stochastic bound and the
corrector estimates. The scale works simultaneously at all polynomial orders,
including order zero, with the same exponent and the dimension identity.
-/

open MeasureTheory Module Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

/-- Lemma 3.17 with one scale for (3.13), (3.40)–(3.42), and (3.85)–(3.87),
including unit ellipticity. -/
theorem lemma_3_17_all_orders_of_one_le (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ β C ε D α : ℝ, 0 < β ∧ 0 < C ∧ 0 < ε ∧ 0 < D ∧ 0 < α ∧ ∀ s : ℝ, 0 < s → s < d →
      ∃ (δ : ℝ) (K : ℕ → ℝ) (Cα Cs : ℝ), 0 < δ ∧ δ ≤ 1 / 2 ∧ (∀ k, 0 ≤ K k) ∧
      0 < Cα ∧ 0 < Cs ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
      ∃ X Y : CoefficientField d Λ → ℝ, OsBound P X s Cs ∧ (∀ a, 1 ≤ X a) ∧
        OsBound P Y (2 + ε) D ∧ ∀ᵐ a ∂P,
          (∀ k : ℕ,
            (∀ u ∈ solutionGrowthSpace a k, ∃ p ∈ harmonicPolys (homogenizedMatrix P) k,
              ∀ R : ℝ, X a ≤ R → scalarRms volume (ball 0 R) (fun x => u x - p x) ≤
                K k * R ^ (-δ) * scalarRms volume (ball 0 R) p) ∧
            (∀ p ∈ harmonicPolys (homogenizedMatrix P) k, ∃ u ∈ solutionGrowthSpace a k,
              ∀ R : ℝ, X a ≤ R → scalarRms volume (ball 0 R) (fun x => u x - p x) ≤
                K k * R ^ (-δ) * scalarRms volume (ball 0 R) p) ∧
            (∀ R : ℝ, X a ≤ R → ∀ u, IsSolutionBall a R u → ∃ φ ∈ solutionGrowthSpace a k,
              ∀ r : ℝ, X a ≤ r → r ≤ R → scalarRms volume (ball 0 r) (fun x => u x - φ x) ≤
                K k * (r / R) ^ (k + 1) * scalarRms volume (ball 0 R) u) ∧
            FiniteDimensional ℝ (classSpan (solutionGrowthSpace a k)) ∧
            finrank ℝ (classSpan (solutionGrowthSpace a k)) =
              finrank ℝ (classSpan (harmonicPolys (homogenizedMatrix P) k)) ∧
            finrank ℝ (classSpan (harmonicPolys (homogenizedMatrix P) k)) =
              if k = 0 then 1 else (d + k - 1).choose k + (d + k - 2).choose (k - 1)) ∧
          (∀ R : ℝ, X a ≤ R → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
            MemLp u 2 (volume.restrict (ball 0 R)) →
            (∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball 0 R))) →
            HasWeakGradient (ball 0 R) u g →
            HasWeakDivergence (ball 0 R) (fun x => (a x).mulVec (g x)) (fun _ => 0) →
            ∃ (uh : Vec d → ℝ) (gh : Vec d → Vec d),
              MemLp uh 2 (volume.restrict (ball 0 (R / 2))) ∧
              (∀ i, MemLp (fun x => gh x i) 2 (volume.restrict (ball 0 (R / 2)))) ∧
              HasWeakGradient (ball 0 (R / 2)) uh gh ∧
              HasWeakDivergence (ball 0 (R / 2)) (fun x => (homogenizedMatrix P).mulVec (gh x))
                (fun _ => 0) ∧
              scalarRms volume (ball 0 (R / 2)) (fun x => u x - uh x) ≤
                Cα * R ^ (-(α * ((d : ℝ) - s))) *
                  scalarRms volume (ball 0 R) (fun x => u x - ⨍ y in ball 0 R, u y)) ∧
          (∀ r : ℝ, X a ≤ r → ∀ e : Vec d, euclideanNorm e = 1 →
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
          ∀ e : Vec d, euclideanNorm e = 1 →
            vectorRms volume (ball 0 1) ((S.linearize.corrector e).grad a) ≤ Y a := by
  obtain ⟨β, C, ε, D, α, hβ, hC, hε, hD, hα, h317⟩ := lemma_3_17_of_one_le d hd Λ hΛ
  refine ⟨β, C, ε, D, α, hβ, hC, hε, hD, hα, fun s hs hsd => ?_⟩
  obtain ⟨_, _, Cα, CX, _, _, _, hCα, hCX, H⟩ := h317 s hs hsd
  obtain ⟨δ, hδ, hδle, K, CK, hK, hCK, h38⟩ := theorem_3_8_full_of_one_le hd hΛ hs hsd
  refine ⟨δ, K, Cα, 2 ^ s⁻¹ * max CX CK, hδ, hδle, hK, hCα,
    mul_pos (Real.rpow_pos_of_pos two_pos _) (lt_max_of_lt_left hCX), fun P hP S => ?_⟩
  obtain ⟨X, Y, hX, hXone, hY, hcorr⟩ := H P hP S
  obtain ⟨Z, hZ, _, hreg, hdim⟩ := h38 P hP
  refine ⟨fun a => max (X a) (Z a), Y, osBound_max hX hZ,
    fun a => (hXone a).trans (le_max_left _ _), hY, ?_⟩
  filter_upwards [hcorr, hreg, hdim] with a ha hreg hdim
  obtain ⟨_, happ, hcorrector, hlocal⟩ := ha
  refine ⟨?_, ?_, ?_, hlocal⟩
  · intro k
    obtain ⟨hforward, hbackward, happrox⟩ := hreg k
    refine ⟨?_, ?_, ?_, hdim k⟩
    · intro u hu
      obtain ⟨p, hp, h⟩ := hforward u hu
      exact ⟨p, hp, fun R hR => h R ((le_max_right _ _).trans hR)⟩
    · intro p hp
      obtain ⟨u, hu, h⟩ := hbackward p hp
      exact ⟨u, hu, fun R hR => h R ((le_max_right _ _).trans hR)⟩
    · intro R hR u hu
      obtain ⟨φ, hφ, hl⟩ := happrox R ((le_max_right _ _).trans hR) u hu
      exact ⟨φ, hφ, fun r hr hrR => hl r ((le_max_right _ _).trans hr) hrR⟩
  · intro R hR
    exact happ R ((le_max_left _ _).trans hR)
  · intro r hr
    exact hcorrector r ((le_max_left _ _).trans hr)

end QSH
