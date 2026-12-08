import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma317FirstOrderScale
import QuantitativeStochasticHomogenization.Ch03.Sec01.Proposition32

/-!
# Lemma 3.17

Armstrong–Kuusi–Mourrat, Lemma 3.17: (3.85), (3.86) and (3.87) for the first-order correctors, on a
scale `X_s` of Theorem 3.8 `(i)₁` (the random variable of `theorem_3_8_i_one`: `(i)₁` holds above it
with its exponent `δ` and prefactor), which also dominates the scale of Proposition 3.2 (the
harmonic approximation (3.13) holds above it). From `lemma_3_17_first_order_common_scale` and
`proposition_3_2`, by a maximum of the two scales.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

/-- ROUTE DEVIATION (rework pending, lc-coord 2026-12-08 route-sweep ruling): in the proof of Lemma
3.17, the printed route ((3.88) from Theorem 3.8 (i)_1 applied to l_e + φ_e, then (3.86) by the
Caccioppoli inequality) is replaced by: the base estimates from the external high-contrast
homogenization theorem (Armstrong–Kuusi–Loher) through `exists_corrector_bounds`; the printed
step is correct.

**Lemma 3.17**, for `d ≥ 2` and `Λ > 1`: there are `β(d, Λ) > 0`, `C(d, Λ)`, `ε(d, Λ) > 0`,
`D(d, Λ)` and, for every `s ∈ (0, d)`, a scale `X_s ≥ 1` with `X_s ≤ O_s(C(s, d, Λ))` such that,
almost surely,
Theorem 3.8 `(i)₁` and the harmonic approximation (3.13) of Proposition 3.2 hold for `R ≥ X_s`, and
for every `r ≥ X_s` and `e ∈ ∂B₁` the sum in (3.85) is `≤ C r^{1-β(d-s)}` and (3.86) holds; and
`sup_{e ∈ ∂B₁} ‖∇φ_e‖_{L̲²(B₁)} ≤ Y` with `Y ≤ O_{2+ε}(D)`, (3.87). -/
theorem lemma_3_17 (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 < Λ) :
    ∃ β C ε D α : ℝ, 0 < β ∧ 0 < C ∧ 0 < ε ∧ 0 < D ∧ 0 < α ∧ ∀ s : ℝ, 0 < s → s < d →
      ∃ δ A Cα Cs : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 ≤ A ∧ 0 < Cα ∧ 0 < Cs ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
      ∃ X Y : CoefficientField d Λ → ℝ, OsBound P X s Cs ∧ (∀ a, 1 ≤ X a) ∧
        OsBound P Y (2 + ε) D ∧ ∀ᵐ a ∂P,
          (∀ u ∈ solutionGrowthSpace a 1, ∃ p ∈ harmonicPolys (homogenizedMatrix P) 1,
            ∀ R : ℝ, X a ≤ R → scalarRms volume (ball 0 R) (fun x => u x - p x) ≤
              A * R ^ (-δ) * scalarRms volume (ball 0 R) p) ∧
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
  obtain ⟨β, C, ε, D, hβ, hC, hε, hD, hcommon⟩ := lemma_3_17_first_order_common_scale d hd Λ hΛ
  obtain ⟨α, hα, h32⟩ := proposition_3_2 hd hΛ
  refine ⟨β, C, ε, D, α, hβ, hC, hε, hD, hα, fun s hs hsd => ?_⟩
  obtain ⟨δ, A, Cs, hδ, hδhalf, hA, hCs, hcommon⟩ := hcommon s hs hsd
  obtain ⟨Cα, hCα, h32⟩ := h32 s hs hsd
  refine ⟨δ, A, Cα, (2 : ℝ) ^ s⁻¹ * max Cs Cα, hδ, hδhalf, hA, hCα, by positivity,
    fun P hP S => ?_⟩
  obtain ⟨R, Y, -, hRos, hYos, hev⟩ := hcommon P hP S
  obtain ⟨X, hXos, hX1, h32⟩ := h32 P hP
  refine ⟨fun a => max (R a) (X a), Y, osBound_max hRos hXos,
    fun a => (hX1 a).trans (le_max_right _ _), hYos, ?_⟩
  filter_upwards [hev, h32] with a ha hb
  refine ⟨fun u hu => ?_, fun r hr => hb r ((le_max_right _ _).trans hr),
    fun r hr => ha.1.2 r ((le_max_left _ _).trans hr), ha.2.1⟩
  obtain ⟨p, hp, hpa⟩ := ha.2.2 u hu
  exact ⟨p, hp, fun r hr => hpa r ((le_max_left _ _).trans hr)⟩

end QSH
