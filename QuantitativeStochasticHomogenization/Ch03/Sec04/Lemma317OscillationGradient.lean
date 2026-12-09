import QuantitativeStochasticHomogenization.Ch06.Sec01.HighContrastEnergyBounds
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorSlopeBounds

/-!
# Common-scale oscillation and energy bounds

The scalar corrector estimates hold on one event for every unit slope.
-/

open MeasureTheory

namespace QSH

/-- ROUTE DEVIATION (rework pending, lc-coord 2026-12-08 route-sweep ruling): in the proof of Lemma
3.17, the printed route ((3.88) from Theorem 3.8 (i)_1 applied to l_e + φ_e, then (3.86) by the
Caccioppoli inequality) is replaced by: the base estimates from the external high-contrast
homogenization theorem (Armstrong–Kuusi–Loher) through `exists_corrector_bounds`; the printed
step is correct.

The linearized correctors satisfy the scalar parts of (3.85) and (3.86) above one scale. -/
theorem lemma_3_17_oscillation_gradient (d : ℕ) (hd : 2 ≤ d)
    (K : ℝ) (hK : 1 < K) :
    ∃ β C : ℝ, 0 < β ∧ 0 < C ∧ ∀ s : ℝ, 0 < s → s < d → ∃ Cs : ℝ, 0 < Cs ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∀ S : HomogenizationData P,
        ∃ X : CoefficientField d K → ℝ, Measurable X ∧ OsBound P X s Cs ∧
          ∀ᵐ a ∂P, 1 ≤ X a ∧ ∀ e : Vec d, euclideanNorm e = 1 → ∀ r : ℝ, X a ≤ r →
            Real.sqrt (ballOscillation ((S.linearize.corrector e).potential a) r) ≤
              C * r ^ (1 - β * ((d : ℝ) - s)) ∧
            Real.sqrt (⨍ x in ball 0 r, euclideanSq ((S.linearize.corrector e).grad a x)) ≤ C := by
  obtain ⟨β, C, hβ, hC, h⟩ := exists_corrector_bounds d hd K hK
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨β, Real.sqrt d * C, hβ, mul_pos (Real.sqrt_pos.mpr hdpos) hC,
    fun s hs hsd => ?_⟩
  obtain ⟨Cs, hCs, h⟩ := h s hs hsd
  refine ⟨Cs, hCs, fun P hP S => ?_⟩
  obtain ⟨X, hXm, hXos, hX1, hX⟩ := h P hP
  refine ⟨X, hXm, hXos, ?_⟩
  filter_upwards [ae_all_iff.mpr (fun i : Fin d =>
    hX (unitVector i) (by
      change Real.sqrt (dotProduct (Pi.single i (1 : ℝ)) (Pi.single i 1)) = 1
      rw [single_dotProduct, Pi.single_eq_same, one_mul, Real.sqrt_one])
      (S.corrector (unitVector i))),
    ae_all_iff.mpr (fun i : Fin d => (S.corrector (unitVector i)).locally_square_integrable)]
    with a ha hl
  refine ⟨hX1 a, fun e he r hr => ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le one_pos ((hX1 a).trans hr)
  have hO : ∀ i : Fin d, Real.sqrt (ballOscillation
      ((S.corrector (unitVector i)).potential a) r) ≤
      C * r ^ (1 - β * ((d : ℝ) - s)) := fun i => by
    have hi := (ha i r hr).1
    simpa only [ballOscillation, sq_abs] using hi
  have hE : ∀ i : Fin d, Real.sqrt (⨍ x in ball 0 r,
      euclideanSq ((S.corrector (unitVector i)).grad a x)) ≤ C := fun i => (ha i r hr).2
  have hb := S.linearize_oscillation_gradient_le a e r _ C he
    (mul_nonneg hC.le (Real.rpow_nonneg hr0.le _)) hC.le
    (fun i => (hl i r hr0).1) (fun i => (hl i r hr0).2) hO hE
  constructor
  · exact hb.1.trans_eq (by ring)
  · exact hb.2

end QSH
