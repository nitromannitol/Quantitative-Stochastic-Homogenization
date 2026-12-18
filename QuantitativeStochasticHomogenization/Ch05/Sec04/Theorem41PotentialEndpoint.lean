import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41LocalBound
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakCongruence
import QuantitativeStochasticHomogenization.Ch04.Sec04.TranslatedCorrectorBounds
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUnitHarmonicGradient

/-! The remaining potential estimates (4.5) and (4.6), at unit ellipticity.
For arbitrary corrector data the gradient vanishes almost everywhere. The
stationary normalized potential is zero; the planar oscillation of any
potential vanishes because it is constant almost everywhere. -/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- The stationary potential in (4.5), with its uniqueness clause including Λ=1. -/
theorem theorem_4_1_stationaryCorrector_of_one_le (hd : 3 ≤ d) (hΛ : 1 ≤ Λ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∃ φ : CoefficientField d Λ → Vec d → ℝ,
        IsStationaryRandomField P φ ∧
        (∀ᵐ a ∂P, HasWeakGradient Set.univ (φ a) ((S.corrector e).grad a)) ∧
        (∀ᵐ a ∂P, IntegrableOn (fun x => φ a x ^ 2) (unitCell d) volume) ∧
        Integrable (fun a => ∫ x in unitCell d, φ a x) P ∧
        (∫ a, ∫ x in unitCell d, φ a x ∂volume ∂P) = 0 ∧
        OsBound P (fun a => Real.sqrt (∫ x in unitCell d, φ a x ^ 2)) (2 + δ) C ∧
        ∀ ψ : CoefficientField d Λ → Vec d → ℝ, IsStationaryRandomField P ψ →
          (∀ᵐ a ∂P, HasWeakGradient Set.univ (ψ a) ((S.corrector e).grad a)) →
          Integrable (fun a => ∫ x in unitCell d, ψ a x) P →
          (∫ a, ∫ x in unitCell d, ψ a x ∂volume ∂P) = 0 →
          ∀ᵐ a ∂P, ψ a =ᵐ[volume] φ a := by
  rcases hΛ.eq_or_lt with h | h
  · subst Λ
    refine ⟨1, 1, one_pos, one_pos, fun P hP S e he => ?_⟩
    have := hP.1
    let φ : CoefficientField d 1 → Vec d → ℝ := fun _ _ => 0
    have hstat : IsStationaryRandomField P φ := ⟨measurable_const,
      fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl⟩
    have hw : ∀ᵐ a ∂P, HasWeakGradient Set.univ (φ a) ((S.corrector e).grad a) := by
      filter_upwards [(S.corrector e).ae_grad_eq_zero_of_unit_ellipticity (by omega)] with a ha
      refine hasWeakGradient_congr_ae isOpen_univ (hasWeakGradient_const (d := d) 0)
        (ae_eq_refl _) ?_
      rw [Measure.restrict_univ]
      filter_upwards [ha] with x hx
      exact hx.symm
    have hi : Integrable (fun a => ∫ x in unitCell d, φ a x) P := by simp [φ]
    have hm : (∫ a, ∫ x in unitCell d, φ a x ∂volume ∂P) = 0 := by simp [φ]
    refine ⟨φ, hstat, hw, Eventually.of_forall fun a => by simp [φ], hi, hm, ?_, ?_⟩
    · simp only [φ, zero_pow (by norm_num : (2 : ℕ) ≠ 0), integral_zero, Real.sqrt_zero]
      refine ⟨measurable_const, by norm_num, one_pos, ?_⟩
      simp [Real.zero_rpow (by norm_num : (2 + 1 : ℝ) ≠ 0)]
    · intro ψ hψ hwψ hiψ hmψ
      exact ae_eq_of_stationary_potential (by omega) hP hψ hstat hwψ hw hiψ hi hmψ hm
  · exact theorem_4_1_stationaryCorrector hd h

/-- The planar ball oscillation estimate (4.6), including Λ=1. -/
theorem theorem_4_1_oscillation_ball_of_one_le (hΛ : 1 ≤ Λ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 → ∀ r : ℝ, 2 ≤ r →
        (∀ᵐ a ∂P, Integrable (fun y => heatKernel 0 r y * (S.corrector e).potential a y) volume) ∧
        AEOsBound P (fun a => Real.sqrt (⨍ x in ball (0 : Vec 2) r,
            ((S.corrector e).potential a x -
              ∫ y, heatKernel 0 r y * (S.corrector e).potential a y) ^ 2 ∂volume))
          s (C * Real.sqrt (Real.log r)) := by
  rcases hΛ.eq_or_lt with h | h
  · subst Λ
    refine ⟨1, one_pos, fun P hP S e he r hr => ?_⟩
    have := hP.1
    have hr0 : 0 < r := two_pos.trans_le hr
    let φ := S.corrector e
    refine ⟨?_, ?_⟩
    · filter_upwards [φ.ae_heatCalculus le_rfl] with a ha
      exact ha.2.1 0 r hr0
    have hscale : 0 < (1 : ℝ) * Real.sqrt (Real.log r) :=
      mul_pos one_pos (Real.sqrt_pos.2 (Real.log_pos (one_lt_two.trans_le hr)))
    have h0 : OsBound P (fun _ => 0) s (1 * Real.sqrt (Real.log r)) := by
      refine ⟨measurable_const, hs0, hscale, ?_⟩
      simp [Real.zero_rpow hs0.ne']
    apply h0.aeOsBound_of_ae_eq
    filter_upwards [φ.weak_gradient, φ.ae_grad_eq_zero_of_unit_ellipticity le_rfl] with a hw hg
    obtain ⟨c, hc'⟩ := exists_ae_eq_comp_sub_add_const (by norm_num) hw
      (hasWeakGradient_const (d := 2) 0) 0 (hg.mono fun _ hx => hx)
    have hheat : ∫ y, heatKernel 0 r y * φ.potential a y = c := by
      calc _ = ∫ y, heatKernel 0 r y * c := integral_congr_ae (hc'.mono fun y hy => by simp [hy])
        _ = c := by rw [integral_mul_const, integral_heatKernel 0 hr0, one_mul]
    change Real.sqrt (⨍ x in ball (0 : Vec 2) r,
      (φ.potential a x - ∫ y, heatKernel 0 r y * φ.potential a y) ^ 2 ∂volume) = 0
    rw [hheat]
    have hzero : (fun x => (φ.potential a x - c) ^ 2) =ᵐ[volume.restrict (ball (0 : Vec 2) r)]
        fun _ => (0 : ℝ) := ae_restrict_of_ae (hc'.mono fun x hx => by simp [hx])
    rw [average_congr hzero]
    simp [average]
  · exact theorem_4_1_oscillation_ball h hs0 hs2

end QSH
