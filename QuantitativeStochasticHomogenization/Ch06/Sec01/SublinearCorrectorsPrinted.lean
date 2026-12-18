import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorPrinted
import QuantitativeStochasticHomogenization.Ch06.Sec01.Proposition62Oscillation
import QuantitativeStochasticHomogenization.Ch06.Sec01.SublinearCorrectorsStatement

/-!
# Sublinearity from the printed scalar and flux corrector estimates

Lemma 3.16 makes the weak gradients of two correctors of the same slope
agree. Their heat-selected flux gradients therefore agree as well, and
entrywise additive constants do not change the matrix oscillation.
Combine Lemma 3.17 with Proposition 6.2, retaining the common stochastic
scale and the estimate for every supplied flux corrector.
-/

open MeasureTheory Filter
open scoped ENNReal

namespace QSH

variable {d : ℕ} {K : ℝ} {P : Measure (CoefficientField d K)} {e : Vec d}

/-- The flux potentials of two correctors of the same slope agree up to
an entrywise additive constant, by uniqueness of heat selection. -/
theorem FluxCorrector.ae_eq_add_const_of_same_slope (hd : 2 ≤ d) (hK : 1 < K)
    (hP : LawHypotheses P) {φ ψ : Corrector P e} (S : FluxCorrector φ) (T : FluxCorrector ψ) :
    ∀ᵐ a ∂P, ∃ M : Mat d, S.potential a =ᵐ[volume] fun x => T.potential a x + M := by
  classical
  filter_upwards [Corrector.ae_eq_add_const_printed hd hK hP φ ψ,
    S.heat_selected, T.heat_selected, S.weak_gradient, T.weak_gradient] with a ha hS hT hwS hwT
  have hflux : (fun y => centeredFlux φ a y + (meanFlux φ - meanFlux ψ)) =ᵐ[volume]
      centeredFlux ψ a := by
    filter_upwards [ha.2] with y hy
    simp only [centeredFlux, hy]
    abel
  have hgrad := isHeatSelectedFluxGradient_ae_unique (hS.of_ae_eq_add_const _ hflux) hT
  have hconst (j k : Fin d) : ∃ c : ℝ,
      (fun x => S.potential a x j k) =ᵐ[volume] fun x => T.potential a x j k + c := by
    have hweakT : HasWeakGradient Set.univ (fun x => T.potential a x j k) (S.grad a j k) := by
      apply hasWeakGradient_congr_ae isOpen_univ (hwT j k) (ae_eq_refl _)
      rw [Measure.restrict_univ]
      filter_upwards [hgrad] with x hx
      ext l
      exact (hx j k l).symm
    have hw := hasWeakGradient_sub (hwS j k) hweakT
    have hloc : LocallyIntegrable (fun x => S.potential a x j k - T.potential a x j k) volume :=
      locallyIntegrableOn_univ.mp (hw ⟨0, by omega⟩).1
    obtain ⟨c, hc⟩ := ae_eq_const_of_zero_weak_gradient hloc (fun l f hf => by
      have h := (hw l).2.2 f hf
      simpa only [Measure.restrict_univ, Pi.sub_apply, sub_self, zero_mul,
        integral_zero, neg_zero] using h)
    refine ⟨c, ?_⟩
    filter_upwards [hc] with x hx
    change S.potential a x j k - T.potential a x j k = c at hx
    linarith
  choose M hM using hconst
  refine ⟨Matrix.of M, ?_⟩
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => hM j k] with x hx
  ext j k
  exact hx j k

/-- A constant matrix does not change the centered Frobenius oscillation. -/
theorem frobenius_oscillation_eq_of_ae_add_const {F G : Vec d → Mat d} {M : Mat d} {r : ℝ}
    (hr : 0 < r) (hF : F =ᵐ[volume] fun x => G x + M)
    (hG : ∀ j k, MemLp (fun x => G x j k) 2 (volume.restrict (ball 0 r))) :
    (⨍ x in ball 0 r, frobeniusNorm (F x - (Matrix.of fun j k => ⨍ y in ball 0 r, F y j k)) ^ 2) =
      ⨍ x in ball 0 r, frobeniusNorm (G x - (Matrix.of fun j k => ⨍ y in ball 0 r, G y j k)) ^ 2 := by
  let := isFiniteMeasure_restrict_ball (d := d) r
  have hV := volume_ball_ne_zero (d := d) hr
  have hVt := volume_ball_ne_top (d := d) hr
  have hV0 : volume.real (ball (0 : Vec d) r) ≠ 0 := (ENNReal.toReal_pos hV hVt).ne'
  have hav (j k : Fin d) : (⨍ y in ball 0 r, F y j k) =
      (⨍ y in ball 0 r, G y j k) + M j k := by
    have hG' := (hG j k).integrable one_le_two
    have hc : ∀ᵐ y ∂(volume.restrict (ball (0 : Vec d) r)), F y j k = G y j k + M j k := by
      filter_upwards [ae_restrict_of_ae hF] with y hy
      rw [hy, Matrix.add_apply]
    rw [setAverage_eq, setAverage_eq, integral_congr_ae hc, integral_add hG' (integrable_const _),
      setIntegral_const, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_add,
      ← mul_assoc, inv_mul_cancel₀ hV0, one_mul]
  refine average_congr ?_
  filter_upwards [ae_restrict_of_ae hF] with x hx
  have heq : F x - (Matrix.of fun j k => ⨍ y in ball 0 r, F y j k) =
      G x - (Matrix.of fun j k => ⨍ y in ball 0 r, G y j k) := by
    ext j k
    simp only [Matrix.sub_apply, Matrix.of_apply, hx, Matrix.add_apply, hav]
    ring
  rw [heq]

/-- The sublinear corrector estimates from Lemma 3.17 and the all-slope
flux oscillation estimate of Proposition 6.2. -/
theorem sublinearCorrectors_printed : sublinearCorrectorsStatement := by
  intro d hd K hK
  obtain ⟨β₁, C₁, hβ₁, hC₁, hscalar⟩ := exists_corrector_bounds d hd K hK
  obtain ⟨β₂, C₂, hβ₂, hC₂, Cs₂, hCs₂, hflux⟩ := proposition_6_2_oscillation d hd K hK
  let β := min β₁ β₂
  refine ⟨β, C₁ + C₂, lt_min hβ₁ hβ₂, add_pos hC₁ hC₂, fun s hs hsd => ?_⟩
  obtain ⟨Cs₁, hCs₁, hscalar⟩ := hscalar s hs hsd
  let s' : Set.Ioo (0 : ℝ) (d : ℝ) := ⟨s, hs, hsd⟩
  refine ⟨(2 : ℝ) ^ s⁻¹ * max Cs₁ (Cs₂ s'),
    mul_pos (Real.rpow_pos_of_pos two_pos _) (lt_max_of_lt_left hCs₁), fun P hP e he φ => ?_⟩
  refine ⟨nonempty_fluxCorrector_printed hd hK hP he φ, fun S => ?_⟩
  obtain ⟨R, -, hRos, hR1, hscalar⟩ := hscalar P hP
  obtain ⟨H, T, hflux⟩ := hflux P hP
  obtain ⟨X, -, hXos, hflux⟩ := hflux s'
  refine ⟨fun a => max (R a) (X a), hRos.1.max hXos.1, osBound_max hRos hXos, ?_⟩
  filter_upwards [hscalar e he φ, hflux,
    S.ae_eq_add_const_of_same_slope hd hK hP (T e), (T e).locally_square_integrable] with a ha hb hc hl
  obtain ⟨M, hM⟩ := hc
  refine ⟨(hR1 a).trans (le_max_left _ _), fun r hr => ?_⟩
  have hrR := (le_max_left _ _).trans hr
  have hrX := (le_max_right _ _).trans hr
  have hr1 : 1 ≤ r := (hR1 a).trans hrR
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hφ := ha r hrR
  have hS := hb.2.2 e he r hrX
  have hosc := frobenius_oscillation_eq_of_ae_add_const hr0 hM (fun j k => (hl r hr0 j k).1)
  rw [← hosc] at hS
  refine ⟨?_, hφ.2.trans (le_add_of_nonneg_right hC₂.le)⟩
  have hpow₁ : r ^ (1 - β₁ * ((d : ℝ) - s)) ≤ r ^ (1 - β * ((d : ℝ) - s)) :=
    Real.rpow_le_rpow_of_exponent_le hr1 (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (min_le_left β₁ β₂) (sub_nonneg.mpr hsd.le)) _)
  have hpow₂ : r ^ (1 - β₂ * ((d : ℝ) - s)) ≤ r ^ (1 - β * ((d : ℝ) - s)) :=
    Real.rpow_le_rpow_of_exponent_le hr1 (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (min_le_right β₁ β₂) (sub_nonneg.mpr hsd.le)) _)
  rw [add_mul]
  exact add_le_add (hφ.1.trans (mul_le_mul_of_nonneg_left hpow₁ hC₁.le))
    (hS.trans (mul_le_mul_of_nonneg_left hpow₂ hC₂.le))

end QSH
