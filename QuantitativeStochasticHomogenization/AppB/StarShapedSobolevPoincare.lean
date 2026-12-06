import QuantitativeStochasticHomogenization.AppB.StarShapedRiesz
import QuantitativeStochasticHomogenization.AppB.RieszPotentialBound
import QuantitativeStochasticHomogenization.Ch01.Sec04.HatNegativeSobolev

/-!
# The Sobolev–Poincaré inequality on a domain star-shaped with respect to a ball

A step of Proposition B.11 on bounded Lipschitz domains. Let `V` be a bounded open set of
Euclidean diameter at most `D` and `S ⊆ V` open, convex and nonempty, such that the segment from
every point of `V` to every point of `S` lies in `V`. For `t ≥ 2` with `1/2 - 1/d < 1/t` and
`u ∈ H¹(V)` with weak gradient `G`,
`‖u - (u)_S‖_{L^t(V)} ≤ C(d, t, D) |S|⁻¹ ‖∇u‖_{L²(V)}`
(`exists_lintegral_sub_integralAverage_rpow_le_of_starShaped`).
It composes the pointwise Riesz potential bound
`ae_ofReal_abs_sub_integralAverage_le_lintegralRieszOn_of_starShaped` with the bound of the Riesz
potential from `L²` to `L^t` (`lintegral_rieszPotential_rpow_le`).
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Sobolev–Poincaré on a domain star-shaped with respect to a convex open set.** For `d > 0`,
`2 ≤ t` with `1/2 - 1/d < 1/t` and `D ≥ 0` there is `C(d, t, D)` such that for every bounded open
`V` of Euclidean diameter at most `D`, every open convex nonempty `S` whose segments to the points
of `V` lie in `V`, and every `u ∈ H¹(V)` with weak gradient `G`,
`‖u - (u)_S‖_{L^t(V)} ≤ (C / |S|) ‖G‖_{L²(V)}`. -/
theorem exists_lintegral_sub_integralAverage_rpow_le_of_starShaped (hd : 0 < d) {t : ℝ}
    (ht : 2 ≤ t) (htd : 1 / 2 - 1 / (d : ℝ) < 1 / t) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V S : Set (Vec d)}, IsOpen V → Bornology.IsBounded V →
      PDE.HasEuclideanDiameterLE V D → IsOpen S → Convex ℝ S → S.Nonempty →
      (∀ x ∈ V, ∀ y ∈ S, segment ℝ x y ⊆ V) →
      ∀ (u : Vec d → ℝ) (G : Vec d → Vec d), H1 V u G →
        (∫⁻ x in V, ENNReal.ofReal |u x - PDE.integralAverage S u| ^ t) ^ (1 / t) ≤
          ENNReal.ofReal (C / (volume S).toReal) *
            (∫⁻ y in V, ENNReal.ofReal (euclideanNorm (G y)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  obtain ⟨C2, hC2, hL2⟩ := lintegral_rieszPotential_rpow_le hd ht htd hD
  have ht0 : 0 < t := by linarith
  refine ⟨D ^ d / d * C2, by positivity,
    fun {V S} hVo hVb hVD hSo hSc hSne hstar u G hu => ?_⟩
  have hVfin : volume V ≠ ⊤ := hVb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.mpr hVfin
  have h12 : (1 : ℝ≥0∞) ≤ 2 := one_le_two
  let w : PDE.W1pFunction V 1 :=
    { toFun := u
      grad := G
      memLp := hu.1.mono_exponent h12
      gradMemLp := fun i => (hu.2.1.eval i).mono_exponent h12
      hasWeakGradient := fun i φ h1 h2 h3 => (hu.2.2 i).2.2 φ ⟨h1, h2, h3⟩ }
  have hL1 := ae_ofReal_abs_sub_integralAverage_le_lintegralRieszOn_of_starShaped hd hVo hVb hVD
    hSo hSc hSne hstar w
  have hf : AEMeasurable (fun y => ENNReal.ofReal (PDE.vecEuclideanNorm (G y)))
      (volume.restrict V) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (PDE.continuous_vecEuclideanNorm.measurable.comp_aemeasurable
        (aemeasurable_pi_iff.2 fun i => (hu.2.1.eval i).aestronglyMeasurable.aemeasurable))
  have hR : PDE.lintegralRieszOn V (fun y => ENNReal.ofReal (PDE.vecEuclideanNorm (G y))) =
      PDE.lintegralRieszOn V (hf.mk _) :=
    funext (PDE.lintegralRieszOn_congr_ae hf.ae_eq_mk)
  have hmk := hL2 (hf.mk _) hVo.measurableSet hVD hf.measurable_mk
  have hnorm : (∫⁻ y in V, hf.mk (fun y => ENNReal.ofReal (PDE.vecEuclideanNorm (G y))) y ^
      (2 : ℝ)) = ∫⁻ y in V, ENNReal.ofReal (euclideanNorm (G y)) ^ (2 : ℝ) :=
    lintegral_congr_ae (hf.ae_eq_mk.symm.mono fun y hy => by
      beta_reduce
      rw [hy]
      rfl)
  rw [hnorm, ← hR] at hmk
  have hm : ENNReal.ofReal (D ^ d / (d * (volume S).toReal)) ^ t ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ht0.le ENNReal.ofReal_ne_top
  calc (∫⁻ x in V, ENNReal.ofReal |u x - PDE.integralAverage S u| ^ t) ^ (1 / t)
      ≤ (∫⁻ x in V, (ENNReal.ofReal (D ^ d / (d * (volume S).toReal)) *
          PDE.lintegralRieszOn V
            (fun y => ENNReal.ofReal (PDE.vecEuclideanNorm (G y))) x) ^ t) ^ (1 / t) :=
        ENNReal.rpow_le_rpow (lintegral_mono_ae (hL1.mono fun x hx =>
          ENNReal.rpow_le_rpow hx ht0.le)) (by positivity)
    _ = ENNReal.ofReal (D ^ d / (d * (volume S).toReal)) *
          (∫⁻ x in V, PDE.lintegralRieszOn V
            (fun y => ENNReal.ofReal (PDE.vecEuclideanNorm (G y))) x ^ t) ^ (1 / t) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ ht0.le]
        rw [lintegral_const_mul' _ _ hm, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel ht0.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal (D ^ d / (d * (volume S).toReal)) *
          (ENNReal.ofReal C2 * (∫⁻ y in V, ENNReal.ofReal (euclideanNorm (G y)) ^ (2 : ℝ)) ^
            (1 / 2 : ℝ)) := mul_le_mul' le_rfl hmk
    _ = _ := by
        have hS : 0 ≤ D ^ d / (d * (volume S).toReal) := by positivity
        rw [← mul_assoc, ← ENNReal.ofReal_mul hS]
        congr 2
        ring

end QSH
