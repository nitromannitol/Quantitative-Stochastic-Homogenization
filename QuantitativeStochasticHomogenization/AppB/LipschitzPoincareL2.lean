import QuantitativeStochasticHomogenization.AppB.LipschitzSobolevPoincare
import QuantitativeStochasticHomogenization.AppB.ConvexLipschitz
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyBounds

/-!
# The `L²` Poincaré inequality on bounded Lipschitz domains

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Proposition B.11 (p. 469) at the exponent `p = 2d/(d+2)`, whose Sobolev conjugate is `2`.
It is the input of the existence of the maximizer of (2.1) on a bounded Lipschitz domain
(Section 2.1, p. 38, `exists_isDualMaximizer_of_isLipschitzDomain`).

* `convex_of_isPreconnected_vec_one`: in dimension one a preconnected set is convex (an interval),
  so a Lipschitz domain of `ℝ¹` is convex and the convex results apply.
* `exists_poincare_sq_of_isLipschitzDomain`: for `d ≥ 2`, the Poincaré inequality
  `∫_U (u - (u)_U)² ≤ C ∫_U |∇u|²` for `u ∈ H¹(U)`, with `C` depending on `U`, from the
  Sobolev–Poincaré inequality on bounded Lipschitz domains
  (`exists_sobolevPoincare_H1_of_isLipschitzDomain`).
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- In dimension one a preconnected set is convex. -/
theorem convex_of_isPreconnected_vec_one {U : Set (Vec 1)} (hU : IsPreconnected U) :
    Convex ℝ U := by
  let e : Vec 1 ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  have h1 : IsPreconnected (e '' U) := hU.image _ e.continuous.continuousOn
  have h2 : Convex ℝ (e '' U) := h1.convex
  have h3 : e ⁻¹' (e '' U) = U := e.toEquiv.preimage_image U
  rw [← h3]
  exact h2.linear_preimage e.toLinearEquiv.toLinearMap

/-- The normalized `L²(U)` norm of an `L²(U)` function is `(⨍_U ψ²)^{1/2}` (the proof of
`eLpMeanNormOn_two_eq_ofReal_sqrt`, `AppC/InteriorCaccioppoli.lean`, outside this closure). -/
private theorem eLpMeanNormOn_two_eq_ofReal_sqrt' {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    {ψ : Vec d → ℝ} (hψ : MemLp ψ 2 (volume.restrict U)) :
    PDE.eLpMeanNormOn U 2 ψ = ENNReal.ofReal (Real.sqrt (⨍ x in U, ψ x ^ 2 ∂volume)) := by
  set μ := PDE.normalizedVolumeOn U with hμ
  have hac : μ ≪ volume.restrict U := Measure.smul_absolutelyContinuous
  have hGμ : Integrable (fun x => ψ x ^ 2) μ :=
    PDE.integrable_normalizedVolumeOn_of_integrableOn hψ.integrable_sq (pos_iff_ne_zero.mpr hU0)
  have hmem : MemLp ψ 2 μ :=
    (memLp_two_iff_integrable_sq (hψ.aestronglyMeasurable.mono_ac hac)).2 hGμ
  have havg : ⨍ x in U, ψ x ^ 2 ∂volume = ∫ x, ψ x ^ 2 ∂μ := by
    rw [hμ, PDE.integral_normalizedVolumeOn_eq_integralAverage, PDE.integralAverage,
      setAverage_eq, smul_eq_mul, measureReal_def]
  rw [PDE.eLpMeanNormOn, ← hμ, hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero
    ENNReal.ofNat_ne_top]
  have hnorm : (fun x => ‖ψ x‖ ^ (ENNReal.toReal 2)) = fun x => ψ x ^ 2 := by
    funext x
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [havg, Real.sqrt_eq_rpow, hnorm, ENNReal.toReal_ofNat]
  simp only [one_div]

/-- **The Poincaré inequality on a bounded Lipschitz domain**, `d ≥ 2`: there is `C ≥ 0`
(depending on `U`) with `∫_U (u - (u)_U)² ≤ C ∫_U |∇u|²` for every `u ∈ H¹(U)` of weak gradient
`g`. From Proposition B.11 (`exists_sobolevPoincare_H1_of_isLipschitzDomain`) with
`p = 2d/(d+2)`. -/
theorem exists_poincare_sq_of_isLipschitzDomain (hd : 2 ≤ d) {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Vec d → ℝ) (g : Vec d → Vec d), H1 U u g →
      ∫ x in U, (u x - ⨍ y in U, u y ∂volume) ^ 2 ≤ C * ∫ x in U, euclideanSq (g x) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨p, hpdef⟩ : ∃ p : ℝ, p = 2 * d / (d + 2) := ⟨_, rfl⟩
  have hp1 : 1 ≤ p := by
    rw [hpdef, le_div_iff₀ (by linarith)]
    linarith
  have hpd : p < d := by
    rw [hpdef, div_lt_iff₀ (by linarith)]
    nlinarith
  have hp2 : p < 2 := by
    rw [hpdef, div_lt_iff₀ (by linarith)]
    linarith
  have hconj : PDE.sobolevConjugate d p = 2 := by
    rw [PDE.sobolevConjugate, hpdef]
    have h1 : (d : ℝ) + 2 ≠ 0 := by linarith
    have h2 : (d : ℝ) - 2 * d / (d + 2) = d ^ 2 / (d + 2) := by
      field_simp
      ring
    rw [h2]
    have h3 : (d : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp
  obtain ⟨C, hC, hSP⟩ := exists_sobolevPoincare_H1_of_isLipschitzDomain hd hp1 hp2 hpd hU hUb
  refine ⟨C ^ 2, sq_nonneg C, fun u g hu => ?_⟩
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  by_cases hU0 : volume U = 0
  · rw [Measure.restrict_eq_zero.mpr hU0, integral_zero_measure, integral_zero_measure, mul_zero]
  have hV : 0 < volume.real U := ENNReal.toReal_pos hU0 hUt
  have hsp := hSP u g hu
  have havgeq : PDE.integralAverage U u = ⨍ y in U, u y ∂volume := by
    simp only [PDE.integralAverage, setAverage_eq, measureReal_def, smul_eq_mul]
  set c := ⨍ y in U, u y ∂volume with hc
  have hmem : MemLp (fun x => u x - c) 2 (volume.restrict U) := hu.1.sub (memLp_const c)
  have hgs : Integrable (fun x => euclideanSq (g x)) (volume.restrict U) :=
    integrable_euclideanSq_of_memLp hu.2.1
  have hnm : AEStronglyMeasurable (fun x => euclideanNorm (g x)) (volume.restrict U) :=
    PDE.continuous_vecEuclideanNorm.comp_aestronglyMeasurable hu.2.1.aestronglyMeasurable
  have hsqn : ∀ x, euclideanNorm (g x) ^ 2 = euclideanSq (g x) := fun x =>
    Real.sq_sqrt (euclideanSq_nonneg _)
  have hgn : MemLp (fun x => euclideanNorm (g x)) 2 (volume.restrict U) :=
    (memLp_two_iff_integrable_sq hnm).2 (by simpa only [hsqn] using hgs)
  rw [hconj, show ENNReal.ofReal 2 = 2 by norm_num, havgeq,
    eLpMeanNormOn_two_eq_ofReal_sqrt' hU0 hmem, eLpMeanNormOn_two_eq_ofReal_sqrt' hU0 hgn,
    ← ENNReal.ofReal_mul hC.le] at hsp
  simp only [hsqn] at hsp
  have hA : 0 ≤ ⨍ x in U, (u x - c) ^ 2 ∂volume := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hV.le) (integral_nonneg fun x => sq_nonneg _)
  have hB : 0 ≤ ⨍ x in U, euclideanSq (g x) ∂volume := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hV.le) (integral_nonneg fun x => euclideanSq_nonneg _)
  have h1 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hsp
  have h2 : ⨍ x in U, (u x - c) ^ 2 ∂volume ≤ C ^ 2 * ⨍ x in U, euclideanSq (g x) ∂volume := by
    have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt hA, mul_pow, Real.sq_sqrt hB] at h3
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul] at h2
  have h4 := mul_le_mul_of_nonneg_left h2 hV.le
  have e1 : ∀ A : ℝ, volume.real U * ((volume.real U)⁻¹ * A) = A := fun A => by
    rw [← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul]
  have e2 : ∀ B : ℝ, volume.real U * (C ^ 2 * ((volume.real U)⁻¹ * B)) = C ^ 2 * B :=
    fun B => by rw [mul_left_comm, e1]
  rwa [e1, e2] at h4

end QSH
