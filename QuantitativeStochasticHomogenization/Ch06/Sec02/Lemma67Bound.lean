import QuantitativeStochasticHomogenization.Ch06.Sec02.Statements
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximationData
import QuantitativeStochasticHomogenization.Ch03.Sec03.TestMollification
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakProduct

/-!
# The `H⁻¹` bound (6.29) of Lemma 6.7

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.2, the estimate (6.29): if `G - F` is weakly divergence free, then
`‖∇·G‖_{H̲⁻¹(U)} ≤ ‖F‖_{L̲²(U)}`.

For a smooth test function `ψ` supported in `U`, the weak divergence identity for `G - F` gives
`⨍_U G · ∇ψ = ⨍_U F · ∇ψ`, and the Cauchy-Schwarz inequality for the normalized measure on `U`
bounds the right side by `‖F‖_{L̲²(U)} ∑_i ‖∂_i ψ‖_{L̲²(U)} ≤ ‖F‖_{L̲²(U)}` when
`‖ψ‖_{H̲¹(U)} ≤ 1`. The constant is `1`; no integrability or measurability of `G` or `F` is needed
(when `F` is not square integrable the right side is `∞`).

Main results:

* `QSH.integral_dot_gradient_eq_of_hasWeakDivergence_sub`: the pairing of `G` and of `F` with the
  gradient of a test function agree;
* `QSH.negativeSobolevOneNorm_two_le_eLpMeanNormOn`: the bound (6.29), for a weak divergence
  identity in `U`;
* `QSH.negativeSobolevOneNorm_two_le_eLpMeanNormOn_of_univ`: the same for a weak divergence
  identity in `ℝ^d`, as it comes out of (6.27).
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem abs_apply_le_euclideanNorm_bound (v : Vec d) (i : Fin d) :
    |v i| ≤ euclideanNorm v := by
  unfold euclideanNorm
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have := Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)
  simpa [euclideanSq, dot, pow_two] using this

private theorem abs_dot_le_euclideanNorm_mul_sum_abs (v w : Vec d) :
    |dot v w| ≤ euclideanNorm v * ∑ k, |w k| := by
  unfold dot
  calc |∑ k, v k * w k| ≤ ∑ k, |v k * w k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, euclideanNorm v * |w k| := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_apply_le_euclideanNorm_bound v k) (abs_nonneg _)
    _ = euclideanNorm v * ∑ k, |w k| := (Finset.mul_sum _ _ _).symm

private theorem dot_gradient_eq_zero_of_notMem_tsupport {ψ : Vec d → ℝ} {x : Vec d}
    (hx : x ∉ tsupport ψ) (v : Vec d) : dot v (gradient ψ x) = 0 := by
  unfold dot gradient
  exact Finset.sum_eq_zero fun k _ => by
    rw [coordinateDerivative_eq_zero_of_notMem_tsupport hx k, mul_zero]

/-- **The pairings of `G` and `F` with a test gradient agree when `G - F` is weakly divergence
free.** If `∇·(G - F) = 0` weakly in `U` and `ψ` is a smooth test function supported in `U`, then
`∫ G · ∇ψ = ∫ F · ∇ψ`. No integrability of `G` or `F` is assumed: both integrals vanish when
`F · ∇ψ` is not integrable. -/
theorem integral_dot_gradient_eq_of_hasWeakDivergence_sub {U : Set (Vec d)} {G F : Vec d → Vec d}
    (h : HasWeakDivergence U (fun x => G x - F x) (fun _ => 0)) {ψ : Vec d → ℝ}
    (hψ : IsSpatialTest U ψ) :
    ∫ x, dot (G x) (gradient ψ x) = ∫ x, dot (F x) (gradient ψ x) := by
  have hsupp : ∀ v : Vec d → Vec d,
      Function.support (fun x => dot (v x) (gradient ψ x)) ⊆ U := by
    intro v x hx
    by_contra hxU
    exact hx (dot_gradient_eq_zero_of_notMem_tsupport (fun ht => hxU (hψ.2.2 ht)) (v x))
  have hQU : IntegrableOn (fun x => dot (G x - F x) (gradient ψ x)) U volume := by
    unfold dot
    exact integrable_finsetSum _ fun i _ =>
      integrableOn_mul_spatialTest (h.1 i) (isSpatialTest_coordinateDerivative hψ i)
  have hQint : Integrable (fun x => dot (G x - F x) (gradient ψ x)) :=
    (integrableOn_iff_integrable_of_support_subset (hsupp _)).mp hQU
  have hset : ∫ x in U, dot (G x - F x) (gradient ψ x) =
      ∫ x, dot (G x - F x) (gradient ψ x) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      by_contra fun hne => hx (hsupp (fun x => G x - F x) hne)
  have hQ0 : ∫ x, dot (G x - F x) (gradient ψ x) = 0 := by
    have h0 := h.2.2 ψ hψ
    simp only [zero_mul, integral_zero, neg_zero] at h0
    rw [← hset]
    exact h0
  have hsplit : ∀ x, dot (G x) (gradient ψ x) =
      dot (G x - F x) (gradient ψ x) + dot (F x) (gradient ψ x) := by
    intro x
    simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sub_add_cancel]
  by_cases hP : Integrable (fun x => dot (F x) (gradient ψ x))
  · simp_rw [hsplit]
    rw [integral_add hQint hP, hQ0, zero_add]
  · have hT : ¬ Integrable (fun x => dot (G x) (gradient ψ x)) := fun hT => hP (by
      have := hT.sub hQint
      refine this.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.sub_apply, hsplit x]
      ring)
    rw [integral_undef hT, integral_undef hP]

private theorem distributionPairing_zero_eq_neg_integral (U : Set (Vec d)) (G : Vec d → Vec d)
    (ψ : Vec d → ℝ) :
    distributionPairing U (fun _ => 0) G ψ =
      -∫ x, dot (G x) (gradient ψ x) ∂(PDE.normalizedVolumeOn U) := by
  have havg : ∀ f : Vec d → ℝ,
      ⨍ x in U, f x ∂volume = ∫ x, f x ∂(PDE.normalizedVolumeOn U) := by
    intro f
    simp only [average, PDE.normalizedVolumeOn, PDE.volumeOn, Measure.restrict_apply_univ]
  unfold distributionPairing
  rw [havg]
  simp [integral_neg]

private theorem integral_normalizedVolumeOn_dot_gradient (U : Set (Vec d)) (H : Vec d → Vec d)
    {ψ : Vec d → ℝ} (hψ : IsSpatialTest U ψ) :
    ∫ x, dot (H x) (gradient ψ x) ∂(PDE.normalizedVolumeOn U) =
      ((volume U)⁻¹).toReal * ∫ x, dot (H x) (gradient ψ x) := by
  have h1 : ∫ x, dot (H x) (gradient ψ x) ∂(PDE.normalizedVolumeOn U) =
      ((volume U)⁻¹).toReal * ∫ x in U, dot (H x) (gradient ψ x) := by
    simp only [PDE.normalizedVolumeOn, integral_smul_measure, smul_eq_mul]
  rw [h1, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro x hx
  exact dot_gradient_eq_zero_of_notMem_tsupport (fun ht => hx (hψ.2.2 ht)) (H x)

/-- The Cauchy-Schwarz bound `|∫ F · ∇ψ dν| ≤ ‖F‖_{L²(ν)} ∑_i ‖∂_i ψ‖_{L²(ν)}` for a smooth `ψ`
and any measure `ν`, with no measurability hypothesis on `F`. -/
private theorem enorm_integral_dot_gradient_le (ν : Measure (Vec d)) (F : Vec d → Vec d)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ‖∫ x, dot (F x) (gradient ψ x) ∂ν‖ₑ ≤
      eLpNorm (fun x => euclideanNorm (F x)) 2 ν *
        ∑ i : Fin d, eLpNorm (coordinateDerivative i ψ) 2 ν := by
  set P : Vec d → ℝ := fun x => dot (F x) (gradient ψ x) with hP
  by_cases hPm : AEStronglyMeasurable P ν
  swap
  · have hni : ¬ Integrable P ν := fun hi => hPm hi.1
    rw [integral_undef hni]
    simp
  have hcd : ∀ i : Fin d, Continuous (coordinateDerivative i ψ) := fun i =>
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  set s : Vec d → ℝ := fun x => ∑ i, |coordinateDerivative i ψ x| with hs
  have hsc : Continuous s := continuous_finsetSum _ fun i _ => (hcd i).abs
  have hs0 : ∀ x, 0 ≤ s x := fun x => Finset.sum_nonneg fun i _ => abs_nonneg _
  have hb : ∀ x, |P x| ≤ euclideanNorm (F x) * s x := fun x =>
    abs_dot_le_euclideanNorm_mul_sum_abs (F x) (gradient ψ x)
  set m : Vec d → ℝ := fun x => P x * (s x)⁻¹ with hm
  have hPms : ∀ x, P x = m x * s x := by
    intro x
    by_cases h0 : s x = 0
    · have h1 := hb x
      rw [h0, mul_zero] at h1
      have h2 : P x = 0 := abs_nonpos_iff.mp h1
      simp [hm, h2, h0]
    · simp only [hm]
      field_simp
  have hmF : ∀ x, ‖m x‖ ≤ ‖euclideanNorm (F x)‖ := by
    intro x
    have hF0 : 0 ≤ euclideanNorm (F x) := Real.sqrt_nonneg _
    rw [Real.norm_of_nonneg hF0, Real.norm_eq_abs]
    by_cases h0 : s x = 0
    · simp [hm, h0, hF0]
    · have hpos : 0 < s x := lt_of_le_of_ne (hs0 x) (Ne.symm h0)
      simp only [hm, abs_mul, abs_inv, abs_of_pos hpos]
      rw [← div_eq_mul_inv, div_le_iff₀ hpos]
      exact hb x
  have hmm : AEStronglyMeasurable m ν :=
    hPm.mul hsc.measurable.inv.aestronglyMeasurable
  have hH : ENNReal.HolderTriple 2 2 1 :=
    ⟨by rw [ENNReal.inv_two_add_inv_two, inv_one]⟩
  have h1 : eLpNorm P 1 ν ≤ eLpNorm m 2 ν * eLpNorm s 2 ν := by
    have hPeq : P = m • s := funext fun x => by simp [hPms x]
    rw [hPeq]
    exact eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hmm hsc.aestronglyMeasurable
  have h2 : eLpNorm m 2 ν ≤ eLpNorm (fun x => euclideanNorm (F x)) 2 ν :=
    eLpNorm_mono hmm hmF
  have h3 : eLpNorm s 2 ν ≤ ∑ i : Fin d, eLpNorm (coordinateDerivative i ψ) 2 ν := by
    have hsum : s = ∑ i : Fin d, fun x => ‖coordinateDerivative i ψ x‖ := by
      funext x
      simp [hs, Real.norm_eq_abs]
    rw [hsum]
    refine (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (eLpNorm_norm _ (hcd i).aestronglyMeasurable).le
  calc ‖∫ x, P x ∂ν‖ₑ ≤ ∫⁻ x, ‖P x‖ₑ ∂ν := enorm_integral_le_lintegral_enorm _
    _ = eLpNorm P 1 ν := (eLpNorm_one_eq_lintegral_enorm hPm).symm
    _ ≤ eLpNorm m 2 ν * eLpNorm s 2 ν := h1
    _ ≤ _ := mul_le_mul' h2 h3

/-- **The bound (6.29) of Lemma 6.7.** If `∇·(G - F) = 0` weakly in `U`, then the normalized
`H⁻¹(U)` norm of `∇·G` is at most the normalized `L²(U)` norm of the Euclidean length of `F`:
`‖∇·G‖_{H̲⁻¹(U)} ≤ ‖F‖_{L̲²(U)}`. The constant is `1`, and neither `G` nor `F` is assumed
integrable; if `F` is not square integrable the right side is `∞`. -/
theorem negativeSobolevOneNorm_two_le_eLpMeanNormOn {U : Set (Vec d)} {G F : Vec d → Vec d}
    (h : HasWeakDivergence U (fun x => G x - F x) (fun _ => 0)) :
    negativeSobolevOneNorm 2 U (fun _ => 0) G ≤
      PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (F x)) := by
  refine iSup_le ?_
  rintro ⟨ψ, hψ, hψn⟩
  show ENNReal.ofReal |distributionPairing U (fun _ => 0) G ψ| ≤ _
  have hq : ENNReal.ofReal ((2 : ℝ) / (2 - 1)) = 2 := by norm_num
  rw [hq] at hψn
  rw [distributionPairing_zero_eq_neg_integral, abs_neg]
  by_cases hν0 : PDE.normalizedVolumeOn U = 0
  · simp [hν0]
  have hpos : 0 < volume U := by
    rcases eq_zero_or_pos (volume U) with h0 | h0
    · exfalso
      apply hν0
      simp [PDE.normalizedVolumeOn, PDE.volumeOn, Measure.restrict_eq_zero.mpr h0]
    · exact h0
  have hfin : volume U < ⊤ := by
    by_contra hnt
    rw [not_lt, top_le_iff] at hnt
    apply hν0
    simp [PDE.normalizedVolumeOn, hnt]
  have : IsProbabilityMeasure (PDE.normalizedVolumeOn U) :=
    PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top hpos hfin
  have hT : ∫ x, dot (G x) (gradient ψ x) ∂(PDE.normalizedVolumeOn U) =
      ∫ x, dot (F x) (gradient ψ x) ∂(PDE.normalizedVolumeOn U) := by
    rw [integral_normalizedVolumeOn_dot_gradient U G hψ,
      integral_normalizedVolumeOn_dot_gradient U F hψ,
      integral_dot_gradient_eq_of_hasWeakDivergence_sub h hψ]
  rw [hT]
  have hfinite : ∀ i : Fin d, eLpNorm (coordinateDerivative i ψ) 2 (PDE.normalizedVolumeOn U) ≠ ⊤ :=
    fun i => by
      have hc : Continuous (coordinateDerivative i ψ) :=
        (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
      exact (hc.memLp_of_hasCompactSupport (hψ.2.1.fderiv_apply ℝ (unitVector i))).ne
  have hsum : ∑ i : Fin d, eLpNorm (coordinateDerivative i ψ) 2 (PDE.normalizedVolumeOn U) ≤ 1 := by
    have h1 : ∑ i : Fin d, (PDE.eLpMeanNormOn U 2 (coordinateDerivative i ψ)).toReal ≤ 1 := by
      have hnn : 0 ≤ (volume U).toReal ^ (-(1 : ℝ) / d) * (PDE.eLpMeanNormOn U 2 ψ).toReal :=
        mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) ENNReal.toReal_nonneg
      have := hψn
      simp only [sobolevOneTestNorm] at this
      linarith
    have h2 : ∑ i : Fin d, eLpNorm (coordinateDerivative i ψ) 2 (PDE.normalizedVolumeOn U) =
        ENNReal.ofReal (∑ i : Fin d, (PDE.eLpMeanNormOn U 2 (coordinateDerivative i ψ)).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => ENNReal.toReal_nonneg]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (ENNReal.ofReal_toReal (hfinite i)).symm
    rw [h2]
    exact ENNReal.ofReal_le_one.mpr h1
  calc ENNReal.ofReal |∫ x, dot (F x) (gradient ψ x) ∂(PDE.normalizedVolumeOn U)|
      = ‖∫ x, dot (F x) (gradient ψ x) ∂(PDE.normalizedVolumeOn U)‖ₑ := by
        rw [← Real.norm_eq_abs, ofReal_norm]
    _ ≤ _ := enorm_integral_dot_gradient_le _ F hψ.1
    _ ≤ eLpNorm (fun x => euclideanNorm (F x)) 2 (PDE.normalizedVolumeOn U) * 1 :=
        mul_le_mul_right hsum _
    _ = _ := mul_one _

/-- **The bound (6.29) for a weak divergence identity in `ℝ^d`.** If `∇·(G - F) = 0` weakly in
`ℝ^d`, then for every set `U`, `‖∇·G‖_{H̲⁻¹(U)} ≤ ‖F‖_{L̲²(U)}`; with `U = B₁` and
`G - F = a^ε Dw - ā Du - F^ε` this is the second assertion of Lemma 6.7 (with `C(d) = 1`). -/
theorem negativeSobolevOneNorm_two_le_eLpMeanNormOn_of_univ {U : Set (Vec d)} {G F : Vec d → Vec d}
    (h : HasWeakDivergence Set.univ (fun x => G x - F x) (fun _ => 0)) :
    negativeSobolevOneNorm 2 U (fun _ => 0) G ≤
      PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (F x)) :=
  negativeSobolevOneNorm_two_le_eLpMeanNormOn h.mono_univ

end QSH
