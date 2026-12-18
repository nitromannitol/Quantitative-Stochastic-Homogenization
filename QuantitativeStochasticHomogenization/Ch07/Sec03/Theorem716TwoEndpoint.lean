import QuantitativeStochasticHomogenization.Ch07.Sec03.Theorem716RandomFinal
import QuantitativeStochasticHomogenization.Ch07.Sec01.Theorem71Deterministic
import QuantitativeStochasticHomogenization.Ch07.Sec01.CoarsenedMaximal

/-!
# The p = 2 endpoint of Theorem 7.16 at orders below one half

For 0 < α < 1/2, a slightly larger exponent p' still satisfies α < 1/p'
and p' < q. The printed rate is identical at p = 2 and p = p', and
Hölder on the normalized domain lowers the maximal-function norm.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section
namespace QSH

variable {d : ℕ}

/-- The small-order p = 2 endpoint, with the same boundary scale and weak
ellipticity bound as Theorem 7.16. -/
def theorem_7_16_random_two_small_order_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → ∃ δ : ℝ, 0 < δ ∧
  ∀ (s : ℝ) (γ : ℝ≥0) (U : Set (Vec d)), 0 < s → s < 2 → 0 < γ → γ ≤ 1 →
    IsCkAlphaDomain 1 γ U → Bornology.IsBounded U →
  ∃ CX CL : ℝ, 0 < CX ∧ 0 < CL ∧
    (∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : ℝ → CoefficientField d Λ → Vec d → ℝ,
        IsBoundaryLipschitzScale P U (s * d / 2) CX CL X) ∧
    ∀ (α : ℝ) (q : ℝ≥0∞), 0 < α → α < 1 / 2 → 2 < q →
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ Y : ℝ → CoefficientField d Λ → ℝ,
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        OsBound P (Y ε) (twoScaleIntegrabilityExponent d s δ)
          (C * lpDirichletTwoScaleRate d 2 α ε)) ∧
      ∀ X : ℝ → CoefficientField d Λ → Vec d → ℝ,
        IsBoundaryLipschitzScale P U (s * d / 2) CX CL X →
      ∀ᵐ a ∂P, ∃ D : CorrectorData a (homogenizedMatrix P), ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      LipschitzEstimateAbove (fun x => a.field (ε⁻¹ • x)) (fun x => ε * X ε a (ε⁻¹ • x)) CL →
      BoundaryLipschitzEstimateAbove (fun x => a.field (ε⁻¹ • x)) U
        (fun x => ε * X ε a (ε⁻¹ • x)) CL →
      ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
      IsW1p Set.univ q u Du → (α = 1 → ∀ k : Fin d, IsW1p Set.univ q (fun x => Du x k) (D2u k)) →
      ∀ (uε : Vec d → ℝ) (gε : Vec d → Vec d),
      H01 U (fun x => uε x - u x) (fun x => gε x - Du x) →
      HasWeakDivergence U
        (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - (homogenizedMatrix P).mulVec (Du x))
        (fun _ => 0) →
      ∀ Dw : Vec d → Vec d, HasWeakGradient U (twoScaleExpansion ε u Du D.φ) Dw →
        normalizedLqNorm U 1
            (coarsenedMaximalFunction (fun x => ε * X ε a (ε⁻¹ • x))
              (indicatorSqNorm U fun x => gε x - Dw x)) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (Y ε a) * sobolevOnePlusNorm α q u Du D2u

private theorem exists_intermediate_p {α : ℝ} (hα : 0 < α) (hα2 : α < 1/2)
    {q : ℝ≥0∞} (hq : 2 < q) :
    ∃ p : ℝ, 2 < p ∧ ENNReal.ofReal p < q ∧ α < 1/p := by
  obtain ⟨r, hr0, hr2, hrq⟩ := ENNReal.lt_iff_exists_real_btwn.mp hq
  have hr : 2 < r := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).1
    (by simpa using hr2)
  have hinv : 2 < 1/α := (lt_div_iff₀ hα).2 (by linarith)
  let p := (2 + min r (1/α))/2
  have hp : 2 < p := by dsimp [p]; linarith [lt_min hr hinv]
  have hpm : p < min r (1/α) := by dsimp [p]; linarith [lt_min hr hinv]
  have hpr := hpm.trans_le (min_le_left _ _)
  have hpa := hpm.trans_le (min_le_right _ _)
  have hαp : α < 1/p := (lt_div_iff₀ (by linarith : 0 < p)).2
    (by simpa [mul_comm] using (lt_div_iff₀ hα).1 hpa)
  exact ⟨p, hp, ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith : 0 ≤ p)).2 hpr).trans hrq, hαp⟩

private theorem lpDirichletTwoScaleRate_eq_of_small_order {α p : ℝ} (hα2 : α ≤ 1/2)
    (hαp : α ≤ 1/p) (ε : ℝ) :
    lpDirichletTwoScaleRate d p α ε = lpDirichletTwoScaleRate d 2 α ε := by
  by_cases hd : d = 2
  · simp only [lpDirichletTwoScaleRate, ite_eq_left hd, ite_eq_left hαp, ite_eq_left hα2]
  · simp only [lpDirichletTwoScaleRate, ite_eq_right hd, min_eq_left hαp, min_eq_left hα2]

/-- Hölder with the constant one on the normalized domain. -/
private theorem normalizedLqNorm_one_le_of_exponent {U : Set (Vec d)} (hUt : volume U ≠ ⊤)
    {s : ℝ} (hs : 1 < s) {h : Vec d → ℝ≥0∞}
    (hm : AEMeasurable h (volume.restrict U)) :
    normalizedLqNorm U 1 h ≤ normalizedLqNorm U s h := by
  by_cases h0 : volume U = 0
  · have hμ : volume.restrict U = 0 := Measure.restrict_eq_zero.mpr h0
    simp only [normalizedLqNorm, hμ, lintegral_zero_measure, mul_zero,
      ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / s),
      ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1 : ℝ) / 1), le_refl]
  let t := s / (s-1)
  have hst := Real.HolderConjugate.conjExponent hs
  have hsum : 1 / (1 : ℝ) = 1/s + 1/t := by
    simpa only [one_div, inv_one, t, Real.conjExponent] using hst.inv_add_inv_eq_one.symm
  have hone : normalizedLqNorm U t (fun _ => 1) = 1 := by
    unfold normalizedLqNorm
    simp only [ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ, one_mul,
      ENNReal.inv_mul_cancel h0 hUt]
  have hh := normalizedLqNorm_mul_le (h := h) (k := fun _ => 1) h0 hUt
    one_pos hs hsum hm aemeasurable_const
  simpa only [mul_one, hone] using hh

private theorem continuous_two_lipschitz {ρ : Vec d → ℝ}
    (h : ∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x-y)) : Continuous ρ := by
  rw [continuous_iff_continuousAt]
  intro x
  have hc : Continuous fun y : Vec d => 2 * euclideanNorm (y-x) :=
    continuous_const.mul (mollifier_continuous_euclideanNorm.comp (continuous_id.sub continuous_const))
  have h1 : Tendsto (fun y : Vec d => 2 * euclideanNorm (y-x)) (𝓝 x) (𝓝 0) := by
    simpa [euclideanNorm, euclideanSq, dot] using hc.tendsto x
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun y => by rw [Real.dist_eq]; exact h y x) h1)

/-- For α below one half, the printed p = 2 estimate follows from the
already verified p > 2 theorem with the same random boundary scale. -/
theorem theorem_7_16_random_two_small_order :
    theorem_7_16_random_two_small_order_statement := by
  intro d Λ hd hΛ
  obtain ⟨δ, hδ, h⟩ := theorem_7_16_random_of_one_le d Λ hd hΛ
  refine ⟨δ, hδ, fun s γ U hs hs2 hγ hγ1 hU hUb => ?_⟩
  obtain ⟨CX, CL, hCX, hCL, hscale, H⟩ := h s γ U hs hs2 hγ hγ1 hU hUb
  refine ⟨CX, CL, hCX, hCL, hscale, fun α q hα hα2 hq => ?_⟩
  obtain ⟨p, hp, hpq, hαp⟩ := exists_intermediate_p hα hα2 hq
  obtain ⟨C, hC, HC⟩ := H α p q hα (by linarith) hp hpq
  refine ⟨C, hC, fun P hP => ?_⟩
  obtain ⟨Y, hY, hAE⟩ := HC P hP
  refine ⟨Y, fun ε hε hε2 => ?_, fun X hX => ?_⟩
  · rw [← lpDirichletTwoScaleRate_eq_of_small_order (d := d) hα2.le hαp.le]
    exact hY ε hε hε2
  · filter_upwards [hAE X hX] with a ha
    obtain ⟨D, hD⟩ := ha
    refine ⟨D, fun ε hε hε2 hLip hBLip u Du D2u hu hu2 uε gε hbc hdiv Dw hDw => ?_⟩
    let ρ : Vec d → ℝ := fun x => ε * X ε a (ε⁻¹ • x)
    have hcont : Continuous ρ :=
      continuous_const.mul ((continuous_two_lipschitz ((hX.1 ε hε hε2).2.2.2 a)).comp
        (continuous_const_smul (ε⁻¹ : ℝ)))
    have hm := (measurable_coarsenedMaximalFunction hcont
      (indicatorSqNorm U (fun x => gε x - Dw x))).aemeasurable (μ := volume.restrict U)
    have hnorm := normalizedLqNorm_one_le_of_exponent hUb.measure_lt_top.ne (by linarith : 1 < p/2) hm
    exact (ENNReal.rpow_le_rpow hnorm (by norm_num)).trans
      (hD ε hε hε2 hLip hBLip u Du D2u hu hu2 uε gε hbc hdiv Dw hDw)

end QSH
