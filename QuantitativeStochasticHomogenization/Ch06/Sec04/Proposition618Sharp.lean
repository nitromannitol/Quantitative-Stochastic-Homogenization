import QuantitativeStochasticHomogenization.Ch06.Sec04.MollifiedDatum
import QuantitativeStochasticHomogenization.Ch06.Sec04.Proposition618

/-!
# Proposition 6.18, sharp planar integrability

Before the two-scale expansion at ε, smooth the macroscopic datum at the
boundary-layer width R(ε). In (6.56), this allows the first-order bulk estimate
at cost R^(α−1), while the approximation of the datum gives an additional
residual of order R^α. Lemma 6.13 and Steps 1–3 of Proposition 6.18 retain the
original order α. This repairs the logarithmic loss in (6.63).
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The gradient approximation in (6.31), with the same datum and mollification scale R. -/
private theorem exists_gradient_mollifierConv_sub_le {α : ℝ} {p : ℝ≥0∞} (hd : 0 < d)
    (hp : 2 < p) (hα : 0 < α) (hα1 : α < 1) {U : Set (Vec d)}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R →
      ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
      IsW1p univ p u Du →
      eLpNorm (fun x => euclideanNorm (Du x - gradient (mollifierConv R u) x)) 2 (volume.restrict U) ≤
        ENNReal.ofReal (C * R ^ α) * sobolevOnePlusNorm α p u Du D2u := by
  obtain ⟨C, hC, H⟩ := lemma_6_8 d p α α hd (by exact one_le_two.trans hp.le) hα le_rfl hα1.le
  let V := (volume U).toReal ^ (1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal)
  have hV : 0 ≤ V := Real.rpow_nonneg ENNReal.toReal_nonneg _
  refine ⟨C * (1 + V), by positivity, ?_⟩
  intro R hR u Du D2u hu
  have hg : ∀ k : Fin d, MemLp (fun x => Du x k) p volume := fun k => by
    simpa only [Measure.restrict_univ] using hu.2.1.eval k
  have hD : ∀ k : Fin d, (fun x => gradient (mollifierConv R u) x k) =
      mollifierConv R (fun x => Du x k) := fun k =>
    coordinateDerivative_mollifierConv_of_hasWeakGradient hR hu.2.2 k
  have hgrad : AEStronglyMeasurable (gradient (mollifierConv R u)) (volume.restrict U) := by
    have huLp : MemLp u p volume := by simpa only [Measure.restrict_univ] using hu.1
    have hcd := contDiff_mollifierConv hR (huLp.locallyIntegrable (one_le_two.trans hp.le))
    exact (continuous_pi fun k => continuous_coordinateDerivative (hcd.of_le (by simp)) k).aestronglyMeasurable
  have hDu : AEStronglyMeasurable Du (volume.restrict U) := by
    have h := hu.2.1.aestronglyMeasurable
    rw [Measure.restrict_univ] at h
    exact h.restrict
  have hdiff := hDu.sub hgrad
  have hs : ∀ k : Fin d, eLpNorm (fun x => (Du x - gradient (mollifierConv R u) x) k) 2
      (volume.restrict U) ≤ ENNReal.ofReal (C * (1 + V) * R ^ α) *
        sobolevSeminorm α p univ (fun x => Du x k) (D2u k) := by
    intro k
    simp only [Pi.sub_apply]
    rw [show (fun x => Du x k - gradient (mollifierConv R u) x k) =
      (fun x => Du x k - mollifierConv R (fun y => Du y k) x) by rw [← hD k]]
    have h := (H 2 one_le_two hp.le U hU hUb R hR (fun x => Du x k) (D2u k) ((hg k).restrict _)
      (fun ha => absurd ha hα1.ne)).1
    refine h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (sobolevSeminorm_mono (subset_univ _) _ _))
    dsimp [V]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC.le) (by positivity)
  have hmeas : AEStronglyMeasurable (fun x => euclideanNorm (Du x - gradient (mollifierConv R u) x))
      (volume.restrict U) := euclideanNorm_continuous.comp_aestronglyMeasurable hdiff
  calc _ ≤ eLpNorm (fun x => ∑ k : Fin d, |(Du x - gradient (mollifierConv R u) x) k|) 2
          (volume.restrict U) := by
        exact eLpNorm_mono_real hmeas (fun x => by
          change ‖euclideanNorm (Du x - gradient (mollifierConv R u) x)‖ ≤ _
          rw [Real.norm_of_nonneg (show 0 ≤ euclideanNorm (Du x - gradient (mollifierConv R u) x) from
            Real.sqrt_nonneg _)]
          exact euclideanNorm_le_sum_abs_apply _)
    _ ≤ ∑ k : Fin d, eLpNorm (fun x => |(Du x - gradient (mollifierConv R u) x) k|) 2
          (volume.restrict U) := eLpNorm_finset_sum_le_sum_eLpNorm _ _ one_le_two
    _ = ∑ k : Fin d, eLpNorm (fun x => (Du x - gradient (mollifierConv R u) x) k) 2
          (volume.restrict U) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hm : AEStronglyMeasurable (fun x => (Du x - gradient (mollifierConv R u) x) k)
            (volume.restrict U) := (continuous_apply k).comp_aestronglyMeasurable hdiff
        simpa only [Real.norm_eq_abs] using
          eLpNorm_norm (p := 2) (fun x => (Du x - gradient (mollifierConv R u) x) k) hm
    _ ≤ ∑ k : Fin d, ENNReal.ofReal (C * (1 + V) * R ^ α) *
          sobolevSeminorm α p univ (fun x => Du x k) (D2u k) := Finset.sum_le_sum fun k _ => hs k
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul' le_rfl (by unfold sobolevOnePlusNorm; exact le_add_self)

private theorem eLpNorm_euclideanNorm_add_le_two {μ : Measure (Vec d)} {f g : Vec d → Vec d}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    eLpNorm (fun x => euclideanNorm (f x + g x)) 2 μ ≤
      eLpNorm (fun x => euclideanNorm (f x)) 2 μ + eLpNorm (fun x => euclideanNorm (g x)) 2 μ := by
  have h := memLp_euclideanNorm_of_memLp_two (hf.add hg)
  refine (eLpNorm_mono_real h.aestronglyMeasurable (fun x => ?_)).trans (eLpNorm_add_le one_le_two)
  change ‖euclideanNorm (f x + g x)‖ ≤ _
  rw [Real.norm_of_nonneg (show 0 ≤ euclideanNorm (f x + g x) from Real.sqrt_nonneg _)]
  exact euclideanNorm_add_le _ _

/-- The deterministic majorant of the repaired (6.63), using the smoothed datum. -/
def dirichletLayerYSharp (U : Set (Vec d)) (r ε : ℝ) (p : ℝ≥0∞) (α γ : ℝ)
    (φ : Vec d → Vec d → ℝ) (Dφ : Vec d → Vec d → Vec d) (S : Vec d → Vec d → Mat d) : ℝ≥0∞ :=
  1 + ENNReal.ofReal (ε / boundaryLayerWidth d ε) * (1 + twoScaleXOn U ε p φ S) +
    ENNReal.ofReal (boundaryLayerWidth d ε ^ (-α)) * boundaryLayerZ U ε p α γ φ Dφ +
    layerCorrectorGradX U (2 * r) ε ((p + 2) / 2) Dφ +
    ENNReal.ofReal (ε ^ min α (1 / 2 - 1 / p.toReal)) * layerCorrectorX U (2 * r) ε p φ

/-- The estimate of Proposition 6.18 with the bulk term `ε/R` in place of `ε^α/R^α`. -/
theorem proposition_6_18_sharp_deterministic (Λ α γ : ℝ) (p : ℝ≥0∞) (hd : 2 ≤ d)
    (hΛ : 1 ≤ Λ) (hα : 0 < α) (hα1 : α ≤ 1 / 2) (hp : 2 < p)
    (hγ0 : 0 ≤ γ) (hγp : γ ≤ 1 / p.toReal) (hγα : γ < α)
    (U : Set (Vec d)) (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d), aBar.transpose = aBar →
      (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
        dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
      ∀ (D : CorrectorData a aBar) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∀ r : ℝ, boundaryLayerWidth d ε ≤ r → r ≤ 1 →
      ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
      IsW1p univ p u Du → ∀ (uε : Vec d → ℝ) (gε : Vec d → Vec d),
      H01 U (fun x => uε x - u x) (fun x => gε x - Du x) →
      HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - aBar.mulVec (Du x)) (fun _ => 0) →
      eLpNorm (fun x => euclideanNorm (gε x)) 2 (volume.restrict (U \ innerParallelSet U r)) ≤
        ENNReal.ofReal (C * r ^ α) * dirichletLayerYSharp U r ε p α γ D.φ D.Dφ D.S *
          sobolevOnePlusNorm α p u Du D2u := by
  have hαlt : α < 1 := by linarith
  have hUo : IsOpen U := hU.1
  obtain ⟨Cs, hCs, hsm⟩ := exists_sobolevOnePlusNorm_mollifierConv_bounds (d := d) (by omega)
    (one_le_two.trans hp.le) hα hαlt
  obtain ⟨CΔ, hCΔ, hdiff⟩ := exists_gradient_mollifierConv_sub_le (by omega : 0 < d) hp hα hαlt hUo hUb
  obtain ⟨Cf, hCf, hflux⟩ := eLpNorm_twoScaleFlux_le_twoScaleXOn Λ 1 p hd one_pos le_rfl hp U hUo hUb
  obtain ⟨Cv, hCv, hboundary⟩ := estimate_6_52 d Λ α γ p hd hα hαlt.le hp hγ0 hγp hγα U hU hUb
  obtain ⟨Cw, hCw, hlayer⟩ := exists_eLpNorm_twoScaleExpansionGradient_layer_le hd hα hαlt.le hp hU hUb
  let C := Cs * (Cf + Cv + Cw) + (2 * Λ + 1) * CΔ
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro a aBar hsym hell D ε hε hε2 r hRr hr1 u Du D2u hu uε gε hH hdiv
  let R := boundaryLayerWidth d ε
  have hR : 0 < R := boundaryLayerWidth_pos hε hε2
  have hR1 : R ≤ 1 := boundaryLayerWidth_le_one hε hε2
  have hr : 0 < r := hR.trans_le hRr
  set N := sobolevOnePlusNorm α p u Du D2u
  have hY : 1 ≤ dirichletLayerYSharp U r ε p α γ D.φ D.Dφ D.S := by
    unfold dirichletLayerYSharp
    exact le_trans le_self_add (le_trans le_self_add (le_trans le_self_add le_self_add))
  by_cases hN : N = ⊤
  · rw [hN, ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
      (zero_lt_one.trans_le hY).ne')]
    exact le_top
  let v := mollifierConv R u
  let Dv := gradient v
  let D2v := fun k => gradient (fun x => Dv x k)
  obtain ⟨hv, hv1, hvs, hv2⟩ := hsm R hR hR1 u Du D2u hu hN
  have hv' := hv.isH1Loc hp.le
  have hu' := hu.isH1Loc hp.le
  obtain ⟨R₀, hR₀, hsub⟩ := exists_subset_ball_zero hUb
  have hDu2 := (hu'.1 R₀ hR₀).2.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hDv2 : MemLp Dv 2 (volume.restrict U) := (hv'.1 R₀ hR₀).2.mono_measure
    (Measure.restrict_mono hsub le_rfl)
  let Δ := fun x => Du x - Dv x
  have hΔ2 : MemLp Δ 2 (volume.restrict U) := hDu2.sub hDv2
  have hΔ : eLpNorm (fun x => euclideanNorm (Δ x)) 2 (volume.restrict U) ≤
      ENNReal.ofReal (CΔ * R ^ α) * N := hdiff R hR u Du D2u hu
  let W := twoScaleExpansionGradient ε Dv D.φ D.Dφ
  have hDw := (hasWeakGradient_twoScaleExpansion D hε hv').mono (subset_univ U)
  obtain ⟨hw0, hw1⟩ := memLp_twoScaleExpansion_sub_of_isBounded D hε hv' hUo hUb hDw
  have hwDiff : MemLp (fun x => W x - Dv x) 2 (volume.restrict U) := memLp_pi_iff.2 hw1
  have hG : H1 U (fun x => twoScaleExpansion ε v Dv D.φ x - v x) (fun x => W x - Dv x) :=
    ⟨hw0, hwDiff, hasWeakGradient_sub hDw (hv.2.2.mono (subset_univ U))⟩
  obtain ⟨vε, gv, hHv, hH1v, hdivv⟩ := exists_boundaryLayerSolution hΛ a hε hUo hUb hG
  have hW2 : MemLp W 2 (volume.restrict U) := by
    have h := hwDiff.add hDv2
    have e : (fun x => W x - Dv x) + Dv = W := funext fun x => sub_add_cancel _ _
    rwa [e] at h
  have hg2 : MemLp gε 2 (volume.restrict U) := by
    have h := hH.2.1.add hDu2
    have e : (fun x => gε x - Du x) + Du = gε := funext fun x => sub_add_cancel _ _
    rwa [e] at h
  let Z := fun x => gε x + gv x - W x - Δ x
  have hZ2 : MemLp Z 2 (volume.restrict U) := ((hg2.add hH1v.2.1).sub hW2).sub hΔ2
  have hF := hflux a aBar hsym hell D ε hε hε2 v Dv D2v hv (fun _ => hv1)
  have hZ := estimate_6_56_of_smoothDatum hΛ hsym hell D hε hUo hv' hΔ2 uε gε hH hdiv vε gv hHv hdivv
  have hgv := hboundary a aBar D ε hε hε2 v Dv D2v hv (fun _ => hv1) W hDw vε gv hHv hdivv
  have hW := hlayer D ε hε hε2 r hRr hr1 v Dv D2v hv (fun _ => hv1)
  rw [min_eq_left hα1] at hW
  let L := U \ innerParallelSet U r
  have hμ : volume.restrict L ≤ volume.restrict U := Measure.restrict_mono Set.sdiff_subset le_rfl
  have hneg : MemLp (fun x => -gv x) 2 (volume.restrict U) := hH1v.2.1.neg
  have hsum : (fun x => gε x) = fun x => ((W x + -gv x) + Z x) + Δ x := by
    funext x
    dsimp [Z]
    abel
  have htri : eLpNorm (fun x => euclideanNorm (gε x)) 2 (volume.restrict L) ≤
      eLpNorm (fun x => euclideanNorm (W x)) 2 (volume.restrict L) +
        eLpNorm (fun x => euclideanNorm (gv x)) 2 (volume.restrict U) +
        eLpNorm (fun x => euclideanNorm (Z x)) 2 (volume.restrict U) +
        eLpNorm (fun x => euclideanNorm (Δ x)) 2 (volume.restrict U) := by
    have hWl := hW2.mono_measure hμ
    have hvl := hneg.mono_measure hμ
    have hZl := hZ2.mono_measure hμ
    have hΔl := hΔ2.mono_measure hμ
    have he : (fun x => euclideanNorm (gε x)) =
        fun x => euclideanNorm (((W x + -gv x) + Z x) + Δ x) :=
      funext fun x => congrArg euclideanNorm (congrFun hsum x)
    rw [he]
    refine (eLpNorm_euclideanNorm_add_le_two ((hWl.add hvl).add hZl) hΔl).trans ?_
    refine add_le_add ((eLpNorm_euclideanNorm_add_le_two (hWl.add hvl) hZl).trans ?_)
      (eLpNorm_mono_measure _ hμ)
    refine add_le_add ((eLpNorm_euclideanNorm_add_le_two hWl hvl).trans ?_)
      (eLpNorm_mono_measure _ hμ)
    simp only [BaseExponent.euclideanNorm_neg]
    exact add_le_add le_rfl (eLpNorm_mono_measure _ hμ)
  -- First-order bulk term, original-order boundary terms, and datum approximation.
  have hRrα : R ^ α ≤ r ^ α := Real.rpow_le_rpow hR.le hRr hα.le
  have hbulk : ε * R ^ (α - 1) ≤ r ^ α * (ε / R) := by
    rw [Real.rpow_sub hR, Real.rpow_one]
    calc ε * (R ^ α / R) = R ^ α * (ε / R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hRrα (by positivity)
  have hboundaryRate : (1 : ℝ) ≤ r ^ α * R ^ (-α) := by
    calc 1 = R ^ α * R ^ (-α) := by rw [← Real.rpow_add hR]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hRrα (by positivity)
  set A := ENNReal.ofReal (ε / R) * (1 + twoScaleXOn U ε p D.φ D.S)
  set B := ENNReal.ofReal (R ^ (-α)) * boundaryLayerZ U ε p α γ D.φ D.Dφ
  set G := layerCorrectorGradX U (2 * r) ε ((p + 2) / 2) D.Dφ
  set J := ENNReal.ofReal (ε ^ min α (1 / 2 - 1 / p.toReal)) * layerCorrectorX U (2 * r) ε p D.φ
  have hWb : eLpNorm (fun x => euclideanNorm (W x)) 2 (volume.restrict L) ≤
      ENNReal.ofReal (Cs * Cw * r ^ α) * (1 + G + J) * N := by
    refine (hW.trans (mul_le_mul' le_rfl hvs)).trans_eq ?_
    rw [ENNReal.ofReal_mul (mul_nonneg hCs.le hCw.le), ENNReal.ofReal_mul hCw.le,
      ENNReal.ofReal_mul hCs.le]
    ring
  have hvb : eLpNorm (fun x => euclideanNorm (gv x)) 2 (volume.restrict U) ≤
      ENNReal.ofReal (Cs * Cv * r ^ α) * B * N := by
    refine hgv.trans ((mul_le_mul' le_rfl hvs).trans ?_)
    rw [ENNReal.ofReal_mul (mul_nonneg hCs.le hCv.le), ENNReal.ofReal_mul hCs.le]
    calc _ = ENNReal.ofReal Cs * ENNReal.ofReal Cv * boundaryLayerZ U ε p α γ D.φ D.Dφ * N := by ring
      _ ≤ _ := by
        dsimp [B]
        have h : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (r ^ α) * ENNReal.ofReal (R ^ (-α)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.one_le_ofReal.mpr hboundaryRate
        calc _ = ENNReal.ofReal Cs * ENNReal.ofReal Cv * 1 * boundaryLayerZ U ε p α γ D.φ D.Dφ * N := by ring
          _ ≤ ENNReal.ofReal Cs * ENNReal.ofReal Cv * (ENNReal.ofReal (r ^ α) *
              ENNReal.ofReal (R ^ (-α))) * boundaryLayerZ U ε p α γ D.φ D.Dφ * N := by gcongr
          _ = _ := by ring
  have hFb : eLpNorm (fun x => euclideanNorm (twoScaleFlux a aBar ε v Dv D.φ D.S x)) 2
      (volume.restrict U) ≤ ENNReal.ofReal (Cs * Cf * r ^ α) * A * N := by
    refine hF.trans ((mul_le_mul' le_rfl hv2).trans ?_)
    rw [Real.rpow_one, ENNReal.ofReal_mul hCf.le, ENNReal.ofReal_mul hCs.le,
      ENNReal.ofReal_mul (mul_nonneg hCs.le hCf.le), ENNReal.ofReal_mul hCs.le]
    dsimp [A]
    calc _ = ENNReal.ofReal Cs * ENNReal.ofReal Cf * (ENNReal.ofReal ε * ENNReal.ofReal (R ^ (α - 1))) *
          (1 + twoScaleXOn U ε p D.φ D.S) * N := by ring
      _ ≤ ENNReal.ofReal Cs * ENNReal.ofReal Cf * (ENNReal.ofReal (r ^ α) * ENNReal.ofReal (ε / R)) *
          (1 + twoScaleXOn U ε p D.φ D.S) * N := by
        have h : ENNReal.ofReal ε * ENNReal.ofReal (R ^ (α - 1)) ≤
            ENNReal.ofReal (r ^ α) * ENNReal.ofReal (ε / R) := by
          rw [← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal hbulk
        exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl h) le_rfl) le_rfl
      _ = _ := by ring
  have hΔb : eLpNorm (fun x => euclideanNorm (Δ x)) 2 (volume.restrict U) ≤
      ENNReal.ofReal (CΔ * r ^ α) * N := hΔ.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hRrα hCΔ.le)) le_rfl)
  have hZb := hZ.trans (add_le_add hFb (mul_le_mul' le_rfl hΔb))
  have hcoeff : ∀ c : ℝ, c ≤ C → ENNReal.ofReal (c * r ^ α) ≤ ENNReal.ofReal (C * r ^ α) :=
    fun c hc => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc (by positivity))
  have hCf0 := mul_nonneg hCs.le hCf.le
  have hCv0 := mul_nonneg hCs.le hCv.le
  have hCw0 := mul_nonneg hCs.le hCw.le
  have hCΔ0 := mul_nonneg (show 0 ≤ 2 * Λ + 1 by positivity) hCΔ.le
  have hC1 : Cs * Cw ≤ C := by
    dsimp [C]
    nlinarith only [hCf0, hCv0, hCΔ0]
  have hC2 : Cs * Cv ≤ C := by
    dsimp [C]
    nlinarith only [hCf0, hCw0, hCΔ0]
  have hC3 : Cs * Cf ≤ C := by
    dsimp [C]
    nlinarith only [hCv0, hCw0, hCΔ0]
  refine htri.trans ((add_le_add (add_le_add (add_le_add hWb hvb) hZb) hΔb).trans ?_)
  -- Combine the constant terms before bounding all coefficients by C.
  have hsum1 : Cs * Cw + (2 * Λ + 1) * CΔ ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg hCs.le hCf.le, mul_nonneg hCs.le hCv.le]
  have hconst : ENNReal.ofReal (Cs * Cw * r ^ α) +
        ENNReal.ofReal (2 * Λ) * ENNReal.ofReal (CΔ * r ^ α) + ENNReal.ofReal (CΔ * r ^ α) ≤
      ENNReal.ofReal (C * r ^ α) := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Λ), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc _ = (Cs * Cw + (2 * Λ + 1) * CΔ) * r ^ α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum1 (by positivity)
  calc _ = (ENNReal.ofReal (Cs * Cw * r ^ α) + ENNReal.ofReal (2 * Λ) *
          ENNReal.ofReal (CΔ * r ^ α) + ENNReal.ofReal (CΔ * r ^ α)) * N +
        ENNReal.ofReal (Cs * Cw * r ^ α) * (G + J) * N +
        ENNReal.ofReal (Cs * Cv * r ^ α) * B * N +
        ENNReal.ofReal (Cs * Cf * r ^ α) * A * N := by ring
    _ ≤ ENNReal.ofReal (C * r ^ α) * N + ENNReal.ofReal (C * r ^ α) * (G + J) * N +
          ENNReal.ofReal (C * r ^ α) * B * N + ENNReal.ofReal (C * r ^ α) * A * N := by
        gcongr
    _ = _ := by unfold dirichletLayerYSharp; dsimp [A, B, G, J, R]; ring

end QSH
