import QuantitativeStochasticHomogenization.AppB.LipschitzFracExtension
import QuantitativeStochasticHomogenization.AppB.FracCapacity
import QuantitativeStochasticHomogenization.AppB.HigherFractionalLower
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma322Sobolev

/-!
# Smooth multipliers in a fractional chart

The existing cutoff estimate (with coefficients in [0,1]) applies to the
positive and negative parts of a uniformly bounded smooth multiplier.
This handles every derivative of a chart cutoff in the Leibniz formula.
The multiplier is supported where the original and the target domain agree.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace QSH

variable {d : ℕ}

/-- The fractional seminorm is absolutely homogeneous for finite p>0. -/
theorem fractionalSeminormOn_const_mul_real {α p : ℝ} (hp : 0 < p)
    (W : Set (Vec d)) (c : ℝ) (u : Vec d → ℝ) :
    fractionalSeminormOn α (ENNReal.ofReal p) W (fun x => c*u x) =
      ENNReal.ofReal |c| * fractionalSeminormOn α (ENNReal.ofReal p) W u := by
  apply (ENNReal.rpow_left_injective hp.ne')
  change fractionalSeminormOn α (ENNReal.ofReal p) W (fun x => c*u x)^p =
    (ENNReal.ofReal |c| * fractionalSeminormOn α (ENNReal.ofReal p) W u)^p
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,
    fractionalSeminormOn_rpow_eq_mul_gagliardoIntegral α p hp,
    fractionalSeminormOn_rpow_eq_mul_gagliardoIntegral α p hp,
    gagliardoIntegral_const_mul,mul_left_comm]

private theorem fractionalSeminormOn_add_measurable_le {α p : ℝ} (hp : 1 ≤ p)
    (W : Set (Vec d)) {u v : Vec d → ℝ} (hu : Measurable u) (hv : Measurable v) :
    fractionalSeminormOn α (ENNReal.ofReal p) W (fun x => u x+v x) ≤
      fractionalSeminormOn α (ENNReal.ofReal p) W u +
      fractionalSeminormOn α (ENNReal.ofReal p) W v := by
  let F : Fin 2 → Vec d → ℝ := fun i => if i = 0 then u else v
  have hM (i : Fin 2) : Measurable (F i) := by
    by_cases hi : i = 0
    · simpa [F,hi] using hu
    · simpa [F,hi] using hv
  simpa [F,Fin.sum_univ_two] using
    fractionalSeminormOn_sum_le hp W Finset.univ F hM

/-- Multiplication by a smooth compactly supported function, followed by
transfer between domains agreeing on its support, is bounded from the
fractional norm on U to the fractional seminorm on W. The input only needs
its restricted Lp representative, and may be signed. -/
theorem exists_fractionalSmoothMultiplier_transfer_bound (hd : 0 < d)
    {α p : ℝ} (hα : 0 < α) (hα1 : α < 1) (hp : 1 < p)
    {U W V : Set (Vec d)} (hU : MeasurableSet U) (hW : MeasurableSet W)
    (hV : MeasurableSet V) (hEq : U ∩ V = W ∩ V)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ V) :
    ∃ C : ℝ≥0, ∀ u : Vec d → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict U) →
      fractionalSeminormOn α (ENNReal.ofReal p) W (U.indicator (fun x => u x*ψ x)) ≤
        C*(fractionalSeminormOn α (ENNReal.ofReal p) U u +
          eLpNorm u (ENNReal.ofReal p) (volume.restrict U)) := by
  have hp0 : 0 < p := by linarith
  let q := ENNReal.ofReal p
  obtain ⟨B,hB⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  obtain ⟨D,hD⟩ := (hψ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (HasCompactSupport.fderiv (𝕜 := ℝ) hψc)
  let M : ℝ := max 1 B
  let L : ℝ := max 1 D
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hψb (x : Vec d) : |ψ x| ≤ M := by
    have h : |ψ x| ≤ B := by simpa only [Real.norm_eq_abs] using hB x
    exact h.trans (le_max_right _ _)
  have hψlip : LipschitzWith L.toNNReal ψ := by
    refine lipschitzWith_of_nnnorm_fderiv_le (hψ.differentiable (by simp)) fun x => ?_
    rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ hL.le]
    exact (hD x).trans (le_max_right _ _)
  let etaPos := fun x => max (ψ x/M) 0
  let etaNeg := fun x => max (-ψ x/M) 0
  have hPosMeas : Measurable etaPos := (hψ.continuous.div_const M).measurable.max measurable_const
  have hNegMeas : Measurable etaNeg := (hψ.continuous.neg.div_const M).measurable.max measurable_const
  have hPos0 (x : Vec d) : 0 ≤ etaPos x := le_max_right _ _
  have hNeg0 (x : Vec d) : 0 ≤ etaNeg x := le_max_right _ _
  have hPos1 (x : Vec d) : etaPos x ≤ 1 :=
    max_le ((div_le_one hM).2 ((le_abs_self _).trans (hψb x))) zero_le_one
  have hNeg1 (x : Vec d) : etaNeg x ≤ 1 :=
    max_le ((div_le_one hM).2 ((neg_le_abs _).trans (hψb x))) zero_le_one
  have hdivLip (x y : Vec d) : |ψ x/M-ψ y/M| ≤ (L/M)*euclideanNorm (x-y) := by
    have h := hψlip.dist_le_mul x y
    rw [Real.dist_eq,Real.coe_toNNReal _ hL.le,dist_eq_norm] at h
    rw [← sub_div,abs_div,abs_of_pos hM,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (h.trans
      (mul_le_mul_of_nonneg_left (norm_le_euclideanNorm_lift _) hL.le)) hM.le
  have hPosLip (x y : Vec d) : |etaPos x-etaPos y| ≤ min 1 ((L/M)*euclideanNorm (x-y)) := by
    refine le_min (abs_sub_le_iff.2 ⟨by linarith [hPos1 x,hPos0 y],
      by linarith [hPos1 y,hPos0 x]⟩) ?_
    have h := MeasureTheory.Lp.lipschitzWith_pos_part.dist_le_mul (ψ x/M) (ψ y/M)
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul] at h
    exact h.trans (hdivLip x y)
  have hNegLip (x y : Vec d) : |etaNeg x-etaNeg y| ≤ min 1 ((L/M)*euclideanNorm (x-y)) := by
    refine le_min (abs_sub_le_iff.2 ⟨by linarith [hNeg1 x,hNeg0 y],
      by linarith [hNeg1 y,hNeg0 x]⟩) ?_
    have h := MeasureTheory.Lp.lipschitzWith_pos_part.dist_le_mul (-ψ x/M) (-ψ y/M)
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul] at h
    refine h.trans ?_
    simpa only [neg_div,neg_sub_neg,abs_sub_comm] using hdivLip x y
  have hzero (x : Vec d) (hx : x ∉ V) : ψ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (hψV h)
  let b := ENNReal.ofReal (2*d*unitBallVolume d*(L/M)^(α*p)/(p*α))
  let J : ℝ≥0∞ := (2^(p-1)*(1+b))^p⁻¹
  let C' := 2*ENNReal.ofReal M*J
  have hC' : C' ≠ ⊤ := by dsimp [C',J,b]; finiteness
  refine ⟨C'.toNNReal,fun u hu => ?_⟩
  let f := hu.aemeasurable.mk u
  have hf := hu.aemeasurable.measurable_mk
  have he : u =ᵐ[volume.restrict U] f := hu.aemeasurable.ae_eq_mk
  let R := fractionalSeminormOn α q U u + eLpNorm u q (volume.restrict U)
  have hpos (η : Vec d → ℝ) (hηm : Measurable η) (hη0 : ∀ x, 0 ≤ η x)
      (hη1 : ∀ x, η x ≤ 1) (hηL : ∀ x y, |η x-η y| ≤ min 1 ((L/M)*euclideanNorm (x-y)))
      (hηV : ∀ x ∈ W, x ∉ V → η x = 0) :
      fractionalSeminormOn α q W (fun x => η x*f x) ≤ J*R := by
    have h := fractionalSeminormOn_mul_cutoff_le hd hα hα1 hp.le (div_pos hL hM)
      hV hW hf hη0 hη1 hηL hηV
    have hsub : V ∩ W ⊆ U := by
      rw [inter_comm V W,← hEq]
      exact inter_subset_left
    have hnorm : fractionalSeminormOn α q (V ∩ W) f ≤ R := by
      refine (fractionalSeminormOn_mono hsub f).trans ?_
      rw [← fractionalSeminormOn_congr_restrict he α q]
      exact le_self_add
    have hLp : (∫⁻ x in V ∩ W, ‖f x‖ₑ ^ p) ≤ R^p := by
      rw [lintegral_enorm_rpow_eq_eLpNorm_rpow hf.aestronglyMeasurable hp0]
      refine ENNReal.rpow_le_rpow ((eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans ?_) hp0.le
      rw [← eLpNorm_congr_ae he]
      exact le_add_self
    apply (ENNReal.rpow_le_rpow_iff hp0).1
    refine h.trans ?_
    calc _ ≤ 2^(p-1)*(R^p+b*R^p) :=
        mul_le_mul_right (add_le_add (ENNReal.rpow_le_rpow hnorm hp0.le) (mul_le_mul_right hLp _)) _
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,← ENNReal.rpow_mul,
          inv_mul_cancel₀ hp0.ne',ENNReal.rpow_one]
        ring
  have hPositive := hpos etaPos hPosMeas hPos0 hPos1 hPosLip (fun x _ hx => by simp [etaPos,hzero x hx])
  have hNegative := hpos etaNeg hNegMeas hNeg0 hNeg1 hNegLip (fun x _ hx => by simp [etaNeg,hzero x hx])
  have heq : U.indicator (fun x => u x*ψ x) =ᵐ[volume.restrict W] fun x => ψ x*f x := by
    have he' := (ae_restrict_iff' hU).1 he
    filter_upwards [ae_restrict_mem hW,ae_restrict_of_ae he'] with x hx hx'
    by_cases hxV : x ∈ V
    · have hxU := (show x ∈ U ∩ V by rw [hEq]; exact ⟨hx,hxV⟩).1
      rw [indicator_of_mem hxU,hx' hxU,mul_comm]
    · simp [hzero x hxV]
  have hs : (fun x => ψ x*f x) = fun x => M*(etaPos x*f x)+(-M)*(etaNeg x*f x) := by
    funext x
    dsimp [etaPos,etaNeg]
    by_cases hx : 0 ≤ ψ x
    · rw [max_eq_left (div_nonneg hx hM.le),max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hM.le)]
      field_simp
      ring
    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx) hM.le),
        max_eq_left (div_nonneg (by linarith) hM.le)]
      field_simp
      ring
  rw [fractionalSeminormOn_congr_restrict heq α q,hs,
    ENNReal.coe_toNNReal hC']
  refine (fractionalSeminormOn_add_measurable_le hp.le W
    (measurable_const.mul (hPosMeas.mul hf)) (measurable_const.mul (hNegMeas.mul hf))).trans ?_
  change fractionalSeminormOn α q W (fun x => M*(etaPos x*f x)) +
    fractionalSeminormOn α q W (fun x => (-M)*(etaNeg x*f x)) ≤ C'*R
  rw [fractionalSeminormOn_const_mul_real hp0,fractionalSeminormOn_const_mul_real hp0,
    abs_neg,abs_of_pos hM]
  calc _ ≤ ENNReal.ofReal M*(J*R)+ENNReal.ofReal M*(J*R) :=
      add_le_add (mul_le_mul_right hPositive _) (mul_le_mul_right hNegative _)
    _ = _ := by dsimp [C']; ring

end QSH
