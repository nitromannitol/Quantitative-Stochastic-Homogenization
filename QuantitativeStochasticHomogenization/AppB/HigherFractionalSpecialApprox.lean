import QuantitativeStochasticHomogenization.AppB.HigherFractionalNorm
import QuantitativeStochasticHomogenization.AppB.SteinLipschitzFractionalApprox
import QuantitativeStochasticHomogenization.AppB.SteinLipschitzClosure

/-!
# Integrated approximation on a special Lipschitz domain

For a compactly supported order-m Sobolev datum, the shifted convolution
commutes with every weak derivative through order m. The normalized kernel
controls the difference and its cancelling derivative controls the extra
order. Summing scalar p-energies gives the precise one-scale hypothesis
of the common-order extension estimate.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace QSH.SteinLipschitz

variable {d : ℕ}

/-- A ball-restricted local difference is bounded by the measurable indicator
of the corresponding closed radius in the same domain. -/
private theorem localDifference_ball_le (U : Set (Vec d)) (x : Vec d)
    (R p : ℝ) (g : Vec d → ℝ) :
    (∫⁻ y in U ∩ ball x R, ENNReal.ofReal (|g y-g x|^p)) ≤
      ∫⁻ y in U, if euclideanNorm (x-y) ≤ R then
        ENNReal.ofReal (|g x-g y|^p) else 0 := by
  have hball : MeasurableSet (ball x R) := (isOpen_ball x R).measurableSet
  rw [inter_comm, ← Measure.restrict_restrict hball, ← lintegral_indicator hball]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ ball x R
  · have hy' : euclideanNorm (x-y) ≤ R := by
      rw [euclideanNorm_sub_comm]
      exact (show euclideanNorm (y-x) < R from hy).le
    simp [hy,hy',abs_sub_comm]
  · simp [hy]

/-- On the same special Lipschitz domain as the integer extension, construct
the shift-and-mollify approximant with its entire W^{m,p} error and its entire
W^{m+1,p} scaled norm. The witness at every t is a genuinely smooth function. -/
theorem exists_specialMollifier_oneScale (H : Depth d) {p : ℝ} (hp : 1 < p)
    (m : ℕ) : ∃ L : ℝ, 0 < L ∧ ∃ C : ℝ≥0, ∀ (u : Vec d → ℝ)
      (g : List (Fin d) → Vec d → ℝ),
      IsWkp H.interior (ENNReal.ofReal p) m u g → (∀ l, Measurable (g l)) →
      HasCompactSupport u → ∀ t : ℝ, 0 < t → t < 1 →
      ∃ (v : Vec d → ℝ) (h : List (Fin d) → Vec d → ℝ),
        IsWkp H.interior (ENNReal.ofReal p) (m+1) v h ∧
        HasCompactSupport v ∧
        (wkpNorm H.interior (ENNReal.ofReal p) m (fun l => g l-h l))^p +
          ENNReal.ofReal (t^p)*(wkpNorm H.interior (ENNReal.ofReal p) (m+1) h)^p ≤
          (C : ℝ≥0∞)*(ENNReal.ofReal (t^p)*(wkpNorm H.interior (ENNReal.ofReal p) m g)^p +
          ENNReal.ofReal (t^(-(d : ℝ))) * ∫⁻ z : Vec d × Vec d,
            if euclideanNorm (z.1-z.2) ≤ L*t then derivativePairDensity H.interior p m g z else 0
              ∂(volume.prod volume)) := by
  have hp0 : 0 < p := by linarith
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.2 hp.le
  obtain ⟨L,C₀,C₁,hL,hC₀,hC₁,hsample⟩ := shiftedMollifier_pointwise_rpow_bounds H hp
  let D : ℝ≥0 := (max C₀ C₁).toNNReal
  have hD₀ : ENNReal.ofReal C₀ ≤ (D : ℝ≥0∞) := by
    rw [show (D : ℝ≥0∞) = ENNReal.ofReal (max C₀ C₁) from ENNReal.ofNNReal_toNNReal _]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hD₁ : ENNReal.ofReal C₁ ≤ (D : ℝ≥0∞) := by
    rw [show (D : ℝ≥0∞) = ENNReal.ofReal (max C₀ C₁) from ENNReal.ofNNReal_toNNReal _]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  obtain ⟨C,haggregate⟩ := exists_wkpNorm_oneScale_energy_bound d m hp0 D
  refine ⟨L,hL,C,fun u g hu hg huK t ht ht1 => ?_⟩
  let U := H.interior
  have hU := H.interior_open.measurableSet
  let a := t/(2*((H.L:ℝ)+1))
  have ha : 0 < a := div_pos ht (by positivity)
  let F := fun l => U.indicator (g l)
  let φ := fun l x => PDE.wholeSpaceMollify a (F l) (x+t • H.n)
  let v := φ []
  let h : List (Fin d) → Vec d → ℝ := fun l => listDerivative l v
  have hF (l : List (Fin d)) (hl : l.length ≤ m) : MemLp (F l) q volume :=
    (memLp_indicator_iff_restrict hU).2 (hu.memLp l hl)
  have hρ := PDE.isConvexApproxKernel_unitConvexApproxKernel (d := d)
  have hM (l : List (Fin d)) (hl : l.length ≤ m) :=
    PDE.contDiff_memLp_convolution_scaledConvexApproxKernel hρ ha hq ENNReal.ofReal_ne_top (hF l hl)
  have hv : ContDiff ℝ (⊤ : ℕ∞) v := (hM [] (by simp)).1.comp (contDiff_id.add contDiff_const)
  have hFc : HasCompactSupport (F []) := by
    refine huK.isCompact.of_isClosed_subset (isClosed_tsupport (F []))
      (closure_minimal (fun x hx => ?_) (isClosed_tsupport u))
    by_contra hn
    exact hx (by simp [F,hu.nil,image_eq_zero_of_notMem_tsupport hn])
  have hvc : HasCompactSupport v := by
    have hMc : HasCompactSupport (PDE.wholeSpaceMollify a (F [])) :=
      HasCompactSupport.convolution (ContinuousLinearMap.lsmul ℝ ℝ)
        (PDE.hasCompactSupport_scaledConvexApproxKernel hρ.compactSupport ha) hFc
    exact hMc.comp_homeomorph (Homeomorph.addRight (t • H.n))
  have hvW : IsWkp U q (m+1) v h := smooth_family hv hvc U q (m+1)
  have hder (l : List (Fin d)) (hl : l.length ≤ m) : EqOn (h l) (φ l) U :=
    shiftedMollifier_derivative H hq hu ht ha le_rfl l hl
  let J := ENNReal.ofReal (t^(-(d : ℝ))) * ∫⁻ z : Vec d × Vec d,
    if euclideanNorm (z.1-z.2) ≤ L*t then derivativePairDensity U p m g z else 0
      ∂(volume.prod volume)
  let B := (wkpNorm U q m g)^p
  have herror (l : List (Fin d)) (hl : l.length ≤ m) :
      eLpNorm (g l-h l) q (volume.restrict U)^p ≤ D*J := by
    have hm := (hu.memLp l hl).aestronglyMeasurable.sub (hvW.memLp l (by omega)).aestronglyMeasurable
    have he := eLpNorm_rpow_le_localDerivativePairs hU hp0 hg hl hm
      (ENNReal.ofReal (C₀*t^(-(d : ℝ)))) ENNReal.ofReal_ne_top (fun x hx => by
        have hs := (hsample (g l) (hu.memLp l hl) t ht x hx).1
        change ENNReal.ofReal (|φ l x-g l x|^p) ≤ _ at hs
        rw [Pi.sub_apply,hder l hl hx,abs_sub_comm]
        exact hs.trans (mul_le_mul_right (localDifference_ball_le U x (L*t) p (g l)) _))
    refine he.trans ?_
    rw [ENNReal.ofReal_mul hC₀,mul_assoc]
    exact mul_le_mul_left hD₀ _
  have hvalue (l : List (Fin d)) (hl : l.length ≤ m) :
      eLpNorm (h l) q (volume.restrict U)^p ≤ B := by
    have he : h l =ᵐ[volume.restrict U] φ l :=
      (ae_restrict_mem hU).mono (hder l hl)
    have hφm : AEStronglyMeasurable (PDE.wholeSpaceMollify a (F l)) volume :=
      (hM l hl).1.continuous.aestronglyMeasurable
    have htrans : eLpNorm (φ l) q volume = eLpNorm
        (PDE.wholeSpaceMollify a (F l)) q volume :=
      eLpNorm_comp_measurePreserving hφm (measurePreserving_add_right volume (t • H.n))
    have hb : eLpNorm (h l) q (volume.restrict U) ≤ wkpNorm U q m g := by
      rw [eLpNorm_congr_ae he]
      calc _ ≤ eLpNorm (φ l) q volume := eLpNorm_mono_measure _ Measure.restrict_le_self
        _ ≤ eLpNorm (F l) q volume := htrans.trans_le (hM l hl).2.2
        _ = eLpNorm (g l) q (volume.restrict U) :=
          eLpNorm_indicator_eq_eLpNorm_restrict hU
        _ ≤ _ := eLpNorm_family_le_wkpNorm g hl
    exact ENNReal.rpow_le_rpow hb hp0.le
  have htop (l : List (Fin d)) (hl : l.length = m+1) :
      ENNReal.ofReal (t^p)*eLpNorm (h l) q (volume.restrict U)^p ≤ D*J := by
    rcases l with _ | ⟨i,l⟩
    · simp at hl
    have hl' : l.length = m := by simpa using hl
    have hh : EqOn (h (i::l)) (coordinateDerivative i (φ l)) U := by
      intro x hx
      have he := Filter.eventuallyEq_of_mem (H.interior_open.mem_nhds hx) (hder l hl'.le)
      exact congrArg (fun D : Vec d →L[ℝ] ℝ => D (unitVector i)) he.fderiv_eq
    have hm := (hvW.memLp (i::l) hl.le).aestronglyMeasurable.const_smul t
    have he := eLpNorm_rpow_le_localDerivativePairs hU hp0 hg hl'.le hm
      (ENNReal.ofReal (C₁*t^(-(d : ℝ)))) ENNReal.ofReal_ne_top (fun x hx => by
        have hs := (hsample (g l) (hu.memLp l hl'.le) t ht x hx).2 i
        change ENNReal.ofReal (|coordinateDerivative i (φ l) x|^p) ≤ _ at hs
        rw [Pi.smul_apply,smul_eq_mul,hh hx,abs_mul,abs_of_pos ht,Real.mul_rpow ht.le (abs_nonneg _),
          ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
        refine (mul_le_mul_right hs _).trans ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
          show t^p*(C₁*t^(-(d : ℝ)-p))=C₁*t^(-(d : ℝ)) by
            rw [mul_left_comm,← Real.rpow_add ht]
            congr 2
            ring]
        exact mul_le_mul_right (localDifference_ball_le U x (L*t) p (g l)) _)
    rw [eLpNorm_const_smul,Real.enorm_eq_ofReal_abs,abs_of_pos ht,
      ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.ofReal_rpow_of_nonneg ht.le hp0.le] at he
    refine he.trans ?_
    rw [ENNReal.ofReal_mul hC₁,mul_assoc]
    exact mul_le_mul_left hD₁ _
  exact ⟨v,h,hvW,hvc,haggregate U t ht ht1 g h J B herror hvalue htop⟩

end QSH.SteinLipschitz
