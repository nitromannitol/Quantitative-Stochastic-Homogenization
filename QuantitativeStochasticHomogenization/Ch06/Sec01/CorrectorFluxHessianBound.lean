import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxGaussianAverage
import QuantitativeStochasticHomogenization.Ch06.Sec01.StochasticHeatHessianBound
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorDivergenceProof
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianSmoothL2
import QuantitativeStochasticHomogenization.AppC.NegativeSobolevPairing
import QuantitativeStochasticHomogenization.Ch03.Sec03.ScalarRmsCalculus
import QuantitativeStochasticHomogenization.Ch03.Sec04.HeatKernelConvolution
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleDeviationBound
import QuantitativeStochasticHomogenization.AppD.HeatSmoothing

/-!
# Heat Hessian decay for the actual corrector flux

At positive times large enough to split into two times of at least one,
the flux average estimate bounds its mixed heat Hessian.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

section NegativeSobolevDuality

variable {d : ℕ}

/-- Iterated coordinate derivatives of a smooth function are smooth. -/
theorem contDiff_foldr_coordinateDerivative (L : List (Fin d)) {ψ : Vec d → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) : ContDiff ℝ (⊤ : ℕ∞) (L.foldr coordinateDerivative ψ) := by
  induction L with
  | nil => simpa using hψ
  | cons i L ih => simpa only [List.foldr_cons] using contDiff_coordinateDerivative_top ih i

/-- Iterated coordinate derivatives commute with multiplication by a constant. -/
theorem foldr_coordinateDerivative_const_mul (L : List (Fin d)) {ψ : Vec d → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (c : ℝ) :
    L.foldr coordinateDerivative (fun x => c * ψ x) =
      fun x => c * L.foldr coordinateDerivative ψ x := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [List.foldr_cons]
    rw [ih]
    exact coordinateDerivative_const_mul (contDiff_foldr_coordinateDerivative L hψ) c i

/-- The normalized `H^m(U)` norm (0.26) is positively homogeneous. -/
theorem integerSobolevTestNorm_const_mul (m : ℕ) (U : Set (Vec d)) {ψ : Vec d → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {c : ℝ} (hc : 0 ≤ c) :
    integerSobolevTestNorm m U (fun x => c * ψ x) = c * integerSobolevTestNorm m U ψ := by
  simp only [integerSobolevTestNorm, multiIndexDerivative,
    foldr_coordinateDerivative_const_mul _ hψ c, scalarRms_const_mul, abs_of_nonneg hc,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  split_ifs <;> ring

/-- **The defining bound of the normalized `H^{-m}(U)` norm (0.29)** for a test function of any
size: `|⨍_U f ψ| ≤ ‖f‖_{H̲^{-m}(U)} N` whenever `ψ` is a test function in `U` with
`‖ψ‖_{H̲^m(U)} ≤ N`, `N > 0` (the supremum in (0.29) is over tests with norm at most one). -/
theorem ofReal_abs_setAverage_mul_le_negativeIntegerSobolevNorm (m : ℕ) {U : Set (Vec d)}
    (f : Vec d → ℝ) {ψ : Vec d → ℝ} (hψ : IsSpatialTest U ψ) {N : ℝ} (hN : 0 < N)
    (hψN : integerSobolevTestNorm m U ψ ≤ N) :
    ENNReal.ofReal |⨍ x in U, f x * ψ x ∂volume| ≤
      negativeIntegerSobolevNorm m U f * ENNReal.ofReal N := by
  have hNi : 0 ≤ N⁻¹ := inv_nonneg.mpr hN.le
  have htest : IsSpatialTest U (fun x => N⁻¹ * ψ x) ∧
      integerSobolevTestNorm m U (fun x => N⁻¹ * ψ x) ≤ 1 := by
    refine ⟨isSpatialTest_const_mul hψ _, ?_⟩
    rw [integerSobolevTestNorm_const_mul m U hψ.1 hNi]
    calc N⁻¹ * integerSobolevTestNorm m U ψ ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hψN hNi
      _ = 1 := inv_mul_cancel₀ hN.ne'
  have hle := le_iSup (fun ψ' : {ψ' : Vec d → ℝ //
      IsSpatialTest U ψ' ∧ integerSobolevTestNorm m U ψ' ≤ 1} =>
        ENNReal.ofReal |⨍ x in U, f x * ψ'.1 x ∂volume|) ⟨_, htest⟩
  have hav : (⨍ x in U, f x * (N⁻¹ * ψ x) ∂volume) = N⁻¹ * ⨍ x in U, f x * ψ x ∂volume := by
    have e : (fun x => f x * (N⁻¹ * ψ x)) = fun x => N⁻¹ * (f x * ψ x) :=
      funext fun x => by ring
    rw [e, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, integral_const_mul]
    ring
  have h1 : ENNReal.ofReal (N⁻¹ * |⨍ x in U, f x * ψ x ∂volume|) ≤
      negativeIntegerSobolevNorm m U f := by
    have := hle
    simp only [hav, abs_mul, abs_of_nonneg hNi] at this
    exact this
  calc ENNReal.ofReal |⨍ x in U, f x * ψ x ∂volume|
      = ENNReal.ofReal (N⁻¹ * |⨍ x in U, f x * ψ x ∂volume|) * ENNReal.ofReal N := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hNi (abs_nonneg _))]
        congr 1
        field_simp
    _ ≤ negativeIntegerSobolevNorm m U f * ENNReal.ofReal N := by gcongr

end NegativeSobolevDuality

section HeatHessianScaling

variable {d : ℕ}

/-- **Parabolic scaling of the heat Hessian** (step 1 of (6.11), the rescaling `ε = t^{-1/2}`):
`∂_j∂_iΦ(t, y) = t^{-d/2} t^{-1} (∂_j∂_iΦ)(1, t^{-1/2} y)`, written with `√t`. -/
theorem coordinateDerivative_heatKernel_rescale {t : ℝ} (ht : 0 < t) (i j : Fin d) (y : Vec d) :
    coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel t)) y =
      (Real.sqrt t ^ d)⁻¹ * (Real.sqrt t)⁻¹ ^ 2 *
        coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel 1))
          ((Real.sqrt t)⁻¹ • y) := by
  set s := Real.sqrt t with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 ht
  have h0 : euclideanHeatKernel (d := d) t =
      fun y => (s ^ d)⁻¹ * euclideanHeatKernel 1 (s⁻¹ • y) := by
    funext y
    rw [hsdef, ← euclideanHeatKernel_sqrt_smul ht, ← hsdef, smul_inv_smul₀ hs.ne']
  have hΦ : ContDiff ℝ (⊤ : ℕ∞) (euclideanHeatKernel (d := d) 1) :=
    contDiff_euclideanHeatKernel 1
  have h1 : coordinateDerivative i (euclideanHeatKernel (d := d) t) =
      fun y => ((s ^ d)⁻¹ * s⁻¹) * coordinateDerivative i (euclideanHeatKernel 1) (s⁻¹ • y) := by
    funext y
    rw [h0, TwoScale.coordinateDerivative_const_mul_comp_smul (hΦ.differentiable (by simp))]
    ring
  rw [h1, TwoScale.coordinateDerivative_const_mul_comp_smul
    ((contDiff_coordinateDerivative_top hΦ i).differentiable (by simp))]
  ring

/-- **The rescaled pairing** (step 1 of (6.11)): with `ε = t^{-1/2}` and `Ψ = ∂_j∂_iΦ(1, ·)`,
`∫ ∂_j∂_iΦ(t, x - y) f(y) dy = ε² ∫ Ψ(εx - z) f(ε⁻¹z) dz`. -/
theorem heatHessianConv_eq_rescale {t : ℝ} (ht : 0 < t) (i j : Fin d) (f : Vec d → ℝ)
    (x : Vec d) :
    heatHessianConv t i j f x =
      (Real.sqrt t)⁻¹ ^ 2 * ∫ z, coordinateDerivative j
        (coordinateDerivative i (euclideanHeatKernel 1)) ((Real.sqrt t)⁻¹ • x - z) *
          f (Real.sqrt t • z) := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsd : 0 < Real.sqrt t ^ d := pow_pos hs d
  unfold heatHessianConv
  have h1 := Measure.integral_comp_smul (volume : Measure (Vec d))
    (fun y => coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel t)) (x - y) *
      f y) (Real.sqrt t)
  rw [Module.finrank_fin_fun, smul_eq_mul, abs_of_pos (inv_pos.mpr hsd)] at h1
  have h2 : (∫ y, coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel t))
      (x - y) * f y) = Real.sqrt t ^ d * ∫ z, coordinateDerivative j
        (coordinateDerivative i (euclideanHeatKernel t)) (x - Real.sqrt t • z) *
          f (Real.sqrt t • z) := by
    rw [h1, ← mul_assoc, mul_inv_cancel₀ hsd.ne', one_mul]
  have h3 : (fun z => coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel t))
      (x - Real.sqrt t • z) * f (Real.sqrt t • z)) = fun z =>
        (Real.sqrt t ^ d)⁻¹ * (Real.sqrt t)⁻¹ ^ 2 * (coordinateDerivative j
          (coordinateDerivative i (euclideanHeatKernel 1)) ((Real.sqrt t)⁻¹ • x - z) *
            f (Real.sqrt t • z)) := by
    funext z
    rw [coordinateDerivative_heatKernel_rescale ht, smul_sub, inv_smul_smul₀ hs.ne']
    ring
  rw [h2, h3, integral_const_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hsd.ne', one_mul]

end HeatHessianScaling

section LatticeCentre

variable {d : ℕ}

/-- **The lattice point next to a centre** (the one stationarity shift of step 2 of (6.11)): every
`x ∈ ℝ^d` lies within `√d` of a point of `ℤ^d`, namely `⌊x⌋` taken coordinatewise. -/
theorem exists_latticeShift_euclideanNorm_sub_le (x : Vec d) :
    ∃ k : LatticeIndex d, euclideanNorm (x - latticeShift k) ≤ Real.sqrt d := by
  refine ⟨fun i => ⌊x i⌋, ?_⟩
  unfold euclideanNorm
  apply Real.sqrt_le_sqrt
  have h : ∀ i : Fin d, (x i - (⌊x i⌋ : ℝ)) * (x i - (⌊x i⌋ : ℝ)) ≤ 1 := by
    intro i
    have h0 := Int.floor_le (x i)
    have h1 := Int.lt_floor_add_one (x i)
    nlinarith
  calc euclideanSq (x - latticeShift fun i => ⌊x i⌋)
      = ∑ i : Fin d, (x i - (⌊x i⌋ : ℝ)) * (x i - (⌊x i⌋ : ℝ)) := by
        simp only [euclideanSq, dot, latticeShift, Pi.sub_apply]
    _ ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => h i
    _ = d := by simp

end LatticeCentre

/-- The large-time part of (6.11) for each scalar component of the given centered flux. -/
theorem exists_corrector_flux_heatHessian_bound (d : ℕ) (hd : 2 ≤ d)
    (K s : ℝ) (hK : 1 < K) (hs : 0 < s) (hs₂ : s < 2) :
    ∃ C > 0, ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∀ (e : Vec d), euclideanNorm e = 1 → ∀ (φ : Corrector P e)
        (i j k : Fin d) (x : Vec d) (T : ℝ), 2 ≤ T →
          OsBound P (fun a => |heatHessianConv T i j (fun y => representativeFlux φ a y k) x|)
            s (C * T ^ (-(1 + (d : ℝ) / 4))) := by
  let q : ℝ := max 1 s
  have hq : 1 ≤ q := le_max_left _ _
  obtain ⟨C₀, hC₀, havg⟩ := exists_corrector_flux_gaussian_average_bound d hd K q hK
    (zero_lt_one.trans_le hq) (max_lt (by norm_num) hs₂)
  let D : ℝ := C₀ * (2 : ℝ) ^ ((d : ℝ) / 2) * 2 * (2 : ℝ) ^ (1 + (d : ℝ) / 4)
  let E : ℝ := (2 * Real.exp 1 - 1) ^ s⁻¹
  have hE : 0 < E := Real.rpow_pos_of_pos (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  refine ⟨E * D, by dsimp [D]; positivity, ?_⟩
  intro P hP e he φ i j k x T hT
  let : IsProbabilityMeasure P := hP.1
  obtain ⟨A, havg⟩ := havg P hP
  let t : ℝ := T / 2
  have ht₁ : 1 ≤ t := by dsimp [t]; linarith
  have ht : 0 < t := by linarith
  have hT₀ : 0 < T := by linarith
  have htT : t + t = T := by dsimp [t]; ring
  let r : ℝ := Real.sqrt t
  have hr : 1 ≤ r := Real.one_le_sqrt.mpr ht₁
  have hr_sq : r ^ 2 = t := Real.sq_sqrt ht.le
  let c : ℝ := (A.mulVec e) k - (meanFlux φ) k
  let F : CoefficientField d K → Vec d → ℝ := fun a y => representativeFlux φ a y k - c
  have hFm : Measurable (fun p : CoefficientField d K × Vec d => F p.1 p.2) :=
    (measurable_representativeFlux φ k).sub_const _
  have hgood := ae_heatFormulaHypotheses_representativeFlux hd hK hP he φ
  have hF : ∀ᵐ a ∂P, HasGaussianMoments (F a) :=
    hgood.mono fun a ha => (ha.moments k).sub_const (ha.measurable k) c
  have hEq (a : CoefficientField d K) : ∀ᵐ v ∂(volume : Measure (Vec d)),
      F a v = ((a v).mulVec (e + φ.grad a v) - A.mulVec e) k := by
    filter_upwards [representativeFlux_ae_eq φ a] with v hv
    have h := congrFun hv k
    simp only [centeredFlux, Pi.sub_apply] at h ⊢
    simp only [F, c]
    linarith
  have hscalar (y : Vec d) :
      OsBound P (fun a => |heatConv t (F a) y|) q (C₀ * r ^ (-((d : ℝ) / 2))) := by
    obtain ⟨hi, ho⟩ := havg e he.le φ y r hr
    have hm : Measurable (fun a => |heatConv t (F a) y|) := by
      unfold heatConv
      have hker : Measurable (fun p : CoefficientField d K × Vec d =>
          euclideanHeatKernel t (y - p.2)) :=
        (continuous_euclideanHeatKernel t).measurable.comp
          (measurable_const.sub measurable_snd)
      exact (((hker.mul hFm).stronglyMeasurable.integral_prod_right'
        (ν := (volume : Measure (Vec d)))).measurable).abs
    apply ho.of_le_ae hm
    filter_upwards [hi] with a ha
    have hvalue :
        heatConv t (F a) y = (∫ v, heatKernel y r v •
          ((a v).mulVec (e + φ.grad a v) - A.mulVec e)) k := by
      rw [eval_integral (fun l => ha.eval l) k]
      unfold heatConv
      apply integral_congr_ae
      filter_upwards [hEq a] with v hv
      simp only [Pi.smul_apply, smul_eq_mul, heatKernel_eq_euclideanHeatKernel_sub, hr_sq, hv]
    rw [hvalue]
    exact abs_apply_le_euclideanNorm _ _
  have hθ : 0 < C₀ * r ^ (-((d : ℝ) / 2)) := by positivity
  have hh := osBound_abs_heatHessianConv_add hFm hF ht ht hq hθ hscalar i j x
  rw [htT] at hh
  have hm : Measurable (fun a => |heatHessianConv T i j
      (fun y => representativeFlux φ a y k) x|) := by
    unfold heatHessianConv
    have hker : Measurable (fun p : CoefficientField d K × Vec d =>
        coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel T)) (x - p.2)) :=
      (contDiff_coordinateDerivative_top (contDiff_coordinateDerivative_top
        (contDiff_euclideanHeatKernel T) i) j).continuous.measurable.comp
        (measurable_const.sub measurable_snd)
    exact (((hker.mul (measurable_representativeFlux φ k)).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Vec d)))).measurable).abs
  have hh' := hh.of_le_ae hm (hgood.mono fun a ha => by
    have heq := heatHessianConv_add_const hT₀ i j x
      ((ha.moments k).integrable_heatHessian_mul hT₀ i j (ha.measurable k) x) (-c)
    simp only [F, sub_eq_add_neg, heq, le_refl])
  have hscale :
      (2 : ℝ) ^ ((d : ℝ) / 2) * (2 / t) * (C₀ * r ^ (-((d : ℝ) / 2))) =
        D * T ^ (-(1 + (d : ℝ) / 4)) := by
    rw [show r = Real.sqrt t from rfl, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le,
      show (1 / 2 : ℝ) * (-((d : ℝ) / 2)) = -((d : ℝ) / 4) by ring]
    calc
      _ = C₀ * (2 : ℝ) ^ ((d : ℝ) / 2) * 2 * t ^ (-(1 + (d : ℝ) / 4)) := by
        rw [show -(1 + (d : ℝ) / 4) = -1 + -((d : ℝ) / 4) by ring,
          Real.rpow_add ht, Real.rpow_neg_one]
        ring
      _ = _ := by
        dsimp [t, D]
        rw [Real.div_rpow hT₀.le (by norm_num : 0 ≤ (2 : ℝ)),
          Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), div_inv_eq_mul]
        ring
  rw [hscale] at hh'
  simpa only [E, mul_assoc] using hh'.mono_exponent hs (le_max_right 1 s)

end QSH
