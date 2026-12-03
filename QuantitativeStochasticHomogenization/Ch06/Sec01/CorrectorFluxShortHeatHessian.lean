import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxWindowInputs
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorDivergenceProof

/-!
# Heat Hessians at positive times

The all-radius energy majorant gives the bound at centers in one lattice cell.
Stationarity of the gradient transfers that bound to every center.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ} {K : ℝ} {P : Measure (CoefficientField d K)} {e : Vec d}

private theorem measurable_heatHessianKernel_integral {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω × Vec d → ℝ} (hf : Measurable f) (i j : Fin d) (x : Vec d) :
    Measurable (fun p : ℝ × Ω => ∫ y, heatHessianKernel p.1 i j (x - y) * f (p.2, y)) := by
  have ht : Measurable (fun p : (ℝ × Ω) × Vec d => p.1.1) :=
    measurable_fst.comp measurable_fst
  have hy : Measurable (fun p : (ℝ × Ω) × Vec d => x - p.2) :=
    measurable_const.sub measurable_snd
  have ha : Measurable (fun p : (ℝ × Ω) × Vec d => p.1.2) :=
    measurable_snd.comp measurable_fst
  have hk : Measurable (fun p : (ℝ × Ω) × Vec d => heatHessianKernel p.1.1 i j (x - p.2)) :=
    (measurable_heatHessianKernel i j).comp (ht.prodMk hy)
  have hF : Measurable (fun p : (ℝ × Ω) × Vec d => f (p.1.2, p.2)) :=
    hf.comp (ha.prodMk measurable_snd)
  exact ((hk.mul hF).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Vec d)))).measurable

/-- The kernel form of a scalar flux Hessian is jointly measurable in time and coefficient. -/
theorem measurable_representativeFlux_heatHessianKernel (φ : Corrector P e)
    (i j k : Fin d) (x : Vec d) :
    Measurable (fun p : ℝ × CoefficientField d K =>
      ∫ y, heatHessianKernel p.1 i j (x - y) * representativeFlux φ p.2 y k) :=
  measurable_heatHessianKernel_integral (measurable_representativeFlux φ k) i j x

private theorem heatHessianConv_representativeFlux_translate (φ : Corrector P e)
    (z : LatticeIndex d) {T : ℝ} (hT : 0 < T) (i j k : Fin d) (x : Vec d) :
    ∀ᵐ a ∂P,
      heatHessianConv T i j (fun y => representativeFlux φ a y k) (x + latticeShift z) =
      heatHessianConv T i j (fun y => representativeFlux φ (translate (latticeShift z) a) y k) x := by
  let v := latticeShift z
  filter_upwards [φ.stationary z] with a ha
  have hrep : ∀ᵐ y ∂(volume : Measure (Vec d)),
      representativeFlux φ a (y + v) = centeredFlux φ a (y + v) :=
    (measurePreserving_add_right volume v).quasiMeasurePreserving.ae (representativeFlux_ae_eq φ a)
  have hF : ∀ᵐ y ∂(volume : Measure (Vec d)),
      representativeFlux φ a (y + v) k = representativeFlux φ (translate v a) y k := by
    filter_upwards [hrep, representativeFlux_ae_eq φ (translate v a), ha] with y hy hyt hg
    rw [hy, hyt]
    simp only [centeredFlux, translate, v, hg, add_comm]
  simp only [heatHessianConv_eq_kernel hT]
  rw [← integral_add_right_eq_self (μ := volume)
    (fun y => heatHessianKernel T i j (x + v - y) * representativeFlux φ a y k) v]
  apply integral_congr_ae
  filter_upwards [hF] with y hy
  rw [add_sub_add_right_eq_sub, hy]

/-- The energy bound controls flux Hessians at all centers and times at least one. -/
theorem exists_corrector_flux_heatHessian_energy_bound (d : ℕ) (hd : 2 ≤ d)
    (K : ℝ) (hK : 1 < K) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∀ (e : Vec d), euclideanNorm e = 1 → ∀ (φ : Corrector P e)
        (i j k : Fin d) (x : Vec d) (T : ℝ), 1 ≤ T →
          OsBound P (fun a => |heatHessianConv T i j (fun y => representativeFlux φ a y k) x|)
            (2 + ε) (C * T⁻¹) := by
  obtain ⟨ε, C₀, _, hε, hC₀, _, hwindow⟩ := exists_corrector_flux_window_bounds d hd K hK
  obtain ⟨G, hG, hgauss⟩ := gaussian_absolute_average_le_of_le_radius d
  let ρ : ℝ := max 1 (Real.sqrt d)
  let D := (2 : ℝ) ^ ((d : ℝ) / 2) * 2 * (1 + G) * ρ ^ d * K
  let L := (Real.log 2) ^ (2 + ε)⁻¹
  have hρ : 1 ≤ ρ := le_max_left _ _
  have hD : 0 < D := by dsimp [D]; positivity
  have hL : 0 < L := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  have hs : 1 ≤ 2 + ε := by linarith
  have hs0 : 0 < 2 + ε := by linarith
  refine ⟨ε, D * (1 / L + C₀), hε, by positivity, ?_⟩
  intro P hP e he φ i j k x T hT
  let : IsProbabilityMeasure P := hP.1
  have ht : 0 < T := by linarith
  obtain ⟨Y, hY, hwin⟩ := hwindow P hP
  have hone : OsBound P (fun _ : CoefficientField d K => (1 : ℝ)) (2 + ε) (1 / L) :=
    osBound_of_le_const measurable_const hs0 one_pos (Eventually.of_forall fun _ => le_rfl)
  have hbound := (osBound_add hone hY hs).const_mul (mul_pos hD (inv_pos.mpr ht))
  have hmeas (z : Vec d) :
      Measurable (fun a => |heatHessianConv T i j (fun y => representativeFlux φ a y k) z|) := by
    simp only [heatHessianConv_eq_kernel ht]
    exact ((measurable_representativeFlux_heatHessianKernel φ i j k z).comp
      (measurable_const.prodMk measurable_id)).abs
  have hcell (z : Vec d) (hz : euclideanNorm z ≤ ρ) :
      OsBound P (fun a => |heatHessianConv T i j (fun y => representativeFlux φ a y k) z|) (2 + ε)
        ((D * (1 / L + C₀)) * T⁻¹) := by
    apply (show OsBound P (fun a => (D * T⁻¹) * (1 + Y a)) (2 + ε)
        ((D * (1 / L + C₀)) * T⁻¹) by
      convert hbound using 1 <;> ring).of_le_ae (hmeas z)
    filter_upwards [hwin e he φ, ae_heatFormulaHypotheses_representativeFlux hd hK hP he φ] with a ha hm
    let f : Vec d → ℝ := fun y => representativeFlux φ a y k + (meanFlux φ) k
    have hf : Measurable f := (hm.measurable k).add_const _
    have hf0 : ∀ᵐ y ∂(volume : Measure (Vec d)),
        f y = ((coefficientRepresentative a y).mulVec (e + φ.grad a y)) k - (0 : Vec d) k := by
      simp [f, representativeFlux]
    have hball (R : ℝ) (hR : 1 ≤ R) : eLpNorm f 2 (volume.restrict (ball 0 R)) ≤
        volume (ball (0 : Vec d) R) ^ (1 / 2 : ℝ) * ENNReal.ofReal (K * (1 + Y a)) := by
      rw [eLpNorm_congr_ae (ae_restrict_of_ae hf0)]
      simpa only [add_zero] using
        (ha.2 0 le_rfl 0 (fun k => by simp) k).1 R hR
    have hY0 := ha.1
    have hU : 0 ≤ K * (1 + Y a) := by positivity
    have hGauss := hgauss f hf _ hU hball (2 * T) ρ (by linarith) hρ z hz
    have hconst := heatHessianConv_add_const ht i j z
      ((hm.moments k).integrable_heatHessian_mul ht i j (hm.measurable k) z) (meanFlux φ k)
    rw [← hconst]
    have hh :
        |heatHessianConv T i j f z| ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (2 / T) *
          (G * ρ ^ d * (K * (1 + Y a))) := by
      refine abs_integral_le_integral_abs.trans ?_
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
        (hGauss.1.const_mul ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 / T)))
        (Eventually.of_forall fun y => ?_)).trans ?_
      · dsimp only
        rw [abs_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (abs_heatHessian_le ht i j (z - y)) (abs_nonneg _)
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hGauss.2 (by positivity)
    refine hh.trans ?_
    dsimp only [D]
    calc
      _ = ((2 : ℝ) ^ ((d : ℝ) / 2) * 2 * ρ ^ d * K * (1 + Y a) * T⁻¹) * G := by
        simp only [div_eq_mul_inv]
        ring
      _ ≤ ((2 : ℝ) ^ ((d : ℝ) / 2) * 2 * ρ ^ d * K * (1 + Y a) * T⁻¹) * (1 + G) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  let m : LatticeIndex d := fun l => ⌊x l⌋
  let z := x - latticeShift m
  have hz : euclideanNorm z ≤ ρ := by
    refine (euclideanNorm_le_sqrt_mul_of_abs_le (M := 1) (v := z) (fun l => ?_)).trans ?_
    · change |x l - (⌊x l⌋ : ℤ)| ≤ 1
      rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le (x l)))]
      linarith [Int.lt_floor_add_one (x l)]
    · simpa only [mul_one] using (le_max_right (1 : ℝ) (Real.sqrt d))
  let shift : CoefficientField d K → CoefficientField d K := translate (latticeShift m)
  have hshift : Measurable shift := measurable_translateCoefficient _
  have hmp : MeasurePreserving shift P P := ⟨hshift, hP.2.1 m⟩
  let X := fun a => |heatHessianConv T i j (fun y => representativeFlux φ a y k) z|
  obtain ⟨hXm, hXq, hXscale, hXi⟩ := hcell z hz
  have hpull : OsBound P (fun a => X (shift a)) (2 + ε)
      ((D * (1 / L + C₀)) * T⁻¹) := by
    refine ⟨hXm.comp hshift, hXq, hXscale, ?_⟩
    let θ := (D * (1 / L + C₀)) * T⁻¹
    let f : CoefficientField d K → ENNReal := fun a =>
      ENNReal.ofReal (Real.exp ((θ⁻¹ * max (X a) 0) ^ (2 + ε)))
    have hf : Measurable f := ENNReal.measurable_ofReal.comp
      (((measurable_const.mul (hXm.max measurable_const)).pow_const (2 + ε)).exp)
    exact (hmp.lintegral_comp hf).trans_le hXi
  refine hpull.of_le_ae (hmeas x) ?_
  filter_upwards [heatHessianConv_representativeFlux_translate φ m ht i j k z] with a ha
  rw [show z + latticeShift m = x from sub_add_cancel _ _] at ha
  exact le_of_eq (congrArg abs ha)

/-- Uniform Hessian control at all centers for times between one and two. -/
theorem exists_corrector_flux_short_heatHessian_bound (d : ℕ) (hd : 2 ≤ d)
    (K q : ℝ) (hK : 1 < K) (hq : 1 ≤ q) (hq₂ : q < 2) :
    ∃ C > 0, ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∀ (e : Vec d), euclideanNorm e = 1 → ∀ (φ : Corrector P e)
        (i j k : Fin d) (x : Vec d) (T : ℝ), 1 ≤ T → T ≤ 2 →
          OsBound P (fun a => |heatHessianConv T i j (fun y => representativeFlux φ a y k) x|) q C := by
  obtain ⟨ε, C, hε, hC, henergy⟩ :=
    exists_corrector_flux_heatHessian_energy_bound d hd K hK
  let E := (2 * Real.exp 1 - 1) ^ q⁻¹
  have hE : 0 < E := Real.rpow_pos_of_pos (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  refine ⟨E * C, mul_pos hE hC, ?_⟩
  intro P hP e he φ i j k x T hT _
  let : IsProbabilityMeasure P := hP.1
  have h := (henergy P hP e he φ i j k x T hT).mono_exponent hq0 (by linarith)
  apply h.mono_scale
  calc
    E * (C * T⁻¹) = (E * C) * T⁻¹ := by ring
    _ ≤ E * C := by
      exact mul_le_of_le_one_right (mul_nonneg hE.le hC.le) (inv_le_one_of_one_le₀ hT)

end QSH
