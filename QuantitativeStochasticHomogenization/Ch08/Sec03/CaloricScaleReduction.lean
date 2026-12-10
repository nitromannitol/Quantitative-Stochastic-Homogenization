import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricApproximation
import QuantitativeStochasticHomogenization.Ch08.Sec03.InteriorParabolicLpBound
import QuantitativeStochasticHomogenization.Ch08.Sec02.Theorem83Random

/-!
# The scale reduction of the caloric approximation, and the caloric approximation

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.3, the input of the proof of Theorem 8.7 (AKM.txt 19589). Steps 1–3 of the transposed
proof of Proposition 3.2 (AKM.txt 5434–5457; see `CaloricApproximation.lean`) at a fixed
coefficient field, `caloric_scale_reduction`:

1. the interior Meyers estimate (3.14), here `interior_parabolic_meyers_statement`, bounds
   `‖∇u‖_{L̲^{2+δ}(Q_{R/2})} ≤ C R⁻¹ ‖u - (u)_{Q_R}‖_{L̲²(Q_R)}`;
2. `u` is extended to the top time (`exists_parH1Function_Ioc`), dilated to the unit cylinder
   (`dilateParH1`, `(x, t) ↦ (R x, R² t)`), restricted to `B_{1/2} × (-1/4, 0)` and the mean
   `c = (u)_{Q_R}` is subtracted: this is the data `f`. Its `W^{1,2+δ}_par` norm: `∇f` from
   step 1 (the normalized norms are dilation invariant), the flux `a(R ·)∇f` from `|a ξ| ≤ Λ|ξ|`,
   and `f` itself from the interior `L^{2+4/d}` bound (`interior_parabolic_lp_bound`, a filled gap
   in place of the Sobolev–Poincaré step of the library's elliptic `proposition_3_2`), with
   `δ = min δ_M (4/d)`;
3. a homogenized solution `ū` is carried back to `Q_{R/2}` (`exists_dilate_back_solution`), and
   `‖u - w‖_{L̲²(Q_{R/2})} = ‖f - ū‖_{L̲²(B_{1/2} × (-1/4, 0))}` by the change of variables.

With step 4 (`section_8_3_caloric_approximation_of_scale_reduction`) this gives
`section_8_3_caloric_approximation_of`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Pointwise

noncomputable section

namespace QSH

open PDE.Parabolic.Rescale

variable {d : ℕ}

/-! ## The top slice of a cylinder is null -/

private theorem restrict_prod_Ioo_eq_Ioc (A : Set (Vec d)) (a b : ℝ) :
    (volume : Measure (Vec d × ℝ)).restrict (A ×ˢ Ioo a b) = volume.restrict (A ×ˢ Ioc a b) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

private theorem volume_prod_Ioo_eq_Ioc (A : Set (Vec d)) (a b : ℝ) :
    volume (A ×ˢ Ioo a b) = volume (A ×ˢ Ioc a b) := by
  rw [← Measure.restrict_apply_univ, restrict_prod_Ioo_eq_Ioc, Measure.restrict_apply_univ]

private theorem spaceTimeMeanLpNorm_prod_Ioo {E : Type*} [NormedAddCommGroup E] (A : Set (Vec d))
    (a b : ℝ) (p : ℝ≥0∞) (g : Vec d × ℝ → E) :
    spaceTimeMeanLpNorm (A ×ˢ Ioo a b) p g = spaceTimeMeanLpNorm (A ×ˢ Ioc a b) p g := by
  unfold spaceTimeMeanLpNorm
  rw [restrict_prod_Ioo_eq_Ioc, volume_prod_Ioo_eq_Ioc]

private theorem scalarRms_prod_Ioo (A : Set (Vec d)) (a b : ℝ) (g : Vec d × ℝ → ℝ) :
    scalarRms volume (A ×ˢ Ioo a b) g = scalarRms volume (A ×ˢ Ioc a b) g := by
  unfold scalarRms
  rw [restrict_prod_Ioo_eq_Ioc]

private theorem ae_restrict_prod_Ioc_ne {A : Set (Vec d)} (hA : MeasurableSet A) (a b : ℝ) :
    ∀ᵐ z ∂((volume : Measure (Vec d × ℝ)).restrict (A ×ˢ Ioc a b)), z.2 ≠ b := by
  rw [← restrict_prod_Ioo_eq_Ioc]
  filter_upwards [ae_restrict_mem (hA.prod measurableSet_Ioo)] with z hz
  exact ne_of_lt hz.2.2

private theorem scalarRms_congr_ae_prod {V : Set (Vec d × ℝ)} {f g : Vec d × ℝ → ℝ}
    (h : ∀ᵐ z ∂((volume : Measure (Vec d × ℝ)).restrict V), f z = g z) :
    scalarRms volume V f = scalarRms volume V g := by
  unfold scalarRms
  congr 1
  exact average_congr (h.mono fun z hz => by simp only [hz])

private theorem volume_parabolicCylinder_ne_zero {r : ℝ} (hr : 0 < r) :
    volume (parabolicCylinder d r) ≠ 0 := by
  unfold parabolicCylinder
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
  exact mul_ne_zero (volume_ball_ne_zero' 0 hr)
    (ENNReal.ofReal_pos.2 (by have := pow_pos hr 2; linarith)).ne'

private theorem volume_parabolicCylinder_ne_top (r : ℝ) : volume (parabolicCylinder d r) ≠ ⊤ := by
  unfold parabolicCylinder
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
  exact ENNReal.mul_ne_top (volume_ball_ne_top' 0 r) ENNReal.ofReal_ne_top

/-- The image of `B_ρ × (a, b]` under `(x, t) ↦ (r x, r² t)`. -/
private theorem cylMap_image_ball_prod_Ioc {r : ℝ} (hr : 0 < r) (ρ a b : ℝ) :
    cylMap 0 r 0 '' (ball (0 : Vec d) ρ ×ˢ Ioc a b) =
      ball 0 (r * ρ) ×ˢ Ioc (r ^ 2 * a) (r ^ 2 * b) := by
  have hV : r⁻¹ • ball (0 : Vec d) (r * ρ) = ball 0 ρ := by
    rw [inv_smul_ball_zero hr, mul_div_cancel_left₀ _ hr.ne']
  rw [cylMap_image_prod, spaceMap_zero_image_of_inv_smul hr hV, timeMap_zero_image_Ioc hr]

/-! ## Elementary bounds -/

private theorem aestronglyMeasurable_euclideanNorm_of_coord_prod {μ : Measure (Vec d × ℝ)}
    {G : Vec d × ℝ → Vec d} (hG : ∀ i, AEStronglyMeasurable (fun z => G z i) μ) :
    AEStronglyMeasurable (fun z => euclideanNorm (G z)) μ := by
  unfold euclideanNorm euclideanSq dot
  exact Real.continuous_sqrt.comp_aestronglyMeasurable
    (Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hG i).mul (hG i))

/-- The normalized `L^q` norm from a bound of `∫ |g|^q`. -/
private theorem spaceTimeMeanLpNorm_le_of_lintegral_le {V : Set (Vec d × ℝ)} {g : Vec d × ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict V)) {q : ℝ} (hq : 0 < q) {B : ℝ≥0∞}
    (h : ∫⁻ z in V, ENNReal.ofReal |g z| ^ q ≤ B) :
    spaceTimeMeanLpNorm V (ENNReal.ofReal q) g ≤ ((volume V)⁻¹ * B) ^ (1 / q) := by
  unfold spaceTimeMeanLpNorm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hq).ne'
    ENNReal.ofReal_ne_top (hg.smul_measure _), ENNReal.toReal_ofReal hq.le,
    lintegral_smul_measure]
  simp only [Real.enorm_eq_ofReal_abs, smul_eq_mul]
  exact ENNReal.rpow_le_rpow (mul_le_mul_right h _) (one_div_pos.2 hq).le

/-- `L^p` membership from a finite normalized norm on a set of finite positive measure. -/
private theorem memLp_of_spaceTimeMeanLpNorm_ne_top {E : Type*} [NormedAddCommGroup E]
    {V : Set (Vec d × ℝ)} (hV0 : volume V ≠ 0) (hVt : volume V ≠ ⊤) {p : ℝ≥0∞}
    {g : Vec d × ℝ → E} (h : spaceTimeMeanLpNorm V p g ≠ ⊤) : MemLp g p (volume.restrict V) := by
  have h1 : MemLp g p ((volume V)⁻¹ • volume.restrict V) := lt_top_iff_ne_top.2 h
  have h2 := h1.smul_measure hVt
  rwa [smul_smul, ENNReal.mul_inv_cancel hV0 hVt, one_smul] at h2

/-- `(X (v ρ²)^e)^{1/(2e)} = (X v^e)^{1/(2e)} ρ`. -/
private theorem rpow_mul_sq_rpow_one_div {X v ρ e : ℝ} (hX : 0 ≤ X) (hv : 0 ≤ v) (hρ : 0 ≤ ρ)
    (he : 0 < e) : (X * (v * ρ ^ 2) ^ e) ^ (1 / (2 * e)) = (X * v ^ e) ^ (1 / (2 * e)) * ρ := by
  rw [Real.mul_rpow hv (sq_nonneg ρ), ← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ, ← mul_assoc,
    Real.mul_rpow (mul_nonneg hX (Real.rpow_nonneg hv e)) (Real.rpow_nonneg hρ _),
    ← Real.rpow_mul hρ]
  congr 1
  rw [show ((2 : ℕ) : ℝ) * e * (1 / (2 * e)) = 1 by push_cast; field_simp, Real.rpow_one]

/-! ## Steps 1–3 -/

/-- Filled gap (AKM.txt 5434–5457, 19589): top-time extension, dilation to the unit scale, the
`L^{2+4/d}` term (`δ = min δ_M (4/d)`) and the flux term.
**Steps 1–3 of the caloric approximation** (see the module docstring), from the interior
parabolic Meyers estimate (3.14) and the interior `L^{2+4/d}` bound. -/
theorem caloric_scale_reduction (hM : interior_parabolic_meyers_statement) :
    caloric_scale_reduction_statement := by
  intro d Λ hd hΛ
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hΛ1 : 1 ≤ Λ := hΛ.le
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨δM, CM, hδM, hCM, hMey⟩ := hM d Λ hd hΛ1
  obtain ⟨CE, hCE, hLp⟩ := interior_parabolic_lp_bound hΛ1 hd0
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min δM (4 / d) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; exact lt_min hδM (by positivity)
  have hδM' : δ ≤ δM := by rw [hδdef]; exact min_le_left _ _
  have hδd : δ ≤ 4 / d := by rw [hδdef]; exact min_le_right _ _
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = ((d : ℝ) + 2) / d := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  have hδq : 2 + δ ≤ 2 * e := by
    have h1 : (d : ℝ) / d = 1 := div_self hdR.ne'
    have h2 : 2 * e = 2 * ((d : ℝ) / d) + 4 / d := by rw [he]; ring
    rw [h2, h1]
    linarith
  -- the cylinders `Q_{1/2}`, `Q_1`
  have hQh0 := volume_parabolicCylinder_ne_zero (d := d) (by norm_num : (0 : ℝ) < 1 / 2)
  have hQht := volume_parabolicCylinder_ne_top (d := d) (1 / 2)
  have hQ10 := volume_parabolicCylinder_ne_zero (d := d) one_pos
  have hQ1t := volume_parabolicCylinder_ne_top (d := d) 1
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = ((volume (parabolicCylinder d (1 / 2)))⁻¹).toReal :=
    ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκdef]; exact ENNReal.toReal_nonneg
  have hκ : ENNReal.ofReal κ = (volume (parabolicCylinder d (1 / 2)))⁻¹ := by
    rw [hκdef, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hQh0)]
  obtain ⟨v1, hv1⟩ : ∃ v1 : ℝ, v1 = (volume (parabolicCylinder d 1)).toReal := ⟨_, rfl⟩
  have hv1pos : 0 < v1 := by rw [hv1]; exact ENNReal.toReal_pos hQ10 hQ1t
  obtain ⟨KE, hKE⟩ : ∃ KE : ℝ, KE = (κ * CE * v1 ^ e) ^ (1 / (2 * e)) := ⟨_, rfl⟩
  have hKE0 : 0 ≤ KE := by
    rw [hKE]
    exact Real.rpow_nonneg (mul_nonneg (mul_nonneg hκ0 hCE.le) (Real.rpow_nonneg hv1pos.le _)) _
  have hdΛ : 0 ≤ Λ := hΛ0
  refine ⟨δ, KE + CM + Λ * CM + 1, hδ, by positivity, fun a R hR2 u hu => ?_⟩
  have hR : 0 < R := by linarith
  set c := ⨍ y in parabolicCylinder d R, u.toFun y with hc
  set ρ := scalarRms volume (parabolicCylinder d R) (fun z => u.toFun z - c) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  -- Step 2: extension to the top time
  have hBRo : IsOpen (ball (0 : Vec d) R) := by
    rw [ball_eq_euclideanBall 0 hR]; exact PDE.isOpen_euclideanBall 0 R
  have hG2 := memLp_parabolicFlux hΛ1 a u (F := fun _ => 0) (fun _ => by simp)
  obtain ⟨u', hu'1, hu'2⟩ := exists_parH1Function_Ioc hBRo (neg_lt_zero.2 (pow_pos hR 2)) u
    hG2 hu
  have hsol' : IsParabolicFluxSolution (ball 0 R) (Ioc (-(R ^ 2)) 0) u'
      (fun z => (a z.1).mulVec (u'.grad z) + (fun _ => (0 : Vec d)) z) := by
    rw [hu'2]
    exact isParabolicFluxSolution_Ioc_of_Ioo hBRo.measurableSet hu'1 hu
  -- the dilation to the unit cylinder
  have hV1 : R⁻¹ • ball (0 : Vec d) R = ball 0 1 := by
    rw [inv_smul_ball_zero hR, div_self hR.ne']
  have hI1 : Ioc (R ^ 2 * -1) (R ^ 2 * 0) ⊆ Ioc (-(R ^ 2)) 0 :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hũF := isParabolicFluxSolution_dilateParH1 hR hV1 hBRo.measurableSet measurableSet_Ioc
    hI1 hsol'
  set ũ := dilateParH1 hR hV1 hI1 u' with hũ
  have hũS : IsParabolicSolution (dilateCoefficientField 0 hR a) (ball 0 1) (Ioc (-1) 0) ũ
      (fun _ => 0) := by
    have e : (fun z => R • ((fun z => (a z.1).mulVec (u'.grad z) + (fun _ => (0 : Vec d)) z)
        (cylMap 0 R 0 z))) = fun z =>
          ((dilateCoefficientField 0 hR a) z.1).mulVec (ũ.grad z) + (fun _ => (0 : Vec d)) z := by
      funext z
      rw [hũ, dilateParH1_grad, Matrix.mulVec_smul]
      simp only [add_zero]
      rfl
    unfold IsParabolicSolution
    rw [← e]
    exact hũF
  -- Step 2: the data `f`
  have hU1 : ball (0 : Vec d) (1 / 2) ⊆ ball 0 1 := fun y hy => by
    have : euclideanNorm (y - 0) < 1 / 2 := hy
    show euclideanNorm (y - 0) < 1
    linarith
  have hJ1 : Ioo (-(1 / 4) : ℝ) 0 ⊆ Ioc (-1) 0 := fun t ht => ⟨by linarith [ht.1], ht.2.le⟩
  have hUm : MeasurableSet (ball (0 : Vec d) (1 / 2)) := by
    rw [ball_eq_euclideanBall 0 (by norm_num)]
    exact (PDE.isOpen_euclideanBall 0 _).measurableSet
  have hUt : volume (ball (0 : Vec d) (1 / 2)) ≠ ⊤ := volume_ball_ne_top' 0 _
  have hJt : volume (Ioo (-(1 / 4) : ℝ) 0) ≠ ⊤ := by simp
  set f := subConstParH1 hUm hUt hJt (PDE.Parabolic.NashLower.restrictParH1 hU1 hJ1 ũ) c
    with hf
  have hfgrad : ∀ z, f.grad z = R • u.grad (cylMap 0 R 0 z) := fun z => by
    rw [← hu'2]; rfl
  have hGa : ∀ z, (a (R • z.1)).mulVec (f.grad z) =
      ((dilateCoefficientField 0 hR a) z.1).mulVec (f.grad z) + (fun _ => (0 : Vec d)) z := by
    intro z
    simp only [add_zero]
    show (a.field (R • z.1)).mulVec _ = (a.field (0 + R • z.1)).mulVec _
    rw [zero_add]
  have hfF : IsParabolicFluxSolution (ball 0 (1 / 2)) (Ioo (-(1 / 4)) 0) f
      (fun z => (a (R • z.1)).mulVec (f.grad z)) := by
    have h2 := isParabolicFluxSolution_subConstParH1 hUm hUt hJt
      (isParabolicFluxSolution_restrict hU1 hJ1 hũS) c
    rw [show (fun z => (a (R • z.1)).mulVec (f.grad z)) = fun z =>
      ((dilateCoefficientField 0 hR a) z.1).mulVec (f.grad z) + (fun _ => (0 : Vec d)) z from
        funext hGa]
    exact h2
  -- sets and measures
  set S := ball (0 : Vec d) (1 / 2) ×ˢ Ioo (-(1 / 4) : ℝ) 0 with hS
  have hSc12 : ball (0 : Vec d) (1 / 2) ×ˢ Ioc (-(1 / 4) : ℝ) 0 = parabolicCylinder d (1 / 2) := by
    unfold parabolicCylinder; norm_num
  have hS0 : volume S ≠ 0 := by rw [hS, volume_prod_Ioo_eq_Ioc, hSc12]; exact hQh0
  have hSt : volume S ≠ ⊤ := by rw [hS, volume_prod_Ioo_eq_Ioc, hSc12]; exact hQht
  have hSR : cylMap 0 R 0 '' (ball (0 : Vec d) (1 / 2) ×ˢ Ioc (-(1 / 4) : ℝ) 0) =
      parabolicCylinder d (R / 2) := by
    rw [cylMap_image_ball_prod_Ioc hR]
    have e1 : R * (1 / 2) = R / 2 := by ring
    have e2 : R ^ 2 * -(1 / 4) = -(R / 2) ^ 2 := by ring
    rw [e1, e2, mul_zero]
    rfl
  have hQ1R : cylMap 0 R 0 '' parabolicCylinder d 1 = parabolicCylinder d R := by
    unfold parabolicCylinder
    rw [cylMap_image_ball_prod_Ioc hR, mul_one]
    have e2 : R ^ 2 * -1 ^ 2 = -R ^ 2 := by ring
    rw [e2, mul_zero]
  set p := ENNReal.ofReal (2 + δ) with hp
  -- the gradient term
  have hgradle : spaceTimeMeanLpNorm S p (fun z => euclideanNorm (f.grad z)) ≤
      ENNReal.ofReal (CM * ρ) := by
    have e : (fun z => euclideanNorm (f.grad z)) =
        R • fun z => euclideanNorm (u.grad (cylMap 0 R 0 z)) := by
      funext z
      rw [hfgrad, euclideanNorm_smul_abs, abs_of_pos hR, Pi.smul_apply, smul_eq_mul]
    have h1 : spaceTimeMeanLpNorm S p (fun z => euclideanNorm (f.grad z)) =
        ENNReal.ofReal R * spaceTimeMeanLpNorm (parabolicCylinder d (R / 2)) p
          (fun z => euclideanNorm (u.grad z)) := by
      rw [hS, spaceTimeMeanLpNorm_prod_Ioo, ← hSR,
        ← spaceTimeMeanLpNorm_comp_cylMap hR, e]
      unfold spaceTimeMeanLpNorm
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hR.le]
    rw [h1]
    calc ENNReal.ofReal R * spaceTimeMeanLpNorm (parabolicCylinder d (R / 2)) p
          (fun z => euclideanNorm (u.grad z))
        ≤ ENNReal.ofReal R * spaceTimeMeanLpNorm (parabolicCylinder d (R / 2))
          (ENNReal.ofReal (2 + δM)) (fun z => euclideanNorm (u.grad z)) :=
          mul_le_mul_right (spaceTimeMeanLpNorm_mono_exponent _
            (ENNReal.ofReal_le_ofReal (by linarith)) _) _
      _ ≤ ENNReal.ofReal R * ENNReal.ofReal (CM / R * ρ) :=
          mul_le_mul_right (hMey a R hR u hu) _
      _ = ENNReal.ofReal (CM * ρ) := by
          rw [← ENNReal.ofReal_mul hR.le, div_mul_eq_mul_div, mul_div_assoc',
            mul_div_cancel_left₀ _ hR.ne']
  -- the flux term
  have hGcoord : ∀ i, MemLp (fun z => (a (R • z.1)).mulVec (f.grad z) i) 2
      (volume.restrict S) := fun i => by
    have h := memLp_parabolicFlux hΛ1 (dilateCoefficientField 0 hR a) f (F := fun _ => 0)
      (fun _ => by simp) i
    refine (memLp_congr_ae (Eventually.of_forall fun z => ?_)).1 h
    rw [hGa z]
  have hGle : spaceTimeMeanLpNorm S p (fun z => euclideanNorm ((a (R • z.1)).mulVec (f.grad z)))
      ≤ ENNReal.ofReal Λ *
        spaceTimeMeanLpNorm S p (fun z => euclideanNorm (f.grad z)) := by
    unfold spaceTimeMeanLpNorm
    rw [← Real.enorm_eq_ofReal hdΛ, ← eLpNorm_const_smul]
    refine eLpNorm_mono_real ((aestronglyMeasurable_euclideanNorm_of_coord_prod fun i =>
      (hGcoord i).aestronglyMeasurable).smul_measure _) fun z => ?_
    have hn : 0 ≤ euclideanNorm ((a (R • z.1)).mulVec (f.grad z)) := Real.sqrt_nonneg _
    rw [Real.norm_of_nonneg hn, Pi.smul_apply, smul_eq_mul]
    exact euclideanNorm_coefficient_mulVec_le a hΛ0 _ _
  -- the term `f`: the mean square of `ũ - c` on `Q_1`
  have hρ1 : scalarRms volume (parabolicCylinder d 1) (fun z => ũ.toFun z - c) = ρ := by
    have h1 : scalarRms volume (parabolicCylinder d 1) (fun z => ũ.toFun z - c) =
        scalarRms volume (parabolicCylinder d R) (fun z => u'.toFun z - c) := by
      rw [← hQ1R]
      exact scalarRms_comp_cylMap hR _ (fun z => u'.toFun z - c)
    rw [h1, hρ]
    exact scalarRms_congr_ae_prod ((ae_restrict_prod_Ioc_ne hBRo.measurableSet (-R ^ 2) 0).mono
      fun z hz => by simp only [hu'1 z hz])
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = ∫ z in parabolicCylinder d 1, (ũ.toFun z - c) ^ 2 :=
    ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hMdef]; exact integral_nonneg fun _ => sq_nonneg _
  have hρsq : ρ ^ 2 = v1⁻¹ * M := by
    have hA : (⨍ z in parabolicCylinder d 1, (ũ.toFun z - c) ^ 2) = v1⁻¹ * M := by
      rw [setAverage_eq, smul_eq_mul, measureReal_def, ← hv1, ← hMdef]
    rw [← hρ1]
    simp only [scalarRms]
    rw [hA, Real.sq_sqrt (mul_nonneg (inv_nonneg.2 hv1pos.le) hM0)]
  have hMv : M = v1 * ρ ^ 2 := by
    rw [hρsq, ← mul_assoc, mul_inv_cancel₀ hv1pos.ne', one_mul]
  -- the interior `L^{2+4/d}` bound at the unit scale
  obtain ⟨-, hlint⟩ := hLp (dilateCoefficientField 0 hR a) (Ioc (-1) 0) measurableSet_Ioc
    subset_rfl ũ hũS c
  rw [← hMdef, mul_div_assoc, ← he, hMv] at hlint
  have hvρ : 0 ≤ v1 * ρ ^ 2 := mul_nonneg hv1pos.le (sq_nonneg ρ)
  have hlint' : ∫⁻ z in parabolicCylinder d (1 / 2), ENNReal.ofReal |f.toFun z| ^ (2 * e) ≤
      ENNReal.ofReal (CE * (v1 * ρ ^ 2) ^ e) := by
    rw [ENNReal.ofReal_mul hCE.le, ← ENNReal.ofReal_rpow_of_nonneg hvρ he0.le]
    exact hlint
  have hfle : spaceTimeMeanLpNorm S p f.toFun ≤ ENNReal.ofReal (KE * ρ) := by
    have hm : AEStronglyMeasurable f.toFun
        (volume.restrict (parabolicCylinder d (1 / 2))) := by
      have := f.memL2.aestronglyMeasurable
      rwa [restrict_prod_Ioo_eq_Ioc, hSc12] at this
    rw [hS, spaceTimeMeanLpNorm_prod_Ioo, hSc12]
    calc spaceTimeMeanLpNorm (parabolicCylinder d (1 / 2)) p f.toFun
        ≤ spaceTimeMeanLpNorm (parabolicCylinder d (1 / 2)) (ENNReal.ofReal (2 * e)) f.toFun :=
          spaceTimeMeanLpNorm_mono_exponent _ (ENNReal.ofReal_le_ofReal hδq) _
      _ ≤ ((volume (parabolicCylinder d (1 / 2)))⁻¹ *
            ENNReal.ofReal (CE * (v1 * ρ ^ 2) ^ e)) ^ (1 / (2 * e)) :=
          spaceTimeMeanLpNorm_le_of_lintegral_le hm (by linarith) hlint'
      _ = ENNReal.ofReal (KE * ρ) := by
          rw [← hκ, ← ENNReal.ofReal_mul hκ0, ENNReal.ofReal_rpow_of_nonneg
            (mul_nonneg hκ0 (mul_nonneg hCE.le (Real.rpow_nonneg hvρ e)))
            (one_div_pos.2 (by linarith)).le, ← mul_assoc,
            rpow_mul_sq_rpow_one_div (mul_nonneg hκ0 hCE.le) hv1pos.le hρ0 he0, ← hKE]
  -- `L^{2+δ}` membership
  have hcoord : ∀ (g : Vec d × ℝ → Vec d) (i : Fin d) (z : Vec d × ℝ),
      ‖g z i‖ ≤ ‖euclideanNorm (g z)‖ := fun g i z => by
    have hn : 0 ≤ euclideanNorm (g z) := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hn]
    exact abs_coord_le_euclideanNorm _ i
  have hgn : MemLp (fun z => euclideanNorm (f.grad z)) p (volume.restrict S) :=
    memLp_of_spaceTimeMeanLpNorm_ne_top hS0 hSt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hgradle)
  have hGn : MemLp (fun z => euclideanNorm ((a (R • z.1)).mulVec (f.grad z))) p
      (volume.restrict S) :=
    memLp_of_spaceTimeMeanLpNorm_ne_top hS0 hSt
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hgradle)) hGle)
  refine ⟨f, ⟨memLp_of_spaceTimeMeanLpNorm_ne_top hS0 hSt
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfle),
    fun i => hgn.of_le (f.gradMemL2 i).aestronglyMeasurable
      (Eventually.of_forall fun z => hcoord f.grad i z),
    fun i => hGn.of_le (hGcoord i).aestronglyMeasurable
      (Eventually.of_forall fun z => hcoord (fun z => (a (R • z.1)).mulVec (f.grad z)) i z),
    hfF⟩, ?_, ?_⟩
  · -- the norm of the data
    unfold parabolicSobolevNorm
    calc _ ≤ ENNReal.ofReal (KE * ρ) + ENNReal.ofReal (CM * ρ) +
          ENNReal.ofReal Λ * ENNReal.ofReal (CM * ρ) :=
          add_le_add (add_le_add hfle hgradle) (hGle.trans (mul_le_mul_right hgradle _))
      _ ≤ ENNReal.ofReal ((KE + CM + Λ * CM + 1) * ρ) := by
          rw [← ENNReal.ofReal_mul hdΛ, ← ENNReal.ofReal_add (mul_nonneg hKE0 hρ0)
            (mul_nonneg hCM.le hρ0), ← ENNReal.ofReal_add
            (add_nonneg (mul_nonneg hKE0 hρ0) (mul_nonneg hCM.le hρ0))
            (mul_nonneg hdΛ (mul_nonneg hCM.le hρ0))]
          exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · -- Step 3: back to the scale `R`
    intro A ū hū
    obtain ⟨w, hw, hwv⟩ := exists_dilate_back_solution hR ū hū c
    refine ⟨w, hw, le_of_eq ?_⟩
    have hΨ : cylMap 0 R⁻¹ 0 '' parabolicCylinder d (R / 2) =
        ball (0 : Vec d) (1 / 2) ×ˢ Ioc (-(1 / 4) : ℝ) 0 := by
      unfold parabolicCylinder
      rw [cylMap_image_ball_prod_Ioc (inv_pos.2 hR)]
      have e1 : R⁻¹ * (R / 2) = 1 / 2 := by rw [mul_div_assoc', inv_mul_cancel₀ hR.ne']
      have e2 : R⁻¹ ^ 2 * -(R / 2) ^ 2 = -(1 / 4) := by
        rw [mul_neg, ← mul_pow, e1]; norm_num
      rw [e1, e2, mul_zero]
    have hBR2 : MeasurableSet (ball (0 : Vec d) (R / 2)) := by
      rw [ball_eq_euclideanBall 0 (by positivity)]
      exact (PDE.isOpen_euclideanBall 0 _).measurableSet
    rw [hS, scalarRms_prod_Ioo, ← hΨ, ← scalarRms_comp_cylMap (inv_pos.2 hR)]
    refine scalarRms_congr_ae_prod ((ae_restrict_prod_Ioc_ne hBR2 (-(R / 2) ^ 2) 0).mono
      fun z hz => ?_)
    have hΦΨ : cylMap 0 R 0 (cylMap 0 R⁻¹ 0 z) = z := by
      rw [cylMap_apply, cylMap_apply]
      refine Prod.ext ?_ ?_
      · simp [smul_smul, hR.ne']
      · simp only [zero_add]
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hR.ne', one_pow, one_mul]
    have hf' : f.toFun (cylMap 0 R⁻¹ 0 z) = u.toFun z - c := by
      show u'.toFun (cylMap 0 R 0 (cylMap 0 R⁻¹ 0 z)) - c = _
      rw [hΦΨ, hu'1 z hz]
    simp only [hf', hwv z hz]
    ring

/-- **The caloric approximation** (the parabolic form of Proposition 3.2, see
`CaloricApproximation.lean`): from Theorem 8.3, the interior parabolic Meyers estimate and the
existence for the Cauchy–Dirichlet problem. -/
theorem section_8_3_caloric_approximation_of (h83 : theorem_8_3_random_statement)
    (hM : interior_parabolic_meyers_statement) (hCD : cauchy_dirichlet_existence_statement) :
    section_8_3_caloric_approximation_statement :=
  section_8_3_caloric_approximation_of_scale_reduction h83 hCD (caloric_scale_reduction hM)

end QSH
