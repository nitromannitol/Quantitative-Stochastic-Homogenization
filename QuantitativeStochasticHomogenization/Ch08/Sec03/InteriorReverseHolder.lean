import QuantitativeStochasticHomogenization.Ch08.Sec03.InteriorParabolicCaccioppoli
import QuantitativeStochasticHomogenization.Ch08.Sec02.ParabolicSobolevPoincare
import QuantitativeStochasticHomogenization.Ch08.Sec02.ParabolicGehring
import QuantitativeStochasticHomogenization.Ch08.Sec02.GlobalMeyersReverseHolder
import QuantitativeStochasticHomogenization.Ch04.Sec01.GramSpace

/-!
# The interior reverse Hölder inequality on truncated cylinders

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.3, the interior parabolic Meyers estimate (the parabolic form of Theorem C.1), step C:
the reverse Hölder inequality with an absorbed term. For a weak solution of
`∂ₜu - ∇·(a∇u) = ∇·F` and the truncated centered cylinders
`D_ρ(z) = C_ρ(z) ∩ {t ≤ 0}`, `C_ρ(z) = B_ρ(x) × (t - ρ², t + ρ²)`, `t ≤ 0`, every `θ₀ > 0` has a
`K(θ₀, d, Λ)` with
`‖∇u‖_{L̲²(D_r(z))} ≤ θ₀ ‖∇u‖_{L̲²(D_{5r}(z))} + K (‖∇u‖_{L̲^q(D_{5r}(z))} + ‖F‖_{L̲²(D_{5r}(z))})`,
`q = 2d/(d+2)` (`lowerSobolevExponent`), whenever `D_{5r}(z)` lies in the domain of the solution
(`parabolicInteriorReverseHolder_truncated`). This is the hypothesis of the local parabolic Gehring
lemma on truncated cylinders, with `L = 5`.

Up to null sets `D_ρ(z)` is the box `B_ρ(x) × (t - ρ², T_ρ]`, `T_ρ = min(t + ρ², 0)`
(`truncatedBox`). The proof is the proof of Theorem C.1's reverse Hölder inequality, in the form of
Giaquinta and Struwe:
* Lemma 8.1 on `B_r(x) × (t - r², T_r]` (`parabolicCaccioppoli_energy_cylinderIoc`) bounds
  `∫|∇u|²` by `r⁻² ∫(u - c)²` on `B_{2r}(x) × J`, `J = (t - 4r², T_r]`, plus `∫|F|²`;
* the constant `c` is that of the slice Sobolev–Poincaré inequality on
  `P = B_{5r}(x) × (T_r - 25r², T_r]` (`exists_parabolicSobolevPoincare_slice`), which bounds
  `‖u(τ) - c‖_{L̲²(B_{5r})}` by `r ‖∇u(τ)‖_{L̲^q(B_{5r})} + r ⨍_P |a∇u + F|` for almost every `τ`;
* Lemma 8.1 on `B_{2r}(x) × J` bounds every slice `∫_{B_{2r}} (u(τ) - c)²`, `τ ∈ J`, and the
  slice inequality bounds the right side by `∫_P |∇u|²` and `∫_P |F|²`;
* the interpolation of Giaquinta and Struwe (`setAverage_sq_le_of_slice_bound`) between the slice
  bound and the Sobolev–Poincaré inequality gives the absorbed term `θ ⨍|∇u|²`.

The cylinders are closed at the top: the solution is assumed on a time set containing
`(t - 25r², T_{5r}]`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Normalized norms as real numbers -/

/-- The normalized `L^s` norm `(|V|⁻¹ ∫_V |h|^s)^{1/s}` of a function with `|h|^s` integrable. -/
theorem eLpNorm_normalized_eq_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α} {V : Set α}
    (hV0 : μ V ≠ 0) (hVt : μ V ≠ ⊤) {s : ℝ} (hs : 0 < s) {h : α → ℝ}
    (hh : AEStronglyMeasurable h (μ.restrict V)) (hint : IntegrableOn (fun x => |h x| ^ s) V μ) :
    eLpNorm h (ENNReal.ofReal s) ((μ V)⁻¹ • μ.restrict V) =
      ENNReal.ofReal (((μ.real V)⁻¹ * ∫ x in V, |h x| ^ s ∂μ) ^ (1 / s)) := by
  have hh' : AEStronglyMeasurable h ((μ V)⁻¹ • μ.restrict V) := hh.smul_measure _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hs) ENNReal.ofReal_ne_top hh',
    ENNReal.toReal_ofReal hs.le, lintegral_smul_measure, smul_eq_mul]
  have hI : ∫⁻ x in V, ‖h x‖ₑ ^ s ∂μ = ENNReal.ofReal (∫ x in V, |h x| ^ s ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => by positivity)]
    refine lintegral_congr fun x => ?_
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs.le]
  have hinv : (μ V)⁻¹ = ENNReal.ofReal (μ.real V)⁻¹ := by
    rw [measureReal_def, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hV0 hVt),
      ENNReal.ofReal_toReal hVt]
  have hI0 : 0 ≤ ∫ x in V, |h x| ^ s ∂μ := integral_nonneg fun x => by positivity
  rw [hI, hinv, ← ENNReal.ofReal_mul (inv_nonneg.mpr measureReal_nonneg),
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (inv_nonneg.mpr measureReal_nonneg) hI0)
      (by positivity)]

/-- **Comparison of normalized norms**: `‖h‖_{L̲^p(V)} ≤ ‖h‖_{L̲^s(V)}` for `0 < p ≤ s`. -/
theorem normalized_rpow_mean_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {V : Set α}
    (hV0 : μ V ≠ 0) (hVt : μ V ≠ ⊤) {p s : ℝ} (hp : 0 < p) (hps : p ≤ s) {h : α → ℝ}
    (hh : AEStronglyMeasurable h (μ.restrict V)) (hintp : IntegrableOn (fun x => |h x| ^ p) V μ)
    (hints : IntegrableOn (fun x => |h x| ^ s) V μ) :
    ((μ.real V)⁻¹ * ∫ x in V, |h x| ^ p ∂μ) ^ (1 / p) ≤
      ((μ.real V)⁻¹ * ∫ x in V, |h x| ^ s ∂μ) ^ (1 / s) := by
  have hs : 0 < s := hp.trans_le hps
  have hh' : AEStronglyMeasurable h ((μ V)⁻¹ • μ.restrict V) := hh.smul_measure _
  have key := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hps) hh'
  have huniv : ((μ V)⁻¹ • μ.restrict V) univ = 1 := by
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hV0 hVt]
  rw [huniv, ENNReal.one_rpow, mul_one, eLpNorm_normalized_eq_ofReal hV0 hVt hp hh hintp,
    eLpNorm_normalized_eq_ofReal hV0 hVt hs hh hints] at key
  have hI0 : 0 ≤ ∫ x in V, |h x| ^ s ∂μ := integral_nonneg fun x => by positivity
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg
    (mul_nonneg (inv_nonneg.mpr measureReal_nonneg) hI0) _)).1 key

/-- The normalized norm on a ball as a real number. -/
theorem eLpMeanNormOn_eq_ofReal {B : Set (Vec d)} (hB0 : volume B ≠ 0) (hBt : volume B ≠ ⊤)
    {s : ℝ} (hs : 0 < s) {h : Vec d → ℝ} (hh : AEStronglyMeasurable h (volume.restrict B))
    (hint : IntegrableOn (fun y => |h y| ^ s) B) :
    PDE.eLpMeanNormOn B (ENNReal.ofReal s) h =
      ENNReal.ofReal (((volume.real B)⁻¹ * ∫ y in B, |h y| ^ s) ^ (1 / s)) := by
  unfold PDE.eLpMeanNormOn PDE.normalizedVolumeOn PDE.volumeOn
  exact eLpNorm_normalized_eq_ofReal hB0 hBt hs hh hint

/-- The normalized space-time norm as a real number. -/
theorem spaceTimeMeanLpNorm_eq_ofReal {V : Set (Vec d × ℝ)} (hV0 : volume V ≠ 0)
    (hVt : volume V ≠ ⊤) {s : ℝ} (hs : 0 < s) {h : Vec d × ℝ → ℝ}
    (hh : AEStronglyMeasurable h (volume.restrict V))
    (hint : IntegrableOn (fun x => |h x| ^ s) V) :
    spaceTimeMeanLpNorm V (ENNReal.ofReal s) h =
      ENNReal.ofReal (((volume.real V)⁻¹ * ∫ x in V, |h x| ^ s) ^ (1 / s)) :=
  eLpNorm_normalized_eq_ofReal hV0 hVt hs hh hint

/-- `|v|^2 = v²` with the real power. -/
theorem abs_rpow_two_eq (v : ℝ) : |v| ^ (2 : ℝ) = v ^ 2 := by
  rw [Real.rpow_two, sq_abs]

/-- `||ξ||^2 = |ξ|²` with the real power. -/
theorem abs_euclideanNorm_rpow_two (ξ : Vec d) : |euclideanNorm ξ| ^ (2 : ℝ) = euclideanSq ξ := by
  rw [abs_rpow_two_eq]
  exact Real.sq_sqrt (euclideanSq_nonneg_coords _)

/-- The integrability of `|h|^s` from `h ∈ L²`, for `0 < s ≤ 2` on a set of finite measure. -/
theorem integrableOn_abs_rpow_of_memLp_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {V : Set α} (hVt : μ V ≠ ⊤) {h : α → ℝ} (hh : MemLp h 2 (μ.restrict V)) {s : ℝ} (hs : 0 < s)
    (hs2 : s ≤ 2) : IntegrableOn (fun x => |h x| ^ s) V μ := by
  have : IsFiniteMeasure (μ.restrict V) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hVt.lt_top⟩
  have hp : MemLp h (ENNReal.ofReal s) (μ.restrict V) :=
    hh.mono_exponent (by simpa using (ENNReal.ofReal_le_ofReal hs2))
  have := hp.integrable_norm_rpow (by simpa using hs) ENNReal.ofReal_ne_top
  have h2 : Integrable (fun x => |h x| ^ s) (μ.restrict V) := by
    simpa [ENNReal.toReal_ofReal hs.le, Real.norm_eq_abs] using this
  exact h2

/-- The Euclidean norm of a vector field with square integrable coordinates is square integrable
(any measure space). -/
theorem memLp_euclideanNorm_of_coord_any {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {G : α → Vec d} (hG : ∀ i, MemLp (fun x => G x i) 2 μ) :
    MemLp (fun x => euclideanNorm (G x)) 2 μ :=
  PDE.MeyersRH.memLp_vecEuclideanNorm_of_coord hG

/-! ## Fubini on boxes -/

/-! ## The boxes -/

/-- The box `B_ρ(x) × (t - ρ², min(t + ρ², 0)]`, equal up to a null set to the truncated centered
cylinder `C_ρ(x, t) ∩ {s ≤ 0}`. -/
def truncatedBox (x : Vec d) (t ρ : ℝ) : Set (Vec d × ℝ) :=
  ball x ρ ×ˢ Ioc (t - ρ ^ 2) (min (t + ρ ^ 2) 0)

theorem ball_subset_ball_of_le' (x : Vec d) {ρ R : ℝ} (h : ρ ≤ R) : ball x ρ ⊆ ball x R :=
  fun _ hy => lt_of_lt_of_le hy h

theorem volume_real_ball_prod_Ioc (x : Vec d) (ρ : ℝ) {a b : ℝ} (hab : a ≤ b) :
    volume.real (ball x ρ ×ˢ Ioc a b) = volume.real (ball x ρ) * (b - a) := by
  rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
    ← measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]

theorem volume_ball_prod_Ioc_ne_top (x : Vec d) (ρ a b : ℝ) :
    volume (ball x ρ ×ˢ Ioc a b) ≠ ⊤ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top (volume_ball_lt_top x ρ).ne measure_Ioc_lt_top.ne

theorem volume_ball_prod_Ioc_ne_zero (x : Vec d) {ρ a b : ℝ} (hρ : 0 < ρ) (hab : a < b) :
    volume (ball x ρ ×ˢ Ioc a b) ≠ 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
  exact mul_ne_zero (volume_ball_pos x hρ).ne' (by simpa using hab)

theorem measurableSet_ball_prod_Ioc (x : Vec d) (ρ a b : ℝ) :
    MeasurableSet (ball x ρ ×ˢ Ioc a b) :=
  (measurableSet_ball' x ρ).prod measurableSet_Ioc

/-- `D_ρ(z) = C_ρ(z) ∩ {s ≤ 0}` is the box `truncatedBox` up to a null set. -/
theorem truncatedCylinder_ae_eq_truncatedBox (z : Vec d × ℝ) (ρ : ℝ) :
    centeredCylinder z ρ ∩ {w | w.2 ≤ 0} =ᵐ[volume] truncatedBox z.1 z.2 ρ := by
  have hset : centeredCylinder z ρ ∩ {w | w.2 ≤ 0} =
      ball z.1 ρ ×ˢ (Ioo (z.2 - ρ ^ 2) (z.2 + ρ ^ 2) ∩ Iic 0) := by
    ext w
    simp only [centeredCylinder, mem_inter_iff, mem_prod, mem_ofPred_eq, mem_Iic]
    tauto
  have h1 : Ioo (z.2 - ρ ^ 2) (min (z.2 + ρ ^ 2) 0) ⊆ Ioo (z.2 - ρ ^ 2) (z.2 + ρ ^ 2) ∩ Iic 0 :=
    fun s hs => ⟨⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩,
      (hs.2.trans_le (min_le_right _ _)).le⟩
  have h2 : Ioo (z.2 - ρ ^ 2) (z.2 + ρ ^ 2) ∩ Iic 0 ⊆ Ioc (z.2 - ρ ^ 2) (min (z.2 + ρ ^ 2) 0) :=
    fun s hs => ⟨hs.1.1, le_min hs.1.2.le hs.2⟩
  have htime : Ioo (z.2 - ρ ^ 2) (z.2 + ρ ^ 2) ∩ Iic 0 =ᵐ[volume]
      Ioc (z.2 - ρ ^ 2) (min (z.2 + ρ ^ 2) 0) :=
    (h2.eventuallyLE).antisymm ((Ioo_ae_eq_Ioc (μ := volume)).symm.le.trans h1.eventuallyLE)
  rw [hset, truncatedBox, Measure.volume_eq_prod]
  exact Measure.set_prod_ae_eq (EventuallyEq.refl _ _) htime

/-- The normalized norm on `D_ρ(z)` is the normalized norm on the box. -/
theorem spaceTimeMeanLpNorm_truncatedCylinder (z : Vec d × ℝ) (ρ : ℝ) (p : ℝ≥0∞)
    (g : Vec d × ℝ → ℝ) :
    spaceTimeMeanLpNorm (centeredCylinder z ρ ∩ {w | w.2 ≤ 0}) p g =
      spaceTimeMeanLpNorm (truncatedBox z.1 z.2 ρ) p g := by
  have h := truncatedCylinder_ae_eq_truncatedBox z ρ
  rw [spaceTimeMeanLpNorm, spaceTimeMeanLpNorm, measure_congr h, Measure.restrict_congr_set h]

theorem euclideanNorm_nonneg_rh (ξ : Vec d) : 0 ≤ euclideanNorm ξ := Real.sqrt_nonneg _

theorem abs_euclideanNorm_rh (ξ : Vec d) : |euclideanNorm ξ| = euclideanNorm ξ :=
  abs_of_nonneg (euclideanNorm_nonneg_rh ξ)

/-- The sup norm of a vector is at most its Euclidean norm. -/
theorem norm_le_euclideanNorm_rh (ξ : Vec d) : ‖ξ‖ ≤ euclideanNorm ξ :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
    rw [Real.norm_eq_abs]
    exact coordinate_abs_le_euclideanNorm ξ i

/-- `|a ξ| ≤ Λ |ξ|`. -/
theorem euclideanNorm_coefficient_mulVec_le_ir {Λ : ℝ} (hΛ : 0 ≤ Λ) (a : CoefficientField d Λ)
    (x ξ : Vec d) : euclideanNorm ((a x).mulVec ξ) ≤ Λ * euclideanNorm ξ := by
  have h := euclideanSq_mulVec_le a x ξ
  unfold euclideanNorm
  calc Real.sqrt (euclideanSq ((a x).mulVec ξ)) ≤ Real.sqrt (Λ ^ 2 * euclideanSq ξ) :=
        Real.sqrt_le_sqrt h
    _ = Λ * Real.sqrt (euclideanSq ξ) := by
        rw [Real.sqrt_mul (sq_nonneg Λ), Real.sqrt_sq hΛ]

/-- `|V|⁻¹ I_V ≤ 2 |W|⁻¹ I_W` for `V ⊆ W` with `|W| ≤ 2|V|` and `I_V ≤ I_W`. -/
theorem inv_mul_le_two_inv_mul {VP VD IP ID : ℝ} (hVP : 0 < VP) (hVD1 : VP ≤ VD)
    (hVD2 : VD ≤ 2 * VP) (hIP : 0 ≤ IP) (hID : IP ≤ ID) :
    VP⁻¹ * IP ≤ 2 * (VD⁻¹ * ID) := by
  have hVD : 0 < VD := hVP.trans_le hVD1
  rw [← div_eq_inv_mul, ← div_eq_inv_mul, div_le_iff₀ hVP]
  have h1 : ID / VD * VD = ID := div_mul_cancel₀ ID hVD.ne'
  have h2 : 0 ≤ ID / VD := div_nonneg (hIP.trans hID) hVD.le
  nlinarith

/-! ## The reverse Hölder inequality on boxes -/

/-- **The slice inequality in real form**: from the slice Sobolev–Poincaré inequality on `B_ρ(x)`
at almost every time, `‖w(τ)‖_{L̲²(B_ρ)} ≤ A ‖g(τ)‖_{L̲^q(B_ρ)} + A m`, with real averages; also
`∫_{B_ρ'} |w(τ)|² ≤ ∫_{B_ρ} |w(τ)|²` and `‖g(τ)‖_{L̲^q} ≤ ‖g(τ)‖_{L̲²}`. -/
theorem ae_slice_bounds_ir {x : Vec d} {ρ ρ' : ℝ} {Jp : Set ℝ}
    {w g : Vec d × ℝ → ℝ} {φ' φ ψ2 ψq : ℝ → ℝ} {ω q A m : ℝ}
    (hφ' : φ' = fun τ => ∫ y in ball x ρ', |w (y, τ)| ^ (2 : ℝ))
    (hφ : φ = fun τ => ∫ y in ball x ρ, |w (y, τ)| ^ (2 : ℝ))
    (hψ2 : ψ2 = fun τ => ∫ y in ball x ρ, |g (y, τ)| ^ (2 : ℝ))
    (hψq : ψq = fun τ => ∫ y in ball x ρ, |g (y, τ)| ^ q)
    (hω : ω = volume.real (ball x ρ)) (hρ : 0 < ρ) (hρ' : ρ' ≤ ρ)
    (hq0 : 0 < q) (hq2 : q ≤ 2) (hA0 : 0 ≤ A) (hm0 : 0 ≤ m)
    (hc : ∀ᵐ τ ∂(volume.restrict Jp),
      PDE.eLpMeanNormOn (ball x ρ) 2 (fun y => w (y, τ)) ≤
        ENNReal.ofReal A * PDE.eLpMeanNormOn (ball x ρ) (ENNReal.ofReal q) (fun y => g (y, τ)) +
          ENNReal.ofReal (A * m))
    (hslu : ∀ᵐ τ ∂(volume.restrict Jp), MemLp (fun y => w (y, τ)) 2 (volume.restrict (ball x ρ)))
    (hslg : ∀ᵐ τ ∂(volume.restrict Jp), MemLp (fun y => g (y, τ)) 2 (volume.restrict (ball x ρ))) :
    ∀ᵐ τ ∂(volume.restrict Jp),
      φ' τ ≤ φ τ ∧
      Real.sqrt (ω⁻¹ * φ τ) ≤ A * (ω⁻¹ * ψq τ) ^ (1 / q) + A * m ∧
      (ω⁻¹ * ψq τ) ^ (1 / q) ≤ Real.sqrt (ω⁻¹ * ψ2 τ) := by
  subst hφ' hφ hψ2 hψq hω
  beta_reduce
  have hB0 : volume (ball x ρ) ≠ 0 := (volume_ball_pos x hρ).ne'
  have hBt : volume (ball x ρ) ≠ ⊤ := (volume_ball_lt_top x _).ne
  filter_upwards [hc, hslu, hslg] with τ hτ hu hg
  have iu : IntegrableOn (fun y => |w (y, τ)| ^ (2 : ℝ)) (ball x ρ) :=
    integrableOn_abs_rpow_of_memLp_two hBt hu two_pos le_rfl
  have ig2' : IntegrableOn (fun y => |g (y, τ)| ^ (2 : ℝ))
      (ball x ρ) := integrableOn_abs_rpow_of_memLp_two hBt hg two_pos le_rfl
  have igq' : IntegrableOn (fun y => |g (y, τ)| ^ q) (ball x ρ) :=
    integrableOn_abs_rpow_of_memLp_two hBt hg hq0 hq2
  refine ⟨?_, ?_, ?_⟩
  · exact setIntegral_mono_set iu (Eventually.of_forall fun _ => by positivity)
      (Eventually.of_forall (ball_subset_ball_of_le' x hρ'))
  · have e1 := eLpMeanNormOn_eq_ofReal hB0 hBt two_pos hu.aestronglyMeasurable iu
    have e2 := eLpMeanNormOn_eq_ofReal hB0 hBt hq0 hg.aestronglyMeasurable igq'
    have hyq0 : 0 ≤ ((volume.real (ball x ρ))⁻¹ *
        ∫ y in ball x ρ, |g (y, τ)| ^ q) ^ (1 / q) :=
      Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
        (integral_nonneg fun _ => by positivity)) _
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, e1, e2, ← ENNReal.ofReal_mul hA0,
      ← ENNReal.ofReal_add (mul_nonneg hA0 hyq0) (mul_nonneg hA0 hm0)] at hτ
    rw [Real.sqrt_eq_rpow]
    exact (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (mul_nonneg hA0 hyq0) (mul_nonneg hA0 hm0))).1 hτ
  · rw [Real.sqrt_eq_rpow]
    exact normalized_rpow_mean_le hB0 hBt hq0 hq2 hg.aestronglyMeasurable igq' ig2'

/-- **The slice inequality integrated in time**: if at almost every `τ ∈ J`,
`√(ω⁻¹ φ(τ)) ≤ A b(τ) + A m` and `b(τ) ≤ √(ω⁻¹ ψ(τ))`, then
`∫_J φ ≤ 2 A² ∫_J ψ + 2 ω A² m² |J|`. -/
theorem setIntegral_le_of_ae_slice_ir {J : Set ℝ} (hJt : volume J ≠ ⊤) {φ ψ b : ℝ → ℝ} {A m ω : ℝ}
    (hω : 0 < ω) (hA0 : 0 ≤ A) (hm0 : 0 ≤ m) (hφ0 : ∀ τ, 0 ≤ φ τ) (hψ0 : ∀ τ, 0 ≤ ψ τ) (hφi : IntegrableOn φ J)
    (hψi : IntegrableOn ψ J)
    (h : ∀ᵐ τ ∂(volume.restrict J),
      Real.sqrt (ω⁻¹ * φ τ) ≤ A * b τ + A * m ∧ b τ ≤ Real.sqrt (ω⁻¹ * ψ τ)) :
    ∫ τ in J, φ τ ≤ 2 * A ^ 2 * (∫ τ in J, ψ τ) + 2 * ω * A ^ 2 * m ^ 2 * volume.real J := by
  have hωi : 0 ≤ ω⁻¹ := inv_nonneg.mpr hω.le
  have hωne : ω * ω⁻¹ = 1 := mul_inv_cancel₀ hω.ne'
  have hpt : ∀ᵐ τ ∂(volume.restrict J), φ τ ≤ 2 * A ^ 2 * ψ τ + 2 * ω * A ^ 2 * m ^ 2 := by
    filter_upwards [h] with τ hτ
    obtain ⟨hsp, hjen⟩ := hτ
    have hs5 : 0 ≤ Real.sqrt (ω⁻¹ * φ τ) := Real.sqrt_nonneg _
    have hs2 : 0 ≤ Real.sqrt (ω⁻¹ * ψ τ) := Real.sqrt_nonneg _
    have e5 : Real.sqrt (ω⁻¹ * φ τ) ^ 2 = ω⁻¹ * φ τ := Real.sq_sqrt (mul_nonneg hωi (hφ0 τ))
    have e2 : Real.sqrt (ω⁻¹ * ψ τ) ^ 2 = ω⁻¹ * ψ τ := Real.sq_sqrt (mul_nonneg hωi (hψ0 τ))
    have h1 : Real.sqrt (ω⁻¹ * φ τ) ≤ A * Real.sqrt (ω⁻¹ * ψ τ) + A * m :=
      hsp.trans (add_le_add (mul_le_mul_of_nonneg_left hjen hA0) le_rfl)
    have h2 : ω⁻¹ * φ τ ≤ 2 * A ^ 2 * (ω⁻¹ * ψ τ) + 2 * A ^ 2 * m ^ 2 := by
      rw [← e5, ← e2]
      nlinarith [mul_nonneg (sub_nonneg.2 h1)
        (by positivity : 0 ≤ A * Real.sqrt (ω⁻¹ * ψ τ) + A * m + Real.sqrt (ω⁻¹ * φ τ)),
        sq_nonneg (A * Real.sqrt (ω⁻¹ * ψ τ) - A * m)]
    have h3 := mul_le_mul_of_nonneg_left h2 hω.le
    have e3 : ω * (ω⁻¹ * φ τ) = φ τ := by
      linear_combination (φ τ) * hωne
    have e4 : ω * (2 * A ^ 2 * (ω⁻¹ * ψ τ) + 2 * A ^ 2 * m ^ 2) =
        2 * A ^ 2 * ψ τ + 2 * ω * A ^ 2 * m ^ 2 := by
      linear_combination (2 * A ^ 2 * ψ τ) * hωne
    rw [e3, e4] at h3
    exact h3
  have : IsFiniteMeasure (volume.restrict J) := isFiniteMeasure_restrict.mpr hJt
  have hc1 : Integrable (fun _ : ℝ => 2 * ω * A ^ 2 * m ^ 2) (volume.restrict J) :=
    integrable_const _
  have hint2 : IntegrableOn (fun τ => 2 * A ^ 2 * ψ τ + 2 * ω * A ^ 2 * m ^ 2) J :=
    (Integrable.const_mul hψi _).add hc1
  calc ∫ τ in J, φ τ ≤ ∫ τ in J, (2 * A ^ 2 * ψ τ + 2 * ω * A ^ 2 * m ^ 2) :=
        integral_mono_ae hφi hint2 hpt
    _ = 2 * A ^ 2 * (∫ τ in J, ψ τ) + 2 * ω * A ^ 2 * m ^ 2 * volume.real J := by
        rw [integral_add (Integrable.const_mul hψi _) hc1, integral_const_mul, setIntegral_const,
          smul_eq_mul]
        ring

/-- **The average of the flux**: if `‖G‖ ≤ Λ g + f` with `g, f` integrable on `P`, then
`⨍_P ‖G‖ ≤ Λ |P|⁻¹ ∫_P g + |P|⁻¹ ∫_P f`. -/
theorem setAverage_norm_le_ir {P : Set (Vec d × ℝ)} {G : Vec d × ℝ → Vec d}
    {g f : Vec d × ℝ → ℝ} {Λ : ℝ} (hG : ∀ z, ‖G z‖ ≤ Λ * g z + f z) (hg : IntegrableOn g P)
    (hf : IntegrableOn f P) :
    ⨍ z in P, ‖G z‖ ≤
      Λ * ((volume.real P)⁻¹ * ∫ z in P, g z) + (volume.real P)⁻¹ * ∫ z in P, f z := by
  have hle : ∫ z in P, ‖G z‖ ≤ ∫ z in P, (Λ * g z + f z) :=
    integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      ((Integrable.const_mul hg Λ).add hf) (Eventually.of_forall hG)
  rw [integral_add (Integrable.const_mul hg Λ) hf, integral_const_mul] at hle
  rw [setAverage_eq, smul_eq_mul]
  calc (volume.real P)⁻¹ * ∫ z in P, ‖G z‖
      ≤ (volume.real P)⁻¹ * (Λ * (∫ z in P, g z) + ∫ z in P, f z) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr measureReal_nonneg)
    _ = _ := by ring

/-- The volumes of the boxes of `parabolicInteriorReverseHolder_box`, with `T = min (t + r², 0)`,
`T₅ = min (t + 25r², 0)`: `|B_{5r}| = 5^d |B_r|`, `|P| = |B_{5r}| 25r²` for
`P = B_{5r} × (T - 25r², T]`, `|P| ≤ |D| ≤ 2|P|` for `D = B_{5r} × (t - 25r², T₅]`,
`|B_r| r² ≤ |Q|` for `Q = B_r × (t - r², T]`, and `4r² ≤ |J| ≤ 5r²` for `J = (t - 4r², T]`. -/
theorem truncatedBox_volumes_ir (x : Vec d) {t r T T5 : ℝ} (hr : 0 < r) (ht : t ≤ 0)
    (hTdef : T = min (t + r ^ 2) 0) (hT5def : T5 = min (t + (5 * r) ^ 2) 0) :
    volume.real (ball x (5 * r)) = 5 ^ d * volume.real (ball x r) ∧
    volume.real (ball x (5 * r) ×ˢ Ioc (T - (5 * r) ^ 2) T) =
      volume.real (ball x (5 * r)) * (25 * r ^ 2) ∧
    volume.real (ball x (5 * r) ×ˢ Ioc (T - (5 * r) ^ 2) T) ≤
      volume.real (ball x (5 * r) ×ˢ Ioc (t - (5 * r) ^ 2) T5) ∧
    volume.real (ball x (5 * r) ×ˢ Ioc (t - (5 * r) ^ 2) T5) ≤
      2 * volume.real (ball x (5 * r) ×ˢ Ioc (T - (5 * r) ^ 2) T) ∧
    volume.real (ball x r) * r ^ 2 ≤ volume.real (ball x r ×ˢ Ioc (t - r ^ 2) T) ∧
    4 * r ^ 2 ≤ volume.real (Ioc (t - r ^ 2 - 3 * r ^ 2) T) ∧
    volume.real (Ioc (t - r ^ 2 - 3 * r ^ 2) T) ≤ 5 * r ^ 2 := by
  have hr2 : 0 < r ^ 2 := by positivity
  have h25 : (5 * r) ^ 2 = 25 * r ^ 2 := by ring
  have hT1 : T ≤ t + r ^ 2 := by rw [hTdef]; exact min_le_left _ _
  have htT : t ≤ T := by rw [hTdef]; exact le_min (by linarith) ht
  have htT5 : t ≤ T5 := by rw [hT5def]; exact le_min (by nlinarith) ht
  have hT55 : T5 ≤ t + (5 * r) ^ 2 := by rw [hT5def]; exact min_le_left _ _
  have hω : 0 < volume.real (ball x (5 * r)) := volume_real_ball_pos x (by positivity)
  have hω₁ : 0 < volume.real (ball x r) := volume_real_ball_pos x hr
  have hVP : volume.real (ball x (5 * r) ×ˢ Ioc (T - (5 * r) ^ 2) T) =
      volume.real (ball x (5 * r)) * (25 * r ^ 2) := by
    rw [volume_real_ball_prod_Ioc x _ (by linarith)]
    rw [h25]; ring
  have hVD : volume.real (ball x (5 * r) ×ˢ Ioc (t - (5 * r) ^ 2) T5) =
      volume.real (ball x (5 * r)) * (T5 - (t - (5 * r) ^ 2)) :=
    volume_real_ball_prod_Ioc x _ (by linarith)
  have hVQ : volume.real (ball x r ×ˢ Ioc (t - r ^ 2) T) =
      volume.real (ball x r) * (T - (t - r ^ 2)) :=
    volume_real_ball_prod_Ioc x _ (by linarith)
  have hVJ : volume.real (Ioc (t - r ^ 2 - 3 * r ^ 2) T) = T - (t - r ^ 2 - 3 * r ^ 2) := by
    rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
  refine ⟨?_, hVP, ?_, ?_, ?_, ?_, ?_⟩
  · rw [volume_real_ball_eq_mul x (by positivity), volume_real_ball_eq_mul x hr, mul_pow]
    ring
  · rw [hVP, hVD]; exact mul_le_mul_of_nonneg_left (by linarith) hω.le
  · rw [hVP, hVD, show 2 * (volume.real (ball x (5 * r)) * (25 * r ^ 2)) =
      volume.real (ball x (5 * r)) * (50 * r ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) hω.le
  · rw [hVQ]; exact mul_le_mul_of_nonneg_left (by linarith) hω₁.le
  · rw [hVJ]; linarith
  · rw [hVJ]; linarith

/-- The integrability facts on a box `D ⊆ U × I` of finite measure for `u ∈ H¹_par(U × I)` and
`F ∈ L²(U × I)`: the coordinates of `∇u`, `|∇u|`, `|F|` and `u - c` are in `L²(D)`, and the powers
`|u - c|²`, `|∇u|^s` (`s = 2, q, 1`), `|F|^s` (`s = 2, 1`) are integrable on `D`. -/
theorem integrability_on_box_ir {U : Set (Vec d)} {I : Set ℝ} {D : Set (Vec d × ℝ)}
    (hDsub : D ⊆ U ×ˢ I) (hDt : volume D ≠ ⊤) (u : PDE.ParH1Function U I)
    {F : Vec d × ℝ → Vec d} (hF : ∀ i, MemLp (fun z => F z i) 2 (volume.restrict (U ×ˢ I)))
    (c : ℝ) {q : ℝ} (hq0 : 0 < q) (hq2 : q ≤ 2) :
    (∀ i, MemLp (fun z => u.grad z i) 2 (volume.restrict D)) ∧
    MemLp (fun z => euclideanNorm (u.grad z)) 2 (volume.restrict D) ∧
    MemLp (fun z => euclideanNorm (F z)) 2 (volume.restrict D) ∧
    MemLp (fun z => u.toFun z - c) 2 (volume.restrict D) ∧
    IntegrableOn (fun z => |u.toFun z - c| ^ (2 : ℝ)) D ∧
    IntegrableOn (fun z => |euclideanNorm (u.grad z)| ^ (2 : ℝ)) D ∧
    IntegrableOn (fun z => |euclideanNorm (u.grad z)| ^ q) D ∧
    IntegrableOn (fun z => |euclideanNorm (u.grad z)| ^ (1 : ℝ)) D ∧
    IntegrableOn (fun z => |euclideanNorm (F z)| ^ (2 : ℝ)) D ∧
    IntegrableOn (fun z => |euclideanNorm (F z)| ^ (1 : ℝ)) D := by
  have hrestr : volume.restrict D ≤ volume.restrict (U ×ˢ I) := Measure.restrict_mono hDsub le_rfl
  have hu2 : MemLp (fun z => u.toFun z - c) 2 (volume.restrict D) := by
    have : IsFiniteMeasure (volume.restrict D) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hDt.lt_top⟩
    exact (u.memL2.mono_measure hrestr).sub (memLp_const c)
  have hgc : ∀ i, MemLp (fun z => u.grad z i) 2 (volume.restrict D) :=
    fun i => (u.gradMemL2 i).mono_measure hrestr
  have hFc : ∀ i, MemLp (fun z => F z i) 2 (volume.restrict D) :=
    fun i => (hF i).mono_measure hrestr
  have hgn : MemLp (fun z => euclideanNorm (u.grad z)) 2 (volume.restrict D) :=
    memLp_euclideanNorm_of_coord_any hgc
  have hFn : MemLp (fun z => euclideanNorm (F z)) 2 (volume.restrict D) :=
    memLp_euclideanNorm_of_coord_any hFc
  exact ⟨hgc, hgn, hFn, hu2, integrableOn_abs_rpow_of_memLp_two hDt hu2 two_pos le_rfl,
    integrableOn_abs_rpow_of_memLp_two hDt hgn two_pos le_rfl,
    integrableOn_abs_rpow_of_memLp_two hDt hgn hq0 hq2,
    integrableOn_abs_rpow_of_memLp_two hDt hgn one_pos one_le_two,
    integrableOn_abs_rpow_of_memLp_two hDt hFn two_pos le_rfl,
    integrableOn_abs_rpow_of_memLp_two hDt hFn one_pos one_le_two⟩

/-- The arithmetic of `parabolicInteriorReverseHolder_box`: from the Caccioppoli inequality on `Q`,
the interpolation of Giaquinta and Struwe on `J`, the slice Sobolev–Poincaré bound on `P` and the
comparison of the averages on `P` with those on `D`, the average of `|∇u|²` on `Q`. All the
quantities are real numbers: `W = ∫_Q |∇u|²`, `IE = ∫_E (u - c)²`, `α = ⨍_J a²`, `B = ⨍_J b^q`,
`I_P(·)`, `I_D(·)` the integrals over `P` and `D`. -/
theorem parabolicInteriorReverseHolder_box_arith {Λ C₀ Cs kS K' θ θγ q r ω ω₁ VP VD VQ VJ S A α
    IE W IP2 IPq IPF IPu Eu EF m M1 N1 B Ψ ID2 IDq IDF : ℝ}
    (hΛ0 : 0 ≤ Λ) (hC₀ : 0 < C₀) (hkS0 : 0 ≤ kS) (hm0 : 0 ≤ m)
    (hkS : kS = C₀ * (25 * Cs ^ 2) * (1 + 2 * Λ ^ 2) + C₀)
    (hK' : K' = 10 * C₀ * kS * θ + 320 * C₀ * Cs ^ 2 * θγ * (164 + 8 * Λ ^ 2) + 2 * C₀)
    (hθ : 0 < θ) (hθγ0 : 0 ≤ θγ) (hq0 : 0 < q) (hq1 : 1 ≤ q) (hr : 0 < r) (hω : 0 < ω)
    (hω₁ : 0 < ω₁) (hωω : ω = 5 ^ d * ω₁)
    (hVP : VP = ω * (25 * r ^ 2)) (hVD1 : VP ≤ VD) (hVD2 : VD ≤ 2 * VP) (hVQ1 : ω₁ * r ^ 2 ≤ VQ)
    (hVJ1 : 4 * r ^ 2 ≤ VJ) (hVJ2 : VJ ≤ 5 * r ^ 2)
    (hSdef : S = ω⁻¹ * (C₀ * ((2 * r) ^ 2)⁻¹ * Eu + C₀ * EF)) (hAdef : A = Cs * (5 * r))
    (hIE'u : Eu ≤ IPu) (hIPu_le : IPu ≤ 2 * A ^ 2 * IP2 + 2 * A ^ 2 * m ^ 2 * VP)
    (hIE'F : EF ≤ IPF)
    (hm1 : m ≤ Λ * M1 + N1) (hM12 : M1 ≤ Real.sqrt (VP⁻¹ * IP2))
    (hM1q : M1 ≤ (VP⁻¹ * IPq) ^ (1 / q)) (hN12 : N1 ≤ Real.sqrt (VP⁻¹ * IPF))
    (hIP20 : 0 ≤ IP2) (hIPq0 : 0 ≤ IPq) (hIPF0 : 0 ≤ IPF)
    (hBdef : B = VJ⁻¹ * (ω⁻¹ * Ψ)) (hΨ : Ψ ≤ IPq) (hΨ0 : 0 ≤ Ψ)
    (hGS : α ≤ θ * S + 64 * θγ * A ^ 2 * (B ^ (2 / q) + m ^ 2))
    (hαIE : IE = ω * VJ * α) (hW' : W ≤ C₀ * (r ^ 2)⁻¹ * IE + C₀ * IPF)
    (hP2 : IP2 ≤ ID2) (hPq : IPq ≤ IDq) (hPF : IPF ≤ IDF) :
    VQ⁻¹ * W ≤ θ * (25 * 5 ^ d * (10 * C₀ * kS)) * (VD⁻¹ * ID2) +
      25 * 5 ^ d * K' * ((VD⁻¹ * IDq) ^ (2 / q) + VD⁻¹ * IDF) := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hVP0 : 0 < VP := by rw [hVP]; positivity
  have hVPi : 0 ≤ VP⁻¹ := inv_nonneg.mpr hVP0.le
  have hωi : 0 ≤ ω⁻¹ := inv_nonneg.mpr hω.le
  have hωne : ω * ω⁻¹ = 1 := mul_inv_cancel₀ hω.ne'
  have hVJ0 : 0 < VJ := by linarith
  set x2 : ℝ := VP⁻¹ * IP2 with hx2def
  set yP : ℝ := VP⁻¹ * IPq with hyPdef
  set fP : ℝ := VP⁻¹ * IPF with hfPdef
  have hx20 : 0 ≤ x2 := mul_nonneg hVPi hIP20
  have hyP0 : 0 ≤ yP := mul_nonneg hVPi hIPq0
  have hfP0 : 0 ≤ fP := mul_nonneg hVPi hIPF0
  have hsx := Real.sq_sqrt hx20
  have hsf := Real.sq_sqrt hfP0
  have hm2a : m ^ 2 ≤ 2 * Λ ^ 2 * x2 + 2 * fP := by
    have h1 : m ≤ Λ * Real.sqrt x2 + Real.sqrt fP :=
      hm1.trans (add_le_add (mul_le_mul_of_nonneg_left hM12 hΛ0) hN12)
    rw [← hsx, ← hsf]
    nlinarith only [mul_nonneg (sub_nonneg.2 h1)
      (by positivity : 0 ≤ Λ * Real.sqrt x2 + Real.sqrt fP + m),
      sq_nonneg (Λ * Real.sqrt x2 - Real.sqrt fP)]
  have hyq2 : (yP ^ (1 / q)) ^ 2 = yP ^ (2 / q) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hyP0]; congr 1; push_cast; ring
  have hm2b : m ^ 2 ≤ 2 * Λ ^ 2 * yP ^ (2 / q) + 2 * fP := by
    have h1 : m ≤ Λ * yP ^ (1 / q) + Real.sqrt fP :=
      hm1.trans (add_le_add (mul_le_mul_of_nonneg_left hM1q hΛ0) hN12)
    have hy : 0 ≤ yP ^ (1 / q) := Real.rpow_nonneg hyP0 _
    rw [← hyq2, ← hsf]
    nlinarith only [mul_nonneg (sub_nonneg.2 h1)
      (by positivity : 0 ≤ Λ * yP ^ (1 / q) + Real.sqrt fP + m),
      sq_nonneg (Λ * yP ^ (1 / q) - Real.sqrt fP)]
  -- `ω S ≤ |P| kS (x2 + fP)`
  have hωS : ω * S ≤ VP * (kS * (x2 + fP)) := by
    have h0 : ω * S = C₀ * ((2 * r) ^ 2)⁻¹ * Eu + C₀ * EF := by
      rw [hSdef, ← mul_assoc, hωne, one_mul]
    have hIP2e : IP2 = VP * x2 := by
      rw [hx2def, ← mul_assoc, mul_inv_cancel₀ hVP0.ne', one_mul]
    have hIPFe : IPF = VP * fP := by
      rw [hfPdef, ← mul_assoc, mul_inv_cancel₀ hVP0.ne', one_mul]
    have eA : C₀ * ((2 * r) ^ 2)⁻¹ * (2 * A ^ 2 * IP2 + 2 * A ^ 2 * m ^ 2 * VP) =
        VP * (C₀ * (25 * Cs ^ 2 / 2) * (x2 + m ^ 2)) := by
      rw [hIP2e, hAdef]; field_simp; ring
    have hin : C₀ * (25 * Cs ^ 2 / 2) * (x2 + m ^ 2) + C₀ * fP ≤ kS * (x2 + fP) := by
      rw [hkS]
      nlinarith only [mul_le_mul_of_nonneg_left hm2a (by positivity : 0 ≤ C₀ * (25 * Cs ^ 2 / 2)),
        mul_nonneg (mul_nonneg hC₀.le (sq_nonneg Cs)) hx20,
        mul_nonneg (mul_nonneg (mul_nonneg hC₀.le (sq_nonneg Cs)) (sq_nonneg Λ)) hx20,
        mul_nonneg (mul_nonneg (mul_nonneg hC₀.le (sq_nonneg Cs)) (sq_nonneg Λ)) hfP0,
        mul_nonneg hC₀.le hx20]
    have hr4 : 0 ≤ C₀ * ((2 * r) ^ 2)⁻¹ := by positivity
    calc ω * S ≤ C₀ * ((2 * r) ^ 2)⁻¹ * (2 * A ^ 2 * IP2 + 2 * A ^ 2 * m ^ 2 * VP) +
          C₀ * (VP * fP) := by
          rw [h0, ← hIPFe]
          exact add_le_add (mul_le_mul_of_nonneg_left (hIE'u.trans hIPu_le) hr4)
            (mul_le_mul_of_nonneg_left hIE'F hC₀.le)
      _ = VP * (C₀ * (25 * Cs ^ 2 / 2) * (x2 + m ^ 2) + C₀ * fP) := by rw [eA]; ring
      _ ≤ VP * (kS * (x2 + fP)) := mul_le_mul_of_nonneg_left hin hVP0.le
  -- `⨍_J b^q ≤ (25/4) yP`
  have hβ : B ≤ 25 / 4 * yP := by
    have hk : VJ⁻¹ * ω⁻¹ ≤ 25 / 4 * VP⁻¹ := by
      have hωne' := hω.ne'
      have hrne := hr.ne'
      rw [hVP, ← mul_inv, show (25 : ℝ) / 4 * (ω * (25 * r ^ 2))⁻¹ = (4 * r ^ 2 * ω)⁻¹ by
        field_simp]
      exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hVJ1 hω.le)
    rw [hBdef, hyPdef, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul hk hΨ hΨ0 (by positivity)
  have hβ0 : 0 ≤ B := by
    rw [hBdef]; exact mul_nonneg (inv_nonneg.mpr hVJ0.le) (mul_nonneg hωi hΨ0)
  have h2q : 2 / q ≤ 2 := by rw [div_le_iff₀ hq0]; linarith only [hq1]
  have h2q0 : 0 ≤ 2 / q := by positivity
  have hβ2 : B ^ (2 / q) ≤ 40 * yP ^ (2 / q) := by
    have hyq : 0 ≤ yP ^ (2 / q) := Real.rpow_nonneg hyP0 _
    calc B ^ (2 / q) ≤ (25 / 4 * yP) ^ (2 / q) :=
          Real.rpow_le_rpow hβ0 hβ h2q0
      _ = (25 / 4) ^ (2 / q) * yP ^ (2 / q) := Real.mul_rpow (by norm_num) hyP0
      _ ≤ (25 / 4) ^ (2 : ℝ) * yP ^ (2 / q) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) h2q) hyq
      _ ≤ 40 * yP ^ (2 / q) := by
          refine mul_le_mul_of_nonneg_right ?_ hyq
          rw [Real.rpow_two]; norm_num
  -- assembling on `P`
  have hβm : B ^ (2 / q) + m ^ 2 ≤
      (40 + 2 * Λ ^ 2) * yP ^ (2 / q) + 2 * fP := by linarith
  have hωα : ω * α ≤ θ * (VP * (kS * (x2 + fP))) +
      64 * θγ * Cs ^ 2 * VP * ((40 + 2 * Λ ^ 2) * yP ^ (2 / q) + 2 * fP) := by
    have h1 := mul_le_mul_of_nonneg_left hGS hω.le
    have e : ω * (θ * S + 64 * θγ * A ^ 2 * (B ^ (2 / q) + m ^ 2)) =
        θ * (ω * S) + 64 * θγ * Cs ^ 2 * VP * (B ^ (2 / q) + m ^ 2) := by
      rw [hAdef, hVP]; ring
    rw [e] at h1
    have h2 : θ * (ω * S) ≤ θ * (VP * (kS * (x2 + fP))) := mul_le_mul_of_nonneg_left hωS hθ.le
    have h3 : 64 * θγ * Cs ^ 2 * VP * (B ^ (2 / q) + m ^ 2) ≤
        64 * θγ * Cs ^ 2 * VP * ((40 + 2 * Λ ^ 2) * yP ^ (2 / q) + 2 * fP) :=
      mul_le_mul_of_nonneg_left hβm (by positivity)
    linarith
  have hρ5 : (r ^ 2)⁻¹ * VJ ≤ 5 := by rw [inv_mul_le_iff₀ hr2]; linarith
  have hρ0 : 0 ≤ (r ^ 2)⁻¹ * VJ := mul_nonneg (inv_nonneg.mpr hr2.le) hVJ0.le
  have hWP : W ≤ VP * (5 * C₀ * θ * kS * (x2 + fP) +
      320 * C₀ * θγ * Cs ^ 2 * ((40 + 2 * Λ ^ 2) * yP ^ (2 / q) + 2 * fP) + C₀ * fP) := by
    have e1 : C₀ * (r ^ 2)⁻¹ * IE = C₀ * ((r ^ 2)⁻¹ * VJ) * (ω * α) := by rw [hαIE]; ring
    have hR0 : 0 ≤ θ * (VP * (kS * (x2 + fP))) +
        64 * θγ * Cs ^ 2 * VP * ((40 + 2 * Λ ^ 2) * yP ^ (2 / q) + 2 * fP) := by
      have := Real.rpow_nonneg hyP0 (2 / q)
      positivity
    have h1 : C₀ * ((r ^ 2)⁻¹ * VJ) * (ω * α) ≤ C₀ * 5 * (θ * (VP * (kS * (x2 + fP))) +
        64 * θγ * Cs ^ 2 * VP * ((40 + 2 * Λ ^ 2) * yP ^ (2 / q) + 2 * fP)) := by
      calc C₀ * ((r ^ 2)⁻¹ * VJ) * (ω * α) ≤ C₀ * ((r ^ 2)⁻¹ * VJ) *
            (θ * (VP * (kS * (x2 + fP))) +
              64 * θγ * Cs ^ 2 * VP * ((40 + 2 * Λ ^ 2) * yP ^ (2 / q) + 2 * fP)) :=
            mul_le_mul_of_nonneg_left hωα (mul_nonneg hC₀.le hρ0)
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ5 hC₀.le) hR0
    have hIPFe : IPF = VP * fP := by
      rw [hfPdef, ← mul_assoc, mul_inv_cancel₀ hVP0.ne', one_mul]
    rw [hIPFe, e1] at hW'
    nlinarith only [hW', h1]
  -- from `P` to `D_{5r}` and from `|P|` to `|Q|`
  set X : ℝ := VD⁻¹ * ID2 with hXdef
  set Y : ℝ := VD⁻¹ * IDq with hYdef
  set Z : ℝ := VD⁻¹ * IDF with hZdef
  have hx2X : x2 ≤ 2 * X := inv_mul_le_two_inv_mul hVP0 hVD1 hVD2 hIP20 hP2
  have hyY : yP ≤ 2 * Y := inv_mul_le_two_inv_mul hVP0 hVD1 hVD2 hIPq0 hPq
  have hfZ : fP ≤ 2 * Z := inv_mul_le_two_inv_mul hVP0 hVD1 hVD2 hIPF0 hPF
  have hX0 : 0 ≤ X := by linarith
  have hY0 : 0 ≤ Y := by linarith
  have hZ0 : 0 ≤ Z := by linarith
  have hY2 : yP ^ (2 / q) ≤ 4 * Y ^ (2 / q) := by
    have hyq : 0 ≤ Y ^ (2 / q) := Real.rpow_nonneg hY0 _
    calc yP ^ (2 / q) ≤ (2 * Y) ^ (2 / q) := Real.rpow_le_rpow hyP0 hyY h2q0
      _ = 2 ^ (2 / q) * Y ^ (2 / q) := Real.mul_rpow (by norm_num) hY0
      _ ≤ 2 ^ (2 : ℝ) * Y ^ (2 / q) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) h2q) hyq
      _ = 4 * Y ^ (2 / q) := by rw [Real.rpow_two]; norm_num
  have hY20 : 0 ≤ Y ^ (2 / q) := Real.rpow_nonneg hY0 _
  set Rf : ℝ := θ * (10 * C₀ * kS) * X + K' * (Y ^ (2 / q) + Z) with hRf
  have hK'0 : 0 ≤ K' := by rw [hK']; positivity
  have hRf0 : 0 ≤ Rf := by positivity
  have hWR : W ≤ VP * Rf := by
    refine hWP.trans (mul_le_mul_of_nonneg_left ?_ hVP0.le)
    have i1 : 5 * C₀ * θ * kS * (x2 + fP) ≤ 5 * C₀ * θ * kS * (2 * X + 2 * Z) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have i2 : 320 * C₀ * θγ * Cs ^ 2 * ((40 + 2 * Λ ^ 2) * yP ^ (2 / q) + 2 * fP) ≤
        320 * C₀ * θγ * Cs ^ 2 * ((40 + 2 * Λ ^ 2) * (4 * Y ^ (2 / q)) + 2 * (2 * Z)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hY2 (by positivity))
        (by linarith)) (by positivity)
    have i3 : C₀ * fP ≤ C₀ * (2 * Z) := mul_le_mul_of_nonneg_left hfZ hC₀.le
    have i4 : 5 * C₀ * θ * kS * (2 * X + 2 * Z) +
        320 * C₀ * θγ * Cs ^ 2 * ((40 + 2 * Λ ^ 2) * (4 * Y ^ (2 / q)) + 2 * (2 * Z)) +
        C₀ * (2 * Z) ≤ Rf := by
      rw [hRf, hK']
      nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hC₀.le hkS0) hθ.le) hY20,
        mul_nonneg (mul_nonneg (mul_nonneg hC₀.le hθγ0) (sq_nonneg Cs)) hY20,
        mul_nonneg (mul_nonneg (mul_nonneg hC₀.le hθγ0) (sq_nonneg Cs)) hZ0,
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC₀.le hθγ0) (sq_nonneg Cs))
          (sq_nonneg Λ)) hZ0,
        mul_nonneg hC₀.le hY20]
    linarith
  have hVQ0 : 0 < VQ := lt_of_lt_of_le (by positivity) hVQ1
  have hratio : VQ⁻¹ * VP ≤ 25 * 5 ^ d := by
    rw [inv_mul_le_iff₀ hVQ0, hVP, hωω]
    have h5 : (0 : ℝ) ≤ 5 ^ d := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hVQ1 (by positivity : (0 : ℝ) ≤ 25 * 5 ^ d)]
  calc VQ⁻¹ * W ≤ VQ⁻¹ * (VP * Rf) := mul_le_mul_of_nonneg_left hWR (inv_nonneg.mpr hVQ0.le)
    _ = (VQ⁻¹ * VP) * Rf := by ring
    _ ≤ (25 * 5 ^ d) * Rf := mul_le_mul_of_nonneg_right hratio hRf0
    _ = _ := by rw [hRf]; ring


/-- **The reverse Hölder inequality with an absorbed term, on boxes.** There is `K₁(d, Λ)` and,
for every `θ > 0`, `K₂(θ, d, Λ)` such that for a weak solution of `∂ₜu - ∇·(a∇u) = ∇·F` on
`U × I`, `t ≤ 0`, `B_{5r}(x) ⊆ U` and `(t - 25r², min(t + 25r², 0)] ⊆ I`,
`⨍_{D_r} |∇u|² ≤ θ K₁ ⨍_{D_{5r}} |∇u|² + K₂ ((⨍_{D_{5r}} |∇u|^q)^{2/q} + ⨍_{D_{5r}} |F|²)`,
`D_ρ = truncatedBox x t ρ`, `q = lowerSobolevExponent d`. -/
theorem parabolicInteriorReverseHolder_box {Λ : ℝ} (hΛ : 1 ≤ Λ) (hd : 1 ≤ d) :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ θ : ℝ, 0 < θ → ∃ K₂ : ℝ, 0 ≤ K₂ ∧
    ∀ (a : CoefficientField d Λ) (U : Set (Vec d)) (I : Set ℝ), IsOpen U → I.OrdConnected →
      ∀ (u : PDE.ParH1Function U I) (F : Vec d × ℝ → Vec d),
      (∀ i, MemLp (fun z => F z i) 2 (volume.restrict (U ×ˢ I))) →
      IsParabolicSolution a U I u F →
      ∀ (x : Vec d) (t r : ℝ), 0 < r → t ≤ 0 → ball x (5 * r) ⊆ U →
      Ioc (t - (5 * r) ^ 2) (min (t + (5 * r) ^ 2) 0) ⊆ I →
      (volume.real (truncatedBox x t r))⁻¹ *
          ∫ z in truncatedBox x t r, |euclideanNorm (u.grad z)| ^ (2 : ℝ) ≤
        θ * K₁ * ((volume.real (truncatedBox x t (5 * r)))⁻¹ *
          ∫ z in truncatedBox x t (5 * r), |euclideanNorm (u.grad z)| ^ (2 : ℝ)) +
        K₂ * (((volume.real (truncatedBox x t (5 * r)))⁻¹ *
          ∫ z in truncatedBox x t (5 * r), |euclideanNorm (u.grad z)| ^ lowerSobolevExponent d) ^
            (2 / lowerSobolevExponent d) +
          (volume.real (truncatedBox x t (5 * r)))⁻¹ *
            ∫ z in truncatedBox x t (5 * r), |euclideanNorm (F z)| ^ (2 : ℝ)) := by
  obtain ⟨C₀, hC₀, hCacc⟩ := parabolicCaccioppoli_energy_cylinderIoc (d := d) hΛ (by omega)
  obtain ⟨Cs, hCs, hSP⟩ := exists_parabolicSobolevPoincare_slice (d := d) hd
  have hq1 : 1 ≤ lowerSobolevExponent d := one_le_lowerSobolevExponent d
  have hq2 : lowerSobolevExponent d < 2 := lowerSobolevExponent_lt_two d
  set q := lowerSobolevExponent d with hqdef
  have hq0 : 0 < q := by linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  set kS : ℝ := C₀ * (25 * Cs ^ 2) * (1 + 2 * Λ ^ 2) + C₀ with hkS
  have hkS0 : 0 ≤ kS := by positivity
  refine ⟨25 * 5 ^ d * (10 * C₀ * kS), by positivity, fun θ hθ => ?_⟩
  set θγ : ℝ := θ ^ (-((2 - q) / q)) with hθγ
  have hθγ0 : 0 ≤ θγ := Real.rpow_nonneg hθ.le _
  set K' : ℝ := 10 * C₀ * kS * θ + 320 * C₀ * Cs ^ 2 * θγ * (164 + 8 * Λ ^ 2) + 2 * C₀ with hK'
  have hK'0 : 0 ≤ K' := by positivity
  refine ⟨25 * 5 ^ d * K', by positivity, ?_⟩
  intro a U I hU hIc u F hF hsol x t r hr ht hU5 hI5
  have hI : MeasurableSet I := hIc.measurableSet
  unfold truncatedBox
  -- the times
  have hr2 : 0 < r ^ 2 := by positivity
  have h25 : (5 * r) ^ 2 = 25 * r ^ 2 := by ring
  have h4 : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
  set T := min (t + r ^ 2) 0 with hTdef
  set T5 := min (t + (5 * r) ^ 2) 0 with hT5def
  have hT1 : T ≤ t + r ^ 2 := min_le_left _ _
  have htT : t ≤ T := le_min (by linarith) ht
  have hTT5 : T ≤ T5 := min_le_min (by linarith) le_rfl
  have hT55 : T5 ≤ t + (5 * r) ^ 2 := min_le_left _ _
  -- the sets
  have hB : ∀ ρ, ρ ≤ 5 * r → ball x ρ ⊆ U := fun ρ hρ => (ball_subset_ball_of_le' x hρ).trans hU5
  have hIsub : ∀ a' b', t - (5 * r) ^ 2 ≤ a' → b' ≤ T5 → Ioc a' b' ⊆ I :=
    fun a' b' ha hb => (Ioc_subset_Ioc ha hb).trans hI5
  set J := Ioc (t - r ^ 2 - 3 * r ^ 2) T with hJdef
  set Jp := Ioc (T - (5 * r) ^ 2) T with hJpdef
  set P := ball x (5 * r) ×ˢ Jp with hPdef
  set D := ball x (5 * r) ×ˢ Ioc (t - (5 * r) ^ 2) T5 with hDdef
  set Q := ball x r ×ˢ Ioc (t - r ^ 2) T with hQdef
  set E := ball x (2 * r) ×ˢ J with hEdef
  set E' := ball x (2 * (2 * r)) ×ˢ Ioc (t - r ^ 2 - 3 * r ^ 2 - 3 * (2 * r) ^ 2) T with hE'def
  have hDsub : D ⊆ U ×ˢ I := prod_mono hU5 hI5
  have hPD : P ⊆ D := prod_mono subset_rfl (Ioc_subset_Ioc (by linarith) hTT5)
  have hJJp : J ⊆ Jp := Ioc_subset_Ioc (by linarith) le_rfl
  have hEP : E ⊆ P := prod_mono (ball_subset_ball_of_le' x (by linarith)) hJJp
  have hE'P : E' ⊆ P :=
    prod_mono (ball_subset_ball_of_le' x (by linarith)) (Ioc_subset_Ioc (by linarith) le_rfl)
  have hPm : MeasurableSet P := measurableSet_ball_prod_Ioc _ _ _ _
  have hDt : volume D ≠ ⊤ := volume_ball_prod_Ioc_ne_top _ _ _ _
  have hPt : volume P ≠ ⊤ := volume_ball_prod_Ioc_ne_top _ _ _ _
  have hP0 : volume P ≠ 0 := volume_ball_prod_Ioc_ne_zero _ (by positivity) (by linarith)
  -- the volumes
  set ω := volume.real (ball x (5 * r)) with hωdef
  set ω₁ := volume.real (ball x r) with hω₁def
  have hω : 0 < ω := volume_real_ball_pos x (by positivity)
  have hω₁ : 0 < ω₁ := volume_real_ball_pos x hr
  have hgeo := truncatedBox_volumes_ir x hr ht (T := T) (T5 := T5) rfl rfl
  have hωω : ω = 5 ^ d * ω₁ := hgeo.1
  set VP := volume.real P with hVPdef
  set VD := volume.real D with hVDdef
  set VQ := volume.real Q with hVQdef
  set VJ := volume.real J with hVJdef
  have hVP : VP = ω * (25 * r ^ 2) := hgeo.2.1
  have hVP0 : 0 < VP := by rw [hVP]; positivity
  have hVD1 : VP ≤ VD := hgeo.2.2.1
  have hVD2 : VD ≤ 2 * VP := hgeo.2.2.2.1
  have hVQ1 : ω₁ * r ^ 2 ≤ VQ := hgeo.2.2.2.2.1
  have hVJ1 : 4 * r ^ 2 ≤ VJ := hgeo.2.2.2.2.2.1
  have hVJ2 : VJ ≤ 5 * r ^ 2 := hgeo.2.2.2.2.2.2
  clear hgeo
  -- the slice Sobolev–Poincaré inequality on `P`
  set G : Vec d × ℝ → Vec d := fun z => (a z.1).mulVec (u.grad z) + F z with hGdef
  have hGL2 : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ I)) :=
    memLp_parabolicFlux hΛ a u hF
  have hJpI : Ioc (T - (5 * r) ^ 2) T ⊆ I := hIsub _ _ (by linarith) hTT5
  obtain ⟨c, hc⟩ := hSP hU hIc u hGL2 hsol (by positivity : (0 : ℝ) < 5 * r) hU5 hJpI
  clear hSP
  set A : ℝ := Cs * (5 * r) with hAdef
  have hA0 : 0 ≤ A := by positivity
  set m : ℝ := ⨍ z in ball x (5 * r) ×ˢ Ioc (T - (5 * r) ^ 2) T, ‖G z‖ with hmdef
  have hm0 : 0 ≤ m := by
    rw [hmdef, setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg fun _ => norm_nonneg _)
  -- integrability on `D`
  have hint := integrability_on_box_ir hDsub hDt u hF c hq0 hq2.le
  have hgc : ∀ i, MemLp (fun z => u.grad z i) 2 (volume.restrict D) := hint.1
  have hgn : MemLp (fun z => euclideanNorm (u.grad z)) 2 (volume.restrict D) := hint.2.1
  have hFn : MemLp (fun z => euclideanNorm (F z)) 2 (volume.restrict D) := hint.2.2.1
  have hu2 : MemLp (fun z => u.toFun z - c) 2 (volume.restrict D) := hint.2.2.2.1
  have iu2 : IntegrableOn (fun z => |u.toFun z - c| ^ (2 : ℝ)) D := hint.2.2.2.2.1
  have ig2 : IntegrableOn (fun z => |euclideanNorm (u.grad z)| ^ (2 : ℝ)) D := hint.2.2.2.2.2.1
  have igq : IntegrableOn (fun z => |euclideanNorm (u.grad z)| ^ q) D := hint.2.2.2.2.2.2.1
  have ig1 : IntegrableOn (fun z => |euclideanNorm (u.grad z)| ^ (1 : ℝ)) D :=
    hint.2.2.2.2.2.2.2.1
  have iF2 : IntegrableOn (fun z => |euclideanNorm (F z)| ^ (2 : ℝ)) D := hint.2.2.2.2.2.2.2.2.1
  have iF1 : IntegrableOn (fun z => |euclideanNorm (F z)| ^ (1 : ℝ)) D := hint.2.2.2.2.2.2.2.2.2
  have hrestr : ∀ {V : Set (Vec d × ℝ)}, V ⊆ U ×ˢ I →
      volume.restrict V ≤ volume.restrict (U ×ˢ I) := fun hV => Measure.restrict_mono hV le_rfl
  clear hint
  -- the slice functions
  set φ5 : ℝ → ℝ := fun τ => ∫ y in ball x (5 * r), |u.toFun (y, τ) - c| ^ (2 : ℝ) with hφ5
  set φ2 : ℝ → ℝ := fun τ => ∫ y in ball x (2 * r), |u.toFun (y, τ) - c| ^ (2 : ℝ) with hφ2
  set ψ2 : ℝ → ℝ := fun τ => ∫ y in ball x (5 * r), |euclideanNorm (u.grad (y, τ))| ^ (2 : ℝ)
    with hψ2
  set ψq : ℝ → ℝ := fun τ => ∫ y in ball x (5 * r), |euclideanNorm (u.grad (y, τ))| ^ q
    with hψq
  have hφ2nn : ∀ τ, 0 ≤ φ2 τ := fun τ => integral_nonneg fun _ => by positivity
  have hφ5nn : ∀ τ, 0 ≤ φ5 τ := fun τ => integral_nonneg fun _ => by positivity
  have hψ2nn : ∀ τ, 0 ≤ ψ2 τ := fun τ => integral_nonneg fun _ => by positivity
  have hψqnn : ∀ τ, 0 ≤ ψq τ := fun τ => integral_nonneg fun _ => by positivity
  have hB5 : MeasurableSet (ball x (5 * r)) := measurableSet_ball' x _
  -- almost every slice
  have hslu : ∀ᵐ τ ∂(volume.restrict Jp),
      MemLp (fun y => u.toFun (y, τ) - c) 2 (volume.restrict (ball x (5 * r))) :=
    ae_slice_memLp_restrict (U := ball x (5 * r)) (J := Jp) (g := fun z => u.toFun z - c) hB5
      (hu2.mono_measure (Measure.restrict_mono hPD le_rfl))
  have hslg : ∀ᵐ τ ∂(volume.restrict Jp),
      MemLp (fun y => euclideanNorm (u.grad (y, τ))) 2 (volume.restrict (ball x (5 * r))) := by
    have h : ∀ᵐ τ ∂(volume.restrict Jp), ∀ i : Fin d,
        MemLp (fun y => u.grad (y, τ) i) 2 (volume.restrict (ball x (5 * r))) :=
      ae_all_iff.2 fun i => ae_slice_memLp_restrict (U := ball x (5 * r)) (J := Jp)
        (g := fun z => u.grad z i) hB5 ((hgc i).mono_measure (Measure.restrict_mono hPD le_rfl))
    filter_upwards [h] with τ hτ
    exact memLp_euclideanNorm_of_coord_any hτ
  -- the slice inequality at almost every time, as real numbers
  have hslice : ∀ᵐ τ ∂(volume.restrict Jp),
      φ2 τ ≤ φ5 τ ∧
      Real.sqrt (ω⁻¹ * φ5 τ) ≤ A * (ω⁻¹ * ψq τ) ^ (1 / q) + A * m ∧
      (ω⁻¹ * ψq τ) ^ (1 / q) ≤ Real.sqrt (ω⁻¹ * ψ2 τ) :=
    ae_slice_bounds_ir (w := fun z => u.toFun z - c) (g := fun z => euclideanNorm (u.grad z))
      hφ2 hφ5 hψ2 hψq hωdef (by positivity) (by linarith) hq0 hq2.le hA0 hm0 hc hslu hslg
  -- Lemma 8.1 on `B_r × (t - r², T]` and on `B_{2r} × J`
  have hball2 : ball x (2 * r) ⊆ U := hB _ (by linarith)
  have hball4 : ball x (2 * (2 * r)) ⊆ U := hB _ (by linarith)
  have hIJ : Ioc (t - r ^ 2 - 3 * r ^ 2) T ⊆ I := hIsub _ _ (by linarith) hTT5
  have hIE' : Ioc (t - r ^ 2 - 3 * r ^ 2 - 3 * (2 * r) ^ 2) T ⊆ I :=
    hIsub _ _ (by linarith) hTT5
  have hFE : ∀ i, MemLp (fun z => F z i) 2 (volume.restrict E) :=
    fun i => (hF i).mono_measure (hrestr (prod_mono hball2 hIJ))
  have hFE' : ∀ i, MemLp (fun z => F z i) 2 (volume.restrict E') :=
    fun i => (hF i).mono_measure (hrestr (prod_mono hball4 hIE'))
  have hW : (∫ y in ball x r, (u.toFun (y, T) - c) ^ 2) + ∫ z in Q, euclideanSq (u.grad z) ≤
      C₀ * (r ^ 2)⁻¹ * (∫ z in E, (u.toFun z - c) ^ 2) + C₀ * ∫ z in E, euclideanSq (F z) :=
    (hCacc a U I hI u F hsol x r (t - r ^ 2) T hr (by linarith) (by linarith) hball2 hIJ hFE c T
      ⟨by linarith, le_rfl⟩).2.2.2.2
  have hSl : ∀ s ∈ J, φ2 s ≤ C₀ * ((2 * r) ^ 2)⁻¹ * (∫ z in E', (u.toFun z - c) ^ 2) +
      C₀ * ∫ z in E', euclideanSq (F z) := by
    intro s hs
    have h : (∫ y in ball x (2 * r), (u.toFun (y, s) - c) ^ 2) +
        ∫ z in ball x (2 * r) ×ˢ Ioc (t - r ^ 2 - 3 * r ^ 2) s, euclideanSq (u.grad z) ≤
        C₀ * ((2 * r) ^ 2)⁻¹ * (∫ z in E', (u.toFun z - c) ^ 2) +
          C₀ * ∫ z in E', euclideanSq (F z) :=
      (hCacc a U I hI u F hsol x (2 * r) (t - r ^ 2 - 3 * r ^ 2) T (by positivity) (by linarith)
        (by linarith) hball4 hIE' hFE' c s hs).2.2.2.2
    have hen : 0 ≤ ∫ z in ball x (2 * r) ×ˢ Ioc (t - r ^ 2 - 3 * r ^ 2) s,
        euclideanSq (u.grad z) := integral_nonneg fun _ => euclideanSq_nonneg _
    have he : φ2 s = ∫ y in ball x (2 * r), (u.toFun (y, s) - c) ^ 2 := by
      simp only [hφ2, abs_rpow_two_eq]
    linarith
  clear hCacc hIsub hB
  -- the interpolation of Giaquinta and Struwe on `J`
  set S : ℝ := ω⁻¹ * (C₀ * ((2 * r) ^ 2)⁻¹ * (∫ z in E', (u.toFun z - c) ^ 2) +
    C₀ * ∫ z in E', euclideanSq (F z)) with hSdef
  have hS0 : 0 ≤ S := by
    have h1 : 0 ≤ ∫ z in E', (u.toFun z - c) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have h2 : 0 ≤ ∫ z in E', euclideanSq (F z) := integral_nonneg fun _ => euclideanSq_nonneg _
    have h3 : 0 ≤ ω⁻¹ := inv_nonneg.mpr hω.le
    positivity
  set aF : ℝ → ℝ := fun τ => Real.sqrt (ω⁻¹ * φ2 τ) with haF
  set bF : ℝ → ℝ := fun τ => (ω⁻¹ * ψq τ) ^ (1 / q) with hbF
  have hωi : 0 ≤ ω⁻¹ := inv_nonneg.mpr hω.le
  have hbq : ∀ τ, bF τ ^ q = ω⁻¹ * ψq τ := fun τ => by
    simp only [hbF]
    rw [← Real.rpow_mul (mul_nonneg hωi (hψqnn τ)), one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hJm : MeasurableSet J := measurableSet_Ioc
  have hGSh : ∀ᵐ τ ∂(volume.restrict J),
      0 ≤ aF τ ∧ aF τ ^ 2 ≤ S ∧ 0 ≤ bF τ ∧ aF τ ≤ A * (bF τ + m) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hJJp hslice, ae_restrict_mem hJm]
      with τ hτs hτJ
    obtain ⟨h25', hsp, -⟩ := hτs
    refine ⟨Real.sqrt_nonneg _, ?_, Real.rpow_nonneg (mul_nonneg hωi (hψqnn τ)) _, ?_⟩
    · simp only [haF]
      rw [Real.sq_sqrt (mul_nonneg hωi (hφ2nn τ)), hSdef]
      exact mul_le_mul_of_nonneg_left (hSl τ hτJ) hωi
    · calc aF τ ≤ Real.sqrt (ω⁻¹ * φ5 τ) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h25' hωi)
        _ ≤ A * bF τ + A * m := hsp
        _ = A * (bF τ + m) := by ring
  have hψqJp : IntegrableOn ψq Jp := integrableOn_slice_integral_rh (igq.mono_set hPD)
  have hb : IntegrableOn (fun τ => bF τ ^ q) J :=
    IntegrableOn.congr_fun (Integrable.const_mul (hψqJp.mono_set hJJp) ω⁻¹)
      (fun τ _ => (hbq τ).symm) hJm
  have hJ0 : volume J ≠ 0 := by
    rw [hJdef, Real.volume_Ioc]; exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hJt : volume J ≠ ⊤ := measure_Ioc_lt_top.ne
  have hGS := setAverage_sq_le_of_slice_bound hq1 hq2 hθ hJ0 hJt aF bF hA0 hm0 hS0 hGSh hb
  rw [← hθγ] at hGS
  -- `∫_E (u - c)² = |B_{5r}| |J| ⨍_J a²`
  set IE : ℝ := ∫ z in E, |u.toFun z - c| ^ (2 : ℝ) with hIEdef
  have hIEJ : IE = ∫ τ in J, φ2 τ := setIntegral_prod_slices_rh (iu2.mono_set (hEP.trans hPD))
  set α : ℝ := ⨍ τ in J, aF τ ^ 2 with hαdef
  have havg : α = VJ⁻¹ * (ω⁻¹ * IE) := by
    rw [hαdef, setAverage_eq, smul_eq_mul, ← hVJdef, hIEJ]
    congr 1
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hJm fun τ _ => ?_
    simp only [haF]
    rw [Real.sq_sqrt (mul_nonneg hωi (hφ2nn τ))]
  have hVJ0 : 0 < VJ := by linarith
  have hαIE : IE = ω * VJ * α := by
    rw [havg]; field_simp
  -- the energy on `Q`
  set W : ℝ := ∫ z in Q, |euclideanNorm (u.grad z)| ^ (2 : ℝ) with hWdef
  set IP2 : ℝ := ∫ z in P, |euclideanNorm (u.grad z)| ^ (2 : ℝ) with hIP2def
  set IPq : ℝ := ∫ z in P, |euclideanNorm (u.grad z)| ^ q with hIPqdef
  set IPF : ℝ := ∫ z in P, |euclideanNorm (F z)| ^ (2 : ℝ) with hIPFdef
  set IPu : ℝ := ∫ z in P, |u.toFun z - c| ^ (2 : ℝ) with hIPudef
  have hIP20 : 0 ≤ IP2 := integral_nonneg fun _ => by positivity
  have hIPq0 : 0 ≤ IPq := integral_nonneg fun _ => by positivity
  have hIPF0 : 0 ≤ IPF := integral_nonneg fun _ => by positivity
  have hW' : W ≤ C₀ * (r ^ 2)⁻¹ * IE + C₀ * IPF := by
    have hQeq : W = ∫ z in Q, euclideanSq (u.grad z) := by
      simp only [hWdef, abs_euclideanNorm_rpow_two]
    have hEeq : ∫ z in E, (u.toFun z - c) ^ 2 = IE := by
      simp only [hIEdef, abs_rpow_two_eq]
    have hEF : ∫ z in E, euclideanSq (F z) ≤ IPF := by
      calc ∫ z in E, euclideanSq (F z) = ∫ z in E, |euclideanNorm (F z)| ^ (2 : ℝ) := by
            simp only [abs_euclideanNorm_rpow_two]
        _ ≤ IPF := setIntegral_mono_set (iF2.mono_set hPD)
            (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall hEP)
    have hsl0 : 0 ≤ ∫ y in ball x r, (u.toFun (y, T) - c) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    rw [hEeq] at hW
    linarith [mul_le_mul_of_nonneg_left hEF hC₀.le]
  -- the bound of `S` by the slice inequality
  have hIE'u : ∫ z in E', (u.toFun z - c) ^ 2 ≤ IPu := by
    calc ∫ z in E', (u.toFun z - c) ^ 2 = ∫ z in E', |u.toFun z - c| ^ (2 : ℝ) := by
          simp only [abs_rpow_two_eq]
      _ ≤ IPu := setIntegral_mono_set (iu2.mono_set hPD)
          (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall hE'P)
  have hIE'F : ∫ z in E', euclideanSq (F z) ≤ IPF := by
    calc ∫ z in E', euclideanSq (F z) = ∫ z in E', |euclideanNorm (F z)| ^ (2 : ℝ) := by
          simp only [abs_euclideanNorm_rpow_two]
      _ ≤ IPF := setIntegral_mono_set (iF2.mono_set hPD)
          (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall hE'P)
  have hφ5int : IntegrableOn φ5 Jp := integrableOn_slice_integral_rh (iu2.mono_set hPD)
  have hψ2int : IntegrableOn ψ2 Jp := integrableOn_slice_integral_rh (ig2.mono_set hPD)
  have hVJp : volume.real Jp = 25 * r ^ 2 := by
    rw [hJpdef, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; ring
  have hIPu_le : IPu ≤ 2 * A ^ 2 * IP2 + 2 * A ^ 2 * m ^ 2 * VP := by
    have hIPu : IPu = ∫ τ in Jp, φ5 τ := setIntegral_prod_slices_rh (iu2.mono_set hPD)
    have hIP2 : IP2 = ∫ τ in Jp, ψ2 τ := setIntegral_prod_slices_rh (ig2.mono_set hPD)
    have h := setIntegral_le_of_ae_slice_ir (b := fun τ => (ω⁻¹ * ψq τ) ^ (1 / q))
      measure_Ioc_lt_top.ne hω hA0 hm0 hφ5nn
      hψ2nn hφ5int hψ2int (by
        filter_upwards [hslice] with τ hτ
        exact ⟨hτ.2.1, hτ.2.2⟩)
    rw [hIPu, hIP2]
    refine h.trans (le_of_eq ?_)
    rw [hVJp, hVP]; ring
  -- the bound of `m`
  have hGle : ∀ z, ‖G z‖ ≤ Λ * euclideanNorm (u.grad z) + euclideanNorm (F z) := fun z =>
    (norm_le_euclideanNorm_rh _).trans ((euclideanNorm_add_le _ _).trans
      (add_le_add (euclideanNorm_coefficient_mulVec_le_ir hΛ0 a z.1 _) le_rfl))
  have ig1P : IntegrableOn (fun z => euclideanNorm (u.grad z)) P :=
    (ig1.mono_set hPD).congr_fun (fun z _ => by simp only [Real.rpow_one, abs_euclideanNorm_rh])
      hPm
  have iF1P : IntegrableOn (fun z => euclideanNorm (F z)) P :=
    (iF1.mono_set hPD).congr_fun (fun z _ => by simp only [Real.rpow_one, abs_euclideanNorm_rh])
      hPm
  set M1 : ℝ := VP⁻¹ * ∫ z in P, |euclideanNorm (u.grad z)| ^ (1 : ℝ) with hM1def
  set N1 : ℝ := VP⁻¹ * ∫ z in P, |euclideanNorm (F z)| ^ (1 : ℝ) with hN1def
  have hm1 : m ≤ Λ * M1 + N1 := by
    have h := setAverage_norm_le_ir hGle ig1P iF1P
    have e1 : M1 = VP⁻¹ * ∫ z in P, euclideanNorm (u.grad z) := by
      simp only [hM1def, Real.rpow_one, abs_euclideanNorm_rh]
    have e2 : N1 = VP⁻¹ * ∫ z in P, euclideanNorm (F z) := by
      simp only [hN1def, Real.rpow_one, abs_euclideanNorm_rh]
    rw [e1, e2, hmdef]
    exact h
  have hgP : AEStronglyMeasurable (fun z => euclideanNorm (u.grad z)) (volume.restrict P) :=
    (hgn.mono_measure (Measure.restrict_mono hPD le_rfl)).aestronglyMeasurable
  have hFP : AEStronglyMeasurable (fun z => euclideanNorm (F z)) (volume.restrict P) :=
    (hFn.mono_measure (Measure.restrict_mono hPD le_rfl)).aestronglyMeasurable
  have hM1q : M1 ≤ (VP⁻¹ * IPq) ^ (1 / q) := by
    have h := normalized_rpow_mean_le hP0 hPt one_pos hq1 hgP (ig1.mono_set hPD) (igq.mono_set hPD)
    rw [div_one, Real.rpow_one] at h
    exact h
  have hM12 : M1 ≤ Real.sqrt (VP⁻¹ * IP2) := by
    have h := normalized_rpow_mean_le hP0 hPt one_pos one_le_two hgP (ig1.mono_set hPD)
      (ig2.mono_set hPD)
    rw [Real.sqrt_eq_rpow]
    rw [div_one, Real.rpow_one] at h
    exact h
  have hN12 : N1 ≤ Real.sqrt (VP⁻¹ * IPF) := by
    have h := normalized_rpow_mean_le hP0 hPt one_pos one_le_two hFP (iF1.mono_set hPD)
      (iF2.mono_set hPD)
    rw [Real.sqrt_eq_rpow]
    rw [div_one, Real.rpow_one] at h
    exact h
  have hΨJ : ∫ τ in J, ψq τ ≤ IPq := by
    rw [hIPqdef, setIntegral_prod_slices_rh (igq.mono_set hPD)]
    exact setIntegral_mono_set hψqJp (Eventually.of_forall fun τ => hψqnn τ)
      (Eventually.of_forall hJJp)
  have hBJ : ⨍ τ in J, bF τ ^ q = VJ⁻¹ * (ω⁻¹ * ∫ τ in J, ψq τ) := by
    rw [setAverage_eq, smul_eq_mul, ← hVJdef]
    congr 1
    rw [← integral_const_mul]
    exact setIntegral_congr_fun hJm fun τ _ => hbq τ
  have hmono : ∀ {f : Vec d × ℝ → ℝ}, (∀ z, 0 ≤ f z) → IntegrableOn f D →
      ∫ z in P, f z ≤ ∫ z in D, f z := fun hf0 hfi =>
    setIntegral_mono_set hfi (Eventually.of_forall hf0) (Eventually.of_forall hPD)
  exact parabolicInteriorReverseHolder_box_arith hΛ0 hC₀ hkS0 hm0 hkS hK' hθ hθγ0 hq0 hq1 hr hω hω₁
    hωω hVP hVD1 hVD2 hVQ1 hVJ1 hVJ2 hSdef hAdef hIE'u hIPu_le hIE'F hm1 hM12 hM1q hN12 hIP20
    hIPq0 hIPF0 hBJ hΨJ (integral_nonneg fun τ => hψqnn τ) hGS hαIE hW'
    (hmono (fun _ => by positivity) ig2) (hmono (fun _ => by positivity) igq)
    (hmono (fun _ => by positivity) iF2)

/-! ## The reverse Hölder inequality on the truncated cylinders -/

/-- **The interior reverse Hölder inequality on truncated cylinders** (the hypothesis of the local
parabolic Gehring lemma, with `L = 5`). For every `θ₀ > 0` there is `K(θ₀, d, Λ) ≥ 1` such that for
a weak solution of `∂ₜu - ∇·(a∇u) = ∇·F` on `U × I`, `z = (x, t)` with `t ≤ 0`,
`B_{5r}(x) ⊆ U` and `(t - 25r², min(t + 25r², 0)] ⊆ I`,
`‖∇u‖_{L̲²(D_r(z))} ≤ θ₀ ‖∇u‖_{L̲²(D_{5r}(z))} + K (‖∇u‖_{L̲^q(D_{5r}(z))} + ‖F‖_{L̲²(D_{5r}(z))})`,
`D_ρ(z) = C_ρ(z) ∩ {s ≤ 0}`, `q = lowerSobolevExponent d`. -/
theorem parabolicInteriorReverseHolder_truncated {Λ : ℝ} (hΛ : 1 ≤ Λ) (hd : 1 ≤ d) :
    ∀ θ₀ : ℝ, 0 < θ₀ → ∃ K : ℝ, 1 ≤ K ∧
    ∀ (a : CoefficientField d Λ) (U : Set (Vec d)) (I : Set ℝ), IsOpen U → I.OrdConnected →
      ∀ (u : PDE.ParH1Function U I) (F : Vec d × ℝ → Vec d),
      (∀ i, MemLp (fun z => F z i) 2 (volume.restrict (U ×ˢ I))) →
      IsParabolicSolution a U I u F →
      ∀ (z : Vec d × ℝ) (r : ℝ), 0 < r → z.2 ≤ 0 → ball z.1 (5 * r) ⊆ U →
      Ioc (z.2 - (5 * r) ^ 2) (min (z.2 + (5 * r) ^ 2) 0) ⊆ I →
      spaceTimeMeanLpNorm (centeredCylinder z r ∩ {w | w.2 ≤ 0}) 2
          (fun w => euclideanNorm (u.grad w)) ≤
        ENNReal.ofReal θ₀ * spaceTimeMeanLpNorm (centeredCylinder z (5 * r) ∩ {w | w.2 ≤ 0}) 2
          (fun w => euclideanNorm (u.grad w)) +
        ENNReal.ofReal K *
          (spaceTimeMeanLpNorm (centeredCylinder z (5 * r) ∩ {w | w.2 ≤ 0})
              (ENNReal.ofReal (lowerSobolevExponent d)) (fun w => euclideanNorm (u.grad w)) +
            spaceTimeMeanLpNorm (centeredCylinder z (5 * r) ∩ {w | w.2 ≤ 0}) 2
              (fun w => euclideanNorm (F w))) := by
  obtain ⟨K₁, hK₁, hRH⟩ := parabolicInteriorReverseHolder_box (d := d) hΛ hd
  intro θ₀ hθ₀
  obtain ⟨K₂, hK₂, hK⟩ := hRH (θ₀ ^ 2 / (K₁ + 1)) (by positivity)
  have hsK : 0 ≤ Real.sqrt K₂ := Real.sqrt_nonneg _
  refine ⟨Real.sqrt K₂ + 1, by linarith, ?_⟩
  intro a U I hU hIc u F hF hsol z r hr hz hU5 hI5
  have h := hK a U I hU hIc u F hF hsol z.1 z.2 r hr hz hU5 hI5
  have hq1 : 1 ≤ lowerSobolevExponent d := one_le_lowerSobolevExponent d
  have hq2 : lowerSobolevExponent d < 2 := lowerSobolevExponent_lt_two d
  set q := lowerSobolevExponent d with hqdef
  have hq0 : 0 < q := by linarith
  simp only [spaceTimeMeanLpNorm_truncatedCylinder]
  -- the two boxes
  have hQD : truncatedBox z.1 z.2 r ⊆ truncatedBox z.1 z.2 (5 * r) :=
    prod_mono (ball_subset_ball_of_le' _ (by linarith))
      (Ioc_subset_Ioc (by nlinarith) (min_le_min (by nlinarith) le_rfl))
  have hDsub : truncatedBox z.1 z.2 (5 * r) ⊆ U ×ˢ I := prod_mono hU5 hI5
  have hpos : ∀ ρ, 0 < ρ → volume (truncatedBox z.1 z.2 ρ) ≠ 0 := fun ρ hρ =>
    volume_ball_prod_Ioc_ne_zero _ hρ (lt_min (by nlinarith) (by nlinarith [sq_nonneg ρ]))
  have hfin : ∀ ρ, volume (truncatedBox z.1 z.2 ρ) ≠ ⊤ := fun ρ =>
    volume_ball_prod_Ioc_ne_top _ _ _ _
  have hgD : MemLp (fun w => euclideanNorm (u.grad w)) 2
      (volume.restrict (truncatedBox z.1 z.2 (5 * r))) :=
    memLp_euclideanNorm_of_coord_any fun i =>
      (u.gradMemL2 i).mono_measure (Measure.restrict_mono hDsub le_rfl)
  have hFD : MemLp (fun w => euclideanNorm (F w)) 2
      (volume.restrict (truncatedBox z.1 z.2 (5 * r))) :=
    memLp_euclideanNorm_of_coord_any fun i =>
      (hF i).mono_measure (Measure.restrict_mono hDsub le_rfl)
  have hgQ : MemLp (fun w => euclideanNorm (u.grad w)) 2
      (volume.restrict (truncatedBox z.1 z.2 r)) :=
    hgD.mono_measure (Measure.restrict_mono hQD le_rfl)
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  have e1 := spaceTimeMeanLpNorm_eq_ofReal (hpos r hr) (hfin r) two_pos hgQ.aestronglyMeasurable
    (integrableOn_abs_rpow_of_memLp_two (hfin r) hgQ two_pos le_rfl)
  have e2 := spaceTimeMeanLpNorm_eq_ofReal (hpos _ (by positivity)) (hfin _) two_pos
    hgD.aestronglyMeasurable (integrableOn_abs_rpow_of_memLp_two (hfin _) hgD two_pos le_rfl)
  have e3 := spaceTimeMeanLpNorm_eq_ofReal (hpos _ (by positivity)) (hfin _) hq0
    hgD.aestronglyMeasurable (integrableOn_abs_rpow_of_memLp_two (hfin _) hgD hq0 hq2.le)
  have e4 := spaceTimeMeanLpNorm_eq_ofReal (hpos _ (by positivity)) (hfin _) two_pos
    hFD.aestronglyMeasurable (integrableOn_abs_rpow_of_memLp_two (hfin _) hFD two_pos le_rfl)
  rw [h2, e1, e2, e3, e4]
  -- the real inequality
  set w := (volume.real (truncatedBox z.1 z.2 r))⁻¹ *
    ∫ y in truncatedBox z.1 z.2 r, |euclideanNorm (u.grad y)| ^ (2 : ℝ) with hwdef
  set X := (volume.real (truncatedBox z.1 z.2 (5 * r)))⁻¹ *
    ∫ y in truncatedBox z.1 z.2 (5 * r), |euclideanNorm (u.grad y)| ^ (2 : ℝ) with hXdef
  set Y := (volume.real (truncatedBox z.1 z.2 (5 * r)))⁻¹ *
    ∫ y in truncatedBox z.1 z.2 (5 * r), |euclideanNorm (u.grad y)| ^ q with hYdef
  set Z := (volume.real (truncatedBox z.1 z.2 (5 * r)))⁻¹ *
    ∫ y in truncatedBox z.1 z.2 (5 * r), |euclideanNorm (F y)| ^ (2 : ℝ) with hZdef
  have hX0 : 0 ≤ X :=
    mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg fun _ => by positivity)
  have hY0 : 0 ≤ Y :=
    mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg fun _ => by positivity)
  have hZ0 : 0 ≤ Z :=
    mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg fun _ => by positivity)
  set K := Real.sqrt K₂ + 1 with hKdef
  have hKK : K₂ ≤ K ^ 2 := by
    have := Real.sq_sqrt hK₂
    nlinarith
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  set sY := Y ^ (1 / q) with hsYdef
  have hsY0 : 0 ≤ sY := Real.rpow_nonneg hY0 _
  have hsY2 : sY ^ 2 = Y ^ (2 / q) := by
    rw [hsYdef, ← Real.rpow_natCast, ← Real.rpow_mul hY0]; congr 1; push_cast; ring
  have hR0 : 0 ≤ θ₀ * Real.sqrt X + K * (sY + Real.sqrt Z) := by positivity
  rw [← ENNReal.ofReal_add hsY0 (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ K by linarith),
    ← ENNReal.ofReal_mul hθ₀.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsX := Real.sq_sqrt hX0
  have hsZ := Real.sq_sqrt hZ0
  have hc1 : θ₀ ^ 2 / (K₁ + 1) * K₁ ≤ θ₀ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg θ₀]
  have hw : w ≤ (θ₀ * Real.sqrt X + K * (sY + Real.sqrt Z)) ^ 2 := by
    have h' : w ≤ θ₀ ^ 2 * X + K ^ 2 * (sY ^ 2 + Real.sqrt Z ^ 2) := by
      rw [hsY2, hsZ]
      calc w ≤ θ₀ ^ 2 / (K₁ + 1) * K₁ * X + K₂ * (Y ^ (2 / q) + Z) := h
        _ ≤ θ₀ ^ 2 * X + K ^ 2 * (Y ^ (2 / q) + Z) := by
          have hY2 : 0 ≤ Y ^ (2 / q) := Real.rpow_nonneg hY0 _
          exact add_le_add (mul_le_mul_of_nonneg_right hc1 hX0)
            (mul_le_mul_of_nonneg_right hKK (by positivity))
    rw [← hsX] at h'
    have hK0 : 0 ≤ K := by linarith
    nlinarith [mul_nonneg (mul_nonneg hθ₀.le (Real.sqrt_nonneg X)) (mul_nonneg hK0
      (add_nonneg hsY0 (Real.sqrt_nonneg Z))), mul_nonneg (mul_nonneg hK0 hK0)
      (mul_nonneg hsY0 (Real.sqrt_nonneg Z))]
  calc Real.sqrt w ≤ Real.sqrt ((θ₀ * Real.sqrt X + K * (sY + Real.sqrt Z)) ^ 2) :=
        Real.sqrt_le_sqrt hw
    _ = θ₀ * Real.sqrt X + K * (sY + Real.sqrt Z) := Real.sqrt_sq hR0

end QSH
