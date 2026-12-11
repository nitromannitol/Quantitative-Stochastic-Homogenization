import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820CorrectorScale
import QuantitativeStochasticHomogenization.Ch08.Sec05.CentredCaccioppoli
import QuantitativeStochasticHomogenization.Ch08.Sec03.Statements
import QuantitativeStochasticHomogenization.Ch03.Sec04.BallMeanSquareComparison
import QuantitativeStochasticHomogenization.Ch04.Sec04.HarmonicPairSpace
import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectedGramLowerBound

/-!
# Theorem 8.20: Theorem 8.7 at every centre above the lattice scale

Armstrong–Kuusi–Mourrat, Section 8.5, proof of Theorem 8.15 (AKM.txt 20096-20110: "An application
of Theorem 8.7 yields that, for every `x, y` and `t > s > 0` with `½√(t - s) ⩾ X_s(x)`, ..."), with
the minimal scale `X_s(x)` of Remark 8.14 (AKM 19935-19960), as used in the proof of Theorem 8.20.
Theorem 8.7 is stated at the origin and at the final time `0`. The book applies it at every centre
`(t, x)` above `X_s(x)`. This file derives that use from `theorem_8_7_statement`, which is a
hypothesis here.

* `scalarRms_sub_setAverage_le_sqrt_ratio`: for `S ⊆ T`, the mean is the best constant on `S`,
  and `‖f - c‖_{L̲²(S)} ⩽ (|T|/|S|)^{1/2} ‖f - c‖_{L̲²(T)}`.
* `volume_real_backwardCylinder`: `|Q_ρ(t, x)| = ρ^{d+2} |B_1|`.
* `parabolicLipschitz_of_translate`: if (8.24) holds at the origin above a scale `X_b` for the
  translate `b = a(v + ·)`, then (8.24) holds for `a` at every centre `(t₀, x)` with
  `|x - v| ⩽ r` and `X_b ⩽ 2r`, with the constant `4 · 4^{d+2} max(C, 1)`.
* `exists_lattice_parabolicLipschitzEstimateAbove`: the lattice family `Y(z) = X(a(z + ·))` of
  translated Theorem 8.7 scales (stationarity of the law gives `Y(z) ⩽ O_s(C)`), and, almost
  surely, `ParabolicLipschitzEstimateAbove a (latticeSupScale Y) C'`.

Filled gap: the book does not spell out the passage from the origin to a general centre. The
coefficients do not depend on time and the law is stationary, so (8.24) holds at each lattice point
`v` and every final time `t₀` above `X(a(v + ·))`. For a general `x`, the nearest lattice point
`v` gives `Q_r(t₀, x) ⊆ Q_{2r}(t₀, v)` and `Q_{R/2}(t₀, v) ⊆ Q_R(t₀, x)` when `4r ⩽ R`. Since the
mean is the best constant, the volume ratios `2^{d+2}` of these cylinders give (8.24) at `x`. The
case `4r > R` is direct.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The mean as the best constant on a smaller set -/

/-- For `S ⊆ T`, `‖f - (f)_S‖_{L̲²(S)} ⩽ (|T| / |S|)^{1/2} ‖f - c‖_{L̲²(T)}` for every constant
`c`. -/
theorem scalarRms_sub_setAverage_le_sqrt_ratio {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S T : Set α} (hST : S ⊆ T) (hS : 0 < μ.real S) (hT : μ T ≠ ⊤) {f : α → ℝ}
    (hf : MemLp f 2 (μ.restrict T)) (c : ℝ) :
    scalarRms μ S (fun z => f z - ⨍ w in S, f w ∂μ) ≤
      Real.sqrt (μ.real T / μ.real S) * scalarRms μ T (fun z => f z - c) := by
  have hS' : μ S ≠ ⊤ := ne_top_of_le_ne_top hT (measure_mono hST)
  have hS0 : μ S ≠ 0 := by
    intro h
    rw [measureReal_def, h, ENNReal.toReal_zero] at hS
    exact lt_irrefl 0 hS
  have : IsFiniteMeasure (μ.restrict T) := isFiniteMeasure_restrict.2 hT
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hS'
  have hfS : MemLp f 2 (μ.restrict S) := hf.mono_measure (Measure.restrict_mono hST le_rfl)
  have hμS : (μ.restrict S).real univ ≠ 0 := by
    rw [measureReal_def, Measure.restrict_apply_univ]
    exact ENNReal.toReal_ne_zero.mpr ⟨hS0, hS'⟩
  have h1 : ⨍ z in S, (f z - ⨍ w in S, f w ∂μ) ^ 2 ∂μ ≤ ⨍ z in S, (f z - c) ^ 2 ∂μ := by
    rw [average_sq_sub_const _ hμS hfS, average_sq_sub_const _ hμS hfS]
    nlinarith [sq_nonneg (c - ⨍ w in S, f w ∂μ)]
  have hint : IntegrableOn (fun z => (f z - c) ^ 2) T μ :=
    (hf.sub (memLp_const c)).integrable_sq
  have h2 : ∫ z in S, (f z - c) ^ 2 ∂μ ≤ ∫ z in T, (f z - c) ^ 2 ∂μ :=
    setIntegral_mono_set hint (ae_of_all _ fun z => sq_nonneg _) hST.eventuallyLE
  have hT' : 0 < μ.real T := lt_of_lt_of_le hS (measureReal_mono hST hT)
  have hT0 : μ.real T ≠ 0 := hT'.ne'
  have hS0' : μ.real S ≠ 0 := hS.ne'
  have h3 : ⨍ z in S, (f z - c) ^ 2 ∂μ ≤ μ.real T / μ.real S * ⨍ z in T, (f z - c) ^ 2 ∂μ := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
    rw [show μ.real T / μ.real S * ((μ.real T)⁻¹ * ∫ z in T, (f z - c) ^ 2 ∂μ) =
      (μ.real S)⁻¹ * ∫ z in T, (f z - c) ^ 2 ∂μ by field_simp]
    exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hS.le)
  unfold scalarRms
  rw [← Real.sqrt_mul (div_nonneg hT'.le hS.le)]
  exact Real.sqrt_le_sqrt (h1.trans h3)

/-! ## Cylinders -/

/-- `|Q_ρ(t, x)| = ρ^{d+2} |B_1|`. -/
theorem volume_real_backwardCylinder (x : Vec d) (t : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    volume.real (backwardCylinder x t ρ) = ρ ^ (d + 2) * volume.real (ball (0 : Vec d) 1) := by
  unfold backwardCylinder
  rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
    ← measureReal_def, volume_real_ball_eq_mul x hρ, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by nlinarith)]
  ring

theorem volume_backwardCylinder_ne_top (x : Vec d) (t ρ : ℝ) :
    volume (backwardCylinder x t ρ) ≠ ⊤ := by
  unfold backwardCylinder
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top (volume_ball_ne_top' x ρ) measure_Ioo_lt_top.ne

private theorem volume_real_backwardCylinder_pos_lip (x : Vec d) (t : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < volume.real (backwardCylinder x t ρ) := by
  rw [volume_real_backwardCylinder x t hρ]
  exact mul_pos (pow_pos hρ _) (volume_real_ball_pos (0 : Vec d) one_pos)

private theorem volume_real_backwardCylinder_ratio_lip (x y : Vec d) (t : ℝ) {ρ₁ ρ₂ : ℝ}
    (h₁ : 0 < ρ₁) (h₂ : 0 < ρ₂) :
    volume.real (backwardCylinder y t ρ₂) / volume.real (backwardCylinder x t ρ₁) =
      (ρ₂ / ρ₁) ^ (d + 2) := by
  have hω := volume_real_ball_pos (0 : Vec d) one_pos
  rw [volume_real_backwardCylinder x t h₁, volume_real_backwardCylinder y t h₂, div_pow]
  field_simp

private theorem backwardCylinder_subset_lip {x y : Vec d} {t ρ₁ ρ₂ : ℝ}
    (h : euclideanNorm (x - y) + ρ₁ ≤ ρ₂) (hρ : 0 ≤ ρ₁) :
    backwardCylinder x t ρ₁ ⊆ backwardCylinder y t ρ₂ := by
  have hn : 0 ≤ euclideanNorm (x - y) := Real.sqrt_nonneg _
  have h12 : ρ₁ ≤ ρ₂ := by linarith
  exact prod_mono (ball_subset_ball_of_add_le h)
    (Ioo_subset_Ioo_left (by nlinarith [mul_le_mul h12 h12 hρ (hρ.trans h12)]))

/-! ## Space-time translates of solutions on `B_R × (t₀ - S, t₀)` -/

private theorem preimage_add_const_Ioo_top_lip (t₀ S : ℝ) :
    (· + t₀) ⁻¹' Ioo (t₀ - S) t₀ = Ioo (-S) 0 := by
  ext s
  simp only [mem_preimage, mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- A weak solution of `∂ₜu = ∇·G` restricts to every sub-cylinder `V × J ⊆ U × I`. -/
private theorem isParabolicFluxSolution_restrict_lip {U V : Set (Vec d)} {I J : Set ℝ}
    (hVU : V ⊆ U) (hJI : J ⊆ I) {u : PDE.ParH1Function U I} {G : Vec d × ℝ → Vec d}
    (hu : IsParabolicFluxSolution U I u G) :
    IsParabolicFluxSolution V J (PDE.Parabolic.NashLower.restrictParH1 hVU hJI u) G := by
  intro φ
  let φ' : PDE.ParTestFunction U (interior I) :=
    ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport,
      φ.tsupport_subset.trans (prod_mono hVU (interior_mono hJI))⟩
  obtain ⟨hint, hzero⟩ := hu φ'
  have hsub : V ×ˢ J ⊆ U ×ˢ I := prod_mono hVU hJI
  refine ⟨hint.mono_set hsub, ?_⟩
  have hKm : MeasurableSet (tsupport φ.toFun) := (isClosed_tsupport _).measurableSet
  have hKS : tsupport φ.toFun ⊆ V ×ˢ J :=
    φ.tsupport_subset.trans (prod_mono subset_rfl interior_subset)
  have heq := PDE.Parabolic.NashLower.setIntegral_eq_of_zero_off'
    (μ := (volume : Measure (Vec d × ℝ))) hsub hKm hKS
    (F := fun z => -(u.toFun z * PDE.parTimeDeriv φ.toFun z) +
      dot (G z) (PDE.parSpaceGrad φ.toFun z))
    (fun z hz => by
      have h0 : fderiv ℝ φ.toFun z = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hz
      simp [PDE.parTimeDeriv, PDE.parSpaceGrad, h0, dot])
  exact heq.trans hzero

/-- A weak solution of `∂ₜu − ∇·(a∇u) = 0` restricts to every sub-cylinder. -/
private theorem isParabolicSolution_restrict_lip {Λ : ℝ} (a : CoefficientField d Λ)
    {U V : Set (Vec d)} {I J : Set ℝ} (hVU : V ⊆ U) (hJI : J ⊆ I) {u : PDE.ParH1Function U I}
    (hu : IsParabolicSolution a U I u (fun _ => 0)) :
    IsParabolicSolution a V J (PDE.Parabolic.NashLower.restrictParH1 hVU hJI u) (fun _ => 0) :=
  isParabolicFluxSolution_restrict_lip hVU hJI
    (G := fun z => (a z.1).mulVec (u.grad z) + (fun _ => (0 : Vec d)) z) hu

/-- A solution on `B_R(x₀) × (t₀ - S, t₀)` translates to a solution on `B_R × (-S, 0)` with the
coefficient field `a(x₀ + ·)`. -/
private theorem exists_translate_solution_Ioo_lip {Λ : ℝ} (a : CoefficientField d Λ)
    (x₀ : Vec d) (t₀ R S : ℝ) (u : PDE.ParH1Function (ball x₀ R) (Ioo (t₀ - S) t₀))
    (hu : IsParabolicSolution a (ball x₀ R) (Ioo (t₀ - S) t₀) u (fun _ => 0)) :
    ∃ w : PDE.ParH1Function (ball (0 : Vec d) R) (Ioo (-S) 0),
      (∀ z, w.toFun z = u.toFun (spaceTimeShift x₀ t₀ z)) ∧
      IsParabolicSolution (translate x₀ a) (ball 0 R) (Ioo (-S) 0) w (fun _ => 0) := by
  rw [← preimage_add_left_ball_self x₀ R, ← preimage_add_const_Ioo_top_lip t₀ S]
  exact ⟨parH1Translate x₀ t₀ (measurableSet_ball' x₀ R) measurableSet_Ioo u, fun _ => rfl,
    isParabolicSolution_translate (F := fun _ => 0) a x₀ t₀ (measurableSet_ball' x₀ R)
      measurableSet_Ioo hu⟩

private theorem setAverage_cylinder_translate_lip (x₀ : Vec d) (t₀ ρ : ℝ)
    (f : Vec d × ℝ → ℝ) :
    ⨍ z in parabolicCylinder d ρ, f (spaceTimeShift x₀ t₀ z) =
      ⨍ z in backwardCylinder x₀ t₀ ρ, f z := by
  have h := setAverage_comp_spaceTimeShift x₀ t₀ (ball x₀ ρ ×ˢ Ioc (t₀ - ρ ^ 2) t₀) f
  rw [preimage_spaceTimeShift_cylinder] at h
  unfold parabolicCylinder backwardCylinder
  rw [← restrict_prod_Ioc_eq_Ioo]
  exact h

/-- The centred `L̲²` norm on `Q_ρ` of the translate is the centred `L̲²` norm on `Q_ρ(t₀, x₀)`. -/
private theorem scalarRms_osc_cylinder_translate_lip (x₀ : Vec d) (t₀ ρ : ℝ)
    (f g : Vec d × ℝ → ℝ) (hg : ∀ z, g z = f (spaceTimeShift x₀ t₀ z)) :
    scalarRms volume (parabolicCylinder d ρ) (fun z => g z - ⨍ y in parabolicCylinder d ρ, g y) =
      scalarRms volume (backwardCylinder x₀ t₀ ρ)
        (fun z => f z - ⨍ w in backwardCylinder x₀ t₀ ρ, f w) := by
  obtain rfl : g = fun z => f (spaceTimeShift x₀ t₀ z) := funext hg
  rw [setAverage_cylinder_translate_lip]
  exact scalarRms_cylinder_translate x₀ t₀ ρ
    (fun w => f w - ⨍ w in backwardCylinder x₀ t₀ ρ, f w)

/-! ## From the origin to a nearby centre -/

/-- **(8.24) at a centre near a lattice point.** If (8.24) holds at the origin, with final time
`0`, above the scale `X_b` and with constant `C`, for the translate `a(v + ·)`, then (8.24) holds
for `a` at `(t₀, x)` for every `r ⩽ R` with `|x - v| ⩽ r` and `X_b ⩽ 2r`, with the constant
`4 · 4^{d+2} max(C, 1)`.

Filled gap (the book applies Theorem 8.7 at every centre without comment): for `4r ⩽ R`,
`Q_r(t₀, x) ⊆ Q_{2r}(t₀, v)` and `Q_{R/2}(t₀, v) ⊆ Q_R(t₀, x)`, the volume ratios are `2^{d+2}`,
and the estimate at `v` is the one at the origin for `a(v + ·)` after the space-time translation;
for `4r > R` the estimate holds by the volume ratio `(R/r)^{d+2} ⩽ 4^{d+2}`. -/
theorem parabolicLipschitz_of_translate {Λ C : ℝ} (hC : 0 < C) (a : CoefficientField d Λ)
    {x v : Vec d} {Xb t₀ r R : ℝ}
    (H : ∀ R' : ℝ, Xb ≤ R' →
      ∀ w : PDE.ParH1Function (ball (0 : Vec d) R') (Ioo (-(R' ^ 2)) 0),
        IsParabolicSolution (translate v a) (ball 0 R') (Ioo (-(R' ^ 2)) 0) w (fun _ => 0) →
        ∀ r' : ℝ, Xb ≤ r' → r' ≤ R' →
          1 / r' * scalarRms volume (parabolicCylinder d r')
              (fun z => w.toFun z - ⨍ y in parabolicCylinder d r', w.toFun y) ≤
            C / R' * scalarRms volume (parabolicCylinder d R')
              (fun z => w.toFun z - ⨍ y in parabolicCylinder d R', w.toFun y))
    (hxv : euclideanNorm (x - v) ≤ r) (hXb : Xb ≤ 2 * r) (hr : 0 < r) (hrR : r ≤ R)
    (u : PDE.ParH1Function (ball x R) (Ioo (t₀ - R ^ 2) t₀))
    (hu : IsParabolicSolution a (ball x R) (Ioo (t₀ - R ^ 2) t₀) u (fun _ => 0)) :
    1 / r * scalarRms volume (backwardCylinder x t₀ r)
        (fun z => u.toFun z - ⨍ w in backwardCylinder x t₀ r, u.toFun w) ≤
      4 * 4 ^ (d + 2) * max C 1 / R * scalarRms volume (backwardCylinder x t₀ R)
        (fun z => u.toFun z - ⨍ w in backwardCylinder x t₀ R, u.toFun w) := by
  have hR : 0 < R := lt_of_lt_of_le hr hrR
  have hu2 : MemLp u.toFun 2 (volume.restrict (backwardCylinder x t₀ R)) := u.memL2
  set B := scalarRms volume (backwardCylinder x t₀ R)
    (fun z => u.toFun z - ⨍ w in backwardCylinder x t₀ R, u.toFun w) with hBdef
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  by_cases h4 : 4 * r ≤ R
  · -- `Q_r(t₀, x) ⊆ Q_{2r}(t₀, v) ⊆ Q_R(t₀, x)` and `Q_{R/2}(t₀, v) ⊆ Q_R(t₀, x)`
    have hvx : euclideanNorm (v - x) ≤ r := by rwa [euclideanNorm_sub_comm]
    have hsub1 : backwardCylinder x t₀ r ⊆ backwardCylinder v t₀ (2 * r) :=
      backwardCylinder_subset_lip (by linarith) hr.le
    have hsub3 : backwardCylinder v t₀ (2 * r) ⊆ backwardCylinder x t₀ R :=
      backwardCylinder_subset_lip (by linarith) (by linarith)
    have hsub2 : backwardCylinder v t₀ (R / 2) ⊆ backwardCylinder x t₀ R :=
      backwardCylinder_subset_lip (by linarith) (by linarith)
    set A2 := scalarRms volume (backwardCylinder v t₀ (2 * r))
      (fun z => u.toFun z - ⨍ w in backwardCylinder v t₀ (2 * r), u.toFun w) with hA2def
    set A3 := scalarRms volume (backwardCylinder v t₀ (R / 2))
      (fun z => u.toFun z - ⨍ w in backwardCylinder v t₀ (R / 2), u.toFun w) with hA3def
    have h1 := scalarRms_sub_setAverage_le_sqrt_ratio hsub1
      (volume_real_backwardCylinder_pos_lip x t₀ hr) (volume_backwardCylinder_ne_top _ _ _)
      (hu2.mono_measure (Measure.restrict_mono hsub3 le_rfl))
      (⨍ w in backwardCylinder v t₀ (2 * r), u.toFun w)
    have h3 := scalarRms_sub_setAverage_le_sqrt_ratio hsub2
      (volume_real_backwardCylinder_pos_lip v t₀ (by linarith : (0 : ℝ) < R / 2))
      (volume_backwardCylinder_ne_top _ _ _) hu2
      (⨍ w in backwardCylinder x t₀ R, u.toFun w)
    rw [volume_real_backwardCylinder_ratio_lip x v t₀ hr (by linarith),
      show 2 * r / r = 2 by field_simp] at h1
    rw [volume_real_backwardCylinder_ratio_lip v x t₀ (by linarith) hR,
      show R / (R / 2) = 2 by field_simp] at h3
    -- the estimate at the origin for the translate, restricted to `Q_{R/2}(t₀, v)`
    have hVU : ball v (R / 2) ⊆ ball x R := ball_subset_ball_of_add_le (by linarith)
    have hJI : Ioo (t₀ - (R / 2) ^ 2) t₀ ⊆ Ioo (t₀ - R ^ 2) t₀ :=
      Ioo_subset_Ioo_left (by nlinarith)
    have hu1 := isParabolicSolution_restrict_lip a hVU hJI hu
    obtain ⟨w, hw, hwsol⟩ := exists_translate_solution_Ioo_lip a v t₀ (R / 2) ((R / 2) ^ 2)
      (PDE.Parabolic.NashLower.restrictParH1 hVU hJI u) hu1
    have hH := H (R / 2) (by linarith) w hwsol (2 * r) hXb (by linarith)
    rw [scalarRms_osc_cylinder_translate_lip v t₀ (2 * r) u.toFun w.toFun hw,
      scalarRms_osc_cylinder_translate_lip v t₀ (R / 2) u.toFun w.toFun hw] at hH
    have hA2 : 0 ≤ A2 := Real.sqrt_nonneg _
    set s := Real.sqrt ((2 : ℝ) ^ (d + 2)) with hsdef
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have hss : s * s = 2 ^ (d + 2) := Real.mul_self_sqrt (by positivity)
    calc 1 / r * scalarRms volume (backwardCylinder x t₀ r)
          (fun z => u.toFun z - ⨍ w in backwardCylinder x t₀ r, u.toFun w)
        ≤ 1 / r * (s * A2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * s * (1 / (2 * r) * A2) := by field_simp
      _ ≤ 2 * s * (C / (R / 2) * A3) := mul_le_mul_of_nonneg_left hH (by positivity)
      _ ≤ 2 * s * (C / (R / 2) * (s * B)) := by gcongr
      _ = 4 * (s * s) * C / R * B := by field_simp; ring
      _ = 4 * 2 ^ (d + 2) * C / R * B := by rw [hss]
      _ ≤ 4 * 4 ^ (d + 2) * max C 1 / R * B := by
          gcongr
          · norm_num
          · exact le_max_left _ _
  · -- `4r > R`: the volume ratio `(R/r)^{d+2} ⩽ 4^{d+2}`
    have h4 : R < 4 * r := not_le.1 h4
    have hsub : backwardCylinder x t₀ r ⊆ backwardCylinder x t₀ R :=
      prod_mono (fun y (hy : euclideanNorm (y - x) < r) =>
        (show euclideanNorm (y - x) < R from lt_of_lt_of_le hy hrR))
        (Ioo_subset_Ioo_left (by nlinarith))
    have h1 := scalarRms_sub_setAverage_le_sqrt_ratio hsub
      (volume_real_backwardCylinder_pos_lip x t₀ hr) (volume_backwardCylinder_ne_top _ _ _) hu2
      (⨍ w in backwardCylinder x t₀ R, u.toFun w)
    rw [volume_real_backwardCylinder_ratio_lip x x t₀ hr hR] at h1
    have hq1 : 1 ≤ R / r := (one_le_div hr).2 hrR
    have hq4 : R / r ≤ 4 := (div_le_iff₀ hr).2 (by linarith)
    have hqpow : (R / r) ^ (d + 2) ≤ 4 ^ (d + 2) :=
      pow_le_pow_left₀ (by linarith) hq4 _
    have hq1' : 1 ≤ (R / r) ^ (d + 2) := one_le_pow₀ hq1
    have hsq : Real.sqrt ((R / r) ^ (d + 2)) ≤ 4 ^ (d + 2) := by
      calc Real.sqrt ((R / r) ^ (d + 2)) ≤ Real.sqrt (((R / r) ^ (d + 2)) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = (R / r) ^ (d + 2) := Real.sqrt_sq (by linarith)
        _ ≤ 4 ^ (d + 2) := hqpow
    have hrR4 : 1 / r ≤ 4 / R := by
      rw [div_le_div_iff₀ hr hR]
      linarith
    calc 1 / r * scalarRms volume (backwardCylinder x t₀ r)
          (fun z => u.toFun z - ⨍ w in backwardCylinder x t₀ r, u.toFun w)
        ≤ 1 / r * (Real.sqrt ((R / r) ^ (d + 2)) * B) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 4 / R * (4 ^ (d + 2) * B) :=
          mul_le_mul hrR4 (mul_le_mul_of_nonneg_right hsq hB) (by positivity) (by positivity)
      _ = 4 * 4 ^ (d + 2) * 1 / R * B := by ring
      _ ≤ 4 * 4 ^ (d + 2) * max C 1 / R * B := by
          gcongr
          exact le_max_right _ _

/-! ## The lattice family of translated Theorem 8.7 scales -/

/-- **Theorem 8.7 at every centre above the lattice scale.** Assume Theorem 8.7
(`theorem_8_7_statement`). For `s ∈ (0, d)` there are `C₁, C' > 0` such that for every law `P`
there is a lattice family `Y ⩾ 1` with `Y(z) ⩽ O_s(C₁)`, namely the Theorem 8.7 scale of the
translate `a(z + ·)`, such that almost surely, if the lattice supremum is finite, (8.24) holds at
every centre `(t₀, x)` above `latticeSupScale Y x` (Remark 8.14) with the constant `C'`. -/
theorem exists_lattice_parabolicLipschitzEstimateAbove (h87 : theorem_8_7_statement) {Λ : ℝ}
    (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ C₁ C' : ℝ, 0 < C₁ ∧ 0 < C' ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ Y : CoefficientField d Λ → LatticeIndex d → ℝ, (∀ a z, 1 ≤ Y a z) ∧
        (∀ z, OsBound P (fun a => Y a z) s C₁) ∧
        ∀ᵐ a ∂P, BddAbove (range fun z => 2 * d * Y a z - euclideanNorm (latticeShift z)) →
          ParabolicLipschitzEstimateAbove a (latticeSupScale (Y a)) C' := by
  obtain ⟨C, hC, h⟩ := h87 d Λ hd hΛ s hs hsd
  refine ⟨C, 4 * 4 ^ (d + 2) * max C 1, hC, by positivity, fun P hP => ?_⟩
  obtain ⟨X, hXos, hX1, hXae⟩ := h P hP
  have hT : ∀ m : LatticeIndex d, MeasurePreserving (translate (latticeShift m)) P P :=
    fun m => ⟨measurable_translateCoefficient _, hP.2.1 m⟩
  refine ⟨fun a m => X (translate (latticeShift m) a), fun a m => hX1 _,
    fun m => hXos.comp_measurePreserving (hT m), ?_⟩
  have E1 := ae_all_iff.2 fun m => (hT m).quasiMeasurePreserving.ae hXae
  filter_upwards [E1] with a h1 hbdd x t₀ R _ u hu r hr hρr hrR
  obtain ⟨m, hm, hdr, hXr, -⟩ := exists_latticeShift_near_le_scale hd
    (Y := fun m => X (translate (latticeShift m) a)) (fun m => hX1 _) hbdd hρr
  exact parabolicLipschitz_of_translate hC a (h1 m) (hm.trans hdr) (by linarith) hr hrR u hu

end QSH
