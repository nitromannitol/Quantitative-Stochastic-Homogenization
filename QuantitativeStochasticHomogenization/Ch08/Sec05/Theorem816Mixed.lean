import QuantitativeStochasticHomogenization.Ch08.Sec05.Theorem816

/-!
# Theorem 8.16, (8.57): the mixed derivative of the elliptic Green function

Filled gap (AKM 20258-20278: "We prove only (8.55)"): (8.57) on the pattern of the proof of
(8.53) (AKM 20134-20181). For a.e. `x' ∈ B_r(x)` and each `i`, the function
`y' ↦ ∂_{x_i} G(x', y')` solves the equation off the pole `x'`; (3.17) and Caccioppoli in `y'`
bound its gradient on `B_{r'}(y)` by its `L²` norm on `B_{3|x-y|/8}(y)`; integrating over
`x' ∈ B_r(x)` and exchanging the integrals (Tonelli), (8.55) at the poles `y''` bounds the result.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Tools -/

private theorem volume_real_ball_mx (z : Vec d) {s : ℝ} (hs : 0 < s) :
    volume.real (ball z s) = s ^ d * (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal := by
  rw [measureReal_def, ball_eq_euclideanBall z hs]
  exact PDE.volume_euclideanBall_toReal_eq_unit_mul_of_pos z hs

private theorem volume_real_ball_pos_mx (z : Vec d) {s : ℝ} (hs : 0 < s) :
    0 < volume.real (ball z s) := by
  rw [volume_real_ball_mx z hs]
  exact mul_pos (pow_pos hs d) (PDE.volume_euclideanBall_toReal_pos 0 one_pos)

private theorem ball_subset_ball_mx {z : Vec d} {s t : ℝ} (h : s ≤ t) : ball z s ⊆ ball z t :=
  fun w (hw : euclideanNorm (w - z) < s) => show euclideanNorm (w - z) < t from hw.trans_le h

/-- `∫_U f² = |U| ‖f‖²_{L̲²(U)}`. -/
private theorem setIntegral_sq_eq_mx {U : Set (Vec d)} (hU : 0 < volume.real U)
    (f : Vec d → ℝ) : ∫ z in U, f z ^ 2 = volume.real U * scalarRms volume U f ^ 2 := by
  unfold scalarRms
  have h0 : 0 ≤ ⨍ z in U, f z ^ 2 := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hU.le) (integral_nonneg fun z => by positivity)
  rw [Real.sq_sqrt h0, setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hU.ne', one_mul]

/-- `∫_U |g|² = |U| ‖g‖²_{L̲²(U)}`. -/
private theorem setIntegral_euclideanSq_eq_mx {U : Set (Vec d)} (hU : 0 < volume.real U)
    (g : Vec d → Vec d) :
    ∫ z in U, euclideanSq (g z) = volume.real U * vectorRms volume U g ^ 2 := by
  unfold vectorRms
  have h0 : 0 ≤ ⨍ z in U, euclideanSq (g z) := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hU.le) (integral_nonneg fun z => euclideanSq_nonneg _)
  rw [Real.sq_sqrt h0, setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hU.ne', one_mul]

/-- `|g|²` is integrable when the components of `g` are in `L²`. -/
theorem integrable_euclideanSq_mx {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → Vec d} (hg : ∀ j, MemLp (fun z => g z j) 2 μ) :
    Integrable (fun z => euclideanSq (g z)) μ := by
  simp only [euclideanSq, dot]
  exact integrable_finsetSum _ fun j _ => by simpa [sq] using (hg j).integrable_sq

/-- **The variance is at most the second moment**: `‖v - (v)_S‖_{L̲²(S)} ≤ ‖v‖_{L̲²(S)}`. -/
theorem scalarRms_sub_average_le_scalarRms {S : Set (Vec d)} (hS0 : 0 < volume.real S)
    (hSt : volume S ≠ ⊤) {v : Vec d → ℝ} (hv : MemLp v 2 (volume.restrict S)) :
    scalarRms volume S (fun z => v z - ⨍ w in S, v w) ≤ scalarRms volume S v := by
  unfold scalarRms
  apply Real.sqrt_le_sqrt
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hSt
  have h1 : Integrable v (volume.restrict S) := hv.integrable one_le_two
  have h2 : Integrable (fun z => v z ^ 2) (volume.restrict S) := hv.integrable_sq
  set m := ⨍ w in S, v w with hm
  set V := volume.real S with hV
  have hm' : m = V⁻¹ * ∫ w in S, v w := by rw [hm, setAverage_eq, smul_eq_mul]
  have hI : ∫ z in S, (v z - m) ^ 2 =
      (∫ z in S, v z ^ 2) - 2 * m * (∫ z in S, v z) + m ^ 2 * V := by
    have e : (fun z => (v z - m) ^ 2) = fun z => (v z ^ 2 - 2 * m * v z) + m ^ 2 := by
      ext z; ring
    have h3 : Integrable (fun z => v z ^ 2 - 2 * m * v z) (volume.restrict S) :=
      h2.sub (h1.const_mul _)
    rw [e, integral_add h3 (integrable_const _), integral_sub h2 (h1.const_mul _),
      integral_const_mul, setIntegral_const, smul_eq_mul]
    ring
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, ← hV, hI]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hS0.le)
  have e2 : m ^ 2 * V = V⁻¹ * (∫ w in S, v w) ^ 2 := by
    rw [hm']; field_simp
  have e3 : 2 * m * (∫ w in S, v w) = 2 * (V⁻¹ * (∫ w in S, v w) ^ 2) := by
    rw [hm']; ring
  have : 0 ≤ V⁻¹ * (∫ w in S, v w) ^ 2 := by positivity
  linarith

/-! ## (3.17) and Caccioppoli -/

section Lip

variable {Λ : ℝ}

/-- **The gradient on `B_r(z)` by the oscillation on `B_R(z)`**: (3.17) from `3r/2` to `R`
(above the scale) and Caccioppoli from `B_r(z)` to `B_{3r/2}(z)`:
`‖g‖_{L̲²(B_r(z))} ≤ 96 √(4Λ(3/2)^d) CL R⁻¹ ‖v - (v)_{B_R(z)}‖_{L̲²(B_R(z))}`. -/
theorem vectorRms_le_of_lip (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {X : Vec d → ℝ} {CL : ℝ}
    (hLip : LipschitzEstimateAbove a X CL) {z : Vec d} {r R : ℝ} (hr : 0 < r)
    (hXr : X z ≤ r) (hrR : 3 * r / 2 ≤ R) {v : Vec d → ℝ} {g : Vec d → Vec d}
    (hv : MemLp v 2 (volume.restrict (ball z R)))
    (hg : ∀ i, MemLp (fun y => g y i) 2 (volume.restrict (ball z R)))
    (hw : HasWeakGradient (ball z R) v g)
    (hdiv : HasWeakDivergence (ball z R) (fun y => (a y).mulVec (g y)) (fun _ => 0)) :
    vectorRms volume (ball z r) g ≤
      96 * Real.sqrt (4 * Λ * (3 / 2) ^ d) * CL / R *
        scalarRms volume (ball z R) (fun w => v w - ⨍ u in ball z R, v u) := by
  set ρ := 3 * r / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  have hR : 0 < R := by linarith
  have hL := (hLip z R (by linarith) v g hv hg hw hdiv ρ hρ (by linarith) hrR).1
  set B := scalarRms volume (ball z R) (fun w => v w - ⨍ u in ball z R, v u) with hBdef
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  set A := scalarRms volume (ball z ρ) (fun w => v w - ⨍ u in ball z ρ, v u) with hAdef
  have hA : A ≤ ρ * (CL / R * B) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hρ] at hL
    linarith
  have hρsub : ball z ρ ⊆ ball z R := ball_subset_ball_mx hrR
  have hc := caccioppoli_ball hΛ a hr (by linarith : r < ρ) (v := v) (g := g)
    (hv.mono_measure (Measure.restrict_mono hρsub le_rfl))
    (fun i => (hg i).mono_measure (Measure.restrict_mono hρsub le_rfl)) (hw.mono hρsub)
    (TwoScale.hasWeakDivergence_mono hρsub hdiv) (⨍ u in ball z ρ, v u)
  have hVr := volume_real_ball_pos_mx z hr
  have hVρ := volume_real_ball_pos_mx z hρ
  have hratio : volume.real (ball z ρ) = (3 / 2) ^ d * volume.real (ball z r) := by
    rw [volume_real_ball_mx z hρ, volume_real_ball_mx z hr, hρdef,
      show 3 * r / 2 = 3 / 2 * r by ring, mul_pow, mul_assoc]
  rw [setIntegral_sq_eq_mx hVρ, ← hAdef, hratio,
    show 32 / (ρ - r) = 64 / r by rw [hρdef]; field_simp; ring] at hc
  have hq : 0 ≤ 4 * Λ * (3 / 2) ^ d := by
    have : (0 : ℝ) < Λ := by linarith
    positivity
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hrms : vectorRms volume (ball z r) g ≤ Real.sqrt (4 * Λ * (3 / 2) ^ d) * (64 / r) * A := by
    unfold vectorRms
    rw [Real.sqrt_le_left (by positivity), setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hVr,
      mul_pow, mul_pow, Real.sq_sqrt hq]
    calc ∫ y in ball z r, euclideanSq (g y)
        ≤ 4 * Λ * (64 / r) ^ 2 * ((3 / 2) ^ d * volume.real (ball z r) * A ^ 2) := hc
      _ = _ := by ring
  refine hrms.trans ?_
  calc Real.sqrt (4 * Λ * (3 / 2) ^ d) * (64 / r) * A
      ≤ Real.sqrt (4 * Λ * (3 / 2) ^ d) * (64 / r) * (ρ * (CL / R * B)) :=
        mul_le_mul_of_nonneg_left hA (by positivity)
    _ = 96 * Real.sqrt (4 * Λ * (3 / 2) ^ d) * CL / R * B := by
        rw [hρdef]; field_simp; ring

/-- **One section of (8.57)**: for a pole `x'` at which `y' ↦ DG(x', y')` solves the equation
with the weak gradient `DDG(x', ·)`, and `B_R(y)` avoiding `x'` (`X(y) ≤ r'`, `3r'/2 ≤ R`),
`∫_{B_{r'}(y)} |DDG(x', ·)|² ≤ |B_{r'}| k² |B_R|⁻¹ ∫_{B_R(y)} |DG(x', ·)|²` with
`k = 96 √(4Λ(3/2)^d) CL R⁻¹`. -/
theorem mixed_section_le (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {X : Vec d → ℝ} {CL : ℝ}
    (hCL : 0 ≤ CL) (hLip : LipschitzEstimateAbove a X CL) {DG : Vec d → Vec d → Vec d}
    {DDG : Vec d → Vec d → Mat d} {x' y : Vec d} {r' R : ℝ} (hr' : 0 < r') (hXr' : X y ≤ r')
    (hrR : 3 * r' / 2 ≤ R) (hRx : R < euclideanNorm (y - x'))
    (hx' : ∀ i : Fin d, HasWeakGradient {x'}ᶜ (fun y => DG x' y i) (fun y j => DDG x' y i j) ∧
      HasWeakDivergence {x'}ᶜ (fun y => (a y).mulVec (fun j => DDG x' y i j)) (fun _ => 0))
    (hL2 : ∀ (y' : Vec d) (R : ℝ), R < euclideanNorm (y' - x') →
      ∀ i j : Fin d, MemLp (fun y => DDG x' y i j) 2 (volume.restrict (ball y' R)))
    (hv : ∀ i, MemLp (fun y'' => DG x' y'' i) 2 (volume.restrict (ball y R))) :
    ∫ y'' in ball y r', ∑ i, ∑ j, DDG x' y'' i j ^ 2 ≤
      volume.real (ball y r') * (96 * Real.sqrt (4 * Λ * (3 / 2) ^ d) * CL / R) ^ 2 /
        volume.real (ball y R) * ∫ y'' in ball y R, euclideanSq (DG x' y'') := by
  have hR : 0 < R := by linarith
  set k := 96 * Real.sqrt (4 * Λ * (3 / 2) ^ d) * CL / R with hk
  have hk0 : 0 ≤ k := div_nonneg (mul_nonneg (by positivity) hCL) hR.le
  have hVr := volume_real_ball_pos_mx y hr'
  have hVR := volume_real_ball_pos_mx y hR
  have hball : ball y R ⊆ {x'}ᶜ := fun w (hw : euclideanNorm (w - y) < R) hwx => by
    rw [mem_singleton_iff.1 hwx, euclideanNorm_sub_comm] at hw
    linarith
  have hsub : ball y r' ⊆ ball y R := ball_subset_ball_mx (by linarith)
  -- each row
  have hrow : ∀ i, ∫ y'' in ball y r', ∑ j, DDG x' y'' i j ^ 2 ≤
      volume.real (ball y r') * k ^ 2 / volume.real (ball y R) *
        ∫ y'' in ball y R, DG x' y'' i ^ 2 := fun i => by
    have h1 := vectorRms_le_of_lip hΛ a hLip hr' hXr' hrR (v := fun y'' => DG x' y'' i)
      (g := fun y'' j => DDG x' y'' i j) (hv i) (fun j => hL2 y R hRx i j)
      ((hx' i).1.mono hball) (TwoScale.hasWeakDivergence_mono hball (hx' i).2)
    have h2 := h1.trans (mul_le_mul_of_nonneg_left
      (scalarRms_sub_average_le_scalarRms hVR (volume_ball_lt_top y R).ne (hv i)) hk0)
    have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    have e1 : ∫ y'' in ball y r', ∑ j, DDG x' y'' i j ^ 2 =
        volume.real (ball y r') * vectorRms volume (ball y r') (fun y'' j => DDG x' y'' i j) ^ 2 := by
      rw [← setIntegral_euclideanSq_eq_mx hVr]
      simp only [euclideanSq, dot, sq]
    have e2 : ∫ y'' in ball y R, DG x' y'' i ^ 2 =
        volume.real (ball y R) * scalarRms volume (ball y R) (fun y'' => DG x' y'' i) ^ 2 :=
      setIntegral_sq_eq_mx hVR _
    rw [mul_pow] at h3
    rw [e1, e2]
    calc volume.real (ball y r') *
          vectorRms volume (ball y r') (fun y'' j => DDG x' y'' i j) ^ 2
        ≤ volume.real (ball y r') *
          (k ^ 2 * scalarRms volume (ball y R) (fun y'' => DG x' y'' i) ^ 2) :=
          mul_le_mul_of_nonneg_left h3 hVr.le
      _ = _ := by field_simp
  -- sum over the rows
  have hint : ∀ i, Integrable (fun y'' => ∑ j, DDG x' y'' i j ^ 2)
      (volume.restrict (ball y r')) := fun i => by
    have := integrable_euclideanSq_mx (g := fun y'' j => DDG x' y'' i j)
      (fun j => (hL2 y R hRx i j).mono_measure (Measure.restrict_mono hsub le_rfl))
    simpa [euclideanSq, dot, sq] using this
  have hintv : ∀ i, Integrable (fun y'' => DG x' y'' i ^ 2) (volume.restrict (ball y R)) :=
    fun i => (hv i).integrable_sq
  rw [integral_finsetSum _ fun i _ => hint i]
  have e3 : ∫ y'' in ball y R, euclideanSq (DG x' y'') = ∑ i, ∫ y'' in ball y R, DG x' y'' i ^ 2 := by
    rw [← integral_finsetSum _ fun i _ => hintv i]
    simp only [euclideanSq, dot, sq]
  rw [e3, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hrow i

end Lip

/-! ## (8.57) -/

private theorem aestronglyMeasurable_euclideanNorm_mx {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {G : α → Vec d} (hG : ∀ i, AEStronglyMeasurable (fun z => G z i) μ) :
    AEStronglyMeasurable (fun z => euclideanNorm (G z)) μ :=
  Real.continuous_sqrt.comp_aestronglyMeasurable
    (Finset.aestronglyMeasurable_fun_sum (f := fun i z => G z i * G z i) Finset.univ
      fun i _ => (hG i).mul (hG i))

private theorem setMeanLpNorm_eq_ofReal_vectorRms_mx {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    {G : Vec d → Vec d} (hG : ∀ i, MemLp (fun x => G x i) 2 (volume.restrict U)) :
    setMeanLpNorm volume U 2 (fun x => euclideanNorm (G x)) =
      ENNReal.ofReal (vectorRms volume U G) := by
  unfold setMeanLpNorm
  have hg : MemLp (fun z => euclideanNorm (G z)) 2 (volume.restrict U) := by
    refine (memLp_finsetSum (f := fun i z => |G z i|) Finset.univ fun i _ => (hG i).abs).of_le
      (aestronglyMeasurable_euclideanNorm_mx fun i => (hG i).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (euclideanNorm_nonneg _),
      Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)]
    exact euclideanNorm_le_sum_abs_apply _
  have hint : ∫ z in U, ‖euclideanNorm (G z)‖ ^ (2 : ℝ) = ∫ z in U, euclideanSq (G z) :=
    integral_congr_ae (ae_of_all _ fun z => by
      dsimp only
      rw [Real.norm_of_nonneg (euclideanNorm_nonneg _), Real.rpow_two, euclideanNorm,
        Real.sq_sqrt (euclideanSq_nonneg _)])
  rw [(hg.smul_measure (ENNReal.inv_ne_top.2 hU0)).eLpNorm_eq_integral_rpow_norm two_ne_zero
    ENNReal.ofNat_ne_top, integral_smul_measure, ENNReal.toReal_ofNat, hint, vectorRms,
    setAverage_eq, ENNReal.toReal_inv, ← measureReal_def, Real.sqrt_eq_rpow, one_div]

/-- `s^{1/2} ≤ M` from `s ≤ M²`. -/
private theorem rpow_half_le_ofReal_mx {s : ℝ≥0∞} {M : ℝ} (hM : 0 ≤ M)
    (h : s ≤ ENNReal.ofReal (M ^ 2)) : s ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal M := by
  refine (ENNReal.rpow_le_rpow h (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq hM]

private theorem prod_restrict_volume_mx (S T : Set (Vec d)) :
    (volume.restrict S).prod (volume.restrict T) =
      (volume : Measure (Vec d × Vec d)).restrict (S ×ˢ T) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

section Mixed

variable {Λ : ℝ}

/-- **(8.57) for one pair of balls**, from (8.55) at the poles `y''` (input `h855`): for
`X(x) ≤ r ≤ ¼|x - y|` and `X(y) ≤ r' ≤ ¼|x - y|`,
`‖∇_x∇_y G‖_{L̲²(B_r(x) × B_{r'}(y))} ≤ 256 √(4Λ(3/2)^d) CL C₅ (5/8)^{1-d} |x - y|^{-d}`.
Filled gap (AKM 20258-20278, on the pattern of 20134-20181): for a.e. `x' ∈ B_r(x)`,
`mixed_section_le` on `B_{3|x-y|/8}(y)`; integration over `x'`, Tonelli, and (8.55) on `B_r(x)`
at each pole `y'' ∈ B_{3|x-y|/8}(y)` (`|x - y''| ≥ 5|x-y|/8`). The joint measurability of `DDG`
and of `DG` is used for Tonelli. -/
theorem mixed_le_of_gradient (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    {X : Vec d → ℝ} {CL C₅ : ℝ} (hCL : 0 ≤ CL) (hC₅ : 0 ≤ C₅)
    (hLip : LipschitzEstimateAbove a X CL) {DG : Vec d → Vec d → Vec d}
    {DDG : Vec d → Vec d → Mat d}
    (hDDG : ∀ᵐ x, (∀ i : Fin d, HasWeakGradient {x}ᶜ (fun y => DG x y i)
        (fun y j => DDG x y i j) ∧
      HasWeakDivergence {x}ᶜ (fun y => (a y).mulVec (fun j => DDG x y i j)) (fun _ => 0)) ∧
      ∀ (y' : Vec d) (R : ℝ), R < euclideanNorm (y' - x) →
        ∀ i j : Fin d, MemLp (fun y => DDG x y i j) 2 (volume.restrict (ball y' R)))
    (hDDGm : AEStronglyMeasurable (fun q : Vec d × Vec d => DDG q.1 q.2) volume)
    (hDGm : AEStronglyMeasurable (fun q : Vec d × Vec d => DG q.1 q.2) volume)
    (hX1 : ∀ z, 1 ≤ X z) {x y : Vec d}
    (h855 : ∀ y'' : Vec d, X x < euclideanNorm (x - y'') / 2 →
      ∀ r : ℝ, X x ≤ r → r ≤ euclideanNorm (x - y'') / 2 →
        MemLp (fun x' => DG x' y'') 2 (volume.restrict (ball x r)) ∧
        setMeanLpNorm volume (ball x r) 2 (fun x' => euclideanNorm (DG x' y'')) ≤
          ENNReal.ofReal (C₅ * euclideanNorm (x - y'') ^ (1 - (d : ℝ))))
    {r r' : ℝ} (hXr : X x ≤ r) (hrD : r ≤ euclideanNorm (x - y) / 4) (hXr' : X y ≤ r')
    (hr'D : r' ≤ euclideanNorm (x - y) / 4) :
    MemLp (fun q : Vec d × Vec d => fun i j => DDG q.1 q.2 i j) 2
        (volume.restrict (ball x r ×ˢ ball y r')) ∧
      setMeanLpNorm volume (ball x r ×ˢ ball y r') 2 (fun q => matFrobeniusNorm (DDG q.1 q.2)) ≤
        ENNReal.ofReal (256 * Real.sqrt (4 * Λ * (3 / 2) ^ d) * CL * C₅ *
          (5 / 8 : ℝ) ^ (1 - (d : ℝ)) * euclideanNorm (x - y) ^ (-(d : ℝ))) := by
  set D := euclideanNorm (x - y) with hDdef
  have hr0 : 0 < r := lt_of_lt_of_le one_pos ((hX1 x).trans hXr)
  have hr'0 : 0 < r' := lt_of_lt_of_le one_pos ((hX1 y).trans hXr')
  have hD : 0 < D := by linarith
  have hd1 : (1 : ℝ) - d ≤ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set R := 3 * D / 8 with hRdef
  have hR : 0 < R := by positivity
  have hAm : MeasurableSet (ball x r) := measurableSet_ball' x r
  have hVA := volume_real_ball_pos_mx x hr0
  have hVB := volume_real_ball_pos_mx y hR
  have hVBp := volume_real_ball_pos_mx y hr'0
  have hAt : volume (ball x r) ≠ ⊤ := (volume_ball_lt_top x r).ne
  have hBt : volume (ball y R) ≠ ⊤ := (volume_ball_lt_top y R).ne
  have hBpt : volume (ball y r') ≠ ⊤ := (volume_ball_lt_top y r').ne
  -- distances
  have hdist1 : ∀ y'' ∈ ball y R, 5 * D / 8 ≤ euclideanNorm (x - y'') := fun y'' hy => by
    have hy3 : euclideanNorm (y'' - y) < R := hy
    have t1 := euclideanNorm_add_le (x - y'') (y'' - y)
    rw [show x - y'' + (y'' - y) = x - y by abel] at t1
    linarith
  have hdist2 : ∀ x' ∈ ball x r, 3 * D / 4 ≤ euclideanNorm (y - x') := fun x' hx => by
    have hx3 : euclideanNorm (x' - x) < r := hx
    have t2 := euclideanNorm_add_le (y - x') (x' - x)
    rw [show y - x' + (x' - x) = y - x by abel, euclideanNorm_sub_comm y x] at t2
    linarith
  -- (8.55) at the poles `y''`
  set K5 := (C₅ * (5 * D / 8) ^ (1 - (d : ℝ))) ^ 2 with hK5
  have hK50 : 0 ≤ K5 := sq_nonneg _
  have hstepa : ∀ y'' ∈ ball y R, ∫⁻ x' in ball x r, ENNReal.ofReal (euclideanSq (DG x' y'')) ≤
      ENNReal.ofReal (volume.real (ball x r) * K5) := by
    intro y'' hy''
    have hd5 := hdist1 y'' hy''
    obtain ⟨hm, hn⟩ := h855 y'' (by linarith) r hXr (by linarith)
    have hcomp : ∀ i, MemLp (fun x' => DG x' y'' i) 2 (volume.restrict (ball x r)) :=
      memLp_pi_iff.1 hm
    rw [setMeanLpNorm_eq_ofReal_vectorRms_mx (fun h => by simp [measureReal_def, h] at hVA)
      hcomp] at hn
    have hpos : 0 ≤ C₅ * euclideanNorm (x - y'') ^ (1 - (d : ℝ)) :=
      mul_nonneg hC₅ (Real.rpow_nonneg (euclideanNorm_nonneg _) _)
    have hv := (ENNReal.ofReal_le_ofReal_iff hpos).1 hn
    have hmono : euclideanNorm (x - y'') ^ (1 - (d : ℝ)) ≤ (5 * D / 8) ^ (1 - (d : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hd5 hd1
    have hv' : vectorRms volume (ball x r) (fun x' => DG x' y'') ≤
        C₅ * (5 * D / 8) ^ (1 - (d : ℝ)) := hv.trans (mul_le_mul_of_nonneg_left hmono hC₅)
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_euclideanSq_mx hcomp)
      (ae_of_all _ fun _ => euclideanSq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [setIntegral_euclideanSq_eq_mx hVA, hK5]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hv' 2) hVA.le
  -- Tonelli for `|DG|²`
  set F : Vec d → Vec d → ℝ≥0∞ := fun x' y'' => ENNReal.ofReal (euclideanSq (DG x' y''))
    with hF
  have hcont : Continuous (fun v : Vec d => ENNReal.ofReal (euclideanSq v)) := by
    refine ENNReal.continuous_ofReal.comp ?_
    show Continuous (fun v : Vec d => ∑ i, v i * v i)
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i)
  have hFm : AEMeasurable (Function.uncurry F)
      ((volume.restrict (ball x r)).prod (volume.restrict (ball y R))) := by
    rw [prod_restrict_volume_mx]
    exact (hcont.comp_aestronglyMeasurable hDGm.restrict).aemeasurable
  have hT : ∫⁻ x' in ball x r, ∫⁻ y'' in ball y R, F x' y'' ≤
      ENNReal.ofReal (volume.real (ball x r) * K5) * volume (ball y R) := by
    rw [lintegral_lintegral_swap hFm]
    calc ∫⁻ y'' in ball y R, ∫⁻ x' in ball x r, F x' y''
        ≤ ∫⁻ y'' in ball y R, ENNReal.ofReal (volume.real (ball x r) * K5) :=
          lintegral_mono_ae ((ae_restrict_iff' (measurableSet_ball' y R)).2
            (ae_of_all _ hstepa))
      _ = _ := setLIntegral_const _ _
  have hTfin : ∫⁻ x' in ball x r, ∫⁻ y'' in ball y R, F x' y'' ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBt) hT
  -- the good poles `x'`
  have hgm : AEMeasurable (fun x' => ∫⁻ y'' in ball y R, F x' y'')
      (volume.restrict (ball x r)) := hFm.lintegral_prod_right'
  have hfin := ae_lt_top' hgm hTfin
  have hsec : ∀ᵐ x' ∂(volume.restrict (ball x r)),
      AEStronglyMeasurable (fun y'' => DG x' y'') (volume.restrict (ball y R)) := by
    have h := hDGm.restrict (s := ball x r ×ˢ ball y R)
    rw [← prod_restrict_volume_mx] at h
    filter_upwards [h.prodMk_left] with x' hx'
    exact hx'
  have hgood := ae_restrict_of_ae (s := ball x r) hDDG
  set cst := volume.real (ball y r') * (96 * Real.sqrt (4 * Λ * (3 / 2) ^ d) * CL / R) ^ 2 /
    volume.real (ball y R) with hcst
  have hcst0 : 0 ≤ cst :=
    div_nonneg (mul_nonneg measureReal_nonneg (sq_nonneg _)) measureReal_nonneg
  have hstepd : ∀ᵐ x' ∂(volume.restrict (ball x r)),
      ∫⁻ y'' in ball y r', ENNReal.ofReal (∑ i, ∑ j, DDG x' y'' i j ^ 2) ≤
        ENNReal.ofReal cst * ∫⁻ y'' in ball y R, F x' y'' := by
    filter_upwards [hgood, hfin, hsec, ae_restrict_mem hAm] with x' hg hf hs hx'A
    obtain ⟨hx', hL2⟩ := hg
    have hd2 := hdist2 x' hx'A
    have hRx : R < euclideanNorm (y - x') := by linarith
    have hv : ∀ i, MemLp (fun y'' => DG x' y'' i) 2 (volume.restrict (ball y R)) := fun i => by
      have hsi : AEStronglyMeasurable (fun y'' => DG x' y'' i) (volume.restrict (ball y R)) :=
        (continuous_apply i).comp_aestronglyMeasurable hs
      refine (memLp_two_iff_integrable_sq hsi).2 ⟨hsi.pow 2, ?_⟩
      refine lt_of_le_of_lt (lintegral_mono fun y'' => ?_) hf
      show ‖DG x' y'' i ^ 2‖ₑ ≤ ENNReal.ofReal (euclideanSq (DG x' y''))
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [euclideanSq, dot, sq]
      exact Finset.single_le_sum (f := fun j => DG x' y'' j * DG x' y'' j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    have hsl := mixed_section_le hΛ a hCL hLip hr'0 hXr' (by linarith) hRx hx' hL2 hv
    have hintL : Integrable (fun y'' => ∑ i, ∑ j, DDG x' y'' i j ^ 2)
        (volume.restrict (ball y r')) :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        ((hL2 y R hRx i j).mono_measure
          (Measure.restrict_mono (ball_subset_ball_mx (by linarith)) le_rfl)).integrable_sq
    have hintR := integrable_euclideanSq_mx hv
    rw [← ofReal_integral_eq_lintegral_ofReal hintL (ae_of_all _ fun _ => by positivity)]
    have e : ∫⁻ y'' in ball y R, F x' y'' =
        ENNReal.ofReal (∫ y'' in ball y R, euclideanSq (DG x' y'')) :=
      (ofReal_integral_eq_lintegral_ofReal hintR (ae_of_all _ fun _ => euclideanSq_nonneg _)).symm
    rw [e, ← ENNReal.ofReal_mul hcst0]
    exact ENNReal.ofReal_le_ofReal hsl
  -- Tonelli for `|DDG|²`
  have hcontH : Continuous (fun M : Mat d => ENNReal.ofReal (∑ i, ∑ j, M i j ^ 2)) :=
    ENNReal.continuous_ofReal.comp (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => (continuous_id.matrix_elem i j).pow 2)
  have hHm : AEMeasurable (fun q : Vec d × Vec d => ENNReal.ofReal (∑ i, ∑ j, DDG q.1 q.2 i j ^ 2))
      ((volume.restrict (ball x r)).prod (volume.restrict (ball y r'))) := by
    rw [prod_restrict_volume_mx]
    exact (hcontH.comp_aestronglyMeasurable hDDGm.restrict).aemeasurable
  have hI : ∫⁻ q in ball x r ×ˢ ball y r', ENNReal.ofReal (∑ i, ∑ j, DDG q.1 q.2 i j ^ 2) ≤
      ENNReal.ofReal cst * (ENNReal.ofReal (volume.real (ball x r) * K5) * volume (ball y R)) := by
    rw [← prod_restrict_volume_mx, lintegral_prod _ hHm]
    calc _ ≤ ∫⁻ x' in ball x r, ENNReal.ofReal cst * ∫⁻ y'' in ball y R, F x' y'' :=
          lintegral_mono_ae hstepd
      _ = ENNReal.ofReal cst * ∫⁻ x' in ball x r, ∫⁻ y'' in ball y R, F x' y'' :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by gcongr
  have hIfin : ∫⁻ q in ball x r ×ˢ ball y r', ENNReal.ofReal (∑ i, ∑ j, DDG q.1 q.2 i j ^ 2) < ⊤ :=
    hI.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_ball_lt_top y R)))
  -- `L²` on the product
  have hmeasP : AEStronglyMeasurable (fun q : Vec d × Vec d => DDG q.1 q.2)
      (volume.restrict (ball x r ×ˢ ball y r')) := hDDGm.restrict
  have hcomp : ∀ i j, MemLp (fun q : Vec d × Vec d => DDG q.1 q.2 i j) 2
      (volume.restrict (ball x r ×ˢ ball y r')) := fun i j => by
    have hsi : AEStronglyMeasurable (fun q : Vec d × Vec d => DDG q.1 q.2 i j)
        (volume.restrict (ball x r ×ˢ ball y r')) :=
      (continuous_id.matrix_elem i j).comp_aestronglyMeasurable hmeasP
    refine (memLp_two_iff_integrable_sq hsi).2
      ⟨hsi.pow 2, lt_of_le_of_lt (lintegral_mono fun q => ?_) hIfin⟩
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    exact (Finset.single_le_sum (f := fun j => DDG q.1 q.2 i j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, DDG q.1 q.2 i j ^ 2)
        (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i))
  refine ⟨memLp_pi_iff.2 fun i => memLp_pi_iff.2 fun j => hcomp i j, ?_⟩
  -- the normalized norm
  have hMf : 0 ≤ 256 * Real.sqrt (4 * Λ * (3 / 2) ^ d) * CL * C₅ * (5 / 8 : ℝ) ^ (1 - (d : ℝ)) *
      D ^ (-(d : ℝ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hCL) hC₅) (by positivity))
      (Real.rpow_nonneg hD.le _)
  have hkey : 96 * Real.sqrt (4 * Λ * (3 / 2) ^ d) * CL / R * (C₅ * (5 * D / 8) ^ (1 - (d : ℝ))) =
      256 * Real.sqrt (4 * Λ * (3 / 2) ^ d) * CL * C₅ * (5 / 8 : ℝ) ^ (1 - (d : ℝ)) *
        D ^ (-(d : ℝ)) := by
    rw [show 5 * D / 8 = 5 / 8 * D by ring, Real.mul_rpow (by norm_num) hD.le,
      show (1 : ℝ) - d = -d + 1 by ring, Real.rpow_add hD, Real.rpow_one, hRdef]
    field_simp
    ring
  have hint_eq : ∫⁻ q in ball x r ×ˢ ball y r', ‖matFrobeniusNorm (DDG q.1 q.2)‖ₑ ^ (2 : ℝ) =
      ∫⁻ q in ball x r ×ˢ ball y r', ENNReal.ofReal (∑ i, ∑ j, DDG q.1 q.2 i j ^ 2) := by
    refine lintegral_congr fun q => ?_
    rw [matFrobeniusNorm, Real.enorm_of_nonneg (Real.sqrt_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
      Real.sq_sqrt (by positivity)]
  have hvolprod : volume (ball x r ×ˢ ball y r') =
      ENNReal.ofReal (volume.real (ball x r) * volume.real (ball y r')) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.ofReal_mul measureReal_nonneg,
      ofReal_measureReal hAt, ofReal_measureReal hBpt]
  have hvolB : volume (ball y R) = ENNReal.ofReal (volume.real (ball y R)) :=
    (ofReal_measureReal hBt).symm
  unfold setMeanLpNorm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top, lintegral_smul_measure,
    ENNReal.toReal_ofNat, hint_eq]
  refine rpow_half_le_ofReal_mx hMf ?_
  rw [hvolprod, ← ENNReal.ofReal_inv_of_pos (mul_pos hVA hVBp)]
  calc ENNReal.ofReal (volume.real (ball x r) * volume.real (ball y r'))⁻¹ *
        ∫⁻ q in ball x r ×ˢ ball y r', ENNReal.ofReal (∑ i, ∑ j, DDG q.1 q.2 i j ^ 2)
      ≤ ENNReal.ofReal (volume.real (ball x r) * volume.real (ball y r'))⁻¹ *
        (ENNReal.ofReal cst * (ENNReal.ofReal (volume.real (ball x r) * K5) *
          volume (ball y R))) := by gcongr
    _ = ENNReal.ofReal ((volume.real (ball x r) * volume.real (ball y r'))⁻¹ *
          (cst * (volume.real (ball x r) * K5 * volume.real (ball y R)))) := by
        rw [hvolB, ← ENNReal.ofReal_mul (mul_nonneg hVA.le hK50), ← ENNReal.ofReal_mul hcst0,
          ← ENNReal.ofReal_mul (inv_nonneg.2 (mul_pos hVA hVBp).le)]
    _ = _ := by
        congr 1
        rw [← hkey, hcst, hK5]
        field_simp
  have hfrob : Continuous (fun M : Mat d => matFrobeniusNorm M) := by
    show Continuous (fun M : Mat d => Real.sqrt (∑ i, ∑ j, M i j ^ 2))
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => (continuous_id.matrix_elem i j).pow 2)
  exact (hfrob.comp_aestronglyMeasurable hmeasP).smul_measure _

end Mixed

/-- **Theorem 8.16, (8.57)** with the range `r, r' ≤ ¼|x - y|` and the joint measurability of
`DDG` (ruling 01:30Z) and of `DG` (both proposed in the report; the printed range `½|x - y|`
lets the balls touch, where `∇_x∇_y G ∉ L²`). The constant is
`256 √(4Λ(3/2)^d) CL C₅ (5/8)^{1-d}`, with `C₅` the constant of (8.55). -/
theorem theorem_8_16_mixed (d : ℕ) (Λ α₁ K γ KH CL : ℝ) (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    (hα₁ : 0 < α₁) (hK : 0 < K) (hγ : 0 < γ) (hKH : 0 < KH) (hCL : 0 < CL) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DG : Vec d → Vec d → Vec d)
      (DDG : Vec d → Vec d → Mat d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP → NashAronsonUpperBound P α₁ K →
      NashHolderOscillation P γ KH →
      (∀ y, HasWeakGradient {y}ᶜ (fun x => ellipticGreenOf P x y) (fun x => DG x y) ∧
        HasWeakDivergence {y}ᶜ (fun x => (a x).mulVec (DG x y)) (fun _ => 0) ∧
        ∀ (x : Vec d) (R : ℝ), R < euclideanNorm (x - y) →
          ∀ i : Fin d, MemLp (fun x' => DG x' y i) 2 (volume.restrict (ball x R))) →
      (∀ᵐ x, (∀ i : Fin d, HasWeakGradient {x}ᶜ (fun y => DG x y i) (fun y j => DDG x y i j) ∧
        HasWeakDivergence {x}ᶜ (fun y => (a y).mulVec (fun j => DDG x y i j)) (fun _ => 0)) ∧
        ∀ (y' : Vec d) (R : ℝ), R < euclideanNorm (y' - x) →
          ∀ i j : Fin d, MemLp (fun y => DDG x y i j) 2 (volume.restrict (ball y' R))) →
      AEStronglyMeasurable (fun q : Vec d × Vec d => DDG q.1 q.2) volume →
      AEStronglyMeasurable (fun q : Vec d × Vec d => DG q.1 q.2) volume →
      (∀ x, 1 ≤ X x) → LipschitzEstimateAbove a X CL →
      ∀ x y : Vec d, ∀ r r' : ℝ, X x ≤ r → r ≤ euclideanNorm (x - y) / 4 →
        X y ≤ r' → r' ≤ euclideanNorm (x - y) / 4 →
        MemLp (fun q : Vec d × Vec d => fun i j => DDG q.1 q.2 i j) 2
          (volume.restrict (ball x r ×ˢ ball y r')) ∧
        setMeanLpNorm volume (ball x r ×ˢ ball y r') 2 (fun q => matFrobeniusNorm (DDG q.1 q.2)) ≤
          ENNReal.ofReal (C * euclideanNorm (x - y) ^ (-(d : ℝ))) := by
  obtain ⟨C₅, hC₅, h55⟩ := theorem_8_16_first_second d Λ α₁ K γ KH CL hd hΛ hα₁ hK hγ hKH hCL
  have hs : 0 < Real.sqrt (4 * Λ * (3 / 2) ^ d) :=
    Real.sqrt_pos.2 (by have : (0 : ℝ) < Λ := by linarith
                        positivity)
  refine ⟨256 * Real.sqrt (4 * Λ * (3 / 2) ^ d) * CL * C₅ * (5 / 8 : ℝ) ^ (1 - (d : ℝ)),
    mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hs) hCL) hC₅) (by positivity), ?_⟩
  intro a P DxP DyP DG DDG X hP hNA hNH hDG hDDG hDDGm hDGm hX1 hLip x y r r' hXr hrD hXr' hr'D
  exact mixed_le_of_gradient hd hΛ a hCL.le hC₅.le hLip hDDG hDDGm hDGm hX1
    (fun y'' => (h55 a P DxP DyP DG X hP hNA hNH hDG hX1 hLip).1 x y'') hXr hrD hXr' hr'D

/-! ## Theorem 8.16 -/

/-- **Theorem 8.16 (Elliptic Green function decay bounds)**: (8.55) and (8.56) by
`theorem_8_16_first_second` (erratum 8.5-d, 8.5-a), and (8.57) on `B_r(x) × B_{r'}(y)` for
`r, r' ≤ ¼|x - y|` by `theorem_8_16_mixed` (erratum 8.16-r, filled gap on the pattern of (8.53)). -/
theorem theorem_8_16 : theorem_8_16_statement := by
  intro d Λ α₁ K γ KH CL hd hΛ hα₁ hK hγ hKH hCL
  obtain ⟨C₁, hC₁, h1⟩ := theorem_8_16_first_second d Λ α₁ K γ KH CL hd hΛ hα₁ hK hγ hKH hCL
  obtain ⟨C₂, -, h2⟩ := theorem_8_16_mixed d Λ α₁ K γ KH CL hd hΛ hα₁ hK hγ hKH hCL
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, ?_⟩
  intro a P DxP DyP _DDP DG DDG X hP _hreg hNA hNH hDG hDDG hDGm hDDGm hX1 hLip
  obtain ⟨h55, h56⟩ := h1 a P DxP DyP DG X hP hNA hNH hDG hX1 hLip
  have hle : ∀ (C : ℝ) (z : Vec d) (e : ℝ), C ≤ max C₁ C₂ →
      ENNReal.ofReal (C * euclideanNorm z ^ e) ≤ ENNReal.ofReal (max C₁ C₂ * euclideanNorm z ^ e) :=
    fun C z e hC => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (euclideanNorm_nonneg _) _))
  refine ⟨fun x y hXD r hXr hrD => ?_, fun x y hXD r hXr hrD => ?_,
    fun x y _hXD r r' hXr hrD hXr' hr'D => ?_⟩
  · obtain ⟨hm, hn⟩ := h55 x y hXD r hXr hrD
    exact ⟨hm, hn.trans (hle _ _ _ (le_max_left _ _))⟩
  · obtain ⟨hm, hn⟩ := h56 x y hXD r hXr hrD
    exact ⟨hm, hn.trans (hle _ _ _ (le_max_left _ _))⟩
  · obtain ⟨hm, hn⟩ := h2 a P DxP DyP DG DDG X hP hNA hNH hDG hDDG hDDGm hDGm hX1 hLip x y r r'
      hXr hrD hXr' hr'D
    exact ⟨hm, hn.trans (hle _ _ _ (le_max_right _ _))⟩

end QSH
