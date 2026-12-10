import QuantitativeStochasticHomogenization.Ch07.Sec02.Lemma715Decomposition
import QuantitativeStochasticHomogenization.Ch07.Sec02.TheoremGlobal
import QuantitativeStochasticHomogenization.AppC.GlobalCaccioppoliBoundary
import QuantitativeStochasticHomogenization.AppB.C11Lipschitz

/-!
# Lemma 7.15, Step 3: the boundary Caccioppoli inequality for the harmonic part

Step 3 of the proof of Lemma 7.15 bounds the maximal function of `|∇u₂|²`, where `u₂` is the
`a`-harmonic part of `u` on the auxiliary set `Ũ` (Step 1, `Lemma715Decomposition.lean`), by
(3.19) and (3.115). The function `u₂` vanishes on `B_{3/4} ∩ ∂U`
(`vanishesOnFrontierWithin_lemma715Harmonic`) but not on all of `∂Ũ`, so it is not in
`H¹₀(Ũ)`, and the boundary Caccioppoli inequality on a ball
`B_r(z)` centred near `∂U` is tested with `φ² u₂`, `φ` the cutoff of `B_{r/2}(z)` in `B_r(z)`.

That `φ² u₂ ∈ H¹₀(B_r(z) ∩ U)` is the characterization of `H¹₀` on Lipschitz domains by the zero
extension (the localized form of `H01_of_isLipschitzDomain`, Appendix B), which is the hypothesis
`H01InterBallMulHypothesis` here. This hypothesis is a pending input: it is to be supplied by
`H01_inter_ball_mul_of_vanishesOnFrontierWithin` (Appendix B, not yet in the library), after which
the definition is deleted. Until then Step 3 and `lemma_7_15_of_h01InterBallMulHypothesis` are
conditional on it, and `lemma_7_15_statement` itself is not proved here.

## Main results

* `H01InterBallMulHypothesis`: the localized characterization of `H¹₀`, as a statement.
* `caccioppoli_of_vanishesOnFrontierWithin_lemma715`: the Caccioppoli inequality (Lemma C.2 with
  the test `φ² v`) for an `a`-harmonic `v ∈ H¹(B_r(z) ∩ U)` vanishing on `B_r(z) ∩ ∂U`, under that
  hypothesis.
* `exists_coarsenedMaximalFunction_lemma715Harmonic_le`: Step 3, the bound
  `M_ρ(1_Ũ |∇u₂|²)(x) ≤ C ∫_Ũ |∇u₂|²` at the points `x ∈ B_{1/2} ∩ U` ((3.19) and (3.115)).
* `lemma_7_15_of_h01InterBallMulHypothesis`: Lemma 7.15 (`lemma_7_15_statement`) under that
  hypothesis, from Steps 1-3.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The localized characterization of `H¹₀` on a Lipschitz domain** (Appendix B): for a bounded
Lipschitz domain `U`, a ball `B_R(x)`, a function `u ∈ H¹(B_R(x) ∩ U)` (gradient `g`) vanishing on
`B_R(x) ∩ ∂U` (its zero extension has the weak gradient `1_U g` in `B_R(x)`) and a smooth `ψ` with
support in `B_R(x)`, the product `ψ u` is in `H¹₀(B_R(x) ∩ U)`, with gradient `ψ g + u ∇ψ`. It is
the localized form of `H01_of_isLipschitzDomain`; the proof of Lemma 7.15 takes it as a
hypothesis. Pending input: it is to be supplied by `H01_inter_ball_mul_of_vanishesOnFrontierWithin`
(Appendix B, not yet in the library), and this definition then deleted. -/
def H01InterBallMulHypothesis (d : ℕ) : Prop :=
  ∀ {U : Set (Vec d)}, IsLipschitzDomain U → Bornology.IsBounded U →
    ∀ {x : Vec d} {R : ℝ} {u : Vec d → ℝ} {g : Vec d → Vec d},
      H1 (ball x R ∩ U) u g → VanishesOnFrontierWithin (ball x R) U u g →
      ∀ {ψ : Vec d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) ψ → tsupport ψ ⊆ ball x R →
        H01 (ball x R ∩ U) (fun y => ψ y * u y) (fun y => ψ y • g y + u y • gradient ψ y)

private theorem negativeSobolevOneNorm_zero_zero_l715 (p : ℝ) (U : Set (Vec d)) :
    negativeSobolevOneNorm p U (fun _ => 0) (fun _ => 0) = 0 := by
  simp [negativeSobolevOneNorm, distributionPairing, dot]

/-- **The boundary Caccioppoli inequality for a function vanishing on a piece of `∂U`** (Lemma C.2,
the test `φ² v`, `φ` the cutoff of `B_{r/2}(z)` in `B_r(z)`): under `H01InterBallMulHypothesis`,
for a bounded Lipschitz domain `U`, a ball `B_r(z)` and `v ∈ H¹(B_r(z) ∩ U)` (gradient `gv`)
vanishing on `B_r(z) ∩ ∂U` and solving `-∇·(a∇v) = 0` in `B_r(z) ∩ U`,
`‖∇v‖_{L̲²(B_{r/2}(z) ∩ U)} ≤ C r⁻¹ ‖v‖_{L̲²(B_r(z) ∩ U)}` with
`C² = (|B_r(z) ∩ U| / |B_{r/2}(z) ∩ U|) · 2 (256 D + 2 D² + 16384 Λ)`, as in
`boundaryCaccioppoli`. Conditional on the pending input `H01InterBallMulHypothesis`. -/
theorem caccioppoli_of_vanishesOnFrontierWithin_lemma715 (hd : 1 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hH : H01InterBallMulHypothesis d) (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {z : Vec d} {r : ℝ} (hr : 0 < r)
    {v : Vec d → ℝ} {gv : Vec d → Vec d} (hv : H1 (ball z r ∩ U) v gv)
    (hvan : VanishesOnFrontierWithin (ball z r) U v gv)
    (hdiv : HasWeakDivergence (ball z r ∩ U) (fun y => (a y).mulVec (gv y)) (fun _ => 0))
    (hW0 : volume (ball z (r / 2) ∩ U) ≠ 0) :
    ENNReal.ofReal (vectorRms volume (ball z (r / 2) ∩ U) gv) ≤
      ENNReal.ofReal (Real.sqrt (volume.real (ball z r ∩ U) / volume.real (ball z (r / 2) ∩ U) *
        (2 * (256 * caccioppoliTestConstant d + 2 * caccioppoliTestConstant d ^ 2 +
          16384 * Λ)))) *
        ENNReal.ofReal (r⁻¹ * scalarRms volume (ball z r ∩ U) v) := by
  have hUo : IsOpen U := hU.1
  have hr2 : 0 < r / 2 := by linarith
  have hVo : IsOpen (ball z r ∩ U) := (isOpen_ball z _).inter hUo
  have hWV : ball z (r / 2) ∩ U ⊆ ball z r ∩ U := inter_subset_inter_left U (ball_half_subset z)
  have hWm : MeasurableSet (ball z (r / 2) ∩ U) := ((isOpen_ball z _).inter hUo).measurableSet
  have hVt : volume (ball z r ∩ U) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_left)
    rw [ball_eq_euclideanBall z hr]
    exact PDE.volume_euclideanBall_ne_top z hr.le
  -- the cutoff
  have φ : PDE.QuantitativeSmoothCutoff (ball z (r / 2)) (ball z r) (64 / r) := by
    have h := PDE.quantitativeBallCutoff z hr2.le (show r / 2 < r by linarith)
    rw [← ball_eq_euclideanBall z hr2, ← ball_eq_euclideanBall z hr,
      show 32 / (r - r / 2) = 64 / r by field_simp; norm_num] at h
    exact h
  have hφd : ∀ x, DifferentiableAt ℝ φ.toFun x := fun x => φ.smooth.differentiable (by simp) x
  set θ : Vec d → ℝ := fun x => φ.toFun x * φ.toFun x with hθdef
  have hθs : ContDiff ℝ (⊤ : ℕ∞) θ := φ.smooth.mul φ.smooth
  have hθB : tsupport θ ⊆ ball z r := tsupport_mul_subset_left.trans φ.tsupport_subset
  have hθgrad : ∀ x, PDE.classicalGradient θ x =
      (2 * φ.toFun x) • PDE.classicalGradient φ.toFun x := by
    intro x
    funext i
    have e : θ = φ.toFun * φ.toFun := rfl
    simp only [PDE.classicalGradient_apply, Pi.smul_apply, smul_eq_mul]
    rw [e, fderiv_mul (hφd x) (hφd x)]
    change φ.toFun x * fderiv ℝ φ.toFun x (PDE.basisVec i) +
      φ.toFun x * fderiv ℝ φ.toFun x (PDE.basisVec i) = _
    ring
  -- the test function `φ² v ∈ H¹₀(B_r(z) ∩ U)`
  set w := (hH hU hUb hv hvan hθs hθB).toH10Function with hwdef
  have hwgrad : ∀ x, w.toH1Function.grad x = φ.toFun x • (φ.toFun x • gv x + (v x - 0) •
      PDE.classicalGradient φ.toFun x) + (φ.toFun x * (v x - 0)) •
        PDE.classicalGradient φ.toFun x := by
    intro x
    rw [hwdef, H01.toH10Function_grad]
    change θ x • gv x + v x • PDE.classicalGradient θ x = _
    rw [hθgrad x, sub_zero]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hθdef]
    ring
  have : IsFiniteMeasure (volume.restrict (ball z r ∩ U)) := isFiniteMeasure_restrict.2 hVt
  have h := caccioppoli_of_cutoff hd hΛ a (f := fun _ => 0) (F := fun _ => 0) hVo.measurableSet
    hVt hWm hWV hW0 hv.1 (fun i => MemLp.eval hv.2.1 i) hv.2.2 (memLp_const 0)
    (fun _ => memLp_const 0) (by simpa using hdiv) hr φ.smooth φ.nonneg φ.le_one
    (fun x hx => φ.eq_one_on_inner x hx.1) φ.gradient_bound 0 w hwgrad
  simpa only [sub_zero, negativeSobolevOneNorm_zero_zero_l715, add_zero] using h

/-! ## Step 3: the maximal function of the harmonic part -/

private theorem euclideanNorm_self_sub_l715 (x : Vec d) : euclideanNorm (x - x) = 0 := by
  simp [euclideanNorm, euclideanSq, dot]

private theorem vectorRms_sq_l715 (V : Set (Vec d)) (G : Vec d → Vec d) :
    vectorRms volume V G ^ 2 = (volume.real V)⁻¹ * ∫ y in V, euclideanSq (G y) := by
  unfold vectorRms
  rw [Real.sq_sqrt (by
    rw [setAverage_eq]
    exact smul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg fun y => euclideanSq_nonneg' _)), setAverage_eq, smul_eq_mul]

private theorem scalarRms_sq_l715 (V : Set (Vec d)) (h : Vec d → ℝ) :
    scalarRms volume V h ^ 2 = (volume.real V)⁻¹ * ∫ y in V, h y ^ 2 := by
  unfold scalarRms
  rw [Real.sq_sqrt (by
    rw [setAverage_eq]
    exact smul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg fun y => sq_nonneg _)), setAverage_eq, smul_eq_mul]

private theorem setIntegral_sq_indicator_l715 {S : Set (Vec d)} (hS : MeasurableSet S)
    (V : Set (Vec d)) (u : Vec d → ℝ) :
    ∫ y in V, (S.indicator u y) ^ 2 = ∫ y in V ∩ S, u y ^ 2 := by
  have e : (fun y => (S.indicator u y) ^ 2) = S.indicator (fun y => u y ^ 2) := by
    funext y
    by_cases hy : y ∈ S <;> simp [hy]
  rw [e, integral_indicator hS, Measure.restrict_restrict hS, inter_comm]

private theorem inv_le_mul_inv_l715 {S B κ : ℝ} (hκ0 : 0 < κ) (hB : 0 < B) (hκ : B ≤ κ * S) :
    S⁻¹ ≤ κ * B⁻¹ := by
  calc S⁻¹ = (κ * S)⁻¹ * κ := by
        rw [mul_inv, mul_comm κ⁻¹, mul_assoc, inv_mul_cancel₀ hκ0.ne', mul_one]
    _ ≤ B⁻¹ * κ := mul_le_mul_of_nonneg_right (inv_anti₀ hB hκ) hκ0.le
    _ = κ * B⁻¹ := mul_comm _ _

private theorem ball_subset_l715 {x : Vec d} (hx : x ∈ ball (0 : Vec d) (1 / 2)) {t : ℝ}
    (ht : t ≤ 1 / 4) : ball x t ⊆ ball (0 : Vec d) (3 / 4) :=
  ball_subset_ball_of_norm (by
    have : euclideanNorm (x - 0) < 1 / 2 := hx
    linarith)

private theorem h1_mono_l715 {V S : Set (Vec d)} (hSV : S ⊆ V) {u : Vec d → ℝ}
    {g : Vec d → Vec d} (hH : H1 V u g) : H1 S u g :=
  ⟨hH.1.mono_measure (Measure.restrict_mono hSV le_rfl),
    hH.2.1.mono_measure (Measure.restrict_mono hSV le_rfl), hH.2.2.mono hSV⟩

/-- On `B_{3/4}`, the zero extensions from `U` and from `Ũ` agree. -/
private theorem indicator_eq_l715 {U V : Set (Vec d)} (h34 : ball (0 : Vec d) (3 / 4) ∩ U ⊆ V)
    (hVU : V ⊆ U) {E : Type*} [Zero E] (f : Vec d → E) {y : Vec d}
    (hy : y ∈ ball (0 : Vec d) (3 / 4)) : U.indicator f y = V.indicator f y := by
  by_cases hyV : y ∈ V
  · rw [indicator_of_mem hyV, indicator_of_mem (hVU hyV)]
  · have hyU : y ∉ U := fun h => hyV (h34 ⟨hy, h⟩)
    rw [indicator_of_notMem hyV, indicator_of_notMem hyU]

private theorem memLp_indicator_l715 {U V S : Set (Vec d)} (hVm : MeasurableSet V)
    (h34 : ball (0 : Vec d) (3 / 4) ∩ U ⊆ V) (hVU : V ⊆ U) {E : Type*} [NormedAddCommGroup E]
    {f : Vec d → E} (hf : MemLp f 2 (volume.restrict V)) (hSm : MeasurableSet S)
    (hS : S ⊆ ball (0 : Vec d) (3 / 4)) : MemLp (U.indicator f) 2 (volume.restrict S) :=
  MemLp.ae_eq ((ae_restrict_iff' hSm).2 (Filter.Eventually.of_forall fun _ hy =>
    (indicator_eq_l715 h34 hVU f (hS hy)).symm))
    (((memLp_indicator_iff_restrict hVm).2 hf).restrict S)

/-- **The oscillation at the radius `1/4` by the energy** (Poincaré on `B_{1/4}(x)` for the zero
extension `1_U u`, whose weak gradient there is `1_U ∇u`):
`(4 ‖1_U u - (1_U u)_{B_{1/4}(x)}‖_{L̲²(B_{1/4}(x))})² ≤ 4^{d+1} |B_{1/4}|⁻¹ ∫_Ũ |∇u|²`. -/
private theorem scaledOscillation_quarter_sq_le_l715 {U V : Set (Vec d)} (hVm : MeasurableSet V)
    (hUm : MeasurableSet U) (h34 : ball (0 : Vec d) (3 / 4) ∩ U ⊆ V) (hVU : V ⊆ U)
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hH : H1 V u g)
    (hvan : VanishesOnFrontierWithin (ball (0 : Vec d) (3 / 4)) U u g)
    (hgi : IntegrableOn (fun y => euclideanSq (g y)) V)
    {x : Vec d} (hx : x ∈ ball (0 : Vec d) (1 / 2)) :
    scaledOscillation (U.indicator u) x (1 / 4) ^ 2 ≤
      4 ^ (d + 1) * ((volume.real (ball x (1 / 4)))⁻¹ * ∫ y in V, euclideanSq (g y)) := by
  have hB : ball x (1 / 4) ⊆ ball (0 : Vec d) (3 / 4) := ball_subset_l715 hx le_rfl
  have hu : MemLp (U.indicator u) 2 (volume.restrict (ball x (1 / 4))) :=
    memLp_indicator_l715 hVm h34 hVU hH.1 (measurableSet_ball' x _) hB
  have hg : MemLp (U.indicator g) 2 (volume.restrict (ball x (1 / 4))) :=
    memLp_indicator_l715 hVm h34 hVU hH.2.1 (measurableSet_ball' x _) hB
  have hP := scalarRms_sub_average_le_vectorRms x (by norm_num : (0 : ℝ) < 1 / 4) hu hg
    (HasWeakGradient.mono hB hvan)
  have hint : ∫ y in ball x (1 / 4), euclideanSq (U.indicator g y) ≤
      ∫ y in V, euclideanSq (g y) := by
    have e : (fun y => euclideanSq (U.indicator g y)) =
        U.indicator (fun y => euclideanSq (g y)) := by
      funext y
      by_cases hy : y ∈ U <;> simp [hy, euclideanSq, dot]
    rw [e, setIntegral_indicator hUm]
    exact setIntegral_mono_set hgi (Filter.Eventually.of_forall fun y => euclideanSq_nonneg' _)
      (Filter.Eventually.of_forall fun y hy => h34 ⟨hB hy.1, hy.2⟩)
  have hv2 : vectorRms volume (ball x (1 / 4)) (U.indicator g) ^ 2 ≤
      (volume.real (ball x (1 / 4)))⁻¹ * ∫ y in V, euclideanSq (g y) := by
    rw [vectorRms_sq_l715]
    exact mul_le_mul_of_nonneg_left hint (inv_nonneg.2 measureReal_nonneg)
  have hosc : scaledOscillation (U.indicator u) x (1 / 4) ≤
      2 ^ (d + 1) * vectorRms volume (ball x (1 / 4)) (U.indicator g) := by
    unfold scaledOscillation
    calc (1 / 4 : ℝ)⁻¹ * scalarRms volume (ball x (1 / 4))
          (fun y => U.indicator u y - ⨍ z in ball x (1 / 4), U.indicator u z)
        ≤ (1 / 4 : ℝ)⁻¹ * ((2 ^ d * 2) * (1 / 4) *
            vectorRms volume (ball x (1 / 4)) (U.indicator g)) :=
          mul_le_mul_of_nonneg_left hP (by norm_num)
      _ = 2 ^ (d + 1) * vectorRms volume (ball x (1 / 4)) (U.indicator g) := by ring
  have e4 : ((2 : ℝ) ^ (d + 1)) ^ 2 = 4 ^ (d + 1) := by
    rw [← pow_mul, mul_comm (d + 1) 2, pow_mul]
    norm_num
  calc scaledOscillation (U.indicator u) x (1 / 4) ^ 2
      ≤ (2 ^ (d + 1) * vectorRms volume (ball x (1 / 4)) (U.indicator g)) ^ 2 :=
        pow_le_pow_left₀ (scaledOscillation_nonneg _ _ (by norm_num)) hosc 2
    _ = 4 ^ (d + 1) * vectorRms volume (ball x (1 / 4)) (U.indicator g) ^ 2 := by
        rw [mul_pow, e4]
    _ ≤ _ := mul_le_mul_of_nonneg_left hv2 (by positivity)

/-- Balls inside `U`: the interior Caccioppoli inequality on `B_{2r}(x)` (`F = 0`). -/
private theorem interior_l715 {V : Set (Vec d)} {u : Vec d → ℝ} {g : Vec d → Vec d} {Cc : ℝ}
    (hCc : 0 < Cc) {x : Vec d} {r : ℝ} (hr0 : 0 < r) (hsub : ball x (2 * r) ⊆ V)
    (h2 : ENNReal.ofReal (vectorRms volume (ball x r) g) ≤
      ENNReal.ofReal Cc * (ENNReal.ofReal ((2 * r)⁻¹ * scalarRms volume (ball x (2 * r))
        (fun y => u y - ⨍ z in ball x (2 * r), u z)) +
          negativeSobolevOneNorm 2 (ball x (2 * r)) (fun _ => 0) (fun _ => 0))) :
    (volume.real (ball x r))⁻¹ * ∫ y in ball x r ∩ V, euclideanSq (g y) ≤
      Cc ^ 2 * scaledOscillation u x (2 * r) ^ 2 := by
  have hsubr : ball x r ⊆ ball x (2 * r) :=
    ball_subset_ball_of_norm (by rw [euclideanNorm_self_sub_l715]; linarith)
  rw [negativeSobolevOneNorm_zero_zero_l715, add_zero] at h2
  have h3 : ENNReal.ofReal (vectorRms volume (ball x r) g) ≤
      ENNReal.ofReal (Cc * scaledOscillation u x (2 * r)) := by
    rw [ENNReal.ofReal_mul hCc.le]
    exact h2
  have h4 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCc.le
    (scaledOscillation_nonneg u x (by linarith)))).1 h3
  rw [inter_eq_left.2 (hsubr.trans hsub), ← vectorRms_sq_l715]
  calc vectorRms volume (ball x r) g ^ 2 ≤ (Cc * scaledOscillation u x (2 * r)) ^ 2 :=
        pow_le_pow_left₀ (vectorRms_nonneg _ _) h4 2
    _ = Cc ^ 2 * scaledOscillation u x (2 * r) ^ 2 := mul_pow _ _ _

/-- Balls meeting `∂U`, the left side:
`|B_r(x)|⁻¹ ∫_{B_r(x) ∩ U} |∇u|² ≤ 3^d ‖∇u‖²_{L̲²(B_{3r}(z) ∩ U)}`. -/
private theorem gterm_l715 {U : Set (Vec d)} {g : Vec d → Vec d} {x z : Vec d} {r : ℝ}
    (hr0 : 0 < r) (hgi : IntegrableOn (fun y => euclideanSq (g y)) (ball z (3 * r) ∩ U))
    (hB13 : ball x r ⊆ ball z (3 * r)) (hS3pos : 0 < volume.real (ball z (3 * r) ∩ U)) :
    (volume.real (ball x r))⁻¹ * ∫ y in ball x r ∩ U, euclideanSq (g y) ≤
      3 ^ d * vectorRms volume (ball z (3 * r) ∩ U) g ^ 2 := by
  have h3r : 0 < 3 * r := by linarith
  have hBr : 0 < volume.real (ball x r) := by
    rw [volume_real_ball_eq_pow_mul x hr0]
    exact mul_pos (pow_pos hr0 d)
      (ENNReal.toReal_pos (volume_ball_ne_zero' 0 one_pos) (volume_ball_ne_top' _ _))
  have hgS3 : ∫ y in ball x r ∩ U, euclideanSq (g y) ≤
      ∫ y in ball z (3 * r) ∩ U, euclideanSq (g y) :=
    setIntegral_mono_set hgi (Filter.Eventually.of_forall fun y => euclideanSq_nonneg' _)
      (inter_subset_inter_left U hB13).eventuallyLE
  have hS3le : volume.real (ball z (3 * r) ∩ U) ≤ 3 ^ d * volume.real (ball x r) := by
    calc volume.real (ball z (3 * r) ∩ U) ≤ volume.real (ball z (3 * r)) :=
          measureReal_mono inter_subset_left (volume_ball_ne_top' _ _)
      _ = 3 ^ d * volume.real (ball x r) := by
          rw [volume_real_ball_eq_pow_mul z h3r, volume_real_ball_eq_pow_mul x hr0, mul_pow]
          ring
  have e : ∫ y in ball z (3 * r) ∩ U, euclideanSq (g y) =
      volume.real (ball z (3 * r) ∩ U) * vectorRms volume (ball z (3 * r) ∩ U) g ^ 2 := by
    rw [vectorRms_sq_l715, ← mul_assoc, mul_inv_cancel₀ hS3pos.ne', one_mul]
  rw [e] at hgS3
  calc (volume.real (ball x r))⁻¹ * ∫ y in ball x r ∩ U, euclideanSq (g y)
      ≤ (volume.real (ball x r))⁻¹ * (volume.real (ball z (3 * r) ∩ U) *
          vectorRms volume (ball z (3 * r) ∩ U) g ^ 2) :=
        mul_le_mul_of_nonneg_left hgS3 (inv_nonneg.2 hBr.le)
    _ ≤ (volume.real (ball x r))⁻¹ * (3 ^ d * volume.real (ball x r) *
          vectorRms volume (ball z (3 * r) ∩ U) g ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS3le (sq_nonneg _))
          (inv_nonneg.2 hBr.le)
    _ = 3 ^ d * vectorRms volume (ball z (3 * r) ∩ U) g ^ 2 := by
        rw [mul_comm (3 ^ d) _, mul_assoc, ← mul_assoc _ (volume.real (ball x r)),
          inv_mul_cancel₀ hBr.ne', one_mul]

/-- Balls meeting `∂U`, the `u` term with the reabsorption on `B_{8r}(x)`:
`((6r)⁻¹ ‖u‖_{L̲²(B_{6r}(z) ∩ U)})²
  ≤ (16/9) κ (1 - (1 - c)^{1/2})⁻² ((8r)⁻¹ ‖1_U u - (1_U u)_{B_{8r}(x)}‖_{L̲²(B_{8r}(x))})²`. -/
private theorem uterm_l715 {U : Set (Vec d)} (hUm : MeasurableSet U) {u : Vec d → ℝ}
    {x z : Vec d} {r κ c : ℝ} (hr0 : 0 < r) (hc : 0 < c) (hκ0 : 0 < κ)
    (hwL : MemLp (U.indicator u) 2 (volume.restrict (ball x (8 * r))))
    (hui : IntegrableOn (fun y => u y ^ 2) (ball x (8 * r) ∩ U))
    (hB68 : ball z (6 * r) ⊆ ball x (8 * r))
    (hS6pos : 0 < volume.real (ball z (6 * r) ∩ U))
    (hinvκ : (volume.real (ball z (6 * r) ∩ U))⁻¹ ≤ κ * (volume.real (ball x (8 * r)))⁻¹)
    (hext : c * volume.real (ball x (8 * r)) ≤ volume.real (ball x (8 * r) \ U)) :
    ((6 * r)⁻¹ * scalarRms volume (ball z (6 * r) ∩ U) u) ^ 2 ≤
      16 / 9 * (κ * meanAbsorptionFactor (1 - c) ^ 2) *
        scaledOscillation (U.indicator u) x (8 * r) ^ 2 := by
  have h8r : 0 < 8 * r := by linarith
  have huS6 : ∫ y in ball z (6 * r) ∩ U, u y ^ 2 ≤
      ∫ y in ball x (8 * r), (U.indicator u y) ^ 2 := by
    rw [setIntegral_sq_indicator_l715 hUm]
    exact setIntegral_mono_set hui (Filter.Eventually.of_forall fun y => sq_nonneg _)
      (inter_subset_inter_left U hB68).eventuallyLE
  have hre := integral_sq_le_of_volume_diff_ge (volume_ball_ne_top' x _) hUm hwL
    (fun y hy => indicator_of_notMem hy u) hc hext
  have hosc : (volume.real (ball x (8 * r)))⁻¹ * ∫ y in ball x (8 * r),
      (U.indicator u y - ⨍ z in ball x (8 * r), U.indicator u z) ^ 2 =
        (8 * r * scaledOscillation (U.indicator u) x (8 * r)) ^ 2 := by
    rw [← scalarRms_sq_l715]
    unfold scaledOscillation
    rw [← mul_assoc, mul_inv_cancel₀ h8r.ne', one_mul]
  have hsR : scalarRms volume (ball z (6 * r) ∩ U) u ^ 2 ≤
      κ * meanAbsorptionFactor (1 - c) ^ 2 *
        (8 * r * scaledOscillation (U.indicator u) x (8 * r)) ^ 2 := by
    rw [scalarRms_sq_l715, ← hosc]
    calc (volume.real (ball z (6 * r) ∩ U))⁻¹ * ∫ y in ball z (6 * r) ∩ U, u y ^ 2
        ≤ (volume.real (ball z (6 * r) ∩ U))⁻¹ *
            ∫ y in ball x (8 * r), (U.indicator u y) ^ 2 :=
          mul_le_mul_of_nonneg_left huS6 (inv_nonneg.2 hS6pos.le)
      _ ≤ κ * (volume.real (ball x (8 * r)))⁻¹ *
            ∫ y in ball x (8 * r), (U.indicator u y) ^ 2 :=
          mul_le_mul_of_nonneg_right hinvκ (integral_nonneg fun y => sq_nonneg _)
      _ ≤ κ * (volume.real (ball x (8 * r)))⁻¹ * (meanAbsorptionFactor (1 - c) ^ 2 *
            ∫ y in ball x (8 * r),
              (U.indicator u y - ⨍ z in ball x (8 * r), U.indicator u z) ^ 2) :=
          mul_le_mul_of_nonneg_left hre
            (mul_nonneg hκ0.le (inv_nonneg.2 measureReal_nonneg))
      _ = _ := by ring
  have hr' : r ≠ 0 := hr0.ne'
  calc ((6 * r)⁻¹ * scalarRms volume (ball z (6 * r) ∩ U) u) ^ 2
      = (6 * r)⁻¹ ^ 2 * scalarRms volume (ball z (6 * r) ∩ U) u ^ 2 := mul_pow _ _ _
    _ ≤ (6 * r)⁻¹ ^ 2 * (κ * meanAbsorptionFactor (1 - c) ^ 2 *
          (8 * r * scaledOscillation (U.indicator u) x (8 * r)) ^ 2) :=
        mul_le_mul_of_nonneg_left hsR (sq_nonneg _)
    _ = 16 / 9 * (κ * meanAbsorptionFactor (1 - c) ^ 2) *
          scaledOscillation (U.indicator u) x (8 * r) ^ 2 := by
        field_simp
        ring

/-- Balls `B_r(x)`, `8r ≤ 1/4`, with `B_{2r}(x) ⊄ U`: the boundary Caccioppoli inequality
`caccioppoli_of_vanishesOnFrontierWithin_lemma715` at a point `z ∈ ∂U ∩ B_{2r}(x)` on
`B_{6r}(z) ⊆ B_{8r}(x)`, the lower density of `U` at `z` and the reabsorption on `B_{8r}(x)` with
the exterior density of `U`, as in the proof of (7.38). -/
private theorem boundary_l715 (hd : 1 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) (hH : H01InterBallMulHypothesis d)
    (a : CoefficientField d Λ) {U V : Set (Vec d)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) (hVm : MeasurableSet V)
    (h34 : ball (0 : Vec d) (3 / 4) ∩ U ⊆ V) (hVU : V ⊆ U)
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hH1 : H1 V u g)
    (hdiv : HasWeakDivergence V (fun y => (a.field y).mulVec (g y)) (fun _ => 0))
    (hvan : VanishesOnFrontierWithin (ball (0 : Vec d) (3 / 4)) U u g)
    (hgi : IntegrableOn (fun y => euclideanSq (g y)) V)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hext : ∀ (x : Vec d) (r : ℝ), 0 < r → r ≤ 1 / 8 → (ball x r ∩ U).Nonempty →
      ¬ ball x r ⊆ U →
        c₁ * volume.real (ball x (2 * r)) ≤ volume.real (ball x (2 * r) ∩ U) ∧
          c₁ * volume.real (ball x (2 * r)) ≤ volume.real (ball x (2 * r) \ U))
    (hlow : ∀ x ∈ closure U, ∀ r : ℝ, 0 < r →
      c₂ * volume.real (ball x (min r 1)) ≤ volume.real (ball x r ∩ U))
    {x : Vec d} (hx0 : x ∈ ball (0 : Vec d) (1 / 2)) (hx : x ∈ U) {r : ℝ} (hr0 : 0 < r)
    (hr : 8 * r ≤ 1 / 4) (hsub2 : ¬ ball x (2 * r) ⊆ U) :
    (volume.real (ball x r))⁻¹ * ∫ y in ball x r ∩ V, euclideanSq (g y) ≤
      3 ^ d * (2 ^ d / c₂ * (2 * (256 * caccioppoliTestConstant d +
        2 * caccioppoliTestConstant d ^ 2 + 16384 * Λ))) *
        (16 / 9 * ((4 / 3) ^ d / c₂ * meanAbsorptionFactor (1 - c₁) ^ 2)) *
          scaledOscillation (U.indicator u) x (8 * r) ^ 2 := by
  have hUo : IsOpen U := hU.1
  have hUm : MeasurableSet U := hUo.measurableSet
  have hΛ0 : 0 < Λ := by linarith
  have h2r : 0 < 2 * r := by linarith
  have h3r : 0 < 3 * r := by linarith
  have h6r : 0 < 6 * r := by linarith
  have h8r : 0 < 8 * r := by linarith
  have hV1 : 0 < volume.real (ball (0 : Vec d) 1) :=
    ENNReal.toReal_pos (volume_ball_ne_zero' 0 one_pos) (volume_ball_ne_top' _ _)
  obtain ⟨z, hz, hzx⟩ := exists_mem_frontier_of_not_subset hUo (isPreconnected_ball x h2r)
    ⟨x, QSH.mem_ball_self x h2r, hx⟩ hsub2
  have hzx' : euclideanNorm (z - x) < 2 * r := hzx
  have hxz : euclideanNorm (x - z) < 2 * r := by
    have := euclideanNorm_sub_le_via x x z
    rw [euclideanNorm_self_sub_l715, zero_add] at this
    linarith
  have hB13 : ball x r ⊆ ball z (3 * r) := ball_subset_ball_of_norm (by linarith)
  have hB68 : ball z (6 * r) ⊆ ball x (8 * r) := ball_subset_ball_of_norm (by linarith)
  have hB8 : ball x (8 * r) ⊆ ball (0 : Vec d) (3 / 4) := ball_subset_l715 hx0 hr
  have hB6 : ball z (6 * r) ⊆ ball (0 : Vec d) (3 / 4) := hB68.trans hB8
  have hS6V : ball z (6 * r) ∩ U ⊆ V := fun y hy => h34 ⟨hB6 hy.1, hy.2⟩
  have hS8V : ball x (8 * r) ∩ U ⊆ V := fun y hy => h34 ⟨hB8 hy.1, hy.2⟩
  have hS3S6 : ball z (3 * r) ⊆ ball z (6 * r) :=
    ball_subset_ball_of_norm (by rw [euclideanNorm_self_sub_l715]; linarith)
  have hBr8 : ball x r ⊆ ball x (8 * r) :=
    ball_subset_ball_of_norm (by rw [euclideanNorm_self_sub_l715]; linarith)
  have hBrV : ball x r ∩ V = ball x r ∩ U :=
    Subset.antisymm (fun y hy => ⟨hy.1, hVU hy.2⟩)
      (fun y hy => ⟨hy.1, h34 ⟨hB8 (hBr8 hy.1), hy.2⟩⟩)
  have hzc : z ∈ closure U := frontier_subset_closure hz
  have hS3low := hlow z hzc (3 * r) h3r
  have hS6low := hlow z hzc (6 * r) h6r
  rw [min_eq_left (by linarith)] at hS3low hS6low
  have hS3pos : 0 < volume.real (ball z (3 * r) ∩ U) :=
    lt_of_lt_of_le (mul_pos hc₂ (by rw [volume_real_ball_eq_pow_mul z h3r]; positivity))
      hS3low
  have hS6pos : 0 < volume.real (ball z (6 * r) ∩ U) :=
    lt_of_lt_of_le (mul_pos hc₂ (by rw [volume_real_ball_eq_pow_mul z h6r]; positivity))
      hS6low
  have hS3ne : volume (ball z (3 * r) ∩ U) ≠ 0 := by
    intro h
    rw [measureReal_def, h, ENNReal.toReal_zero] at hS3pos
    exact lt_irrefl _ hS3pos
  -- the boundary Caccioppoli inequality on `B_{6r}(z)`
  have hcac := caccioppoli_of_vanishesOnFrontierWithin_lemma715 hd hΛ hH a hU hUb h6r
    (h1_mono_l715 hS6V hH1) (HasWeakGradient.mono hB6 hvan)
    (TwoScale.hasWeakDivergence_mono hS6V hdiv)
    (by rwa [show 6 * r / 2 = 3 * r by ring])
  rw [show 6 * r / 2 = 3 * r by ring] at hcac
  have hD := caccioppoliTestConstant_nonneg d
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * (256 * caccioppoliTestConstant d +
      2 * caccioppoliTestConstant d ^ 2 + 16384 * Λ) := ⟨_, rfl⟩
  rw [← hK] at hcac ⊢
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hP0 : 0 ≤ (6 * r)⁻¹ * scalarRms volume (ball z (6 * r) ∩ U) u :=
    mul_nonneg (inv_nonneg.2 h6r.le) (Real.sqrt_nonneg _)
  have hq0 : 0 ≤ volume.real (ball z (6 * r) ∩ U) / volume.real (ball z (3 * r) ∩ U) :=
    div_nonneg measureReal_nonneg measureReal_nonneg
  have hA : vectorRms volume (ball z (3 * r) ∩ U) g ≤
      Real.sqrt (volume.real (ball z (6 * r) ∩ U) / volume.real (ball z (3 * r) ∩ U) * K) *
        ((6 * r)⁻¹ * scalarRms volume (ball z (6 * r) ∩ U) u) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg _) hP0)).1 (by
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      exact hcac)
  have hqle : volume.real (ball z (6 * r) ∩ U) / volume.real (ball z (3 * r) ∩ U) ≤
      2 ^ d / c₂ := by
    rw [div_le_iff₀ hS3pos]
    calc volume.real (ball z (6 * r) ∩ U) ≤ volume.real (ball z (6 * r)) :=
          measureReal_mono inter_subset_left (volume_ball_ne_top' _ _)
      _ = 2 ^ d / c₂ * (c₂ * volume.real (ball z (3 * r))) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hc₂.ne', volume_real_ball_eq_pow_mul z h6r,
            volume_real_ball_eq_pow_mul z h3r, ← mul_assoc, ← mul_pow,
            show (2 : ℝ) * (3 * r) = 6 * r by ring]
      _ ≤ 2 ^ d / c₂ * volume.real (ball z (3 * r) ∩ U) :=
          mul_le_mul_of_nonneg_left hS3low (by positivity)
  have hA2 : vectorRms volume (ball z (3 * r) ∩ U) g ^ 2 ≤
      (2 ^ d / c₂ * K) * ((6 * r)⁻¹ * scalarRms volume (ball z (6 * r) ∩ U) u) ^ 2 :=
    calc vectorRms volume (ball z (3 * r) ∩ U) g ^ 2
        ≤ (Real.sqrt (volume.real (ball z (6 * r) ∩ U) / volume.real (ball z (3 * r) ∩ U) * K) *
            ((6 * r)⁻¹ * scalarRms volume (ball z (6 * r) ∩ U) u)) ^ 2 :=
          pow_le_pow_left₀ (vectorRms_nonneg _ _) hA 2
      _ = volume.real (ball z (6 * r) ∩ U) / volume.real (ball z (3 * r) ∩ U) * K *
            ((6 * r)⁻¹ * scalarRms volume (ball z (6 * r) ∩ U) u) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg hq0 hK0)]
      _ ≤ (2 ^ d / c₂ * K) * ((6 * r)⁻¹ * scalarRms volume (ball z (6 * r) ∩ U) u) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqle hK0) (sq_nonneg _)
  -- the left side
  have hgS3 : IntegrableOn (fun y => euclideanSq (g y)) (ball z (3 * r) ∩ U) :=
    hgi.mono_set ((inter_subset_inter_left U hS3S6).trans hS6V)
  have hL := gterm_l715 hr0 hgS3 hB13 hS3pos
  rw [← hBrV] at hL
  -- the `u` term
  have hκ0 : 0 < (4 / 3 : ℝ) ^ d / c₂ := by positivity
  have hB8pos : 0 < volume.real (ball x (8 * r)) := by
    rw [volume_real_ball_eq_pow_mul x h8r]; positivity
  have hκ : volume.real (ball x (8 * r)) ≤
      (4 / 3) ^ d / c₂ * volume.real (ball z (6 * r) ∩ U) := by
    have e : volume.real (ball x (8 * r)) = (4 / 3) ^ d * volume.real (ball z (6 * r)) := by
      rw [volume_real_ball_eq_pow_mul x h8r, volume_real_ball_eq_pow_mul z h6r, ← mul_assoc,
        ← mul_pow, show 4 / 3 * (6 * r) = 8 * r by ring]
    rw [e]
    calc (4 / 3) ^ d * volume.real (ball z (6 * r))
        = (4 / 3) ^ d / c₂ * (c₂ * volume.real (ball z (6 * r))) := by
          field_simp
      _ ≤ (4 / 3) ^ d / c₂ * volume.real (ball z (6 * r) ∩ U) :=
          mul_le_mul_of_nonneg_left hS6low hκ0.le
  have hinvκ := inv_le_mul_inv_l715 hκ0 hB8pos hκ
  have hext8 := (hext x (4 * r) (by linarith) (by linarith)
    ⟨x, QSH.mem_ball_self x (by linarith), hx⟩ (fun h => hsub2 ((ball_subset_ball_of_norm
      (by rw [euclideanNorm_self_sub_l715]; linarith)).trans h))).2
  rw [show 2 * (4 * r) = 8 * r by ring] at hext8
  have hwL : MemLp (U.indicator u) 2 (volume.restrict (ball x (8 * r))) :=
    memLp_indicator_l715 hVm h34 hVU hH1.1 (measurableSet_ball' x _) hB8
  have hui : IntegrableOn (fun y => u y ^ 2) (ball x (8 * r) ∩ U) :=
    (show IntegrableOn (fun y => u y ^ 2) V volume from hH1.1.integrable_sq).mono_set hS8V
  have hu := uterm_l715 hUm hr0 hc₁ hκ0 hwL hui hB68 hS6pos hinvκ hext8
  have hmaf := meanAbsorptionFactor_pos (θ := 1 - c₁) (by linarith)
  calc (volume.real (ball x r))⁻¹ * ∫ y in ball x r ∩ V, euclideanSq (g y)
      ≤ 3 ^ d * vectorRms volume (ball z (3 * r) ∩ U) g ^ 2 := hL
    _ ≤ 3 ^ d * ((2 ^ d / c₂ * K) *
          ((6 * r)⁻¹ * scalarRms volume (ball z (6 * r) ∩ U) u) ^ 2) :=
        mul_le_mul_of_nonneg_left hA2 (by positivity)
    _ ≤ 3 ^ d * ((2 ^ d / c₂ * K) * (16 / 9 * ((4 / 3) ^ d / c₂ *
          meanAbsorptionFactor (1 - c₁) ^ 2) * scaledOscillation (U.indicator u) x (8 * r) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity)
    _ = _ := by ring

/-- **Step 3 of the proof of Lemma 7.15** ((3.19) and (3.115) for `u₂`, AKM 18215-18230): for
`d ≥ 1`, `Λ ≥ 1`, `CL > 0` and a bounded Lipschitz domain `U` there is `C(d, Λ, CL, U)` such that,
under `H01InterBallMulHypothesis` (a pending input, see the module docstring), for every
coefficient field `a`, every positive 2-Lipschitz `ρ`
above which the interior and boundary Lipschitz estimates on `U` hold with constant `CL`, every
open `Ũ` with `B_{3/4} ∩ U ⊆ Ũ ⊆ U`, every `u₂ ∈ H¹(Ũ)` (gradient `g₂`) solving
`-∇·(a∇u₂) = 0` in `Ũ` and vanishing on `B_{3/4} ∩ ∂U`, and every `x ∈ B_{1/2} ∩ U`,
`M_ρ(1_Ũ |∇u₂|²)(x) ≤ C ∫_Ũ |∇u₂|²`.

For a radius `r > ρ(x)`: if `r ≥ 1/32`, directly; otherwise the average on `B_r(x)` is bounded by
`(2r)⁻¹ ‖1_U u₂ - (1_U u₂)_{B_{2r}(x)}‖_{L̲²(B_{2r}(x))}` (interior Caccioppoli,
`B_{2r}(x) ⊆ U`) or by the same quantity at the radius `8r` (boundary Caccioppoli at a point of
`∂U ∩ B_{2r}(x)` with the reabsorption, `B_{2r}(x) ⊄ U`; the reabsorption is the display of the
proof of (7.38), AKM 18170-18183); the Lipschitz estimate at the centre `x`
(`exists_scaledOscillation_indicator_le`, Theorems 3.3 and 3.26 combined at a centre of `U` near
`∂U` as in Remark 3.28) carries it to the radius `1/4`,
and Poincaré on `B_{1/4}(x)` for `1_U u₂` gives `C ‖∇u₂‖_{L²(Ũ)}`. -/
theorem exists_coarsenedMaximalFunction_lemma715Harmonic_le (hd : 1 ≤ d) {Λ CL : ℝ}
    (hΛ : 1 ≤ Λ) (hCL : 0 < CL) (hH : H01InterBallMulHypothesis d) {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (ρ : Vec d → ℝ), (∀ x, 0 < ρ x) →
      (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) → LipschitzEstimateAbove a.field ρ CL →
      BoundaryLipschitzEstimateAbove a.field U ρ CL →
      ∀ V : Set (Vec d), IsOpen V → ball (0 : Vec d) (3 / 4) ∩ U ⊆ V → V ⊆ U →
      ∀ (u₂ : Vec d → ℝ) (g₂ : Vec d → Vec d), H1 V u₂ g₂ →
        HasWeakDivergence V (fun y => (a.field y).mulVec (g₂ y)) (fun _ => 0) →
        VanishesOnFrontierWithin (ball (0 : Vec d) (3 / 4)) U u₂ g₂ →
        ∀ x ∈ ball (0 : Vec d) (1 / 2) ∩ U,
          coarsenedMaximalFunction ρ (indicatorSqNorm V g₂) x ≤
            ENNReal.ofReal (C * ∫ y in V, euclideanSq (g₂ y)) := by
  have hUL : IsCkAlphaOpenSet 0 1 U := IsCkAlphaDomain.isCkAlphaOpenSet hU
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨Cc, hCc, hcacc⟩ := interiorCaccioppoli (d := d) hΛ
  obtain ⟨c, hc, -, hden⟩ := hasBoundaryDensity_of_isLipschitzOpenSet hUL hUb (1 / 8)
  obtain ⟨Cosc, -, hosc⟩ := exists_scaledOscillation_indicator_le (d := d) hCL hc
  obtain ⟨c₁, hc₁, -, hext⟩ :=
    exists_volume_real_ball_diff_ge_of_isLipschitzOpenSet hUL hUb (1 / 8)
  obtain ⟨c₂, hc₂, -, hlow⟩ :=
    exists_volume_real_ball_inter_ge_of_isLipschitzOpenSet hUL hUb (R₀ := 1) one_pos
  have hD := caccioppoliTestConstant_nonneg d
  have hmaf := meanAbsorptionFactor_pos (θ := 1 - c₁) (by linarith)
  obtain ⟨Kb, hKb⟩ : ∃ Kb : ℝ, Kb = 3 ^ d * (2 ^ d / c₂ * (2 * (256 * caccioppoliTestConstant d +
      2 * caccioppoliTestConstant d ^ 2 + 16384 * Λ))) *
      (16 / 9 * ((4 / 3) ^ d / c₂ * meanAbsorptionFactor (1 - c₁) ^ 2)) := ⟨_, rfl⟩
  have hKb0 : 0 ≤ Kb := by rw [hKb]; positivity
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ, ω = volume.real (ball (0 : Vec d) 1) := ⟨_, rfl⟩
  have hω0 : 0 < ω := by
    rw [hω]
    exact ENNReal.toReal_pos (volume_ball_ne_zero' 0 one_pos) (volume_ball_ne_top' _ _)
  obtain ⟨M, hM⟩ : ∃ M : ℝ,
      M = (Cc ^ 2 + Kb) * Cosc ^ 2 * 4 ^ (d + 1) * ((1 / 4) ^ d * ω)⁻¹ := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  refine ⟨((1 / 32) ^ d * ω)⁻¹ + M, by positivity, ?_⟩
  intro a ρ hρpos hρ hLip hBd V hVo h34 hVU u₂ g₂ hH1 hdiv hvan x hx
  obtain ⟨hx0, hxU⟩ := hx
  have hUo : IsOpen U := hU.1
  have hUm : MeasurableSet U := hUo.measurableSet
  have hVm : MeasurableSet V := hVo.measurableSet
  have hgc : ∀ i, MemLp (fun y => g₂ y i) 2 (volume.restrict V) := fun i =>
    hH1.2.1.continuousLinearMap_comp (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)
  have hgi : IntegrableOn (fun y => euclideanSq (g₂ y)) V := integrableOn_euclideanSq_of_coord hgc
  have hI0 : 0 ≤ ∫ y in V, euclideanSq (g₂ y) := integral_nonneg fun y => euclideanSq_nonneg' _
  -- the oscillation at the radius `1/4` by the energy, and the Lipschitz estimate up to `1/4`
  have hT := scaledOscillation_quarter_sq_le_l715 hVm hUm h34 hVU hH1 hvan hgi hx0
  rw [volume_real_ball_eq_pow_mul x (by norm_num : (0 : ℝ) < 1 / 4), ← hω] at hT
  have hB14 : ball x (1 / 4) ⊆ ball (0 : Vec d) (3 / 4) := ball_subset_l715 hx0 le_rfl
  have hS14 : ball x (1 / 4) ∩ U ⊆ V := fun y hy => h34 ⟨hB14 hy.1, hy.2⟩
  have hsmall : ∀ t : ℝ, ρ x ≤ t → t ≤ 1 / 4 → scaledOscillation (U.indicator u₂) x t ^ 2 ≤
      Cosc ^ 2 * 4 ^ (d + 1) * ((1 / 4) ^ d * ω)⁻¹ * ∫ y in V, euclideanSq (g₂ y) := by
    intro t ht1 ht2
    have h := hosc a.field ρ U (1 / 8) hρpos hρ hUo hLip hBd hden u₂ g₂ x (1 / 4) hxU
      (by norm_num) (h1_mono_l715 hS14 hH1) (HasWeakGradient.mono hB14 hvan)
      (TwoScale.hasWeakDivergence_mono hS14 hdiv) t ht1 ht2
    calc scaledOscillation (U.indicator u₂) x t ^ 2
        ≤ (Cosc * scaledOscillation (U.indicator u₂) x (1 / 4)) ^ 2 :=
          pow_le_pow_left₀ (scaledOscillation_nonneg _ _ ((hρpos x).le.trans ht1)) h 2
      _ = Cosc ^ 2 * scaledOscillation (U.indicator u₂) x (1 / 4) ^ 2 := mul_pow _ _ _
      _ ≤ Cosc ^ 2 * (4 ^ (d + 1) * (((1 / 4) ^ d * ω)⁻¹ * ∫ y in V, euclideanSq (g₂ y))) :=
          mul_le_mul_of_nonneg_left hT (sq_nonneg _)
      _ = _ := by ring
  have hbound : ∀ {K₀ : ℝ}, K₀ ≤ Cc ^ 2 + Kb → ∀ t : ℝ, ρ x ≤ t → t ≤ 1 / 4 →
      K₀ * scaledOscillation (U.indicator u₂) x t ^ 2 ≤ M * ∫ y in V, euclideanSq (g₂ y) := by
    intro K₀ hK₀le t ht1 ht2
    calc K₀ * scaledOscillation (U.indicator u₂) x t ^ 2
        ≤ (Cc ^ 2 + Kb) * (Cosc ^ 2 * 4 ^ (d + 1) * ((1 / 4) ^ d * ω)⁻¹ *
            ∫ y in V, euclideanSq (g₂ y)) :=
          mul_le_mul hK₀le (hsmall t ht1 ht2) (sq_nonneg _) (add_nonneg (sq_nonneg _) hKb0)
      _ = M * ∫ y in V, euclideanSq (g₂ y) := by rw [hM]; ring
  -- the radii
  have hmain : ∀ r : ℝ, 0 < r → ρ x < r →
      (volume.real (ball x r))⁻¹ * ∫ y in ball x r ∩ V, euclideanSq (g₂ y) ≤
        (((1 / 32) ^ d * ω)⁻¹ + M) * ∫ y in V, euclideanSq (g₂ y) := by
    intro r hr0 hρr
    have hIr : ∫ y in ball x r ∩ V, euclideanSq (g₂ y) ≤ ∫ y in V, euclideanSq (g₂ y) :=
      setIntegral_mono_set hgi (Filter.Eventually.of_forall fun y => euclideanSq_nonneg' _)
        (Filter.Eventually.of_forall fun y hy => hy.2)
    by_cases hrl : 1 / 32 ≤ r
    · have hinv : (volume.real (ball x r))⁻¹ ≤ ((1 / 32) ^ d * ω)⁻¹ := by
        rw [volume_real_ball_eq_pow_mul x hr0, ← hω]
        exact inv_anti₀ (by positivity)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hrl d) hω0.le)
      calc (volume.real (ball x r))⁻¹ * ∫ y in ball x r ∩ V, euclideanSq (g₂ y)
          ≤ ((1 / 32) ^ d * ω)⁻¹ * ∫ y in V, euclideanSq (g₂ y) :=
            mul_le_mul hinv hIr (integral_nonneg fun y => euclideanSq_nonneg' _) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM0) hI0
    have hr32 : r < 1 / 32 := not_le.1 hrl
    have hL : (volume.real (ball x r))⁻¹ * ∫ y in ball x r ∩ V, euclideanSq (g₂ y) ≤
        M * ∫ y in V, euclideanSq (g₂ y) := by
      by_cases hsub2 : ball x (2 * r) ⊆ U
      · have hB2 : ball x (2 * r) ⊆ ball (0 : Vec d) (3 / 4) :=
          ball_subset_l715 hx0 (by linarith)
        have hsubV : ball x (2 * r) ⊆ V := fun y hy => h34 ⟨hB2 hy, hsub2 hy⟩
        have hmono : volume.restrict (ball x (2 * r)) ≤ volume.restrict V :=
          Measure.restrict_mono hsubV le_rfl
        have h2 := hcacc x (2 * r) (by linarith) a u₂ g₂ (fun _ => 0) (fun _ => 0)
          (hH1.1.mono_measure hmono) (fun i => (hgc i).mono_measure hmono) (hH1.2.2.mono hsubV)
          (memLp_const 0) (fun _ => memLp_const 0)
          (by simpa using TwoScale.hasWeakDivergence_mono hsubV hdiv)
        rw [show 2 * r / 2 = r by ring] at h2
        have hi := interior_l715 hCc hr0 hsubV h2
        rw [scaledOscillation_congr_ae (w := U.indicator u₂)
          ((ae_restrict_iff' (measurableSet_ball' x _)).2 (Filter.Eventually.of_forall
            fun y hy => (indicator_of_mem (hsub2 hy) u₂).symm))] at hi
        exact hi.trans (hbound (le_add_of_nonneg_right hKb0) (2 * r) (by linarith)
          (by linarith))
      · have hb := boundary_l715 hd hΛ hH a hU hUb hVm h34 hVU hH1 hdiv hvan hgi hc₁ hc₂
          hext hlow hx0 hxU hr0 (by linarith) hsub2
        rw [← hKb] at hb
        exact hb.trans (hbound (le_add_of_nonneg_left (sq_nonneg _)) (8 * r) (by linarith)
          (by linarith))
    exact hL.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hI0)
  -- the supremum over the radii
  show (⨆ r : ℝ, ⨆ (_ : 0 < r ∧ ρ x < r),
      (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, ‖indicatorSqNorm V g₂ y‖ₑ) ≤ _
  refine iSup₂_le fun r hr => ?_
  rw [inv_volume_mul_lintegral_enorm_eq (volume_ball_ne_zero' x hr.1) (volume_ball_ne_top' x r)
    (indicatorSqNorm_nonneg V g₂) ((integrable_indicator_iff hVm).2 hgi).integrableOn,
    setAverage_eq, smul_eq_mul]
  unfold indicatorSqNorm
  rw [integral_indicator hVm, Measure.restrict_restrict hVm, inter_comm]
  exact ENNReal.ofReal_le_ofReal (hmain r hr.1 hr.2)


/-! ## The assembly of Lemma 7.15 -/

/-- `‖|G|‖²_{L̲²(W)} = |W|⁻¹ ∫_W |G|²`, as a lower integral. -/
private theorem eLpMeanNormOn_two_sq_l715 {W : Set (Vec d)} {G : Vec d → Vec d}
    (hG : AEStronglyMeasurable G (volume.restrict W)) :
    (PDE.eLpMeanNormOn W 2 (fun x => euclideanNorm (G x))) ^ 2 =
      (volume W)⁻¹ * ∫⁻ x in W, ENNReal.ofReal (euclideanSq (G x)) := by
  have h := eLpMeanNormOn_rpow_eq (U := W) (s := 2) two_pos
    (continuous_euclideanNorm_of_vec.comp_aestronglyMeasurable hG)
  have e2 : ENNReal.ofReal 2 = 2 := by norm_num
  simp only [e2, ENNReal.rpow_two] at h
  rw [h]
  congr 1
  refine lintegral_congr fun x => ?_
  have h0 : 0 ≤ euclideanNorm (G x) := Real.sqrt_nonneg _
  have h1 : euclideanNorm (G x) ^ 2 = euclideanSq (G x) := by
    unfold euclideanNorm
    exact Real.sq_sqrt (euclideanSq_nonneg' _)
  rw [Real.enorm_eq_ofReal h0, ← ENNReal.ofReal_pow h0, h1]

private theorem euclideanSq_sub_le_l715 (v w : Vec d) :
    euclideanSq (v - w) ≤ 2 * euclideanSq v + 2 * euclideanSq w := by
  unfold euclideanSq dot
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg (v i + w i)]

private theorem coarsenedMaximalFunction_indicatorSqNorm_mono_l715 {V W : Set (Vec d)}
    (hVW : V ⊆ W) (ρ : Vec d → ℝ) (F : Vec d → Vec d) (x : Vec d) :
    coarsenedMaximalFunction ρ (indicatorSqNorm V F) x ≤
      coarsenedMaximalFunction ρ (indicatorSqNorm W F) x := by
  unfold coarsenedMaximalFunction
  refine iSup₂_mono fun r _ => mul_le_mul' le_rfl (lintegral_mono fun y => ?_)
  unfold indicatorSqNorm
  by_cases hy : y ∈ V
  · rw [indicator_of_mem hy, indicator_of_mem (hVW hy)]
  · rw [indicator_of_notMem hy]
    simp

/-- `∫_W |G|² = |W| ‖|G|‖²_{L̲²(W)}` as lower integrals, for `0 < |W| < ∞`. -/
private theorem lintegral_ofReal_euclideanSq_eq_l715 {W : Set (Vec d)} {G : Vec d → Vec d}
    (hG : AEStronglyMeasurable G (volume.restrict W)) (h0 : volume W ≠ 0) (ht : volume W ≠ ⊤) :
    ∫⁻ x in W, ENNReal.ofReal (euclideanSq (G x)) =
      volume W * (PDE.eLpMeanNormOn W 2 (fun x => euclideanNorm (G x))) ^ 2 := by
  rw [eLpMeanNormOn_two_sq_l715 hG, ← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]

/-- **The comparison of normalized norms on nested sets**: for `V ⊆ W` with `0 < |W| < ∞` and
`s > 0`, `‖G‖_{L̲^s(V)} ≤ (|W| / |V|)^{1/s} ‖G‖_{L̲^s(W)}`. -/
theorem normalizedLqNorm_le_rpow_mul_of_subset {V W : Set (Vec d)} (hVW : V ⊆ W)
    (hW0 : volume W ≠ 0) (hWt : volume W ≠ ⊤) {s : ℝ} (hs0 : 0 < s) (G : Vec d → ℝ≥0∞) :
    normalizedLqNorm V s G ≤
      (volume W * (volume V)⁻¹) ^ (1 / s) * normalizedLqNorm W s G := by
  unfold normalizedLqNorm
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hs0.le)]
  refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.2 hs0.le)
  calc (volume V)⁻¹ * ∫⁻ x in V, G x ^ s ≤ (volume V)⁻¹ * ∫⁻ x in W, G x ^ s :=
        mul_le_mul' le_rfl (lintegral_mono_set hVW)
    _ = volume W * (volume V)⁻¹ * ((volume W)⁻¹ * ∫⁻ x in W, G x ^ s) := by
        rw [show volume W * (volume V)⁻¹ * ((volume W)⁻¹ * ∫⁻ x in W, G x ^ s) =
            (volume V)⁻¹ * (volume W * (volume W)⁻¹) * ∫⁻ x in W, G x ^ s by ring,
          ENNReal.mul_inv_cancel hW0 hWt, mul_one]

/-- **Lemma 7.15, the form on `Ũ`** (the printed proof before its last step), under the localized
characterization of `H¹₀` (`H01InterBallMulHypothesis`, a pending input):
`‖M_ρ(1_{B_1 ∩ U}|∇u|²)‖_{L̲^{p/2}(B_{1/2} ∩ U)}
  ≤ C ‖∇u‖²_{L̲²(B_1 ∩ U)} + C ‖M_ρ(1_Ũ|F|²)‖_{L̲^{p/2}(Ũ)}`.
Proof as printed: Step 1 splits `u = u₁ + u₂` on `Ũ`
(`exists_lemma715Decomposition`) and the maximal function at `x ∈ B_{1/2}`
(`coarsenedMaximalFunction_indicatorSqNorm_le_lemma715`); Step 2 bounds the `u₁` part by the global
form on `Ũ` (`lemma_7_15_global_of_isLipschitzOpenSet`, with the boundary estimate on `∂Ũ`) and the
energy bound `‖∇u₁‖_{L²(Ũ)} ≤ C ‖∇u‖_{L²(B_1 ∩ U)}`; Step 3 bounds the `u₂` part pointwise
(`exists_coarsenedMaximalFunction_lemma715Harmonic_le`) by `C ‖∇u₂‖²_{L²(Ũ)} ≤ C Λ ‖∇u‖²_{L²(Ũ)}`.
The norms over `Ũ` and `B_{1/2} ∩ U` are compared with the volume ratio of these fixed sets, so the
constant depends on `U` and `Ũ`. (7.37) follows by `M_ρ(1_Ũ|F|²) ≤ M_ρ(1_{B_1 ∩ U}|F|²)`
(`lemma_7_15_of_h01InterBallMulHypothesis`); Theorem 7.7 uses this form directly. -/
theorem lemma_7_15_tilde_of_h01InterBallMulHypothesis (hH : ∀ d, H01InterBallMulHypothesis d)
    (d : ℕ) (Λ CL p : ℝ) (γ : NNReal) (U : Set (Vec d)) (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) (hCL : 0 < CL)
    (hp : 2 < p) (hU : IsCkAlphaDomain 1 γ U) (hUb : Bornology.IsBounded U) (V : Set (Vec d))
    (hV : IsLemma715Domain γ U V) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (ρ : Vec d → ℝ), (∀ x, 0 < ρ x) →
      (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) → LipschitzEstimateAbove a.field ρ CL →
      BoundaryLipschitzEstimateAbove a.field U ρ CL →
      BoundaryLipschitzEstimateAbove a.field V ρ CL →
    ∀ (u : Vec d → ℝ) (g F : Vec d → Vec d),
      IsDivergenceFormSolution a.field (ball (0 : Vec d) 1 ∩ U) u g F →
      VanishesOnFrontierWithin (ball (0 : Vec d) 1) U u g →
        normalizedLqNorm (ball (0 : Vec d) (1 / 2) ∩ U) (p / 2)
            (coarsenedMaximalFunction ρ (indicatorSqNorm (ball (0 : Vec d) 1 ∩ U) g)) ≤
          ENNReal.ofReal C *
            ((PDE.eLpMeanNormOn (ball (0 : Vec d) 1 ∩ U) 2 (fun x => euclideanNorm (g x))) ^ 2 +
              normalizedLqNorm V (p / 2) (coarsenedMaximalFunction ρ (indicatorSqNorm V F))) := by
  obtain ⟨hVc, h34, hV1, -⟩ := hV
  have hVo : IsOpen V := hVc.1
  have hVm : MeasurableSet V := hVo.measurableSet
  have hVU : V ⊆ U := fun y hy => (hV1 hy).2
  have hVb : Bornology.IsBounded V := (isBounded_ball (0 : Vec d) 1).subset fun y hy => (hV1 hy).1
  have hUL : IsLipschitzDomain U := isLipschitzDomain_of_isCkAlphaDomain_one hU
  have hUo : IsOpen U := hUL.1
  have hUm : MeasurableSet U := hUo.measurableSet
  have hp0 : 0 < p := by linarith
  set s : ℝ := p / 2 with hsdef
  have hs1 : 1 ≤ s := by rw [hsdef]; linarith
  have hs0 : 0 < s := by linarith
  have hWhm : MeasurableSet (ball (0 : Vec d) (1 / 2) ∩ U) := (measurableSet_ball' 0 _).inter hUm
  have hW1m : MeasurableSet (ball (0 : Vec d) 1 ∩ U) := (measurableSet_ball' 0 _).inter hUm
  -- the empty case
  by_cases hWh0 : volume (ball (0 : Vec d) (1 / 2) ∩ U) = 0
  · refine ⟨1, one_pos, fun a ρ _ _ _ _ _ u g F _ _ => ?_⟩
    unfold normalizedLqNorm
    rw [Measure.restrict_eq_zero.2 hWh0, lintegral_zero_measure, mul_zero,
      ENNReal.zero_rpow_of_pos (one_div_pos.2 hs0)]
    positivity
  -- the volumes
  have hWhB : ball (0 : Vec d) (1 / 2) ∩ U ⊆ V := fun y hy => h34 ⟨(ball_subset_ball_of_norm
    (by rw [euclideanNorm_self_sub_l715]; norm_num) : ball (0 : Vec d) (1 / 2) ⊆
      ball (0 : Vec d) (3 / 4)) hy.1, hy.2⟩
  have hWht : volume (ball (0 : Vec d) (1 / 2) ∩ U) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_ne_top' 0 _) (measure_mono inter_subset_left)
  have hVne : V.Nonempty := (nonempty_of_measure_ne_zero hWh0).mono hWhB
  have hV0 : volume V ≠ 0 := hVo.measure_ne_zero volume hVne
  have hVt : volume V ≠ ⊤ := hVb.measure_lt_top.ne
  have hW10 : volume (ball (0 : Vec d) 1 ∩ U) ≠ 0 := fun h => hV0 (measure_mono_null hV1 h)
  have hW1t : volume (ball (0 : Vec d) 1 ∩ U) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_ne_top' 0 _) (measure_mono inter_subset_left)
  have hB14 : volume (ball (0 : Vec d) (1 / 4)) ≠ 0 := volume_ball_ne_zero' 0 (by norm_num)
  -- the constants
  obtain ⟨C15, hC15, hglob⟩ := lemma_7_15_global_of_isLipschitzOpenSet hd hΛ hCL hp
    (isCkAlphaOpenSet_zero_one_of_one hVc) hVne hVb
  obtain ⟨C3, hC3, hstep3⟩ :=
    exists_coarsenedMaximalFunction_lemma715Harmonic_le hd hΛ hCL (hH d) hUL hUb
  obtain ⟨rV, hrV⟩ : ∃ rV : ℝ≥0∞, rV = volume (ball (0 : Vec d) 1 ∩ U) * (volume V)⁻¹ :=
    ⟨_, rfl⟩
  have hrVt : rV ≠ ⊤ := by rw [hrV]; exact ENNReal.mul_ne_top hW1t (ENNReal.inv_ne_top.2 hV0)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ≥0∞,
      c₁ = ENNReal.ofReal C15 * (ENNReal.ofReal (2 * (1 + Λ)) * rV + 1) := ⟨_, rfl⟩
  have hc₁t : c₁ ≠ ⊤ := by
    rw [hc₁]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hrVt, ENNReal.one_ne_top⟩)
  obtain ⟨R, hR⟩ : ∃ R : ℝ≥0∞, R = (volume (ball (0 : Vec d) (1 / 2) ∩ U))⁻¹ * volume V :=
    ⟨_, rfl⟩
  have hRt : R ≠ ⊤ := by rw [hR]; exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hWh0) hVt
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0∞, K = 2 * ENNReal.ofReal (C3 * Λ) * volume (ball (0 : Vec d) 1 ∩ U) +
      (volume (ball (0 : Vec d) (1 / 4)))⁻¹ * volume (ball (0 : Vec d) 1 ∩ U) := ⟨_, rfl⟩
  have hKt : K ≠ ⊤ := by
    rw [hK]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      ENNReal.ofReal_ne_top) hW1t, ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hB14) hW1t⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ≥0∞,
      κ = 2 ^ (s - 1) * (2 ^ s * R * c₁ ^ s + K ^ s) := ⟨_, rfl⟩
  have h2s1 : (2 : ℝ≥0∞) ^ (s - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
  have h2s : (2 : ℝ≥0∞) ^ s ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofNat_ne_top
  have hκt : κ ≠ ⊤ := by
    rw [hκ]
    exact ENNReal.mul_ne_top h2s1 (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top h2s hRt)
        (ENNReal.rpow_ne_top_of_nonneg hs0.le hc₁t),
        ENNReal.rpow_ne_top_of_nonneg hs0.le hKt⟩)
  set C : ℝ := (κ ^ (1 / s)).toReal + 1 with hC
  have hCpos : 0 < C := by
    have := ENNReal.toReal_nonneg (a := κ ^ (1 / s))
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro a ρ hρpos hρ hLip hBU hBV u g F hsol hvan
  have hcont := continuous_of_lipschitz_two hρ
  -- Step 1
  obtain ⟨u₂, g₂, h01, hsol1, hH2, hdiv2, hE2⟩ :=
    exists_lemma715Decomposition hΛ a hVo hVb hV1 hsol
  have hvan2 := vanishesOnFrontierWithin_lemma715Harmonic hVo hVb h34 hVU hvan h01
  set g₁ : Vec d → Vec d := fun x => g x - g₂ x with hg₁
  set X := PDE.eLpMeanNormOn (ball (0 : Vec d) 1 ∩ U) 2 (fun x => euclideanNorm (g x)) with hX
  set YV := normalizedLqNorm V s (coarsenedMaximalFunction ρ (indicatorSqNorm V F)) with hYV
  set Mg := coarsenedMaximalFunction ρ (indicatorSqNorm (ball (0 : Vec d) 1 ∩ U) g) with hMg
  set M1 := coarsenedMaximalFunction ρ (indicatorSqNorm V g₁) with hM1
  set N1 := normalizedLqNorm V s M1 with hN1def
  set Wt : ℝ≥0∞ := X ^ 2 + YV with hWt
  have hgW : AEStronglyMeasurable g (volume.restrict (ball (0 : Vec d) 1 ∩ U)) :=
    hsol.1.2.1.aestronglyMeasurable
  have hgV : AEStronglyMeasurable g (volume.restrict V) := hgW.mono_measure
    (Measure.restrict_mono hV1 le_rfl)
  have hg2V : AEStronglyMeasurable g₂ (volume.restrict V) := hH2.2.1.aestronglyMeasurable
  have hgc : ∀ i, MemLp (fun y => g y i) 2 (volume.restrict (ball (0 : Vec d) 1 ∩ U)) := fun i =>
    hsol.1.2.1.continuousLinearMap_comp (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)
  have hgi : IntegrableOn (fun y => euclideanSq (g y)) (ball (0 : Vec d) 1 ∩ U) :=
    integrableOn_euclideanSq_of_coord hgc
  have hgiV : IntegrableOn (fun y => euclideanSq (g y)) V := hgi.mono_set hV1
  have hg2i : IntegrableOn (fun y => euclideanSq (g₂ y)) V := integrableOn_euclideanSq_of_coord
    fun i => hH2.2.1.continuousLinearMap_comp (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)
  have hg1i : IntegrableOn (fun y => euclideanSq (g₁ y)) V := integrableOn_euclideanSq_of_coord
    fun i => h01.2.1.continuousLinearMap_comp (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)
  -- `∫_Ũ |∇u|² ≤ |B_1 ∩ U| X²`, as lower integrals
  have hIW := lintegral_ofReal_euclideanSq_eq_l715 hgW hW10 hW1t
  rw [← hX] at hIW
  have hIV : ENNReal.ofReal (∫ y in V, euclideanSq (g y)) ≤
      volume (ball (0 : Vec d) 1 ∩ U) * X ^ 2 := by
    rw [ofReal_integral_eq_lintegral_ofReal hgiV
      (Filter.Eventually.of_forall fun y => euclideanSq_nonneg' _), ← hIW]
    exact lintegral_mono_set hV1
  -- Step 2: the `u₁` part, by the global form on `Ũ`
  have hN1 : N1 ≤ c₁ * Wt := by
    have h := hglob a ρ hρpos hρ hLip hBV (fun x => u x - u₂ x) g₁ F hsol1 h01
    -- the energy of `u₁`
    have hXV : (PDE.eLpMeanNormOn V 2 (fun x => euclideanNorm (g₁ x))) ^ 2 ≤
        ENNReal.ofReal (2 * (1 + Λ)) * rV * X ^ 2 := by
      rw [eLpMeanNormOn_two_sq_l715 (G := g₁) (hgV.sub hg2V)]
      have hpt : ∫⁻ y in V, ENNReal.ofReal (euclideanSq (g₁ y)) ≤
          2 * (∫⁻ y in V, ENNReal.ofReal (euclideanSq (g y))) +
            2 * ∫⁻ y in V, ENNReal.ofReal (euclideanSq (g₂ y)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
          ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
        have hmg : AEMeasurable (fun y => 2 * ENNReal.ofReal (euclideanSq (g y)))
            (volume.restrict V) :=
          (ENNReal.measurable_ofReal.comp_aemeasurable hgiV.aemeasurable).const_mul 2
        refine (lintegral_mono fun y => ?_).trans (le_of_eq (lintegral_add_left' hmg _))
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
          ← ENNReal.ofReal_mul zero_le_two,
          ← ENNReal.ofReal_add (by have := euclideanSq_nonneg' (g y); positivity)
            (by have := euclideanSq_nonneg' (g₂ y); positivity)]
        exact ENNReal.ofReal_le_ofReal (euclideanSq_sub_le_l715 _ _)
      have h2 : ∫⁻ y in V, ENNReal.ofReal (euclideanSq (g₂ y)) ≤
          ENNReal.ofReal Λ * ∫⁻ y in V, ENNReal.ofReal (euclideanSq (g y)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hg2i
            (Filter.Eventually.of_forall fun y => euclideanSq_nonneg' _),
          ← ofReal_integral_eq_lintegral_ofReal hgiV
            (Filter.Eventually.of_forall fun y => euclideanSq_nonneg' _),
          ← ENNReal.ofReal_mul (by linarith)]
        exact ENNReal.ofReal_le_ofReal hE2
      have hVW : ∫⁻ y in V, ENNReal.ofReal (euclideanSq (g y)) ≤
          volume (ball (0 : Vec d) 1 ∩ U) * X ^ 2 := by
        rw [← hIW]; exact lintegral_mono_set hV1
      have h3 : ∫⁻ y in V, ENNReal.ofReal (euclideanSq (g₁ y)) ≤
          ENNReal.ofReal (2 * (1 + Λ)) * (volume (ball (0 : Vec d) 1 ∩ U) * X ^ 2) := by
        have e2 : ENNReal.ofReal (2 * (1 + Λ)) = 2 + 2 * ENNReal.ofReal Λ := by
          rw [mul_add, mul_one, ENNReal.ofReal_add zero_le_two (by linarith),
            ENNReal.ofReal_mul zero_le_two]
          norm_num
        calc ∫⁻ y in V, ENNReal.ofReal (euclideanSq (g₁ y))
            ≤ 2 * (∫⁻ y in V, ENNReal.ofReal (euclideanSq (g y))) +
                2 * (ENNReal.ofReal Λ * ∫⁻ y in V, ENNReal.ofReal (euclideanSq (g y))) :=
              hpt.trans (add_le_add le_rfl (mul_le_mul' (le_refl (2 : ℝ≥0∞)) h2))
          _ = ENNReal.ofReal (2 * (1 + Λ)) * ∫⁻ y in V, ENNReal.ofReal (euclideanSq (g y)) := by
              rw [e2]
              ring
          _ ≤ _ := mul_le_mul' le_rfl hVW
      calc (volume V)⁻¹ * ∫⁻ y in V, ENNReal.ofReal (euclideanSq (g₁ y))
          ≤ (volume V)⁻¹ * (ENNReal.ofReal (2 * (1 + Λ)) *
              (volume (ball (0 : Vec d) 1 ∩ U) * X ^ 2)) := mul_le_mul' le_rfl h3
        _ = _ := by rw [hrV]; ring
    calc N1 ≤ ENNReal.ofReal C15 * ((PDE.eLpMeanNormOn V 2 (fun x => euclideanNorm (g₁ x))) ^ 2 +
          normalizedLqNorm V s (coarsenedMaximalFunction ρ (indicatorSqNorm V F))) := h
      _ ≤ ENNReal.ofReal C15 * (ENNReal.ofReal (2 * (1 + Λ)) * rV * X ^ 2 + YV) :=
          mul_le_mul' le_rfl (add_le_add hXV le_rfl)
      _ ≤ ENNReal.ofReal C15 * ((ENNReal.ofReal (2 * (1 + Λ)) * rV + 1) * Wt) := by
          refine mul_le_mul' le_rfl ?_
          rw [add_mul, one_mul]
          exact add_le_add (mul_le_mul' le_rfl le_self_add) le_add_self
      _ = c₁ * Wt := by rw [hc₁, mul_assoc]
  -- Step 3 and the split of Step 1: the pointwise bound at `x ∈ B_{1/2} ∩ U`
  obtain ⟨B, hB⟩ : ∃ B : ℝ≥0∞, B = 2 * ENNReal.ofReal (C3 * ∫ y in V, euclideanSq (g₂ y)) +
      (volume (ball (0 : Vec d) (1 / 4)))⁻¹ *
        ∫⁻ y in ball (0 : Vec d) 1 ∩ U, ‖euclideanSq (g y)‖ₑ := ⟨_, rfl⟩
  have hpt : ∀ x ∈ ball (0 : Vec d) (1 / 2) ∩ U, Mg x ≤ 2 * M1 x + B := by
    intro x hx
    have h1 := coarsenedMaximalFunction_indicatorSqNorm_le_lemma715 hUm h34 ρ (g := g) (g₁ := g₁)
      (g₂ := g₂) (fun y _ => (sub_add_cancel (g y) (g₂ y)).symm)
      ((integrable_indicator_iff hVm).2 hg1i).aemeasurable hx.1
    have h2 := hstep3 a ρ hρpos hρ hLip hBU V hVo h34 hVU u₂ g₂ hH2 hdiv2 hvan2 x hx
    calc Mg x ≤ 2 * (M1 x + coarsenedMaximalFunction ρ (indicatorSqNorm V g₂) x) +
          (volume (ball (0 : Vec d) (1 / 4)))⁻¹ *
            ∫⁻ y in ball (0 : Vec d) 1 ∩ U, ‖euclideanSq (g y)‖ₑ := h1
      _ ≤ 2 * (M1 x + ENNReal.ofReal (C3 * ∫ y in V, euclideanSq (g₂ y))) +
          (volume (ball (0 : Vec d) (1 / 4)))⁻¹ *
            ∫⁻ y in ball (0 : Vec d) 1 ∩ U, ‖euclideanSq (g y)‖ₑ :=
          add_le_add (mul_le_mul' le_rfl (add_le_add le_rfl h2)) le_rfl
      _ = 2 * M1 x + B := by rw [hB]; ring
  have hBK : B ≤ K * Wt := by
    have hE : ∫⁻ y in ball (0 : Vec d) 1 ∩ U, ‖euclideanSq (g y)‖ₑ =
        volume (ball (0 : Vec d) 1 ∩ U) * X ^ 2 := by
      rw [← hIW]
      exact lintegral_congr fun y => Real.enorm_of_nonneg (euclideanSq_nonneg' _)
    have hC3 : ENNReal.ofReal (C3 * ∫ y in V, euclideanSq (g₂ y)) ≤
        ENNReal.ofReal (C3 * Λ) * (volume (ball (0 : Vec d) 1 ∩ U) * X ^ 2) := by
      calc ENNReal.ofReal (C3 * ∫ y in V, euclideanSq (g₂ y))
          ≤ ENNReal.ofReal (C3 * Λ * ∫ y in V, euclideanSq (g y)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hE2 hC3.le
        _ = ENNReal.ofReal (C3 * Λ) * ENNReal.ofReal (∫ y in V, euclideanSq (g y)) :=
            ENNReal.ofReal_mul (by positivity)
        _ ≤ _ := mul_le_mul' le_rfl hIV
    rw [hB, hE, hK]
    calc 2 * ENNReal.ofReal (C3 * ∫ y in V, euclideanSq (g₂ y)) +
          (volume (ball (0 : Vec d) (1 / 4)))⁻¹ * (volume (ball (0 : Vec d) 1 ∩ U) * X ^ 2)
        ≤ 2 * (ENNReal.ofReal (C3 * Λ) * (volume (ball (0 : Vec d) 1 ∩ U) * X ^ 2)) +
          (volume (ball (0 : Vec d) (1 / 4)))⁻¹ * (volume (ball (0 : Vec d) 1 ∩ U) * X ^ 2) :=
          add_le_add (mul_le_mul' le_rfl hC3) le_rfl
      _ = (2 * ENNReal.ofReal (C3 * Λ) * volume (ball (0 : Vec d) 1 ∩ U) +
          (volume (ball (0 : Vec d) (1 / 4)))⁻¹ * volume (ball (0 : Vec d) 1 ∩ U)) * X ^ 2 := by
          ring
      _ ≤ _ := mul_le_mul' le_rfl le_self_add
  -- integration over `B_{1/2} ∩ U`
  have hptS : ∀ x ∈ ball (0 : Vec d) (1 / 2) ∩ U,
      Mg x ^ s ≤ 2 ^ (s - 1) * (2 ^ s * M1 x ^ s + B ^ s) := by
    intro x hx
    calc Mg x ^ s ≤ (2 * M1 x + B) ^ s := ENNReal.rpow_le_rpow (hpt x hx) hs0.le
      _ ≤ 2 ^ (s - 1) * ((2 * M1 x) ^ s + B ^ s) := ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hs1
      _ = 2 ^ (s - 1) * (2 ^ s * M1 x ^ s + B ^ s) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le]
  have hN1s : N1 ^ s = (volume V)⁻¹ * ∫⁻ x in V, M1 x ^ s := by
    rw [hN1def, normalizedLqNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hs0.ne', ENNReal.rpow_one]
  have hM1W : (volume (ball (0 : Vec d) (1 / 2) ∩ U))⁻¹ *
      ∫⁻ x in ball (0 : Vec d) (1 / 2) ∩ U, M1 x ^ s ≤ R * N1 ^ s := by
    rw [hN1s, hR, show (volume (ball (0 : Vec d) (1 / 2) ∩ U))⁻¹ * volume V *
        ((volume V)⁻¹ * ∫⁻ x in V, M1 x ^ s) = (volume (ball (0 : Vec d) (1 / 2) ∩ U))⁻¹ *
          (volume V * (volume V)⁻¹) * ∫⁻ x in V, M1 x ^ s by ring,
      ENNReal.mul_inv_cancel hV0 hVt, mul_one]
    exact mul_le_mul' le_rfl (lintegral_mono_set hWhB)
  have hJ : (volume (ball (0 : Vec d) (1 / 2) ∩ U))⁻¹ *
      ∫⁻ x in ball (0 : Vec d) (1 / 2) ∩ U, Mg x ^ s ≤ κ * Wt ^ s := by
    calc (volume (ball (0 : Vec d) (1 / 2) ∩ U))⁻¹ *
          ∫⁻ x in ball (0 : Vec d) (1 / 2) ∩ U, Mg x ^ s
        ≤ (volume (ball (0 : Vec d) (1 / 2) ∩ U))⁻¹ *
            ∫⁻ x in ball (0 : Vec d) (1 / 2) ∩ U, 2 ^ (s - 1) * (2 ^ s * M1 x ^ s + B ^ s) :=
          mul_le_mul' le_rfl (setLIntegral_mono' hWhm hptS)
      _ = 2 ^ (s - 1) * (2 ^ s * ((volume (ball (0 : Vec d) (1 / 2) ∩ U))⁻¹ *
            ∫⁻ x in ball (0 : Vec d) (1 / 2) ∩ U, M1 x ^ s) +
            B ^ s * ((volume (ball (0 : Vec d) (1 / 2) ∩ U))⁻¹ *
              volume (ball (0 : Vec d) (1 / 2) ∩ U))) := by
          rw [lintegral_const_mul' _ _ h2s1, lintegral_add_right' _ aemeasurable_const,
            lintegral_const_mul' _ _ h2s, setLIntegral_const]
          ring
      _ ≤ 2 ^ (s - 1) * (2 ^ s * (R * (c₁ * Wt) ^ s) + (K * Wt) ^ s * 1) := by
          rw [ENNReal.inv_mul_cancel hWh0 hWht]
          refine mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (hM1W.trans
            (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hN1 hs0.le)))) ?_)
          exact mul_le_mul' (ENNReal.rpow_le_rpow hBK hs0.le) le_rfl
      _ = κ * Wt ^ s := by
          rw [hκ, ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ENNReal.mul_rpow_of_nonneg _ _ hs0.le]
          ring
  -- conclusion
  show normalizedLqNorm (ball (0 : Vec d) (1 / 2) ∩ U) s Mg ≤ ENNReal.ofReal C * Wt
  unfold normalizedLqNorm
  have hκC : κ ^ (1 / s) ≤ ENNReal.ofReal C :=
    (ENNReal.le_ofReal_iff_toReal_le (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hs0.le) hκt)
      hCpos.le).2 (by rw [hC]; linarith)
  calc ((volume (ball (0 : Vec d) (1 / 2) ∩ U))⁻¹ *
        ∫⁻ x in ball (0 : Vec d) (1 / 2) ∩ U, Mg x ^ s) ^ (1 / s)
      ≤ (κ * Wt ^ s) ^ (1 / s) := ENNReal.rpow_le_rpow hJ (one_div_nonneg.2 hs0.le)
    _ = κ ^ (1 / s) * Wt := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hs0.le), ← ENNReal.rpow_mul,
          mul_one_div_cancel hs0.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal C * Wt := mul_le_mul' hκC le_rfl


/-- **Lemma 7.15** (7.37), deterministic form, under the localized characterization of `H¹₀`
(`H01InterBallMulHypothesis`, a pending input: the theorem `lemma_7_15` follows once it is
supplied). It is the form on `Ũ` (`lemma_7_15_tilde_of_h01InterBallMulHypothesis`) with the last
step of the printed Step 2: `M_ρ(1_Ũ|F|²) ≤ M_ρ(1_{B_1 ∩ U}|F|²)` and `Ũ ⊆ B_1 ∩ U`. -/
theorem lemma_7_15_of_h01InterBallMulHypothesis (hH : ∀ d, H01InterBallMulHypothesis d) :
    lemma_7_15_statement := by
  intro d Λ CL p γ U hd hΛ hCL hp _ _ hU hUb V hV
  obtain ⟨C, hC, h⟩ :=
    lemma_7_15_tilde_of_h01InterBallMulHypothesis hH d Λ CL p γ U hd hΛ hCL hp hU hUb V hV
  have hV1 : V ⊆ ball (0 : Vec d) 1 ∩ U := hV.2.2.1
  have hs0 : 0 < p / 2 := by linarith
  have hW1t : volume (ball (0 : Vec d) 1 ∩ U) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_ne_top' 0 _) (measure_mono inter_subset_left)
  by_cases hW10 : volume (ball (0 : Vec d) 1 ∩ U) = 0
  · -- then `|Ũ| = 0` and the `F` term on `Ũ` vanishes
    refine ⟨C, hC, fun a ρ hρpos hρ hLip hBU hBV u g F hsol hvan => ?_⟩
    have hYV : normalizedLqNorm V (p / 2)
        (coarsenedMaximalFunction ρ (indicatorSqNorm V F)) = 0 := by
      unfold normalizedLqNorm
      rw [Measure.restrict_eq_zero.2 (measure_mono_null hV1 hW10), lintegral_zero_measure,
        mul_zero, ENNReal.zero_rpow_of_pos (one_div_pos.2 hs0)]
    refine (h a ρ hρpos hρ hLip hBU hBV u g F hsol hvan).trans (mul_le_mul' le_rfl ?_)
    rw [hYV, add_zero]
    exact le_self_add
  obtain ⟨r, hr⟩ : ∃ r : ℝ≥0∞,
      r = (volume (ball (0 : Vec d) 1 ∩ U) * (volume V)⁻¹) ^ (1 / (p / 2)) := ⟨_, rfl⟩
  refine ⟨C * (1 + r.toReal), by positivity, fun a ρ hρpos hρ hLip hBU hBV u g F hsol hvan => ?_⟩
  have hYV := normalizedLqNorm_le_rpow_mul_of_subset hV1 hW10 hW1t hs0
    (coarsenedMaximalFunction ρ (indicatorSqNorm V F))
  rw [← hr] at hYV
  have hmono : normalizedLqNorm V (p / 2) (coarsenedMaximalFunction ρ (indicatorSqNorm V F)) ≤
      r * normalizedLqNorm (ball (0 : Vec d) 1 ∩ U) (p / 2)
        (coarsenedMaximalFunction ρ (indicatorSqNorm (ball (0 : Vec d) 1 ∩ U) F)) := by
    refine hYV.trans (mul_le_mul' le_rfl ?_)
    unfold normalizedLqNorm
    exact ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (lintegral_mono fun x =>
      ENNReal.rpow_le_rpow (coarsenedMaximalFunction_indicatorSqNorm_mono_l715 hV1 ρ F x)
        hs0.le)) (one_div_nonneg.2 hs0.le)
  refine (h a ρ hρpos hρ hLip hBU hBV u g F hsol hvan).trans ?_
  set A := (PDE.eLpMeanNormOn (ball (0 : Vec d) 1 ∩ U) 2 (fun x => euclideanNorm (g x))) ^ 2
  set Y := normalizedLqNorm (ball (0 : Vec d) 1 ∩ U) (p / 2)
    (coarsenedMaximalFunction ρ (indicatorSqNorm (ball (0 : Vec d) 1 ∩ U) F))
  by_cases hrt : r = ⊤
  · rw [hrt, ENNReal.toReal_top, add_zero, mul_one]
    -- `r = ⊤` only if `|Ũ| = 0`; then the `F` term on `Ũ` is `0`
    have hV0 : volume V = 0 := by
      by_contra hV0
      rw [hr] at hrt
      exact (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hs0.le)
        (ENNReal.mul_ne_top hW1t (ENNReal.inv_ne_top.2 hV0))) hrt
    have hYV0 : normalizedLqNorm V (p / 2)
        (coarsenedMaximalFunction ρ (indicatorSqNorm V F)) = 0 := by
      unfold normalizedLqNorm
      rw [Measure.restrict_eq_zero.2 hV0, lintegral_zero_measure, mul_zero,
        ENNReal.zero_rpow_of_pos (one_div_pos.2 hs0)]
    rw [hYV0, add_zero]
    exact mul_le_mul' le_rfl le_self_add
  calc ENNReal.ofReal C * (A + normalizedLqNorm V (p / 2)
        (coarsenedMaximalFunction ρ (indicatorSqNorm V F)))
      ≤ ENNReal.ofReal C * (A + r * Y) := mul_le_mul' le_rfl (add_le_add le_rfl hmono)
    _ ≤ ENNReal.ofReal C * ((1 + r) * (A + Y)) := by
        refine mul_le_mul' le_rfl ?_
        calc A + r * Y ≤ (A + Y) + r * (A + Y) :=
              add_le_add le_self_add (mul_le_mul' le_rfl le_add_self)
          _ = (1 + r) * (A + Y) := by ring
    _ = ENNReal.ofReal (C * (1 + r.toReal)) * (A + Y) := by
        rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,
          ENNReal.ofReal_one, ENNReal.ofReal_toReal hrt, mul_assoc]

end QSH
