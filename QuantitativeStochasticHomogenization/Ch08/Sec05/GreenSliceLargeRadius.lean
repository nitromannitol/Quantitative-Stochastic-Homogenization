import QuantitativeStochasticHomogenization.Ch08.Sec05.ExactTimeSlice
import QuantitativeStochasticHomogenization.Ch08.Sec05.CentredCaccioppoli
import QuantitativeStochasticHomogenization.Ch08.Sec02.EnergyBound
import QuantitativeStochasticHomogenization.AppE.LemmaE7Steps
import QuantitativeStochasticHomogenization.Ch01.Sec05.ConvexMeyers
import QuantitativeStochasticHomogenization.Ch01.Sec04.FluxAverage
import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectedGramLowerBound
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp
import QuantitativeStochasticHomogenization.Ch04.Sec04.HarmonicPairSpace
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletMinimizer

/-!
# Theorem 8.15: the deterministic large-radius bound and the slice tools

The deterministic bound of erratum 8.5-c (ii) for (8.51) at radii `r ∈ [√t/8, √t]`
(`green_slice_large`, no regularity scale) and the tools of the proof of (8.51)
(p. 325):

* `constParH1`, `subConstParH1Fin`: a solution minus a constant is a solution (used to turn the
  oscillation bound (8.24) into a gradient bound by Lemma 8.1, as in Remark 8.8);
* `exists_green_cylinder`: `P(·, ·, y)` as an `H¹_par` solution on every cylinder above time `0`;
* `scalarRms_le_of_abs_le`, `scalarRms_sub_average_le`: normalized norms bounded by the supremum;
* `setMeanLpNorm_eq_ofReal_vectorRms`: the norm of the statement as `vectorRms`;
* `gaussian_shift_le`: the Nash–Aronson envelope at `(τ, x')` near `(t, x)`, at the cost `α₁ > α`;
* `green_slice_le_of_ae`: the slice at the exact time `t` (8.5-c (i), with
  `integral_euclideanSq_le_of_tendsto_weakGradient`);
* `ball_subset_iUnion_latticeCentre`, `vectorRms_le_of_cover`: the covering by `C(d)` balls.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Subtracting a constant from a solution -/

/-- The constant `c` as a parabolic energy function on a cylinder of finite measure. -/
def constParH1 {U : Set (Vec d)} {I : Set ℝ} (hfin : volume (U ×ˢ I) ≠ ⊤) (c : ℝ) :
    PDE.ParH1Function U I where
  toFun _ := c
  grad _ := 0
  memL2 := by
    have : IsFiniteMeasure (volume.restrict (U ×ˢ I)) := isFiniteMeasure_restrict.mpr hfin
    exact memLp_const c
  gradMemL2 i := by
    have : IsFiniteMeasure (volume.restrict (U ×ˢ I)) := isFiniteMeasure_restrict.mpr hfin
    exact memLp_const 0
  sliceWeakGradient := by
    refine ae_of_all _ fun t => ?_
    have hl := PDE.HasWeakGradientOn.of_contDiff (U := U) (contDiff_const (c := c))
    have hg : (fun (x : Vec d) (i : Fin d) =>
        fderiv ℝ (fun _ : Vec d => c) x (PDE.basisVec i)) = fun _ => 0 :=
      funext fun x => funext fun i => by simp
    rw [hg] at hl
    exact hl
  sliceL2loc t _ K hK _ := by
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    exact memLp_const c
  weakCont _ _ := continuousOn_const

private theorem integral_parTimeDeriv_eq_zero {φ : Vec d × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) : ∫ z, PDE.parTimeDeriv φ z = 0 := by
  have : (volume : Measure (Vec d × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hφ' : Continuous (fun z => fderiv ℝ φ z (0, 1)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφ'c : HasCompactSupport (fun z => fderiv ℝ φ z (0, 1)) := hφc.fderiv_apply (𝕜 := ℝ) _
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (Vec d × ℝ))) (f := fun _ => (1 : ℝ)) (g := φ) (v := (0, 1))
    (by simp) (by simpa using hφ'.integrable_of_hasCompactSupport hφ'c)
    (by simpa using hφ.continuous.integrable_of_hasCompactSupport hφc)
    (fun x _ => differentiableAt_const _) (fun x _ => (hφ.differentiable (by simp)) x)
  simpa [PDE.parTimeDeriv] using h

/-- The constant solves `∂ₜc = ∇·0` weakly. -/
theorem isParabolicFluxSolution_constParH1 {U : Set (Vec d)} {I : Set ℝ}
    (hfin : volume (U ×ˢ I) ≠ ⊤) (c : ℝ) :
    IsParabolicFluxSolution U I (constParH1 hfin c) (fun _ => 0) := by
  intro φ
  have hφ : ContDiff ℝ 1 φ.toFun := φ.contDiff
  have hφc : HasCompactSupport φ.toFun := φ.hasCompactSupport
  have hT : Continuous (PDE.parTimeDeriv φ.toFun) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hTc : HasCompactSupport (PDE.parTimeDeriv φ.toFun) := hφc.fderiv_apply (𝕜 := ℝ) (0, 1)
  have he : (fun z => -((constParH1 hfin c : PDE.ParH1Function U I).toFun z *
      PDE.parTimeDeriv φ.toFun z) + dot ((fun _ => (0 : Vec d)) z) (PDE.parSpaceGrad φ.toFun z)) =
      fun z => -c * PDE.parTimeDeriv φ.toFun z := by
    funext z
    simp [constParH1, dot]
  rw [he]
  have hI : Integrable (fun z => -c * PDE.parTimeDeriv φ.toFun z) :=
    (continuous_const.mul hT).integrable_of_hasCompactSupport hTc.mul_left
  refine ⟨hI.integrableOn, ?_⟩
  have hout : ∀ z ∉ U ×ˢ I, -c * PDE.parTimeDeriv φ.toFun z = 0 := by
    intro z hz
    have hzt : z ∉ tsupport φ.toFun := fun h =>
      hz ⟨(φ.tsupport_subset h).1, interior_subset (φ.tsupport_subset h).2⟩
    have h0 : fderiv ℝ φ.toFun z = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hzt
    simp [PDE.parTimeDeriv, h0]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout, integral_const_mul,
    integral_parTimeDeriv_eq_zero hφ hφc, mul_zero]

/-- `u - c` for a constant `c`. -/
def subConstParH1Fin {U : Set (Vec d)} (hU : MeasurableSet U) {I : Set ℝ}
    (hfin : volume (U ×ˢ I) ≠ ⊤) (u : PDE.ParH1Function U I) (c : ℝ) : PDE.ParH1Function U I :=
  subParH1 hU u (constParH1 hfin c)

theorem subConstParH1Fin_toFun {U : Set (Vec d)} (hU : MeasurableSet U) {I : Set ℝ}
    (hfin : volume (U ×ˢ I) ≠ ⊤) (u : PDE.ParH1Function U I) (c : ℝ) (z : Vec d × ℝ) :
    (subConstParH1Fin hU hfin u c).toFun z = u.toFun z - c := rfl

theorem subConstParH1Fin_grad {U : Set (Vec d)} (hU : MeasurableSet U) {I : Set ℝ}
    (hfin : volume (U ×ˢ I) ≠ ⊤) (u : PDE.ParH1Function U I) (c : ℝ) (z : Vec d × ℝ) :
    (subConstParH1Fin hU hfin u c).grad z = u.grad z := by
  show u.grad z - 0 = u.grad z
  rw [sub_zero]

/-- A solution minus a constant is a solution. -/
theorem isParabolicSolution_subConstParH1Fin {Λ : ℝ} {a : CoefficientField d Λ} {U : Set (Vec d)}
    (hU : MeasurableSet U) {I : Set ℝ} (hfin : volume (U ×ˢ I) ≠ ⊤) {u : PDE.ParH1Function U I}
    (hu : IsParabolicSolution a U I u (fun _ => 0)) (c : ℝ) :
    IsParabolicSolution a U I (subConstParH1Fin hU hfin u c) (fun _ => 0) := by
  have h := isParabolicFluxSolution_subParH1 hU hu (isParabolicFluxSolution_constParH1 hfin c)
  have e : (fun z : Vec d × ℝ => (a z.1).mulVec ((subConstParH1Fin hU hfin u c).grad z) +
      (fun _ => (0 : Vec d)) z) =
      fun z => (fun z => (a z.1).mulVec (u.grad z) + (fun _ => (0 : Vec d)) z) z -
        (fun _ => (0 : Vec d)) z := by
    funext z
    rw [subConstParH1Fin_grad]
    simp
  unfold IsParabolicSolution
  rw [e]
  exact h

/-! ## The Green function on cylinders -/

section Green

variable {Λ : ℝ} {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
  {DxP DyP : ℝ → Vec d → Vec d → Vec d}

/-- **`P(·, ·, y)` on a cylinder above time `0`**, from (E.1): on `B_ρ(x₀) × J` with
`J ⊆ [T₀, T₁]`, `T₀ > 0`, it is an `H¹_par` solution with gradient `∇ₓP`. -/
theorem exists_green_cylinder (hP : IsParabolicGreenFunction a P DxP DyP) (y x₀ : Vec d)
    (ρ : ℝ) {T₀ T₁ : ℝ} (hT₀ : 0 < T₀) (hT : T₀ < T₁) {J : Set ℝ} (hJ : J ⊆ Icc T₀ T₁) :
    ∃ u : PDE.ParH1Function (ball x₀ ρ) J,
      (∀ z ∈ ball x₀ ρ ×ˢ J, u.toFun z = P z.2 z.1 y ∧ u.grad z = DxP z.2 z.1 y) ∧
      IsParabolicSolution a (ball x₀ ρ) J u (fun _ => 0) := by
  have hR : 0 < euclideanNorm x₀ + |ρ| + 1 := by
    have := euclideanNorm_nonneg x₀
    positivity
  obtain ⟨u, hu1, hu2⟩ := hP.solves_fst y _ hR T₀ T₁ hT₀ hT
  have hsub : ball x₀ ρ ⊆ ball (0 : Vec d) (euclideanNorm x₀ + |ρ| + 1) :=
    ball_subset_ball_of_add_le (by rw [sub_zero]; linarith [le_abs_self ρ])
  exact ⟨PDE.Parabolic.NashLower.restrictParH1 hsub hJ u,
    fun z hz => hu1 z ⟨hsub hz.1, hJ hz.2⟩, E7.isParabolicSolution_restrict hsub hJ hu2⟩

end Green

/-! ## Normalized norms bounded by the supremum -/

theorem setAverage_sq_le_of_abs_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}
    {f : X → ℝ} {M : ℝ} (h : ∀ z ∈ S, |f z| ≤ M) :
    ⨍ z in S, f z ^ 2 ∂μ ≤ M ^ 2 := by
  rw [setAverage_eq, smul_eq_mul]
  rcases eq_or_ne (μ S) ⊤ with hS | hS
  · simp [measureReal_def, hS]; positivity
  rcases eq_or_ne (μ S) 0 with hS0 | hS0
  · simp [measureReal_def, hS0]; positivity
  have hpos : 0 < μ.real S := ENNReal.toReal_pos hS0 hS
  have hI : ‖∫ z in S, f z ^ 2 ∂μ‖ ≤ M ^ 2 * μ.real S :=
    norm_setIntegral_le_of_norm_le_const hS.lt_top fun z hz => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (h z hz) 2
  rw [inv_mul_le_iff₀ hpos]
  linarith [le_abs_self (∫ z in S, f z ^ 2 ∂μ), (Real.norm_eq_abs _).symm.le.trans hI]

theorem scalarRms_le_of_abs_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}
    {f : X → ℝ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ z ∈ S, |f z| ≤ M) : scalarRms μ S f ≤ M := by
  unfold scalarRms
  rw [Real.sqrt_le_left hM]
  exact setAverage_sq_le_of_abs_le h

theorem abs_setAverage_le_of_abs_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}
    {f : X → ℝ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ z ∈ S, |f z| ≤ M) : |⨍ z in S, f z ∂μ| ≤ M := by
  rw [setAverage_eq, smul_eq_mul, abs_mul]
  rcases eq_or_ne (μ S) ⊤ with hS | hS
  · simp [measureReal_def, hS, hM]
  rcases eq_or_ne (μ S) 0 with hS0 | hS0
  · simp [measureReal_def, hS0, hM]
  have hpos : 0 < μ.real S := ENNReal.toReal_pos hS0 hS
  have hI : ‖∫ z in S, f z ∂μ‖ ≤ M * μ.real S :=
    norm_setIntegral_le_of_norm_le_const hS.lt_top fun z hz => by
      rw [Real.norm_eq_abs]; exact h z hz
  rw [abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos]
  rw [Real.norm_eq_abs] at hI
  linarith

/-- `‖f - (f)_S‖_{L̲²(S)} ≤ 2 sup_S |f|`. -/
theorem scalarRms_sub_average_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}
    {f : X → ℝ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ z ∈ S, |f z| ≤ M) :
    scalarRms μ S (fun z => f z - ⨍ w in S, f w ∂μ) ≤ 2 * M := by
  refine scalarRms_le_of_abs_le (by positivity) fun z hz => ?_
  have h1 := h z hz
  have h2 := abs_setAverage_le_of_abs_le (μ := μ) hM h
  calc |f z - ⨍ w in S, f w ∂μ| ≤ |f z| + |⨍ w in S, f w ∂μ| := abs_sub _ _
    _ ≤ 2 * M := by linarith

/-! ## The norm of the statement -/

private theorem aestronglyMeasurable_euclideanNorm_t815 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {G : α → Vec d} (hG : ∀ i, AEStronglyMeasurable (fun z => G z i) μ) :
    AEStronglyMeasurable (fun z => euclideanNorm (G z)) μ :=
  Real.continuous_sqrt.comp_aestronglyMeasurable
    (Finset.aestronglyMeasurable_fun_sum (f := fun i z => G z i * G z i) Finset.univ
      fun i _ => (hG i).mul (hG i))

/-- `‖|G|‖_{L̲²(U)}` (the norm `setMeanLpNorm` of the statements) is `vectorRms`. -/
theorem setMeanLpNorm_eq_ofReal_vectorRms {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    {G : Vec d → Vec d} (hG : ∀ i, MemLp (fun x => G x i) 2 (volume.restrict U)) :
    setMeanLpNorm volume U 2 (fun x => euclideanNorm (G x)) =
      ENNReal.ofReal (vectorRms volume U G) := by
  unfold setMeanLpNorm
  have hg : MemLp (fun z => euclideanNorm (G z)) 2 (volume.restrict U) := by
    refine (memLp_finsetSum (f := fun i z => |G z i|) Finset.univ fun i _ => (hG i).abs).of_le
      (aestronglyMeasurable_euclideanNorm_t815 fun i => (hG i).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (euclideanNorm_nonneg _),
      Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)]
    exact euclideanNorm_le_sum_abs_apply _
  have hint : ∫ z in U, ‖euclideanNorm (G z)‖ ^ (2 : ℝ) = ∫ z in U, euclideanSq (G z) :=
    integral_congr_ae (ae_of_all _ fun z => by
      dsimp only
      rw [Real.norm_of_nonneg (euclideanNorm_nonneg _), Real.rpow_two, euclideanNorm,
        Real.sq_sqrt (euclideanSq_nonneg' _)])
  rw [(hg.smul_measure (ENNReal.inv_ne_top.2 hU0)).eLpNorm_eq_integral_rpow_norm two_ne_zero
    ENNReal.ofNat_ne_top, integral_smul_measure, ENNReal.toReal_ofNat, hint, vectorRms,
    setAverage_eq, ENNReal.toReal_inv, ← measureReal_def, Real.sqrt_eq_rpow, one_div]

/-! ## The Gaussian envelope near `(t, x)` -/

/-- The constant `2^{d/2} e^{α(1 + 1/ε)(d + 1)²/4}` of the shifted envelope. -/
def envelopeConst (d : ℕ) (α ε : ℝ) : ℝ :=
  (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (α * (1 + 1 / ε) * ((d : ℝ) + 1) ^ 2 / 4)

/-- **The shift of the Nash–Aronson envelope**: for `τ ∈ [t/2, (1 + ε)t]`, `|x' - x| ≤ (d + 1)√t`
and `α(1 + ε)² ≤ α₁`,
`τ^{-d/2} exp(-α₁|x' - y|²/(4τ)) ≤ 2^{d/2} e^{α(1 + 1/ε)(d+1)²/4} t^{-d/2} exp(-α|x - y|²/(4t))`. -/
theorem gaussian_shift_le {α α₁ ε t τ : ℝ} (hα : 0 ≤ α) (hε : 0 < ε)
    (hεα : α * (1 + ε) ^ 2 ≤ α₁) (ht : 0 < t) (hτ1 : t / 2 ≤ τ) (hτ2 : τ ≤ (1 + ε) * t)
    {x x' y : Vec d} (hx : euclideanNorm (x' - x) ≤ ((d : ℝ) + 1) * Real.sqrt t) :
    τ ^ (-(d : ℝ) / 2) * Real.exp (-(α₁ * euclideanSq (x' - y)) / (4 * τ)) ≤
      envelopeConst d α ε *
        (t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t))) := by
  set L : ℝ := (d : ℝ) + 1 with hL
  have hL0 : 0 ≤ L := by positivity
  have hτ : 0 < τ := by linarith
  -- the prefactor
  have hpre : τ ^ (-(d : ℝ) / 2) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) := by
    have h1 : τ ^ (-(d : ℝ) / 2) ≤ (t / 2) ^ (-(d : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hτ1 (by
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        linarith)
    have e : (t / 2) ^ (-(d : ℝ) / 2) = (2 : ℝ) ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) := by
      rw [Real.div_rpow ht.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
        neg_div, neg_neg, mul_comm]
    exact h1.trans e.le
  -- the exponent
  set A := euclideanNorm (x' - y)
  set B := euclideanNorm (x' - x)
  have hA : 0 ≤ A := euclideanNorm_nonneg _
  have hB : 0 ≤ B := euclideanNorm_nonneg _
  have htri : euclideanNorm (x - y) ≤ A + B := by
    have h := euclideanNorm_add_le (x' - y) (x - x')
    have e : x' - y + (x - x') = x - y := by abel
    rw [e, euclideanNorm_sub_comm x x'] at h
    exact h
  have hsq : euclideanSq (x - y) ≤ (1 + ε) * A ^ 2 + (1 + 1 / ε) * (L ^ 2 * t) := by
    rw [euclideanSq_eq_euclideanNorm_sq]
    have hB2 : B ^ 2 ≤ L ^ 2 * t := by
      have := pow_le_pow_left₀ hB hx 2
      rwa [mul_pow, Real.sq_sqrt ht.le] at this
    have hxy := pow_le_pow_left₀ (euclideanNorm_nonneg _) htri 2
    have key : (A + B) ^ 2 ≤ (1 + ε) * A ^ 2 + (1 + 1 / ε) * B ^ 2 := by
      have hεi : 1 / ε * ε = 1 := by field_simp
      nlinarith [sq_nonneg (ε * A - B), mul_pos hε hε, sq_nonneg B, hεi]
    have : (1 + 1 / ε) * B ^ 2 ≤ (1 + 1 / ε) * (L ^ 2 * t) :=
      mul_le_mul_of_nonneg_left hB2 (by positivity)
    linarith
  have hexp : -(α₁ * euclideanSq (x' - y)) / (4 * τ) ≤
      α * (1 + 1 / ε) * L ^ 2 / 4 + -(α * euclideanSq (x - y)) / (4 * t) := by
    rw [euclideanSq_eq_euclideanNorm_sq]
    have hA2 : 0 ≤ A ^ 2 := sq_nonneg A
    have h1 : α * (1 + ε) * A ^ 2 / (4 * t) ≤ α₁ * A ^ 2 / (4 * τ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : α * (1 + ε) * τ ≤ α * (1 + ε) * ((1 + ε) * t) :=
        mul_le_mul_of_nonneg_left hτ2 (by positivity)
      have h3 : α * (1 + ε) * ((1 + ε) * t) ≤ α₁ * t := by nlinarith
      nlinarith
    have h4 : α * euclideanSq (x - y) / (4 * t) ≤
        α * (1 + ε) * A ^ 2 / (4 * t) + α * (1 + 1 / ε) * L ^ 2 / 4 := by
      have h5 := mul_le_mul_of_nonneg_left hsq hα
      rw [div_add_div _ _ (by positivity) (by norm_num), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    rw [neg_div, neg_div]
    linarith
  calc τ ^ (-(d : ℝ) / 2) * Real.exp (-(α₁ * euclideanSq (x' - y)) / (4 * τ))
      ≤ ((2 : ℝ) ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2)) *
          Real.exp (α * (1 + 1 / ε) * L ^ 2 / 4 + -(α * euclideanSq (x - y)) / (4 * t)) :=
        mul_le_mul hpre (Real.exp_le_exp.2 hexp) (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [Real.exp_add, envelopeConst, ← hL]; ring

/-! ## Normalized norms of functions that agree on the set -/

theorem scalarRms_congr_on {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}
    (hS : MeasurableSet S) {f g : X → ℝ} (h : ∀ z ∈ S, f z = g z) :
    scalarRms μ S f = scalarRms μ S g := by
  unfold scalarRms
  rw [setAverage_eq, setAverage_eq, setIntegral_congr_fun hS (g := fun z => g z ^ 2)
    fun z hz => by simp only [h z hz]]

theorem vectorRms_congr_on {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}
    (hS : MeasurableSet S) {f g : X → Vec d} (h : ∀ z ∈ S, f z = g z) :
    vectorRms μ S f = vectorRms μ S g := by
  unfold vectorRms
  rw [setAverage_eq, setAverage_eq, setIntegral_congr_fun hS (g := fun z => euclideanSq (g z))
    fun z hz => by simp only [h z hz]]

/-- Balls increase with the radius. -/
theorem ball_subset_ball_t815 {x : Vec d} {r s : ℝ} (h : r ≤ s) : ball x r ⊆ ball x s :=
  fun w (hw : euclideanNorm (w - x) < r) => show euclideanNorm (w - x) < s from lt_of_lt_of_le hw h

theorem measurableSet_backwardCylinder (x : Vec d) (t r : ℝ) :
    MeasurableSet (backwardCylinder x t r) :=
  (measurableSet_ball' x r).prod measurableSet_Ioo

/-- The `H⁻¹` norm of `u* = ∇·0` vanishes. -/
theorem timeNegativeSobolevNorm_zero (I : Set ℝ) (U : Set (Vec d)) :
    timeNegativeSobolevNorm I U (fun _ => (0 : Vec d)) = 0 := by
  unfold timeNegativeSobolevNorm
  simp only [negativeSobolevOneNorm_zero_zero]
  simp

/-! ## Lemmas 8.1 and 8.2 at a general centre (inputs) -/

/-- The statement of Lemma 8.1 at the centre `(t₀, x₀)` with the constant `C` (the body of
`lemma_8_1_at`, module `Ch08/Sec05/CentredCaccioppoli.lean`). -/
def CentredLemma81 (d : ℕ) (Λ C : ℝ) : Prop :=
  ∀ (a : CoefficientField d Λ) (x₀ : Vec d) (t₀ r : ℝ), 0 < r →
    ∀ (u : PDE.ParH1Function (ball x₀ (2 * r)) (Ioc (t₀ - (2 * r) ^ 2) t₀))
      (F : Vec d × ℝ → Vec d),
    (∀ i, MemLp (fun z => F z i) 2
      (volume.restrict (ball x₀ (2 * r) ×ˢ Ioc (t₀ - (2 * r) ^ 2) t₀))) →
    IsParabolicSolution a (ball x₀ (2 * r)) (Ioc (t₀ - (2 * r) ^ 2) t₀) u F →
    ENNReal.ofReal (vectorRms volume (backwardCylinder x₀ t₀ r) u.grad) ≤
        ENNReal.ofReal (C * r⁻¹ * scalarRms volume (backwardCylinder x₀ t₀ (2 * r)) u.toFun) +
          ENNReal.ofReal C *
            timeNegativeSobolevNorm (Ioc (t₀ - (2 * r) ^ 2) t₀) (ball x₀ (2 * r)) F ∧
      ∀ s ∈ Ioc (t₀ - r ^ 2) t₀,
        ENNReal.ofReal (scalarRms volume (ball x₀ r) fun x => u.toFun (x, s)) ≤
          ENNReal.ofReal (C * r * vectorRms volume (backwardCylinder x₀ t₀ (2 * r)) u.grad) +
            ENNReal.ofReal (C * scalarRms volume (backwardCylinder x₀ t₀ (2 * r)) u.toFun) +
            ENNReal.ofReal (C * r) *
              timeNegativeSobolevNorm (Ioc (t₀ - (2 * r) ^ 2) t₀) (ball x₀ (2 * r)) F

/-- The statement of Lemma 8.2 at the centre `(t₀, x₀)` with the constant `C` (the body of
`lemma_8_2_at`). -/
def CentredLemma82 (d : ℕ) (Λ C : ℝ) : Prop :=
  ∀ (a : CoefficientField d Λ) (x₀ : Vec d) (t₀ R : ℝ), 0 < R →
    ∀ u : PDE.ParH1Function (ball x₀ (2 * R)) (Ioc (t₀ - (2 * R) ^ 2) t₀),
      IsParabolicSolution a (ball x₀ (2 * R)) (Ioc (t₀ - (2 * R) ^ 2) t₀) u (fun _ => 0) →
        ∀ᵐ t ∂(volume.restrict (Ioc (t₀ - R ^ 2) t₀)),
          vectorRms volume (ball x₀ R) (fun x => u.grad (x, t)) ≤
            C * vectorRms volume (backwardCylinder x₀ t₀ (2 * R)) u.grad

/-- Lemma 8.1 (8.8) for a solution with `u* = 0`, in real form. -/
theorem vectorRms_grad_le_of_centredLemma81 {Λ C : ℝ} (h81 : CentredLemma81 d Λ C) (hC : 0 ≤ C)
    (a : CoefficientField d Λ) (x₀ : Vec d) (t₀ r : ℝ) (hr : 0 < r)
    (u : PDE.ParH1Function (ball x₀ (2 * r)) (Ioc (t₀ - (2 * r) ^ 2) t₀))
    (hu : IsParabolicSolution a (ball x₀ (2 * r)) (Ioc (t₀ - (2 * r) ^ 2) t₀) u (fun _ => 0)) :
    vectorRms volume (backwardCylinder x₀ t₀ r) u.grad ≤
      C * r⁻¹ * scalarRms volume (backwardCylinder x₀ t₀ (2 * r)) u.toFun := by
  have h := (h81 a x₀ t₀ r hr u (fun _ => 0) (fun i => by simp)
    hu).1
  rw [timeNegativeSobolevNorm_zero, mul_zero, add_zero] at h
  have h0 : 0 ≤ C * r⁻¹ * scalarRms volume (backwardCylinder x₀ t₀ (2 * r)) u.toFun := by
    unfold scalarRms
    have := inv_nonneg.2 hr.le
    positivity
  exact (ENNReal.ofReal_le_ofReal_iff h0).1 h

/-! ## The slice at the exact time `t` -/

section Green

variable {Λ : ℝ} {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
  {DxP DyP : ℝ → Vec d → Vec d → Vec d} {DDP : ℝ → Vec d → Vec d → Mat d}

/-- Almost every slice of `∇ₓP(·, ·, y)` in `(t, t + δ)` is in `L²(B_ρ(x₀))`. -/
theorem green_slice_memLp_ae (hP : IsParabolicGreenFunction a P DxP DyP) (y x₀ : Vec d)
    (ρ : ℝ) {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) :
    ∀ᵐ τ ∂(volume.restrict (Ioo t (t + δ))),
      ∀ j, MemLp (fun x => DxP τ x y j) 2 (volume.restrict (ball x₀ ρ)) := by
  obtain ⟨u, hu1, -⟩ := exists_green_cylinder hP y x₀ ρ ht (by linarith : t < t + δ)
    (subset_refl (Icc t (t + δ)))
  have hsl := ae_all_iff.2 fun i =>
    ae_slice_memLp_restrict (measurableSet_ball' x₀ ρ) (u.gradMemL2 i)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hsl,
    ae_restrict_mem measurableSet_Ioo] with τ h2 h3 j
  refine (h2 j).ae_eq ((ae_restrict_iff' (measurableSet_ball' x₀ ρ)).2
    (ae_of_all _ fun x hx => ?_))
  simp only
  rw [(hu1 (x, τ) ⟨hx, Ioo_subset_Icc_self h3⟩).2]

/-- **The slice at the exact time `t`** (filled gap of erratum 8.5-c (i)), from the weak
gradient of `P(τ, ·, y)` at every time `τ > 0`: a bound for almost every time of `(t, t + δ)` on
an open `U ⊆ B_ρ(x₀)` gives the bound and `L²` at time `t`. Shared with the slice step of (8.65)
(erratum E-8.65-cite, Section 8.6). -/
theorem green_slice_le_of_ae_of_weakGradient (hP : IsParabolicGreenFunction a P DxP DyP)
    (y : Vec d) (hW : ∀ τ, 0 < τ → HasWeakGradient univ (fun x => P τ x y) (fun x => DxP τ x y))
    (x₀ : Vec d) {ρ t δ m : ℝ}
    {U : Set (Vec d)} (hU : IsOpen U) (hUb : U ⊆ ball x₀ ρ) (hU0 : volume U ≠ 0) (ht : 0 < t)
    (hδ : 0 < δ) (hm : 0 ≤ m)
    (hae : ∀ᵐ τ ∂(volume.restrict (Ioo t (t + δ))),
      vectorRms volume U (fun x => DxP τ x y) ≤ m) :
    (∀ i, MemLp (fun x => DxP t x y i) 2 (volume.restrict U)) ∧
      vectorRms volume U (fun x => DxP t x y) ≤ m := by
  have hUt : volume U ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_lt_top x₀ ρ).ne (measure_mono hUb)
  have hcont : ContinuousOn (fun z : Vec d × ℝ => P z.2 z.1 y) (U ×ˢ Icc t (t + δ)) := by
    refine hP.continuousOn.comp (Continuous.continuousOn
      (continuous_snd.prodMk (continuous_fst.prodMk continuous_const))) fun z hz => ?_
    exact ⟨show 0 < z.2 from ht.trans_le hz.2.1, mem_univ _⟩
  refine slice_vectorRms_le_of_ae (v := fun z => P z.2 z.1 y) (Dv := fun z => DxP z.2 z.1 y)
    hU hU0 hUt hδ hm hcont ((hW t ht).mono (subset_univ U)) ?_
  filter_upwards [hae, green_slice_memLp_ae hP y x₀ ρ ht hδ, ae_restrict_mem measurableSet_Ioo]
    with τ h1 h2 h3
  exact ⟨(hW τ (ht.trans h3.1)).mono (subset_univ U),
    fun i => (h2 i).mono_measure (Measure.restrict_mono hUb le_rfl), h1⟩

/-- **The slice at the exact time `t`**, with the weak gradient of `P(τ, ·, y')` at every `τ > 0`
and every `y'` as the hypothesis (`green_slice_le_of_ae_of_weakGradient` at the pole `y`). -/
theorem green_slice_le_of_ae_of_grad (hP : IsParabolicGreenFunction a P DxP DyP)
    (hRx : ∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y))
    (y x₀ : Vec d) {ρ t δ m : ℝ}
    {U : Set (Vec d)} (hU : IsOpen U) (hUb : U ⊆ ball x₀ ρ) (hU0 : volume U ≠ 0) (ht : 0 < t)
    (hδ : 0 < δ) (hm : 0 ≤ m)
    (hae : ∀ᵐ τ ∂(volume.restrict (Ioo t (t + δ))),
      vectorRms volume U (fun x => DxP τ x y) ≤ m) :
    (∀ i, MemLp (fun x => DxP t x y i) 2 (volume.restrict U)) ∧
      vectorRms volume U (fun x => DxP t x y) ≤ m :=
  green_slice_le_of_ae_of_weakGradient hP y (fun τ hτ => hRx τ y hτ) x₀ hU hUb hU0 ht hδ hm hae

/-- **The slice at the exact time `t`** (filled gap of erratum 8.5-c (i)): a bound for
almost every time of `(t, t + δ)` on an open `U ⊆ B_ρ(x₀)` gives the bound and `L²` at time `t`. -/
theorem green_slice_le_of_ae (hP : IsParabolicGreenFunction a P DxP DyP)
    (hR : IsParabolicGreenRegular a P DxP DyP DDP) (y x₀ : Vec d) {ρ t δ m : ℝ}
    {U : Set (Vec d)} (hU : IsOpen U) (hUb : U ⊆ ball x₀ ρ) (hU0 : volume U ≠ 0) (ht : 0 < t)
    (hδ : 0 < δ) (hm : 0 ≤ m)
    (hae : ∀ᵐ τ ∂(volume.restrict (Ioo t (t + δ))),
      vectorRms volume U (fun x => DxP τ x y) ≤ m) :
    (∀ i, MemLp (fun x => DxP t x y i) 2 (volume.restrict U)) ∧
      vectorRms volume U (fun x => DxP t x y) ≤ m :=
  green_slice_le_of_ae_of_weakGradient hP y (fun τ hτ => hR.1 τ y hτ) x₀ hU hUb hU0 ht hδ hm hae

end Green

/-! ## The Nash–Aronson bound (8.47) near `(t, x)` -/

section Green

variable {Λ : ℝ} {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
  {DxP DyP : ℝ → Vec d → Vec d → Vec d} {DDP : ℝ → Vec d → Vec d → Mat d}

/-- **The Nash–Aronson bound (8.47) near `(t, x)`**: for `τ ∈ [t/2, (1 + ε)t]` and
`|x' - x| ≤ (d + 1)√t`, `|P(τ, x', y)| ≤ K c(d, α, ε) t^{-d/2} exp(-α|x - y|²/(4t))`. -/
theorem green_abs_le_envelope {α α₁ ε K : ℝ} (hNA : NashAronsonUpperBound P α₁ K) (hK : 0 ≤ K)
    (hα : 0 ≤ α) (hε : 0 < ε) (hεα : α * (1 + ε) ^ 2 ≤ α₁) {t τ : ℝ} (ht : 0 < t)
    (hτ1 : t / 2 ≤ τ) (hτ2 : τ ≤ (1 + ε) * t) {x x' y : Vec d}
    (hx : euclideanNorm (x' - x) ≤ ((d : ℝ) + 1) * Real.sqrt t) :
    |P τ x' y| ≤ K * envelopeConst d α ε *
      (t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t))) := by
  have hτ : 0 < τ := by linarith
  have h := gaussian_shift_le (y := y) hα hε hεα ht hτ1 hτ2 hx
  calc |P τ x' y| ≤ K * τ ^ (-(d : ℝ) / 2) * Real.exp (-(α₁ * euclideanSq (x' - y)) / (4 * τ)) :=
        hNA τ x' y hτ
    _ = K * (τ ^ (-(d : ℝ) / 2) * Real.exp (-(α₁ * euclideanSq (x' - y)) / (4 * τ))) := by ring
    _ ≤ K * (envelopeConst d α ε *
          (t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t)))) :=
        mul_le_mul_of_nonneg_left h hK
    _ = _ := by ring

theorem volume_ball_prod_ne_top (x : Vec d) (ρ : ℝ) {I : Set ℝ} (hI : volume I ≠ ⊤) :
    volume (ball x ρ ×ˢ I) ≠ ⊤ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top (volume_ball_lt_top x ρ).ne hI

end Green

/-! ## The covering of `B_{8ρ}(x)` by `C(d)` balls of radius `ρ` -/

/-- The lattice point `x + (ρ/d)(i - 8d)`, `i ∈ {0, …, 16d}^d`. -/
def latticeCentre (x : Vec d) (ρ : ℝ) (i : Fin d → Fin (16 * d + 1)) : Vec d :=
  fun j => x j + ρ / d * (((i j : ℕ) : ℝ) - 8 * d)

private theorem sq_apply_le_euclideanSq_t815 (v : Vec d) (j : Fin d) :
    v j ^ 2 ≤ euclideanSq v := by
  simp only [euclideanSq, dot]
  have := Finset.single_le_sum (f := fun k => v k * v k) (fun k _ => mul_self_nonneg _)
    (Finset.mem_univ j)
  simpa [sq] using this

private theorem euclideanSq_le_of_apply_le (v : Vec d) {b : ℝ} (h : ∀ j, v j ^ 2 ≤ b) :
    euclideanSq v ≤ d * b := by
  simp only [euclideanSq, dot]
  calc ∑ j, v j * v j ≤ ∑ _j : Fin d, b := Finset.sum_le_sum fun j _ => by
        rw [← sq]; exact h j
    _ = d * b := by simp

/-- The lattice centres are within `8dρ` of `x`. -/
theorem euclideanNorm_latticeCentre_sub_le (hd : 0 < d) (x : Vec d) {ρ : ℝ} (hρ : 0 < ρ)
    (i : Fin d → Fin (16 * d + 1)) :
    euclideanNorm (latticeCentre x ρ i - x) ≤ 8 * d * ρ := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have hco : ∀ j, (latticeCentre x ρ i - x) j ^ 2 ≤ (8 * ρ) ^ 2 := by
    intro j
    have hi : ((i j : ℕ) : ℝ) ≤ 16 * d := by
      have := (i j).isLt
      exact_mod_cast Nat.lt_succ_iff.1 this
    have hi0 : (0 : ℝ) ≤ ((i j : ℕ) : ℝ) := Nat.cast_nonneg _
    have e : (latticeCentre x ρ i - x) j = ρ / d * (((i j : ℕ) : ℝ) - 8 * d) := by
      simp [latticeCentre]
    rw [e, mul_pow]
    have h1 : (((i j : ℕ) : ℝ) - 8 * d) ^ 2 ≤ (8 * d) ^ 2 := by
      exact sq_le_sq' (by linarith) (by linarith)
    calc (ρ / d) ^ 2 * (((i j : ℕ) : ℝ) - 8 * d) ^ 2 ≤ (ρ / d) ^ 2 * (8 * d) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = (8 * ρ) ^ 2 := by field_simp
  have hsq := euclideanSq_le_of_apply_le _ hco
  have h2 : (d : ℝ) * (8 * ρ) ^ 2 ≤ (8 * d * ρ) ^ 2 := by
    have : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (8 * ρ)]
  rw [euclideanNorm]
  calc Real.sqrt (euclideanSq (latticeCentre x ρ i - x)) ≤ Real.sqrt ((8 * d * ρ) ^ 2) :=
        Real.sqrt_le_sqrt (hsq.trans h2)
    _ = 8 * d * ρ := Real.sqrt_sq (by positivity)

/-- **`B_{8ρ}(x)` is covered by the `(16d + 1)^d` balls `B_ρ(x_i)`.** -/
theorem ball_subset_iUnion_latticeCentre (hd : 0 < d) (x : Vec d) {ρ : ℝ} (hρ : 0 < ρ) :
    ball x (8 * ρ) ⊆ ⋃ i : Fin d → Fin (16 * d + 1), ball (latticeCentre x ρ i) ρ := by
  intro w hw
  have hw' : euclideanNorm (w - x) < 8 * ρ := hw
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  set h := ρ / d with hh
  have hh0 : 0 < h := div_pos hρ hd'
  -- the rounded coordinates `n_j = ⌊q_j + 1/2⌋`, `q_j = (w_j - x_j)/h`
  have hq : ∀ j, |(w j - x j) / h| < 8 * d := fun j => by
    have h1 := sq_apply_le_euclideanSq_t815 (w - x) j
    have h2 : euclideanSq (w - x) < (8 * ρ) ^ 2 := by
      rw [euclideanSq_eq_euclideanNorm_sq]
      exact pow_lt_pow_left₀ hw' (euclideanNorm_nonneg _) two_ne_zero
    have h3 : |w j - x j| < 8 * ρ := abs_lt_of_sq_lt_sq (h1.trans_lt h2) (by positivity)
    rw [abs_div, abs_of_pos hh0, div_lt_iff₀ hh0, hh]
    calc |w j - x j| < 8 * ρ := h3
      _ = 8 * ↑d * (ρ / ↑d) := by field_simp
  set n : Fin d → ℤ := fun j => ⌊(w j - x j) / h + 1 / 2⌋ with hn
  have hn1 : ∀ j, (n j : ℝ) ≤ (w j - x j) / h + 1 / 2 := fun j => Int.floor_le _
  have hn2 : ∀ j, (w j - x j) / h + 1 / 2 < n j + 1 := fun j => Int.lt_floor_add_one _
  have hlo : ∀ j, -(8 * (d : ℤ)) ≤ n j := fun j => by
    by_contra hc
    push Not at hc
    have : (n j : ℝ) ≤ -(8 * (d : ℝ)) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hc
    have := (abs_lt.1 (hq j)).1
    linarith [hn2 j]
  have hhi : ∀ j, n j ≤ 8 * (d : ℤ) := fun j => by
    by_contra hc
    push Not at hc
    have : 8 * (d : ℝ) + 1 ≤ (n j : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hc
    have := (abs_lt.1 (hq j)).2
    linarith [hn1 j]
  let i : Fin d → Fin (16 * d + 1) := fun j => ⟨(n j + 8 * d).toNat, by
    have := hhi j
    omega⟩
  have hi : ∀ j, ((i j : ℕ) : ℝ) = n j + 8 * d := fun j => by
    have h0 : 0 ≤ n j + 8 * (d : ℤ) := by linarith [hlo j]
    have : (((n j + 8 * d).toNat : ℕ) : ℤ) = n j + 8 * d := Int.toNat_of_nonneg h0
    have h' : ((((n j + 8 * d).toNat : ℕ) : ℤ) : ℝ) = ((n j + 8 * d : ℤ) : ℝ) := by
      rw [this]
    push_cast at h'
    exact h'
  refine mem_iUnion.2 ⟨i, ?_⟩
  show euclideanNorm (w - latticeCentre x ρ i) < ρ
  have hco : ∀ j, (w - latticeCentre x ρ i) j ^ 2 ≤ (h / 2) ^ 2 := by
    intro j
    have e : (w - latticeCentre x ρ i) j = h * ((w j - x j) / h - n j) := by
      simp only [Pi.sub_apply, latticeCentre, hi j, hh]
      field_simp
      ring
    rw [e, mul_pow, div_pow h 2]
    have h1 : ((w j - x j) / h - n j) ^ 2 ≤ (1 / 2) ^ 2 := by
      exact sq_le_sq' (by linarith [hn1 j]) (by linarith [hn2 j])
    calc h ^ 2 * ((w j - x j) / h - n j) ^ 2 ≤ h ^ 2 * (1 / 2) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = h ^ 2 / 2 ^ 2 := by ring
  have hsq := euclideanSq_le_of_apply_le _ hco
  have hlt : (d : ℝ) * (h / 2) ^ 2 < ρ ^ 2 := by
    rw [hh, div_div, div_pow, mul_div_assoc']
    rw [div_lt_iff₀ (by positivity)]
    have h3 : 0 < ρ ^ 2 * ↑d := by positivity
    nlinarith [h3, hd1]
  rw [euclideanNorm, Real.sqrt_lt' hρ]
  exact hsq.trans_lt hlt

/-- The normalized `L²` norm on `U` from the bounds on `C(d)` covering balls. -/
theorem vectorRms_le_of_cover {ι : Type*} [Fintype ι] {U : Set (Vec d)}
    (hU0 : 0 < volume.real U) {c : ι → Vec d} {ρ m : ℝ} (hcov : U ⊆ ⋃ i, ball (c i) ρ)
    (hvol : ∀ i, volume.real (ball (c i) ρ) ≤ volume.real U)
    (hpos : ∀ i, 0 < volume.real (ball (c i) ρ)) {G : Vec d → Vec d}
    (hG : ∀ i j, MemLp (fun x => G x j) 2 (volume.restrict (ball (c i) ρ))) (hm : 0 ≤ m)
    (hb : ∀ i, vectorRms volume (ball (c i) ρ) G ≤ m) :
    vectorRms volume U G ≤ Real.sqrt (Fintype.card ι) * m := by
  have hintg : ∀ i, Integrable (fun x => euclideanSq (G x)) (volume.restrict (ball (c i) ρ)) := by
    intro i
    unfold euclideanSq dot
    exact integrable_finsetSum _ fun j _ => (hG i j).integrable_mul (hG i j)
  have hint : ∀ i, ∫ x in ball (c i) ρ, euclideanSq (G x) ≤ m ^ 2 * volume.real U := by
    intro i
    have h := hb i
    unfold vectorRms at h
    rw [Real.sqrt_le_left hm, setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ (hpos i)] at h
    nlinarith [hvol i, sq_nonneg m]
  have hmeas : AEStronglyMeasurable (fun x => euclideanSq (G x)) (volume.restrict U) :=
    (aestronglyMeasurable_iUnion_iff.2 fun i => (hintg i).aestronglyMeasurable).mono_measure
      (Measure.restrict_mono hcov le_rfl)
  have hlin : ∫⁻ x in U, ENNReal.ofReal (euclideanSq (G x)) ≤
      ENNReal.ofReal (Fintype.card ι * (m ^ 2 * volume.real U)) :=
    calc ∫⁻ x in U, ENNReal.ofReal (euclideanSq (G x))
        ≤ ∫⁻ x in ⋃ i, ball (c i) ρ, ENNReal.ofReal (euclideanSq (G x)) :=
          lintegral_mono_set hcov
      _ ≤ ∑' i, ∫⁻ x in ball (c i) ρ, ENNReal.ofReal (euclideanSq (G x)) :=
          lintegral_iUnion_le _ _
      _ = ∑ i, ∫⁻ x in ball (c i) ρ, ENNReal.ofReal (euclideanSq (G x)) := tsum_fintype _
      _ ≤ ∑ _i : ι, ENNReal.ofReal (m ^ 2 * volume.real U) := Finset.sum_le_sum fun i _ => by
          rw [← ofReal_integral_eq_lintegral_ofReal (hintg i)
            (ae_of_all _ fun x => euclideanSq_nonneg' _)]
          exact ENNReal.ofReal_le_ofReal (hint i)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hI : ∫ x in U, euclideanSq (G x) ≤ Fintype.card ι * (m ^ 2 * volume.real U) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => euclideanSq_nonneg' _) hmeas]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin
  unfold vectorRms
  rw [setAverage_eq, smul_eq_mul]
  calc Real.sqrt ((volume.real U)⁻¹ * ∫ x in U, euclideanSq (G x))
      ≤ Real.sqrt (Fintype.card ι * m ^ 2) := Real.sqrt_le_sqrt (by
        rw [inv_mul_le_iff₀ hU0]
        nlinarith)
    _ = Real.sqrt (Fintype.card ι) * m := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hm]

theorem volBall_t815 (z : Vec d) {s : ℝ} (hs : 0 < s) :
    volume.real (ball z s) = s ^ d * (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal := by
  rw [measureReal_def, ball_eq_euclideanBall z hs]
  exact PDE.volume_euclideanBall_toReal_eq_unit_mul_of_pos z hs

theorem volBallPos_t815 (z : Vec d) {s : ℝ} (hs : 0 < s) : 0 < volume.real (ball z s) := by
  rw [volBall_t815 z hs]
  exact mul_pos (pow_pos hs d) (PDE.volume_euclideanBall_toReal_pos 0 one_pos)

theorem volBallLe_t815 (z z' : Vec d) {s s' : ℝ} (hs : 0 < s) (hss : s ≤ s') :
    volume.real (ball z s) ≤ volume.real (ball z' s') := by
  rw [volBall_t815 z hs, volBall_t815 z' (hs.trans_le hss)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hss d)
    (PDE.volume_euclideanBall_toReal_pos 0 one_pos).le

/-! ## Case `r ∈ [√t/8, √t]`: the deterministic bound (erratum 8.5-c (ii)) -/

section Green

variable {Λ : ℝ} {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
  {DxP DyP : ℝ → Vec d → Vec d → Vec d} {DDP : ℝ → Vec d → Vec d → Mat d}

/-- On one ball `B_ρ(x₀)`, `ρ = √t/8`, `|x₀ - x| ≤ d√t`: Lemma 8.2 at the centre `(t + δ, x₀)`,
Lemma 8.1 at radius `2ρ` and (8.47) on `Q_{4ρ}(t + δ, x₀) ⊆ (3t/4, t + δ) × B_{(d+1)√t}(x)`, for
almost every time of `(t, t + δ)`. -/
theorem green_ball_ae_large {C₁ C₂ K α α₁ ε : ℝ} (h81 : CentredLemma81 d Λ C₁)
    (h82 : CentredLemma82 d Λ C₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hK : 0 ≤ K) (hα : 0 ≤ α)
    (hε : 0 < ε) (hεα : α * (1 + ε) ^ 2 ≤ α₁) (hP : IsParabolicGreenFunction a P DxP DyP)
    (hNA : NashAronsonUpperBound P α₁ K) {x y x₀ : Vec d} {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ)
    (hδt : δ ≤ ε * t) (hδρ : δ ≤ (Real.sqrt t / 8) ^ 2)
    (hx₀ : euclideanNorm (x₀ - x) ≤ d * Real.sqrt t) :
    ∀ᵐ τ ∂(volume.restrict (Ioo t (t + δ))),
      vectorRms volume (ball x₀ (Real.sqrt t / 8)) (fun x' => DxP τ x' y) ≤
        C₂ * (C₁ * (2 * (Real.sqrt t / 8))⁻¹ * (K * envelopeConst d α ε *
          (t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t))))) := by
  set M := K * envelopeConst d α ε *
    (t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t))) with hMdef
  have hM : 0 ≤ M := by rw [hMdef]; unfold envelopeConst; positivity
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  set ρ := Real.sqrt t / 8 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρ2 : ρ ^ 2 = t / 64 := by rw [hρdef, div_pow, hsq]; norm_num
  set t₀ := t + δ with ht₀
  -- Lemma 8.1 at radius `2ρ`
  have h16 : (2 * (2 * ρ)) ^ 2 = 16 * ρ ^ 2 := by ring
  have h4 : (2 * ρ) ^ 2 = 4 * ρ ^ 2 := by ring
  have hρ2p : 0 < ρ ^ 2 := pow_pos hρ 2
  obtain ⟨u₁, hu₁1, hu₁2⟩ := exists_green_cylinder hP y x₀ (2 * (2 * ρ))
    (T₀ := t₀ - (2 * (2 * ρ)) ^ 2) (T₁ := t₀) (by linarith) (by linarith) Ioc_subset_Icc_self
  have h1 := vectorRms_grad_le_of_centredLemma81 h81 hC₁ a x₀ t₀ (2 * ρ) (by positivity) u₁ hu₁2
  have hsup : scalarRms volume (backwardCylinder x₀ t₀ (2 * (2 * ρ))) u₁.toFun ≤ M := by
    refine scalarRms_le_of_abs_le hM fun z hz => ?_
    rw [(hu₁1 z ⟨hz.1, Ioo_subset_Ioc_self hz.2⟩).1]
    have hz1 : euclideanNorm (z.1 - x₀) < 2 * (2 * ρ) := hz.1
    have hz2 := hz.2
    refine green_abs_le_envelope hNA hK hα hε hεα ht ?_ ?_ ?_
    · linarith [hz2.1]
    · linarith [hz2.2]
    · have htri := euclideanNorm_add_le (z.1 - x₀) (x₀ - x)
      rw [show z.1 - x₀ + (x₀ - x) = z.1 - x by abel] at htri
      rw [hρdef] at hz1
      have e : ((d : ℝ) + 1) * Real.sqrt t = d * Real.sqrt t + Real.sqrt t := by ring
      linarith
  -- Lemma 8.2 at radius `ρ`
  obtain ⟨u₂, hu₂1, hu₂2⟩ := exists_green_cylinder hP y x₀ (2 * ρ)
    (T₀ := t₀ - (2 * ρ) ^ 2) (T₁ := t₀) (by linarith) (by linarith) Ioc_subset_Icc_self
  have h2 := h82 a x₀ t₀ ρ hρ u₂ hu₂2
  have hgrad : vectorRms volume (backwardCylinder x₀ t₀ (2 * ρ)) u₂.grad =
      vectorRms volume (backwardCylinder x₀ t₀ (2 * ρ)) u₁.grad := by
    refine vectorRms_congr_on (measurableSet_backwardCylinder _ _ _) fun z hz => ?_
    have hz1 : z.1 ∈ ball x₀ (2 * (2 * ρ)) := ball_subset_ball_t815 (by linarith) hz.1
    have hz2 : z.2 ∈ Ioc (t₀ - (2 * (2 * ρ)) ^ 2) t₀ := ⟨by linarith [hz.2.1], hz.2.2.le⟩
    rw [(hu₂1 z ⟨hz.1, Ioo_subset_Ioc_self hz.2⟩).2, (hu₁1 z ⟨hz1, hz2⟩).2]
  have hsub : Ioo t (t + δ) ⊆ Ioc (t₀ - ρ ^ 2) t₀ := fun τ hτ => ⟨by linarith [hτ.1], hτ.2.le⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h2,
    ae_restrict_mem measurableSet_Ioo] with τ hτ hτm
  have hball : ∀ x' ∈ ball x₀ ρ, DxP τ x' y = u₂.grad (x', τ) := fun x' hx' =>
    ((hu₂1 (x', τ) ⟨ball_subset_ball_t815 (by linarith) hx',
      ⟨by linarith [hτm.1], by linarith [hτm.2]⟩⟩).2).symm
  rw [vectorRms_congr_on (measurableSet_ball' x₀ ρ) hball]
  refine hτ.trans (mul_le_mul_of_nonneg_left ?_ hC₂)
  rw [hgrad]
  refine h1.trans (mul_le_mul_of_nonneg_left hsup ?_)
  have := inv_nonneg.2 (show (0 : ℝ) ≤ 2 * ρ by positivity)
  positivity

/-- Departure from the printed proof (erratum 8.5-c): **(8.51) for `r ∈ [√t/8, √t]`, deterministic** (erratum
8.5-c (ii)): cover `B_r(x) ⊆ B_{√t}(x)` by the `(16d + 1)^d` balls
`B_{√t/8}(x_i)` and use `green_ball_ae_large` on each; the exact time `t` by
`green_slice_le_of_ae_of_grad`. No scale enters; only the first clause of
`IsParabolicGreenRegular` is used (the weak `x`-gradient at every time). -/
theorem green_slice_large_of_grad {C₁ C₂ K α α₁ ε : ℝ} (hd : 0 < d)
    (h81 : CentredLemma81 d Λ C₁)
    (h82 : CentredLemma82 d Λ C₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hK : 0 ≤ K) (hα : 0 ≤ α)
    (hε : 0 < ε) (hεα : α * (1 + ε) ^ 2 ≤ α₁) (hP : IsParabolicGreenFunction a P DxP DyP)
    (hRx : ∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y))
    (hNA : NashAronsonUpperBound P α₁ K)
    {x y : Vec d} {t r : ℝ} (ht : 0 < t) (hr1 : Real.sqrt t / 8 ≤ r) (hr2 : r ≤ Real.sqrt t) :
    (∀ i, MemLp (fun x' => DxP t x' y i) 2 (volume.restrict (ball x r))) ∧
      vectorRms volume (ball x r) (fun x' => DxP t x' y) ≤
        Real.sqrt ((16 * d + 1) ^ d) * (4 * C₁ * C₂ * (K * envelopeConst d α ε *
          (t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t)))) /
          Real.sqrt t) := by
  set M := K * envelopeConst d α ε *
    (t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t))) with hMdef
  have hM : 0 ≤ M := by rw [hMdef]; unfold envelopeConst; positivity
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  set ρ := Real.sqrt t / 8 with hρdef
  have hρ : 0 < ρ := by positivity
  have hr : 0 < r := hρ.trans_le hr1
  set δ := min (ε * t) (ρ ^ 2) with hδdef
  have hδ : 0 < δ := lt_min (mul_pos hε ht) (pow_pos hρ 2)
  set m₁ := C₂ * (C₁ * (2 * ρ)⁻¹ * M) with hm₁
  have hm₁0 : 0 ≤ m₁ := by
    rw [hm₁]
    have := inv_nonneg.2 (show (0 : ℝ) ≤ 2 * ρ by positivity)
    positivity
  have hb : ∀ i : Fin d → Fin (16 * d + 1), ∀ᵐ τ ∂(volume.restrict (Ioo t (t + δ))),
      vectorRms volume (ball (latticeCentre x ρ i) ρ) (fun x' => DxP τ x' y) ≤ m₁ := by
    intro i
    refine green_ball_ae_large h81 h82 hC₁ hC₂ hK hα hε hεα hP hNA ht hδ (min_le_left _ _)
      (min_le_right _ _) ?_
    have := euclideanNorm_latticeCentre_sub_le hd x hρ i
    rw [hρdef] at this
    linarith
  have hsubB : ∀ i : Fin d → Fin (16 * d + 1),
      ball (latticeCentre x ρ i) ρ ⊆ ball x (8 * d * ρ + ρ) := fun i =>
    ball_subset_ball_of_add_le (by linarith [euclideanNorm_latticeCentre_sub_le hd x hρ i])
  have hmem := green_slice_memLp_ae hP y x (8 * d * ρ + ρ) ht hδ
  have hae : ∀ᵐ τ ∂(volume.restrict (Ioo t (t + δ))),
      vectorRms volume (ball x r) (fun x' => DxP τ x' y) ≤
        Real.sqrt (Fintype.card (Fin d → Fin (16 * d + 1))) * m₁ := by
    filter_upwards [ae_all_iff.2 hb, hmem] with τ hτb hτm
    refine vectorRms_le_of_cover (volBallPos_t815 x hr)
      ((ball_subset_ball_t815 (by rw [hρdef]; linarith)).trans
        (ball_subset_iUnion_latticeCentre hd x hρ))
      (fun i => volBallLe_t815 _ _ hρ hr1) (fun i => volBallPos_t815 _ hρ)
      (fun i j => (hτm j).mono_measure (Measure.restrict_mono (hsubB i) le_rfl)) hm₁0 hτb
  have key := green_slice_le_of_ae_of_grad hP hRx y x (isOpen_ball x r) subset_rfl
    (volume_ball_pos x hr).ne' ht hδ (by positivity) hae
  refine ⟨key.1, key.2.trans (le_of_eq ?_)⟩
  rw [hm₁, hρdef, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  field_simp
  ring

/-- **(8.51) for `r ∈ [√t/8, √t]`** under `IsParabolicGreenRegular` (`green_slice_large_of_grad`
with its first clause). -/
theorem green_slice_large {C₁ C₂ K α α₁ ε : ℝ} (hd : 0 < d) (h81 : CentredLemma81 d Λ C₁)
    (h82 : CentredLemma82 d Λ C₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hK : 0 ≤ K) (hα : 0 ≤ α)
    (hε : 0 < ε) (hεα : α * (1 + ε) ^ 2 ≤ α₁) (hP : IsParabolicGreenFunction a P DxP DyP)
    (hR : IsParabolicGreenRegular a P DxP DyP DDP) (hNA : NashAronsonUpperBound P α₁ K)
    {x y : Vec d} {t r : ℝ} (ht : 0 < t) (hr1 : Real.sqrt t / 8 ≤ r) (hr2 : r ≤ Real.sqrt t) :
    (∀ i, MemLp (fun x' => DxP t x' y i) 2 (volume.restrict (ball x r))) ∧
      vectorRms volume (ball x r) (fun x' => DxP t x' y) ≤
        Real.sqrt ((16 * d + 1) ^ d) * (4 * C₁ * C₂ * (K * envelopeConst d α ε *
          (t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t)))) /
          Real.sqrt t) :=
  green_slice_large_of_grad hd h81 h82 hC₁ hC₂ hK hα hε hεα hP hR.1 hNA ht hr1 hr2

end Green

end QSH
