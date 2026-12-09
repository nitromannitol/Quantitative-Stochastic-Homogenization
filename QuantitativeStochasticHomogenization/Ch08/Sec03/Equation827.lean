import QuantitativeStochasticHomogenization.Ch08.Sec03.Statements
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricTimeCutoffLimit
import QuantitativeStochasticHomogenization.Ch01.Sec04.FluxAverage
import EllipticRegularity.Meyers.RHBoundaryData

/-!
# (8.27): the equation tested with `ϕ(x)θ(t)`

Armstrong–Kuusi–Mourrat, Section 8.3, proof of Remark 8.8, AKM 19540-19560. For
`t₁, t₂ ∈ (-R², 0)` the print computes
`R⁻¹ |∫_{B_R} ϕ (u(t₂) - u(t₁))| = R⁻¹ |∫_{t₁}^{t₂} ∫_{B_R} ϕ ∂ₜu| = R⁻¹ |∫_{t₁}^{t₂} ∫_{B_R} ∇ϕ·a∇u|`
`≤ C R⁻¹ ∫_{Q_R} |∇ϕ| |∇u| ≤ C ‖∇u‖_{L̲²(Q_R)}`.

For a weak solution `u ∈ H¹_par(Q_R)` the first two equalities are the equation tested with
`ϕ(x)θ(t)`, `θ → 1_{[t₁, t₂]}` (filled gap: the print writes `∫ ϕ ∂ₜu`), and the time slices are
recovered by the weak continuity of `t ↦ ∫ ϕ u(t)` (`u.weakCont`):

* Step 1, the window `θ = c(t₂) - c(t₁)` (`equation827Window`) made of the smooth backward
  cutoffs `c(τ) = backwardKernelTimeCutoff τ ε` of Section 8.3, with `θ' = w(t₁) - w(t₂)` for the
  weights `w(τ) = backwardKernelTimeWeight τ ε` of unit mass on `[τ - ε, τ - ε/2]`, and the test
  function `ϕ(x)θ(t)` (`equation827Test`, `equation827TestFunction`);
* Step 2, the tested equation `∫_{Q_R} u ϕ θ' = ∫_{Q_R} θ ∇ϕ·a∇u`
  (`equation827_tested_identity`) and its time slices
  `∫ (w(t₁) - w(t₂)) (∫_{B_R} uϕ) dt` (`equation827_tested_slices`);
* Step 3, `|∇ϕ·a∇u| ≤ Λ |∇ϕ| |∇u|` (`abs_integral_equation827_flux_le`);
* Step 4, Cauchy–Schwarz on `Q_R`: `∫_{Q_R} |∇u| ≤ |Q_R| ‖∇u‖_{L̲²(Q_R)}`
  (`integral_euclideanNorm_le_vectorRms`), with `|Q_R| = |B_1| R^d R²`;
* Step 5, `θ → 1_{[t₁, t₂]}`: the weighted time averages converge to the slices by weak continuity
  (`abs_slice_sub_slice_le`), and `equation_8_27 : equation_8_27_statement` with `C = Λ |B_1|`.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Step 1: the time window `θ` and the test function `ϕ(x)θ(t)` -/

/-- The smooth time window `θ = c(t₂) - c(t₁)` of the backward cutoffs: `0` before
`min t₁ t₂ - ε` and after `max t₁ t₂ - ε/2`, and, for `t₁ < t₂`, `1` on `[t₁ - ε/2, t₂ - ε]`. -/
def equation827Window (t₁ t₂ ε s : ℝ) : ℝ :=
  backwardKernelTimeCutoff t₂ ε s - backwardKernelTimeCutoff t₁ ε s

theorem contDiff_equation827Window (t₁ t₂ ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (equation827Window t₁ t₂ ε) :=
  (contDiff_backwardKernelTimeCutoff t₂ ε).sub (contDiff_backwardKernelTimeCutoff t₁ ε)

/-- `θ' = w(t₁) - w(t₂)`. -/
theorem deriv_equation827Window (t₁ t₂ ε s : ℝ) :
    deriv (equation827Window t₁ t₂ ε) s =
      backwardKernelTimeWeight t₁ ε s - backwardKernelTimeWeight t₂ ε s := by
  have h1 := (contDiff_backwardKernelTimeCutoff t₁ ε).differentiable (by simp) s
  have h2 := (contDiff_backwardKernelTimeCutoff t₂ ε).differentiable (by simp) s
  change deriv (backwardKernelTimeCutoff t₂ ε - backwardKernelTimeCutoff t₁ ε) s = _
  rw [deriv_sub h2 h1]
  unfold backwardKernelTimeWeight
  ring

/-- `|θ| ≤ 1`. -/
theorem abs_equation827Window_le (t₁ t₂ ε s : ℝ) : |equation827Window t₁ t₂ ε s| ≤ 1 := by
  have h1 := backwardKernelTimeCutoff_mem_Icc t₁ ε s
  have h2 := backwardKernelTimeCutoff_mem_Icc t₂ ε s
  unfold equation827Window
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- `θ = 0` outside `[min t₁ t₂ - ε, max t₁ t₂ - ε/2]`. -/
theorem equation827Window_eq_zero (t₁ t₂ ε s : ℝ) (hε : 0 < ε)
    (hs : s ∉ Icc (min t₁ t₂ - ε) (max t₁ t₂ - ε / 2)) : equation827Window t₁ t₂ ε s = 0 := by
  unfold equation827Window
  rcases not_and_or.mp hs with hs | hs
  · have hs : s ≤ min t₁ t₂ - ε := (lt_of_not_ge hs).le
    rw [backwardKernelTimeCutoff_eq_one t₂ ε s hε (by linarith [min_le_right t₁ t₂]),
      backwardKernelTimeCutoff_eq_one t₁ ε s hε (by linarith [min_le_left t₁ t₂]), sub_self]
  · have hs : max t₁ t₂ - ε / 2 ≤ s := (lt_of_not_ge hs).le
    rw [backwardKernelTimeCutoff_eq_zero t₂ ε s hε (by linarith [le_max_right t₁ t₂]),
      backwardKernelTimeCutoff_eq_zero t₁ ε s hε (by linarith [le_max_left t₁ t₂]), sub_self]

/-- The test function `ϕ(x)θ(t)`. -/
def equation827Test (ϕ : Vec d → ℝ) (t₁ t₂ ε : ℝ) (z : Vec d × ℝ) : ℝ :=
  ϕ z.1 * equation827Window t₁ t₂ ε z.2

/-- The derivative of `ϕ(x)θ(t)` in the direction `v = (v₁, v₂)`:
`ϕ(x) θ'(t) v₂ + θ(t) Dϕ(x) v₁`. -/
theorem fderiv_equation827Test {ϕ : Vec d → ℝ} (hϕ : ContDiff ℝ 1 ϕ) (t₁ t₂ ε : ℝ)
    (z v : Vec d × ℝ) :
    fderiv ℝ (equation827Test ϕ t₁ t₂ ε) z v =
      ϕ z.1 * (deriv (equation827Window t₁ t₂ ε) z.2 * v.2) +
        equation827Window t₁ t₂ ε z.2 * fderiv ℝ ϕ z.1 v.1 := by
  have hθ : Differentiable ℝ (equation827Window t₁ t₂ ε) :=
    (contDiff_equation827Window t₁ t₂ ε).differentiable (by simp)
  have h1 : HasFDerivAt (fun w : Vec d × ℝ => ϕ w.1)
      ((fderiv ℝ ϕ z.1).comp (ContinuousLinearMap.fst ℝ (Vec d) ℝ)) z :=
    ((hϕ.differentiable (by simp)) z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have h2 : HasFDerivAt (fun w : Vec d × ℝ => equation827Window t₁ t₂ ε w.2)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (deriv (equation827Window t₁ t₂ ε) z.2)).comp (ContinuousLinearMap.snd ℝ (Vec d) ℝ)) z :=
    (hθ z.2).hasDerivAt.hasFDerivAt.comp z hasFDerivAt_snd
  have e : equation827Test ϕ t₁ t₂ ε = fun w => ϕ w.1 * equation827Window t₁ t₂ ε w.2 := rfl
  rw [e]
  change fderiv ℝ ((fun w : Vec d × ℝ => ϕ w.1) * fun w => equation827Window t₁ t₂ ε w.2) z v = _
  rw [(h1.mul h2).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
  ring

/-- `∂ₜ(ϕθ) = ϕ θ'`. -/
theorem parTimeDeriv_equation827Test {ϕ : Vec d → ℝ} (hϕ : ContDiff ℝ 1 ϕ) (t₁ t₂ ε : ℝ)
    (z : Vec d × ℝ) :
    PDE.parTimeDeriv (equation827Test ϕ t₁ t₂ ε) z =
      ϕ z.1 * deriv (equation827Window t₁ t₂ ε) z.2 := by
  unfold PDE.parTimeDeriv
  rw [fderiv_equation827Test hϕ]
  simp

/-- `∇ₓ(ϕθ) = θ ∇ϕ`. -/
theorem parSpaceGrad_equation827Test {ϕ : Vec d → ℝ} (hϕ : ContDiff ℝ 1 ϕ) (t₁ t₂ ε : ℝ)
    (z : Vec d × ℝ) :
    PDE.parSpaceGrad (equation827Test ϕ t₁ t₂ ε) z =
      fun i => equation827Window t₁ t₂ ε z.2 * gradient ϕ z.1 i := by
  funext i
  unfold PDE.parSpaceGrad
  rw [fderiv_equation827Test hϕ]
  simp only [mul_zero, zero_add]
  rfl

/-- `ϕθ = 0` outside `tsupport ϕ × [min t₁ t₂ - ε, max t₁ t₂ - ε/2]`. -/
theorem equation827Test_eq_zero {ϕ : Vec d → ℝ} (t₁ t₂ ε : ℝ) (hε : 0 < ε) (z : Vec d × ℝ)
    (hz : z ∉ tsupport ϕ ×ˢ Icc (min t₁ t₂ - ε) (max t₁ t₂ - ε / 2)) :
    equation827Test ϕ t₁ t₂ ε z = 0 := by
  unfold equation827Test
  rcases not_and_or.mp hz with h | h
  · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
  · rw [equation827Window_eq_zero t₁ t₂ ε z.2 hε h, mul_zero]

/-- For `ϕ ∈ C¹_c(B_R)`, `t₁, t₂ ∈ (-R², 0)` and `0 < ε < min(t₁, t₂) + R²`, `ϕ(x)θ(t)` is a test
function of the weak formulation on `B_R × (-R², 0)`. -/
def equation827TestFunction {R : ℝ} {ϕ : Vec d → ℝ} (hϕ : ContDiff ℝ 1 ϕ)
    (hϕc : HasCompactSupport ϕ) (hϕR : tsupport ϕ ⊆ ball (0 : Vec d) R) {t₁ t₂ ε : ℝ}
    (ht₁ : t₁ ∈ Ioo (-(R ^ 2)) (0 : ℝ)) (ht₂ : t₂ ∈ Ioo (-(R ^ 2)) (0 : ℝ)) (hε : 0 < ε)
    (hε₁ : ε < t₁ + R ^ 2) (hε₂ : ε < t₂ + R ^ 2) :
    PDE.ParTestFunction (ball (0 : Vec d) R) (interior (Ioc (-(R ^ 2)) 0)) where
  toFun := equation827Test ϕ t₁ t₂ ε
  contDiff := (hϕ.comp contDiff_fst).mul
    (((contDiff_equation827Window t₁ t₂ ε).of_le (by simp)).comp contDiff_snd)
  hasCompactSupport := HasCompactSupport.intro (hϕc.isCompact.prod isCompact_Icc)
    fun z hz => equation827Test_eq_zero t₁ t₂ ε hε z hz
  tsupport_subset := by
    rw [interior_Ioc]
    have hK : tsupport (equation827Test ϕ t₁ t₂ ε) ⊆
        tsupport ϕ ×ˢ Icc (min t₁ t₂ - ε) (max t₁ t₂ - ε / 2) :=
      closure_minimal (fun z hz => by
        by_contra h
        exact hz (equation827Test_eq_zero t₁ t₂ ε hε z h))
        ((hϕc.isCompact.prod isCompact_Icc).isClosed)
    refine hK.trans (prod_mono hϕR fun s hs => ⟨?_, ?_⟩)
    · rcases min_choice t₁ t₂ with h | h <;> rw [h] at hs <;> linarith [hs.1]
    · rcases max_choice t₁ t₂ with h | h <;> rw [h] at hs <;> linarith [hs.2, ht₁.2, ht₂.2]

/-! ## Step 2: the tested equation and its time slices -/

private theorem isFiniteMeasure_ball_prod_Ioc (R : ℝ) :
    IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) (0 : ℝ))) :=
  isFiniteMeasure_restrict.mpr (volume_ball_prod_Ioc_lt_top R _ _).ne

private theorem integrableOn_parH1_toFun {R : ℝ}
    (u : PDE.ParH1Function (ball (0 : Vec d) R) (Ioc (-(R ^ 2)) 0)) :
    IntegrableOn u.toFun (ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) 0) := by
  have := isFiniteMeasure_ball_prod_Ioc (d := d) R
  exact u.memL2.integrable (by norm_num)

/-- **Step 2** (AKM 19545-19550, `∫ ϕ ∂ₜu = ∫ ∇ϕ·a∇u`): the equation tested with `ϕ(x)θ(t)`,
`∫_{Q_R} u ϕ θ' = ∫_{Q_R} θ ∇ϕ·a∇u`, both sides integrable. -/
theorem equation827_tested_identity {Λ R : ℝ} (a : CoefficientField d Λ) {ϕ : Vec d → ℝ}
    (hϕ : ContDiff ℝ 1 ϕ) (hϕc : HasCompactSupport ϕ) (hϕR : tsupport ϕ ⊆ ball (0 : Vec d) R)
    (u : PDE.ParH1Function (ball (0 : Vec d) R) (Ioc (-(R ^ 2)) 0))
    (hu : IsParabolicSolution a (ball 0 R) (Ioc (-(R ^ 2)) 0) u (fun _ => 0))
    {t₁ t₂ ε : ℝ} (ht₁ : t₁ ∈ Ioo (-(R ^ 2)) (0 : ℝ)) (ht₂ : t₂ ∈ Ioo (-(R ^ 2)) (0 : ℝ))
    (hε : 0 < ε) (hε₁ : ε < t₁ + R ^ 2) (hε₂ : ε < t₂ + R ^ 2) :
    IntegrableOn (fun z => u.toFun z * (ϕ z.1 * deriv (equation827Window t₁ t₂ ε) z.2))
        (ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) 0) ∧
      IntegrableOn (fun z => equation827Window t₁ t₂ ε z.2 *
          dot ((a z.1).mulVec (u.grad z)) (gradient ϕ z.1))
        (ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) 0) ∧
      ∫ z in ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) 0,
          u.toFun z * (ϕ z.1 * deriv (equation827Window t₁ t₂ ε) z.2) =
        ∫ z in ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) 0,
          equation827Window t₁ t₂ ε z.2 * dot ((a z.1).mulVec (u.grad z)) (gradient ϕ z.1) := by
  have hS : MeasurableSet (ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) (0 : ℝ)) :=
    (measurableSet_ball' 0 R).prod measurableSet_Ioc
  set Φ := equation827TestFunction hϕ hϕc hϕR ht₁ ht₂ hε hε₁ hε₂ with hΦ
  obtain ⟨hint, heq⟩ := hu Φ
  have hT : ∀ z, PDE.parTimeDeriv Φ.toFun z = ϕ z.1 * deriv (equation827Window t₁ t₂ ε) z.2 :=
    parTimeDeriv_equation827Test hϕ t₁ t₂ ε
  have hpt : ∀ z, -(u.toFun z * PDE.parTimeDeriv Φ.toFun z) +
      dot ((a z.1).mulVec (u.grad z) + (fun _ => (0 : Vec d)) z) (PDE.parSpaceGrad Φ.toFun z) =
      -(u.toFun z * (ϕ z.1 * deriv (equation827Window t₁ t₂ ε) z.2)) +
        equation827Window t₁ t₂ ε z.2 * dot ((a z.1).mulVec (u.grad z)) (gradient ϕ z.1) := by
    intro z
    rw [hT z]
    change _ + dot _ (PDE.parSpaceGrad (equation827Test ϕ t₁ t₂ ε) z) = _
    rw [parSpaceGrad_equation827Test hϕ, add_zero]
    congr 1
    unfold dot
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hint2 : IntegrableOn (fun z => -(u.toFun z * (ϕ z.1 *
      deriv (equation827Window t₁ t₂ ε) z.2)) + equation827Window t₁ t₂ ε z.2 *
        dot ((a z.1).mulVec (u.grad z)) (gradient ϕ z.1))
      (ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) 0) :=
    hint.congr_fun (fun z _ => hpt z) hS
  have heq2 : ∫ z in ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) 0,
      (-(u.toFun z * (ϕ z.1 * deriv (equation827Window t₁ t₂ ε) z.2)) +
        equation827Window t₁ t₂ ε z.2 * dot ((a z.1).mulVec (u.grad z)) (gradient ϕ z.1)) = 0 :=
    (setIntegral_congr_fun hS fun z _ => hpt z).symm.trans heq
  have hcont : Continuous (fun z : Vec d × ℝ => ϕ z.1 * deriv (equation827Window t₁ t₂ ε) z.2) := by
    have hd : deriv (equation827Window t₁ t₂ ε) =
        fun s => backwardKernelTimeWeight t₁ ε s - backwardKernelTimeWeight t₂ ε s :=
      funext (deriv_equation827Window t₁ t₂ ε)
    rw [hd]
    exact (hϕ.continuous.comp continuous_fst).mul
      (((continuous_backwardKernelTimeWeight t₁ ε).sub
        (continuous_backwardKernelTimeWeight t₂ ε)).comp continuous_snd)
  have hsupp : HasCompactSupport
      (fun z : Vec d × ℝ => ϕ z.1 * deriv (equation827Window t₁ t₂ ε) z.2) := by
    have h := Φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) ((0 : Vec d), (1 : ℝ))
    convert h using 1
    funext z
    exact (hT z).symm
  obtain ⟨B, hB⟩ := hcont.bounded_above_of_compact_support hsupp
  have hp1 : IntegrableOn (fun z => u.toFun z * (ϕ z.1 * deriv (equation827Window t₁ t₂ ε) z.2))
      (ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) 0) :=
    (integrableOn_parH1_toFun u).mul_bdd hcont.aestronglyMeasurable (Eventually.of_forall hB)
  have hp2 : IntegrableOn (fun z => equation827Window t₁ t₂ ε z.2 *
      dot ((a z.1).mulVec (u.grad z)) (gradient ϕ z.1))
      (ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) 0) :=
    (hint2.add hp1).congr (Eventually.of_forall fun z => by simp only [Pi.add_apply]; ring)
  refine ⟨hp1, hp2, ?_⟩
  rw [integral_add (f := fun z => -(u.toFun z * (ϕ z.1 * deriv (equation827Window t₁ t₂ ε) z.2)))
    hp1.neg hp2, integral_neg] at heq2
  linarith

/-- **Step 2, time slices** (Fubini on `B_R × (-R², 0]`):
`∫_{Q_R} u ϕ θ' = ∫_{(-R², 0]} θ'(t) ∫_{B_R} u(t) ϕ dt`. -/
theorem equation827_tested_slices {R : ℝ} {ϕ : Vec d → ℝ} {t₁ t₂ ε : ℝ}
    (u : PDE.ParH1Function (ball (0 : Vec d) R) (Ioc (-(R ^ 2)) 0))
    (hint : IntegrableOn (fun z => u.toFun z * (ϕ z.1 * deriv (equation827Window t₁ t₂ ε) z.2))
      (ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) 0)) :
    ∫ z in ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) 0,
        u.toFun z * (ϕ z.1 * deriv (equation827Window t₁ t₂ ε) z.2) =
      ∫ t in Ioc (-(R ^ 2)) 0, deriv (equation827Window t₁ t₂ ε) t *
        ∫ x in ball (0 : Vec d) R, u.toFun (x, t) * ϕ x := by
  rw [(PDE.Parabolic.WeakSlice.integral_prod_slices hint).2]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  ring

/-! ## Step 3: `|∇ϕ·a∇u| ≤ Λ |∇ϕ| |∇u|` -/

private theorem memLp_euclideanNorm_grad {R : ℝ}
    (u : PDE.ParH1Function (ball (0 : Vec d) R) (Ioc (-(R ^ 2)) 0)) :
    MemLp (fun z => euclideanNorm (u.grad z)) 2
      (volume.restrict (ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) 0)) :=
  PDE.MeyersRH.memLp_vecEuclideanNorm_of_coord u.gradMemL2

/-- **Step 3** (AKM 19551-19553, `|∇ϕ·a∇u| ≤ C|∇ϕ||∇u|`, from `|aξ| ≤ Λ|ξ|`): for `|θ| ≤ 1` and
`|∇ϕ| ≤ K R^{-(d+1)}`, `|∫_{Q_R} θ ∇ϕ·a∇u| ≤ Λ K R^{-(d+1)} ∫_{Q_R} |∇u|`. -/
theorem abs_integral_equation827_flux_le {Λ R K : ℝ} (hΛ : 0 ≤ Λ) (a : CoefficientField d Λ)
    {ϕ : Vec d → ℝ} (hϕK : ∀ x, euclideanNorm (gradient ϕ x) ≤ K * R ^ (-((d : ℝ) + 1)))
    (u : PDE.ParH1Function (ball (0 : Vec d) R) (Ioc (-(R ^ 2)) 0)) (θ : ℝ → ℝ)
    (hθ : ∀ s, |θ s| ≤ 1) :
    |∫ z in ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) 0,
        θ z.2 * dot ((a z.1).mulVec (u.grad z)) (gradient ϕ z.1)| ≤
      Λ * (K * R ^ (-((d : ℝ) + 1))) *
        ∫ z in ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) 0, euclideanNorm (u.grad z) := by
  have := isFiniteMeasure_ball_prod_Ioc (d := d) R
  have hG : IntegrableOn (fun z => euclideanNorm (u.grad z))
      (ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) 0) := (memLp_euclideanNorm_grad u).integrable (by norm_num)
  rw [← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun z => abs_nonneg _) (hG.const_mul _) (Eventually.of_forall fun z => ?_))
  have h2 : |dot ((a z.1).mulVec (u.grad z)) (gradient ϕ z.1)| ≤
      euclideanNorm ((a z.1).mulVec (u.grad z)) * euclideanNorm (gradient ϕ z.1) :=
    PDE.abs_vecDot_le_vecEuclideanNorm_mul _ _
  have h3 := euclideanNorm_coefficient_mulVec_le a hΛ z.1 (u.grad z)
  have h4 := hϕK z.1
  have n1 : 0 ≤ euclideanNorm ((a z.1).mulVec (u.grad z)) := Real.sqrt_nonneg _
  have n2 : 0 ≤ euclideanNorm (gradient ϕ z.1) := Real.sqrt_nonneg _
  have n3 : 0 ≤ euclideanNorm (u.grad z) := Real.sqrt_nonneg _
  show |θ z.2 * dot ((a z.1).mulVec (u.grad z)) (gradient ϕ z.1)| ≤
    Λ * (K * R ^ (-((d : ℝ) + 1))) * euclideanNorm (u.grad z)
  rw [abs_mul]
  calc |θ z.2| * |dot ((a z.1).mulVec (u.grad z)) (gradient ϕ z.1)|
      ≤ 1 * (euclideanNorm ((a z.1).mulVec (u.grad z)) * euclideanNorm (gradient ϕ z.1)) :=
        mul_le_mul (hθ z.2) h2 (abs_nonneg _) zero_le_one
    _ ≤ (Λ * euclideanNorm (u.grad z)) * (K * R ^ (-((d : ℝ) + 1))) := by
        rw [one_mul]
        exact mul_le_mul h3 h4 n2 (mul_nonneg hΛ n3)
    _ = _ := by ring

/-! ## Step 4: Cauchy–Schwarz on `Q_R` -/

/-- **Step 4** (AKM 19553, `≤ C ‖∇u‖_{L²(Q_R)}`): `∫_{Q_R} |∇u| ≤ |Q_R| ‖∇u‖_{L̲²(Q_R)}`. -/
theorem integral_euclideanNorm_le_vectorRms {R : ℝ} (hR : 0 < R)
    (u : PDE.ParH1Function (ball (0 : Vec d) R) (Ioc (-(R ^ 2)) 0)) :
    ∫ z in ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) 0, euclideanNorm (u.grad z) ≤
      volume.real (parabolicCylinder d R) * vectorRms volume (parabolicCylinder d R) u.grad := by
  have := isFiniteMeasure_ball_prod_Ioc (d := d) R
  have hpos : 0 < volume.real (parabolicCylinder d R) := by
    rw [measureReal_def, parabolicCylinder, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [sq_nonneg R])]
    exact mul_pos (ENNReal.toReal_pos (volume_ball_pos 0 hR).ne' (volume_ball_ne_top' 0 R))
      (by have : 0 < R ^ 2 := by positivity
          linarith)
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := volume.restrict (ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) 0)) Real.HolderConjugate.two_two
    (f := fun _ => (1 : ℝ)) (g := fun z => euclideanNorm (u.grad z))
    (Eventually.of_forall fun _ => zero_le_one) (Eventually.of_forall fun z => Real.sqrt_nonneg _)
    (by rw [h2]; exact memLp_const 1) (by rw [h2]; exact memLp_euclideanNorm_grad u)
  have hsq : ∀ z, euclideanNorm (u.grad z) ^ (2 : ℝ) = euclideanSq (u.grad z) := fun z => by
    rw [Real.rpow_two]
    exact Real.sq_sqrt (euclideanSq_nonneg _)
  simp only [one_mul, Real.one_rpow, hsq, integral_const, smul_eq_mul, mul_one,
    measureReal_restrict_apply_univ] at hH
  set V := volume.real (parabolicCylinder d R) with hVdef
  set I := ∫ z in ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) 0, euclideanSq (u.grad z) with hIdef
  have hV' : volume.real (ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) 0) = V := rfl
  rw [hV', ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hH
  have hrms : vectorRms volume (parabolicCylinder d R) u.grad = Real.sqrt (V⁻¹ * I) := by
    unfold vectorRms
    rw [setAverage_eq, smul_eq_mul]
    rfl
  rw [hrms, Real.sqrt_mul (inv_nonneg.mpr hpos.le), Real.sqrt_inv]
  have hs0 : 0 < Real.sqrt V := Real.sqrt_pos.mpr hpos
  have hs : Real.sqrt V * Real.sqrt V = V := Real.mul_self_sqrt hpos.le
  calc _ ≤ Real.sqrt V * Real.sqrt I := hH
    _ = Real.sqrt V * Real.sqrt I * (Real.sqrt V * (Real.sqrt V)⁻¹) := by
        rw [mul_inv_cancel₀ hs0.ne', mul_one]
    _ = (Real.sqrt V * Real.sqrt V) * ((Real.sqrt V)⁻¹ * Real.sqrt I) := by ring
    _ = V * ((Real.sqrt V)⁻¹ * Real.sqrt I) := by rw [hs]

/-! ## Step 5: `θ → 1_{[t₁, t₂]}` by weak continuity, and (8.27) -/

private theorem weight_average_close {R : ℝ} {G : ℝ → ℝ} (hG : ContinuousOn G (Ioc (-(R ^ 2)) 0))
    {τ ε δ η : ℝ} (hτ : τ ∈ Ioo (-(R ^ 2)) (0 : ℝ)) (hε : 0 < ε) (hεδ : ε < δ)
    (hετ : ε < τ + R ^ 2)
    (hmod : ∀ s ∈ Ioc (-(R ^ 2)) (0 : ℝ), dist s τ < δ → dist (G s) (G τ) < η) :
    IntegrableOn (fun t => backwardKernelTimeWeight τ ε t * G t) (Ioc (-(R ^ 2)) 0) ∧
      |(∫ t in Ioc (-(R ^ 2)) 0, backwardKernelTimeWeight τ ε t * G t) - G τ| ≤ η := by
  have hsub : Icc (τ - ε) (τ - ε / 2) ⊆ Ioc (-(R ^ 2)) 0 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2, hτ.2]⟩
  have hzero : ∀ t ∈ Ioc (-(R ^ 2)) (0 : ℝ) \ Icc (τ - ε) (τ - ε / 2),
      backwardKernelTimeWeight τ ε t * G t = 0 := fun t ht => by
    rw [backwardKernelTimeWeight_eq_zero τ ε t hε ht.2, zero_mul]
  have hcont : ContinuousOn (fun t => backwardKernelTimeWeight τ ε t * G t)
      (Icc (τ - ε) (τ - ε / 2)) :=
    (continuous_backwardKernelTimeWeight τ ε).continuousOn.mul (hG.mono hsub)
  have hIcc : IntegrableOn (fun t => backwardKernelTimeWeight τ ε t * G t)
      (Icc (τ - ε) (τ - ε / 2)) := hcont.integrableOn_Icc
  refine ⟨hIcc.of_forall_sdiff_eq_zero measurableSet_Ioc hzero, ?_⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc hsub hzero,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  refine abs_integral_backwardKernelTimeWeight_sub_le τ ε η G hε (hG.mono hsub) fun s hs => ?_
  have h := hmod s (hsub hs) (by
    rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]
    linarith [hs.1])
  rw [Real.dist_eq] at h
  exact h.le

/-- **Step 5** (`θ → 1_{[t₁, t₂]}`, AKM 19545 `∫ ϕ (u(t₂) - u(t₁))`): if the tested time
averages `∫ θ'(t) ∫_{B_R} u(t) ψ dt` are bounded by `B` for all small `ε`, so is the difference of
the slices at `t₁` and `t₂`, by the weak continuity of `t ↦ ∫_{B_R} u(t) ψ` (`u.weakCont`). -/
theorem abs_slice_sub_slice_le {R B : ℝ}
    (u : PDE.ParH1Function (ball (0 : Vec d) R) (Ioc (-(R ^ 2)) 0)) {ψ : Vec d → ℝ}
    (hψ : PDE.IsL2c (ball (0 : Vec d) R) ψ) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo (-(R ^ 2)) (0 : ℝ))
    (ht₂ : t₂ ∈ Ioo (-(R ^ 2)) (0 : ℝ))
    (hB : ∀ ε, 0 < ε → ε < t₁ + R ^ 2 → ε < t₂ + R ^ 2 →
      |∫ t in Ioc (-(R ^ 2)) 0, deriv (equation827Window t₁ t₂ ε) t *
        ∫ x in ball (0 : Vec d) R, u.toFun (x, t) * ψ x| ≤ B) :
    |(∫ x in ball (0 : Vec d) R, u.toFun (x, t₁) * ψ x) -
        ∫ x in ball (0 : Vec d) R, u.toFun (x, t₂) * ψ x| ≤ B := by
  set G : ℝ → ℝ := fun t => ∫ x in ball (0 : Vec d) R, u.toFun (x, t) * ψ x with hGdef
  have hG : ContinuousOn G (Ioc (-(R ^ 2)) 0) := u.weakCont ψ hψ
  change |G t₁ - G t₂| ≤ B
  refine le_of_forall_pos_lt_add fun η hη => ?_
  obtain ⟨δ₁, hδ₁, h₁⟩ :=
    Metric.continuousWithinAt_iff.mp (hG t₁ ⟨ht₁.1, ht₁.2.le⟩) (η / 4) (by positivity)
  obtain ⟨δ₂, hδ₂, h₂⟩ :=
    Metric.continuousWithinAt_iff.mp (hG t₂ ⟨ht₂.1, ht₂.2.le⟩) (η / 4) (by positivity)
  have hT₁ : 0 < t₁ + R ^ 2 := by linarith [ht₁.1]
  have hT₂ : 0 < t₂ + R ^ 2 := by linarith [ht₂.1]
  set m := min (min δ₁ δ₂) (min (t₁ + R ^ 2) (t₂ + R ^ 2)) with hm
  have hm0 : 0 < m := lt_min (lt_min hδ₁ hδ₂) (lt_min hT₁ hT₂)
  have hm1 : m ≤ min δ₁ δ₂ := min_le_left _ _
  have hm2 : m ≤ min (t₁ + R ^ 2) (t₂ + R ^ 2) := min_le_right _ _
  have hε : 0 < m / 2 := by positivity
  have hεδ₁ : m / 2 < δ₁ := by linarith [min_le_left δ₁ δ₂]
  have hεδ₂ : m / 2 < δ₂ := by linarith [min_le_right δ₁ δ₂]
  have hε₁ : m / 2 < t₁ + R ^ 2 := by linarith [min_le_left (t₁ + R ^ 2) (t₂ + R ^ 2)]
  have hε₂ : m / 2 < t₂ + R ^ 2 := by linarith [min_le_right (t₁ + R ^ 2) (t₂ + R ^ 2)]
  obtain ⟨i₁, c₁⟩ := weight_average_close hG ht₁ hε hεδ₁ hε₁ h₁
  obtain ⟨i₂, c₂⟩ := weight_average_close hG ht₂ hε hεδ₂ hε₂ h₂
  have hb : |∫ t in Ioc (-(R ^ 2)) 0, deriv (equation827Window t₁ t₂ (m / 2)) t * G t| ≤ B :=
    hB (m / 2) hε hε₁ hε₂
  have hsplit : (∫ t in Ioc (-(R ^ 2)) 0, deriv (equation827Window t₁ t₂ (m / 2)) t * G t) =
      (∫ t in Ioc (-(R ^ 2)) 0, backwardKernelTimeWeight t₁ (m / 2) t * G t) -
        ∫ t in Ioc (-(R ^ 2)) 0, backwardKernelTimeWeight t₂ (m / 2) t * G t := by
    rw [← integral_sub i₁ i₂]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [deriv_equation827Window]
    ring
  rw [hsplit] at hb
  obtain ⟨b1, b2⟩ := abs_le.mp hb
  obtain ⟨c1, c2⟩ := abs_le.mp c₁
  obtain ⟨d1, d2⟩ := abs_le.mp c₂
  rw [abs_lt]
  constructor <;> linarith

/-- **(8.27)**, AKM 19540-19560, with `C = Λ |B_1|`: by Steps 2-5,
`|∫ ϕ u(t₁) - ∫ ϕ u(t₂)| ≤ Λ K R^{-(d+1)} |Q_R| ‖∇u‖_{L̲²(Q_R)}` and
`R^{-(d+1)} |Q_R| = R^{-(d+1)} |B_1| R^d R² = |B_1| R`. -/
theorem equation_8_27 : equation_8_27_statement := by
  intro d Λ _ hΛ
  refine ⟨Λ * volume.real (ball (0 : Vec d) 1),
    mul_pos (by linarith) (ENNReal.toReal_pos (volume_ball_pos 0 one_pos).ne' (volume_ball_ne_top' 0 1)), fun a R K hR hK ϕ hϕ hϕc hϕR hϕK u hu t₁ ht₁ t₂ ht₂ => ?_⟩
  have hψ : PDE.IsL2c (ball (0 : Vec d) R) ϕ :=
    ⟨hϕ.continuous.memLp_of_hasCompactSupport hϕc, tsupport ϕ, hϕc, hϕR,
      fun x hx => image_eq_zero_of_notMem_tsupport hx⟩
  have hI := integral_euclideanNorm_le_vectorRms hR u
  set V := volume.real (parabolicCylinder d R) with hVdef
  set W := vectorRms volume (parabolicCylinder d R) u.grad with hWdef
  have hRK : 0 ≤ K * R ^ (-((d : ℝ) + 1)) := mul_nonneg hK (Real.rpow_nonneg hR.le _)
  have hmain := abs_slice_sub_slice_le (B := Λ * (K * R ^ (-((d : ℝ) + 1))) * (V * W)) u hψ ht₁ ht₂
    (fun ε hε hε₁ hε₂ => by
      obtain ⟨hi1, -, heq⟩ := equation827_tested_identity a hϕ hϕc hϕR u hu ht₁ ht₂ hε hε₁ hε₂
      rw [← equation827_tested_slices u hi1, heq]
      exact (abs_integral_equation827_flux_le (by linarith) a hϕK u _
        (abs_equation827Window_le t₁ t₂ ε)).trans
        (mul_le_mul_of_nonneg_left hI (mul_nonneg (by linarith) hRK)))
  have e : ∀ t, (∫ x in ball (0 : Vec d) R, ϕ x * u.toFun (x, t)) =
      ∫ x in ball (0 : Vec d) R, u.toFun (x, t) * ϕ x := fun t =>
    integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  rw [e, e]
  have hb : volume (ball (0 : Vec d) R) = ENNReal.ofReal (R ^ d) * volume (ball (0 : Vec d) 1) := by
    simpa using volume_ball_zero_mul (d := d) hR 1
  have hV : V = R ^ d * volume.real (ball (0 : Vec d) 1) * R ^ 2 := by
    rw [hVdef, measureReal_def, measureReal_def, parabolicCylinder, Measure.volume_eq_prod,
      Measure.prod_prod, hb, Real.volume_Ioc, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by linarith [sq_nonneg R])]
    ring
  have hR1 : R ^ (-((d : ℝ) + 1)) = (R ^ (d + 1))⁻¹ := by
    rw [Real.rpow_neg hR.le, show ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have key : 1 / R * (Λ * (K * R ^ (-((d : ℝ) + 1))) * (V * W)) =
      Λ * volume.real (ball (0 : Vec d) 1) * K * W := by
    rw [hR1, hV]
    field_simp
    ring
  calc 1 / R * |(∫ x in ball (0 : Vec d) R, u.toFun (x, t₁) * ϕ x) -
        ∫ x in ball (0 : Vec d) R, u.toFun (x, t₂) * ϕ x|
      ≤ 1 / R * (Λ * (K * R ^ (-((d : ℝ) + 1))) * (V * W)) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = Λ * volume.real (ball (0 : Vec d) 1) * K * W := key

end QSH
