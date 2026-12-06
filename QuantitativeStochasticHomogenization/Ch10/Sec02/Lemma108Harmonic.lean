import QuantitativeStochasticHomogenization.Ch10.Sec02.PeriodicHodge
import QuantitativeStochasticHomogenization.Ch10.Sec02.Quantities
import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma109
import QuantitativeStochasticHomogenization.Ch03.Sec03.EllipticRepresentative
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakLocalization
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanSqNonneg
import EllipticRegularity.Energy.CoefficientEnergyCaccioppoli

/-!
# The potential `h` of the periodic decomposition is harmonic inside, with a Caccioppoli bound

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Lemma 10.8, Step 1 (the harmonic part).

Let `Q = □_m = cube 0 (3^m)`, `g ∈ L²_sol(Q)`, `F = η' g` with the cutoff `η' = lemma108EtaOuter`
(equal to `1` on the cube of relative side `7/10`), and let `h` be a function of `H¹(Q)` with
weak gradient `gh` satisfying the weak form (10.28) `∫ gh · ∇ψ = ∫ F · ∇ψ` for all test functions
`ψ ∈ C_c^∞(Q)`. Then

* `lemma108_weakly_harmonic`: `h` is weakly harmonic (for the identity coefficient field) in the
  cube of relative side `7/10`, as a function of the elliptic regularity library;
* `lemma108_gradient_energy_le_of_cutoff`: for `0 < ρ₁ < ρ₂ < 7/10`,
  `∫_{□_{ρ₁ 3^m}} |gh|² ≤ 4 d K² 3^{-2m} ∫_Q h²` with `K = cubeCutoffGradConst d ρ₁ ρ₂`;
* `lemma108_gradient_energy_le`: the same on the support of the cutoff `η` of Lemma 10.8.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The identity coefficient field -/

theorem matVecMul_one_cell (x : Vec d) :
    PDE.matVecMul (1 : Matrix (Fin d) (Fin d) ℝ) x = x := by
  classical
  funext i
  simp [PDE.matVecMul, Matrix.one_apply]

theorem isEllipticMatrix_one_cell :
    PDE.IsEllipticMatrix 1 1 (1 : Matrix (Fin d) (Fin d) ℝ) := by
  classical
  refine ⟨one_pos, le_rfl, ?_, ?_⟩
  · intro ξ
    rw [matVecMul_one_cell, one_mul]
    exact le_rfl
  · intro ξ
    simp only [inv_one, matVecMul_one_cell, one_mul]
    exact le_rfl

theorem isEllipticFieldOn_one_cell {U : Set (Vec d)} (hU : MeasurableSet U) :
    PDE.IsEllipticFieldOn 1 1 U (fun _ => (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  classical
  refine ⟨?_, fun _ _ => isEllipticMatrix_one_cell⟩
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  exact Measurable.ite hU measurable_const measurable_const

/-- A function of the elliptic regularity library whose gradient is orthogonal to every smooth test
function in `U` is weakly harmonic for the identity coefficient field. -/
theorem isWeakDivergenceFormHarmonicOn_one_cell {U : Set (Vec d)} (hU : MeasurableSet U)
    (w : PDE.H1Function U)
    (h : ∀ φ : PDE.WeakTestFunction U, ∫ x in U, PDE.vecDot (w.grad x) (φ.grad x) = 0) :
    PDE.IsWeakDivergenceFormHarmonicOn (fun _ => (1 : Matrix (Fin d) (Fin d) ℝ)) U w := by
  intro φ
  have hdata : PDE.DivergenceFormL2DataOn (fun _ => (1 : Matrix (Fin d) (Fin d) ℝ)) U w 0 0 :=
    PDE.DivergenceFormL2DataOn.of_isEllipticFieldOn (isEllipticFieldOn_one_cell hU)
      MemLp.zero (fun _ => MemLp.zero)
  refine ⟨hdata.testable φ, ?_⟩
  have e : ∫ x in U, PDE.vecDot (PDE.matVecMul ((fun _ => (1 : Matrix (Fin d) (Fin d) ℝ)) x)
      (w.grad x)) (φ.grad x) = ∫ x in U, PDE.vecDot (w.grad x) (φ.grad x) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [matVecMul_one_cell]
  rw [e, h φ]
  simp [PDE.vecDot]

/-! ## Cubes and restriction to a subcube -/

theorem cube_zero_mono {a b : ℝ} (hab : a ≤ b) : cube (0 : Vec d) a ⊆ cube (0 : Vec d) b := by
  intro x hx i
  have h := hx i
  simp only [Pi.zero_apply, sub_zero] at h ⊢
  linarith

theorem cube_seven_tenths_subset (m : ℕ) :
    cube (0 : Vec d) (7 / 10 * (3 : ℝ) ^ m) ⊆ cube (0 : Vec d) ((3 : ℝ) ^ m) :=
  cube_zero_mono (by
    have h3 : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
    linarith)

/-- Restriction of an `H¹(U)` function to a subset, as an `H¹` function of the elliptic
regularity library. -/
def H1.restrictToPDEH1Function {U V : Set (Vec d)} (hVU : V ⊆ U) {u : Vec d → ℝ}
    {g : Vec d → Vec d} (hu : H1 U u g) : PDE.H1Function V :=
  toH1FunctionOn (hu.1.mono_measure (Measure.restrict_mono hVU le_rfl))
    (fun i => ((hu.2.1.eval i)).mono_measure (Measure.restrict_mono hVU le_rfl))
    (hasWeakGradient_mono hVU hu.2.2)

@[simp] theorem H1.restrictToPDEH1Function_toFun {U V : Set (Vec d)} (hVU : V ⊆ U)
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hu : H1 U u g) :
    (hu.restrictToPDEH1Function hVU).toFun = u := rfl

@[simp] theorem H1.restrictToPDEH1Function_grad {U V : Set (Vec d)} (hVU : V ⊆ U)
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hu : H1 U u g) :
    (hu.restrictToPDEH1Function hVU).grad = g := rfl

/-! ## Harmonicity of `h` in the cube of relative side `7/10` -/

/-- **`h` is weakly harmonic in the cube of relative side `7/10`.** If `h ∈ H¹(□_m)` with weak
gradient `gh` satisfies the weak form `∫ gh · ∇ψ = ∫ (η' g) · ∇ψ` for every test function `ψ` of
`□_m`, and `g ∈ L²_sol(□_m)`, then `h` is a weak solution of `-Δh = 0` in the cube
`□_{(7/10) 3^m}`, where `η' = 1`. -/
theorem lemma108_weakly_harmonic (m : ℕ) {h : Vec d → ℝ} {gh g : Vec d → Vec d}
    (hh : H1 (cube (0 : Vec d) ((3 : ℝ) ^ m)) h gh)
    (hweak : ∀ ψ : Vec d → ℝ, IsSpatialTest (cube (0 : Vec d) ((3 : ℝ) ^ m)) ψ →
      ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m), dot (gh x) (gradient ψ x) =
        ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m),
          dot (lemma108EtaOuter d m x • g x) (gradient ψ x))
    (hg : IsL2SolOn (cube (0 : Vec d) ((3 : ℝ) ^ m)) g) :
    PDE.IsWeakDivergenceFormHarmonicOn (fun _ => (1 : Matrix (Fin d) (Fin d) ℝ))
      (cube (0 : Vec d) (7 / 10 * (3 : ℝ) ^ m))
      (hh.restrictToPDEH1Function (cube_seven_tenths_subset m)) := by
  have hVQ := cube_seven_tenths_subset (d := d) m
  have hQm : MeasurableSet (cube (0 : Vec d) ((3 : ℝ) ^ m)) :=
    (isOpen_cube_zero _).measurableSet
  apply isWeakDivergenceFormHarmonicOn_one_cell (isOpen_cube_zero _).measurableSet
  intro φ
  have hφQ : IsSpatialTest (cube (0 : Vec d) ((3 : ℝ) ^ m)) φ.toFun :=
    ⟨φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hVQ⟩
  have hzero : ∀ x, x ∉ tsupport φ.toFun → gradient φ.toFun x = 0 := fun x hx =>
    gradient_eq_zero_of_notMem_tsupport hx
  have h1 : ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m), dot (gh x) (gradient φ.toFun x) =
      ∫ x in cube (0 : Vec d) (7 / 10 * (3 : ℝ) ^ m), dot (gh x) (gradient φ.toFun x) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hQm hVQ fun x hx => ?_
    rw [hzero x (fun hxt => hx.2 (φ.tsupport_subset hxt))]
    simp [dot]
  have h2 : ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m), dot (lemma108EtaOuter d m x • g x)
        (gradient φ.toFun x) =
      ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m), dot (g x) (gradient φ.toFun x) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport φ.toFun
    · have hη : lemma108EtaOuter d m x = 1 :=
        cubeCutoff_eq_one_of_mem_cube (by norm_num) (by norm_num) (φ.tsupport_subset hx)
      simp only [hη, one_smul]
    · simp [hzero x hx, dot]
  have h3' : ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m), dot (g x) (gradient φ.toFun x) = 0 := by
    exact hg.2 hφQ.h01.toCGH10Function
  show ∫ x in cube (0 : Vec d) (7 / 10 * (3 : ℝ) ^ m), dot (gh x) (gradient φ.toFun x) = 0
  rw [← h1]
  exact (hweak φ.toFun hφQ).trans (h2.trans h3')

/-! ## The Caccioppoli bound -/

/-- **Caccioppoli bound for `h`.** For `0 < ρ₁ < ρ₂ < 7/10`,
`∫_{□_{ρ₁ 3^m}} |gh|² ≤ 4 d K² 3^{-2m} ∫_{□_m} h²`, `K = cubeCutoffGradConst d ρ₁ ρ₂`. -/
theorem lemma108_gradient_energy_le_of_cutoff (m : ℕ) {h : Vec d → ℝ} {gh g : Vec d → Vec d}
    (hh : H1 (cube (0 : Vec d) ((3 : ℝ) ^ m)) h gh)
    (hweak : ∀ ψ : Vec d → ℝ, IsSpatialTest (cube (0 : Vec d) ((3 : ℝ) ^ m)) ψ →
      ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m), dot (gh x) (gradient ψ x) =
        ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m),
          dot (lemma108EtaOuter d m x • g x) (gradient ψ x))
    (hg : IsL2SolOn (cube (0 : Vec d) ((3 : ℝ) ^ m)) g) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁)
    (hρ : ρ₁ < ρ₂) (hρρ : ρ₂ < 7 / 10) :
    ∫ x in cube (0 : Vec d) (ρ₁ * (3 : ℝ) ^ m), euclideanSq (gh x) ≤
      4 * d * cubeCutoffGradConst d ρ₁ ρ₂ ^ 2 / ((3 : ℝ) ^ m) ^ 2 *
        ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m), h x ^ 2 := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  have hVQ := cube_seven_tenths_subset (d := d) m
  have hU := isOpenBoundedConvexDomain_cube_zero (d := d) (7 / 10 * (3 : ℝ) ^ m)
  have hsol := lemma108_weakly_harmonic m hh hweak hg
  have hEll := isEllipticFieldOn_one_cell (isOpen_cube_zero (d := d)
    (7 / 10 * (3 : ℝ) ^ m)).measurableSet
  have hmain := PDE.caccioppoli_coefficient_energy_on_inner (k := 0) hU
    (isOpen_cube_zero _).measurableSet (isOpen_cube_zero _).measurableSet hEll one_pos
    zero_le_one hsol (cubeCutoff.toQuantitativeSmoothCutoff (d := d) (m := m) hρ₁ hρ hρρ)
    subset_rfl
  have hK0 : 0 ≤ (d : ℝ) * (cubeCutoffGradConst d ρ₁ ρ₂ / (3 : ℝ) ^ m) ^ 2 := by positivity
  rw [Real.sq_sqrt hK0] at hmain
  simp only [div_one, mul_one, sub_zero] at hmain
  have hint : Integrable (fun x => h x ^ 2)
      (volume.restrict (cube (0 : Vec d) ((3 : ℝ) ^ m))) := hh.1.integrable_sq
  have hmono : ∫ x in cube (0 : Vec d) (7 / 10 * (3 : ℝ) ^ m), h x ^ 2 ≤
      ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m), h x ^ 2 :=
    setIntegral_mono_set hint (Filter.Eventually.of_forall fun x => sq_nonneg (h x))
      hVQ.eventuallyLE
  refine (le_of_eq ?_).trans (hmain.trans ?_)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact (congrArg (PDE.vecDot (gh x)) (matVecMul_one_cell (gh x))).symm
  · have hnn : 0 ≤ 4 * ((d : ℝ) * (cubeCutoffGradConst d ρ₁ ρ₂ / (3 : ℝ) ^ m) ^ 2) := by
      positivity
    calc _ ≤ 4 * ((d : ℝ) * (cubeCutoffGradConst d ρ₁ ρ₂ / (3 : ℝ) ^ m) ^ 2) *
          ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m), h x ^ 2 :=
        mul_le_mul_of_nonneg_left hmono hnn
      _ = _ := by ring

/-- The constant of the Caccioppoli bound of Lemma 10.8: `4 d K²` with `K` the gradient constant
of the cutoff of relative sides `(21/40, 3/5)`. -/
def lemma108CaccioppoliConst (d : ℕ) : ℝ := 4 * d * cubeCutoffGradConst d (21 / 40) (3 / 5) ^ 2

/-- **`∇h` in `L²` of the support of the cutoff `η`.** With `η = lemma108Eta d m`,
`∫_{supp η} |gh|² ≤ C(d) 3^{-2m} ∫_{□_m} h²`. -/
theorem lemma108_gradient_energy_le (m : ℕ) {h : Vec d → ℝ} {gh g : Vec d → Vec d}
    (hh : H1 (cube (0 : Vec d) ((3 : ℝ) ^ m)) h gh)
    (hweak : ∀ ψ : Vec d → ℝ, IsSpatialTest (cube (0 : Vec d) ((3 : ℝ) ^ m)) ψ →
      ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m), dot (gh x) (gradient ψ x) =
        ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m),
          dot (lemma108EtaOuter d m x • g x) (gradient ψ x))
    (hg : IsL2SolOn (cube (0 : Vec d) ((3 : ℝ) ^ m)) g) :
    ∫ x in tsupport (lemma108Eta d m), euclideanSq (gh x) ≤
      lemma108CaccioppoliConst d / ((3 : ℝ) ^ m) ^ 2 *
        ∫ x in cube (0 : Vec d) ((3 : ℝ) ^ m), h x ^ 2 := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  have hmain := lemma108_gradient_energy_le_of_cutoff m hh hweak hg (ρ₁ := 21 / 40)
    (ρ₂ := 3 / 5) (by norm_num) (by norm_num) (by norm_num)
  unfold lemma108CaccioppoliConst
  refine le_trans ?_ hmain
  have hsub : tsupport (lemma108Eta d m) ⊆ cube (0 : Vec d) (21 / 40 * (3 : ℝ) ^ m) :=
    tsupport_cubeCutoff_subset_cube (d := d) (m := m) (ρ₁ := 2 / 5) (ρ₂ := 1 / 2) (by norm_num)
      (by norm_num) (ρ := 21 / 40) (by norm_num)
  have hsubQ : cube (0 : Vec d) (21 / 40 * (3 : ℝ) ^ m) ⊆ cube (0 : Vec d) ((3 : ℝ) ^ m) :=
    cube_zero_mono (by linarith)
  have hint : Integrable (fun x => euclideanSq (gh x))
      (volume.restrict (cube (0 : Vec d) (21 / 40 * (3 : ℝ) ^ m))) := by
    have e : (fun x => euclideanSq (gh x)) = fun x => ∑ i, (gh x i) ^ 2 := by
      funext x
      simp [euclideanSq, dot, sq]
    rw [e]
    exact integrable_finsetSum _ fun i _ =>
      ((hh.2.1.eval i).mono_measure (Measure.restrict_mono hsubQ le_rfl)).integrable_sq
  exact setIntegral_mono_set hint (Filter.Eventually.of_forall fun x => euclideanSq_nonneg _)
    hsub.eventuallyLE

end QSH
