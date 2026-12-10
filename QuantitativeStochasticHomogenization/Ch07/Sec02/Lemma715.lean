import QuantitativeStochasticHomogenization.Ch07.Sec02.Lemma715Decomposition
import QuantitativeStochasticHomogenization.Ch07.Sec02.TheoremGlobal
import QuantitativeStochasticHomogenization.AppC.GlobalCaccioppoliBoundary
import QuantitativeStochasticHomogenization.AppB.C11Lipschitz

/-!
# Lemma 7.15, Step 3: the boundary Caccioppoli inequality for the harmonic part

Step 3 of the proof of Lemma 7.15 bounds the maximal function of `|∇u₂|²`, where `u₂` is the
`a`-harmonic part of `u` on the auxiliary set `Ũ` (Step 1, `Lemma715Decomposition.lean`), by (3.19)
and (3.115). The function `u₂` vanishes on `B_{3/4} ∩ ∂U` (`vanishesOnFrontierWithin_lemma715Harmonic`)
but not on all of `∂Ũ`, so it is not in `H¹₀(Ũ)`, and the boundary Caccioppoli inequality on a ball
`B_r(z)` centred near `∂U` is tested with `φ² u₂`, `φ` the cutoff of `B_{r/2}(z)` in `B_r(z)`.

That `φ² u₂ ∈ H¹₀(B_r(z) ∩ U)` is the characterization of `H¹₀` on Lipschitz domains by the zero
extension (the localized form of `H01_of_isLipschitzDomain`, Appendix B), which is the hypothesis
`H01InterBallMulHypothesis` here.

## Main results

* `H01InterBallMulHypothesis`: the localized characterization of `H¹₀`, as a statement.
* `caccioppoli_of_vanishesOnFrontierWithin_lemma715`: the Caccioppoli inequality (Lemma C.2 with
  the test `φ² v`) for an `a`-harmonic `v ∈ H¹(B_r(z) ∩ U)` vanishing on `B_r(z) ∩ ∂U`, under that
  hypothesis.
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
hypothesis. -/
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
`C² = (|B_r(z) ∩ U| / |B_{r/2}(z) ∩ U|) · 2 (256 D + 2 D² + 16384 Λ)`, as in `boundaryCaccioppoli`. -/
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

end QSH
