import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331DataCutoff
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331MeyersSource
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331MeyersDomainScaling
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331Hypotheses
import QuantitativeStochasticHomogenization.AppC.GlobalCaccioppoliBoundary
import QuantitativeStochasticHomogenization.AppB.H2Energy
import QuantitativeStochasticHomogenization.AppB.TheoremB8
import QuantitativeStochasticHomogenization.Ch03.Sec04.CutoffTestIdentity
import QuantitativeStochasticHomogenization.Ch04.Sec04.CoordinateMinimizerCoercivity
import QuantitativeStochasticHomogenization.Ch04.Sec04.SmoothedObservationBound
import QuantitativeStochasticHomogenization.AppC.GehringBallEstimates
import QuantitativeStochasticHomogenization.AppC.ReverseHolderRatio
import QuantitativeStochasticHomogenization.AppB.TheoremB10

/-!
# Lemma 3.31: steps of the boundary Meyers estimate

Filled gap (L331-unif), Armstrong–Kuusi–Mourrat Section 3.5, Lemma 3.31 (AKM 7650-7688), the
assembly `g5` of `BoundaryMeyersStatement` (`Lemma331BoundaryMeyers.lean`). This file has:
* `exists_ball_cutoff_annulus`: a smooth cut-off between two concentric Euclidean balls;
* the normalized norm facts used in the assembly, and the equation of the cut-off solution
  (`hasWeakDivergence_cutoff`): if `∇·(AG) = 0` then
  `∇·(A(φ(G - ∇g̃) + e∇φ) + (φ A∇g̃ - e A∇φ)) = ∇φ · AG`.
-/

open MeasureTheory Set Filter Topology
open scoped Matrix NNReal ENNReal

noncomputable section

namespace QSH

namespace Lemma331BoundaryMeyers

variable {d : ℕ}

theorem continuous_euclideanNorm' : Continuous fun x : Vec d => euclideanNorm x := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

/-- Filled gap (L331-unif): **a cut-off between two concentric Euclidean balls**: smooth, with
compact support in `B_R`, between `0` and `1`, equal to `1` on `B_r`, with
`|∇φ| ≤ 32/(R - r)`. -/
theorem exists_ball_cutoff_annulus {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ ball 0 R ∧
      (∀ x, 0 ≤ φ x) ∧ (∀ x, φ x ≤ 1) ∧ (∀ x ∈ ball (0 : Vec d) r, φ x = 1) ∧
      ∀ x, euclideanNorm (gradient φ x) ≤ 32 / (R - r) := by
  have hR : 0 < R := hr.trans hrR
  let c := PDE.quantitativeBallCutoff (0 : Vec d) hr.le hrR
  refine ⟨c.toFun, c.smooth, c.hasCompactSupport, ?_, c.nonneg, c.le_one, ?_, ?_⟩
  · rw [ball_eq_euclideanBall 0 hR]
    exact c.tsupport_subset
  · intro x hx
    rw [ball_eq_euclideanBall 0 hr] at hx
    exact c.eq_one_on_inner x hx
  · intro x
    rw [euclideanNorm_eq_vecEuclideanNorm, ← classicalGradient_eq_gradient]
    exact c.gradient_bound x

/-- `∇(φ²) = 2φ∇φ`. -/
theorem gradient_mul_self {φ : Vec d → ℝ} (hφ : Differentiable ℝ φ) (x : Vec d) :
    gradient (fun y => φ y * φ y) x = (2 * φ x) • gradient φ x := by
  funext i
  simp only [gradient, coordinateDerivative, Pi.smul_apply, smul_eq_mul]
  rw [show (fun y => φ y * φ y) = φ * φ from rfl, fderiv_mul (hφ x) (hφ x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem aestronglyMeasurable_normalized {E : Type*} [NormedAddCommGroup E] {D : Set (Vec d)}
    {f : Vec d → E} (hf : AEStronglyMeasurable f (volume.restrict D)) :
    AEStronglyMeasurable f (PDE.normalizedVolumeOn D) :=
  hf.smul_measure _

/-- A pointwise bound on `D` bounds the normalized norm. -/
theorem eLpMeanNormOn_le_of_forall {E : Type*} [NormedAddCommGroup E] {D : Set (Vec d)}
    (hDm : MeasurableSet D) (hD0 : volume D ≠ 0) (hDt : volume D ≠ ⊤) (p : ℝ≥0∞)
    {f : Vec d → E} (hf : AEStronglyMeasurable f (volume.restrict D)) {M : ℝ≥0∞}
    (h : ∀ x ∈ D, ‖f x‖ₑ ≤ M) : PDE.eLpMeanNormOn D p f ≤ M := by
  have := PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top (pos_iff_ne_zero.2 hD0)
    (lt_top_iff_ne_top.2 hDt)
  have hb := eLpNorm_le_of_ae_enorm_bound (p := p) (aestronglyMeasurable_normalized hf)
    (Measure.ae_smul_measure (ae_restrict_of_forall_mem hDm h) _)
  unfold PDE.eLpMeanNormOn
  simpa using hb

/-- A finite normalized norm gives membership in `L^p(D)`. -/
theorem memLp_of_eLpMeanNormOn_ne_top {E : Type*} [NormedAddCommGroup E] {D : Set (Vec d)}
    (hD0 : volume D ≠ 0) (hDt : volume D ≠ ⊤) {p : ℝ≥0∞} {f : Vec d → E} (h : PDE.eLpMeanNormOn D p f ≠ ⊤) :
    MemLp f p (volume.restrict D) := by
  have h1 : MemLp f p (PDE.normalizedVolumeOn D) := by
    unfold PDE.eLpMeanNormOn at h
    exact lt_top_iff_ne_top.2 h
  have h2 := PDE.volume_smul_normalizedVolumeOn_eq_volumeOn (pos_iff_ne_zero.2 hD0)
    (lt_top_iff_ne_top.2 hDt)
  have h3 := h1.smul_measure hDt
  rw [h2] at h3
  exact h3

/-- `negativeSobolevOneNorm_zero_le` for a measurable field, without the `L^s` hypothesis. -/
theorem negativeSobolevOneNorm_zero_le' {D : Set (Vec d)} (hD0 : volume D ≠ 0)
    (hDt : volume D ≠ ⊤) {s : ℝ} (hs : 1 < s) {H : Vec d → Vec d}
    (hH : AEStronglyMeasurable H (volume.restrict D)) :
    negativeSobolevOneNorm s D (fun _ => 0) H ≤
      PDE.eLpMeanNormOn D (ENNReal.ofReal s) (fun x => euclideanNorm (H x)) := by
  by_cases htop : PDE.eLpMeanNormOn D (ENNReal.ofReal s) (fun x => euclideanNorm (H x)) = ⊤
  · rw [htop]
    exact le_top
  refine negativeSobolevOneNorm_zero_le hD0 hs fun i => ?_
  have hn := memLp_of_eLpMeanNormOn_ne_top hD0 hDt htop
  refine hn.of_le ((continuous_apply i).comp_aestronglyMeasurable hH)
    (Eventually.of_forall fun x => ?_)
  have h1 := norm_le_pi_norm (H x) i
  have h2 := GraphCylinderGeometry.norm_le_euclideanNorm'' (H x)
  rw [Real.norm_eq_abs (euclideanNorm (H x)), abs_of_nonneg (show 0 ≤ euclideanNorm (H x) from Real.sqrt_nonneg _)]
  exact h1.trans h2

/-- Filled gap (L331-unif): **the equation of the cut-off solution.** If `∇·(AG) = 0` in `D`
and `φ` is smooth with compact support, then `v = φ e` with gradient `φ(G - Gt) + e∇φ` solves
`∇·(A∇v + F) = -f` with `F = φ A Gt - e A∇φ` and `f = -∇φ · AG`. -/
theorem hasWeakDivergence_cutoff {D : Set (Vec d)} {A : Vec d → Mat d} {G Gt : Vec d → Vec d}
    {e φ : Vec d → ℝ} (H : HasWeakDivergence D (fun x => (A x).mulVec (G x)) (fun _ => 0))
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    HasWeakDivergence D
      (fun x => (A x).mulVec (φ x • (G x - Gt x) + e x • gradient φ x) +
        (φ x • (A x).mulVec (Gt x) - e x • (A x).mulVec (gradient φ x)))
      (fun x => -(-dot ((A x).mulVec (G x)) (gradient φ x))) := by
  have h := H.smooth_smul hφ hφc
  have e1 : (fun x => (A x).mulVec (φ x • (G x - Gt x) + e x • gradient φ x) +
      (φ x • (A x).mulVec (Gt x) - e x • (A x).mulVec (gradient φ x))) =
      fun x => φ x • (A x).mulVec (G x) := funext fun x => by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, smul_sub]
    abel
  have e2 : (fun x => -(-dot ((A x).mulVec (G x)) (gradient φ x))) =
      fun x => φ x * 0 + dot ((A x).mulVec (G x)) (gradient φ x) := funext fun x => by ring
  rw [e1, e2]
  exact h

/-! ## Balls, cut-offs and the boundary data -/

theorem ball_mono {r R : ℝ} (h : r ≤ R) : ball (0 : Vec d) r ⊆ ball 0 R :=
  fun _ hx => lt_of_lt_of_le hx h

theorem gradient_eq_zero_of_notMem_tsupport {φ : Vec d → ℝ} {x : Vec d} (hx : x ∉ tsupport φ) :
    gradient φ x = 0 := by
  funext i
  simp [gradient, coordinateDerivative, fderiv_of_notMem_tsupport ℝ hx]

theorem eq_zero_of_notMem_tsupport {φ : Vec d → ℝ} {x : Vec d} (hx : x ∉ tsupport φ) :
    φ x = 0 :=
  Function.notMem_support.1 fun h => hx (subset_tsupport _ h)

theorem gradient_eq_zero_of_eq_one {φ : Vec d → ℝ} {r : ℝ}
    (h : ∀ x ∈ ball (0 : Vec d) r, φ x = 1) {x : Vec d} (hx : x ∈ ball 0 r) :
    gradient φ x = 0 := by
  have hev : φ =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
    Filter.eventuallyEq_of_mem ((isOpen_ball 0 r).mem_nhds hx) h
  funext i
  simp [gradient, coordinateDerivative, hev.fderiv_eq]

/-- A cut-off between `B_{kt/128}` and `B_{(k+1)t/128}` with `|∇φ| ≤ 4096/t`. -/
theorem exists_cutoff_128 {t : ℝ} (ht : 0 < t) {k : ℝ} (hk : 0 < k) :
    ∃ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ ball 0 ((k + 1) / 128 * t) ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x, φ x ≤ 1) ∧
      (∀ x ∈ ball (0 : Vec d) (k / 128 * t), φ x = 1) ∧
      ∀ x, euclideanNorm (gradient φ x) ≤ 4096 / t := by
  obtain ⟨φ, h1, h2, h3, h4, h5, h6, h7⟩ := exists_ball_cutoff_annulus (d := d)
    (r := k / 128 * t) (R := (k + 1) / 128 * t) (by positivity) (by nlinarith)
  refine ⟨φ, h1, h2, h3, h4, h5, h6, fun x => (h7 x).trans_eq ?_⟩
  rw [show (k + 1) / 128 * t - k / 128 * t = t / 128 by ring, div_div_eq_mul_div]
  norm_num

theorem continuousOn_gradient_of_contDiffOn {h : Vec d → ℝ} {S : Set (Vec d)} (hS : IsOpen S)
    (hh : ContDiffOn ℝ 1 h S) : ContinuousOn (gradient h) S :=
  continuousOn_pi.2 fun _ =>
    (hh.continuousOn_fderiv_of_isOpen hS le_rfl).clm_apply continuousOn_const

theorem volume_ball_le_of_density {A : Set (Vec d)} {r c R : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hR : R = c * r) (hA : volume.real (ball (0 : Vec d) r) ≤ volume.real A)
    (hAt : volume A ≠ ⊤) : volume (ball (0 : Vec d) R) ≤ ENNReal.ofReal (c ^ d) * volume A := by
  subst hR
  rw [volume_ball_mul 0 hc hr]
  refine mul_le_mul' le_rfl ?_
  rwa [measureReal_def, measureReal_def,
    ENNReal.toReal_le_toReal (volume_ball_ne_top' _ _) hAt] at hA

theorem volume_ne_zero_of_density {A : Set (Vec d)} {r : ℝ} (hr : 0 < r)
    (hA : volume.real (ball (0 : Vec d) r) ≤ volume.real A) : volume A ≠ 0 := by
  intro h0
  have hpos : 0 < (volume (ball (0 : Vec d) r)).toReal :=
    ENNReal.toReal_pos (volume_ball_ne_zero' 0 hr) (volume_ball_ne_top' 0 r)
  simp only [measureReal_def, h0, ENNReal.toReal_zero] at hA
  linarith

theorem measureReal_div_le_of_density {A V : Set (Vec d)} {r c R : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hR : R = c * r) (hV : V ⊆ ball 0 R) (hA : volume.real (ball (0 : Vec d) r) ≤ volume.real A)
    (hAt : volume A ≠ ⊤) : volume.real V / volume.real A ≤ c ^ d := by
  have hA0 : 0 < volume.real A := ENNReal.toReal_pos (volume_ne_zero_of_density hr hA) hAt
  rw [div_le_iff₀ hA0]
  have h1 : volume.real V ≤ volume.real (ball (0 : Vec d) R) :=
    measureReal_mono hV (volume_ball_ne_top' _ _)
  have h2 := volume_ball_le_of_density hc hr hR hA hAt
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAt) h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h3
  exact h1.trans h3

/-- Normalized norms on `A ⊆ B` with `|B| ≤ K |A|`, `K ≥ 1`. -/
theorem eLpMeanNormOn_le_of_volume_le {A B : Set (Vec d)} (hAB : A ⊆ B) (hA0 : volume A ≠ 0)
    (hBt : volume B ≠ ⊤) {s : ℝ≥0∞} (hs : 1 ≤ s) {K : ℝ} (hK : 1 ≤ K)
    (hv : volume B ≤ ENNReal.ofReal K * volume A) (f : Vec d → ℝ) :
    PDE.eLpMeanNormOn A s f ≤ ENNReal.ofReal K * PDE.eLpMeanNormOn B s f := by
  refine (eLpMeanNormOn_le_of_subset hAB hA0 hBt s f).trans (mul_le_mul' ?_ le_rfl)
  have hr1 : (1 / s).toReal ≤ 1 := by
    have : 1 / s ≤ 1 := by rw [one_div]; exact ENNReal.inv_le_one.2 hs
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top this
  have hK1 : 1 ≤ ENNReal.ofReal K := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hK
  calc (volume B / volume A) ^ (1 / s).toReal ≤ ENNReal.ofReal K ^ (1 / s).toReal :=
        ENNReal.rpow_le_rpow (ENNReal.div_le_of_le_mul hv) ENNReal.toReal_nonneg
    _ ≤ ENNReal.ofReal K ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le hK1 hr1
    _ = ENNReal.ofReal K := ENNReal.rpow_one _

/-- The mean value bound `|h(x) - h(0)| ≤ d M r` on `B_r` for `|∇h| ≤ M`. -/
theorem abs_sub_le_of_gradient_le {h : Vec d → ℝ} {r M : ℝ} (hh : ContDiffOn ℝ 1 h (ball 0 r))
    (hb : ∀ x ∈ ball (0 : Vec d) r, euclideanNorm (gradient h x) ≤ M) {x : Vec d}
    (hx : x ∈ ball 0 r) : |h x - h 0| ≤ d * M * r := by
  have hx' : euclideanNorm x < r := by
    have : euclideanNorm (x - 0) < r := hx
    rwa [sub_zero] at this
  have h0 : (0 : Vec d) ∈ ball 0 r := by
    change euclideanNorm ((0 : Vec d) - 0) < r
    rw [sub_zero, show euclideanNorm (0 : Vec d) = 0 by simp [euclideanNorm, euclideanSq, dot]]
    exact lt_of_le_of_lt (euclideanNorm_nonneg x) hx'
  have hM : 0 ≤ M := (euclideanNorm_nonneg _).trans (hb 0 h0)
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun y hy => (hh.contDiffAt ((isOpen_ball 0 r).mem_nhds hy)).differentiableAt one_ne_zero)
    (fun y hy => (Lemma331DataExtension.norm_fderiv_le_card_mul_euclideanNorm_gradient h y).trans
      (mul_le_mul_of_nonneg_left (hb y hy) (Nat.cast_nonneg _)))
    (Lemma331DataExtension.convex_ball' 0 r) h0 hx
  rw [Real.norm_eq_abs, sub_zero] at hmv
  exact hmv.trans (mul_le_mul_of_nonneg_left
    ((GraphCylinderGeometry.norm_le_euclideanNorm'' x).trans hx'.le) (by positivity))

/-- The supremum of `|∇g|` over a subset of a ball is finite: a real `s` with
`⨆_K |∇g| = s` and `|∇g| ≤ s` on `K`. -/
theorem exists_sup_gradient {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g) {t : ℝ} {K : Set (Vec d)}
    (hK : K ⊆ ball 0 t) : ∃ s : ℝ, 0 ≤ s ∧
      (⨆ x ∈ K, ENNReal.ofReal (euclideanNorm (gradient g x))) = ENNReal.ofReal s ∧
      ∀ x ∈ K, euclideanNorm (gradient g x) ≤ s := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vec d) t).exists_bound_of_continuousOn
    (continuous_euclideanNorm'.comp (continuous_gradient_of_contDiff hg)).continuousOn
  set S := ⨆ x ∈ K, ENNReal.ofReal (euclideanNorm (gradient g x)) with hS
  have hSC : S ≤ ENNReal.ofReal C := iSup₂_le fun x hx => by
    have := hC x (ball_subset_metric_closedBall 0 t (hK hx))
    simp only [Function.comp_apply, Real.norm_eq_abs] at this
    rw [abs_of_nonneg (euclideanNorm_nonneg _)] at this
    exact ENNReal.ofReal_le_ofReal this
  have hSt : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSC
  refine ⟨S.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hSt).symm, fun x hx => ?_⟩
  exact (ENNReal.ofReal_le_iff_le_toReal hSt).1 (le_iSup₂ (f := fun x (_ : x ∈ K) =>
    ENNReal.ofReal (euclideanNorm (gradient g x))) x hx)

end Lemma331BoundaryMeyers

end QSH
