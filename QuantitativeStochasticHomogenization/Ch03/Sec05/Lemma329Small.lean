import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma329Core
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma329FlatDecayStatement
import QuantitativeStochasticHomogenization.Ch03.Sec05.BoundaryCaccioppoliData
import QuantitativeStochasticHomogenization.Ch03.Sec05.BoundaryStarShaped
import QuantitativeStochasticHomogenization.Ch01.Sec02.TestPoincare
import QuantitativeStochasticHomogenization.Ch07.Sec02.GlobalSetup

/-!
# Lemma 3.29 below the chart scale: the half balls, the chart transfer and `g̃`

Armstrong–Kuusi–Mourrat, proof of Lemma 3.29, Steps 1-4 (pp. 109–111), in a chart ball
`(Q, i, ψ)` at `0 ∈ ∂U` with `∇ψ(0) = 0` (`exists_c1HolderChartBall_fderiv_eq_zero`),
`Φ = chartFlatten Q i ψ`, `Ψ = Φ⁻¹ = chartUnflatten Q i ψ`, `E_s = B_s ∩ {y_i > 0}` and
`O_s = Ψ⁻¹(B_s) ∩ {y_i > 0} = Φ(B_s ∩ U)`.

* `halfSpace_cork`, `slope_le_scalarRms_halfBall`, `scalarRms_halfBall_ratio_le`,
  `volume_real_halfBall_ratio`: the half balls are balls of the half space, which has the
  corkscrew balls `B_{ρ/4}((ρ/2)e_i) ⊆ E_ρ`, so the volume ratios and the size of the slope of a
  linear function of Lemma 3.32 apply to them.
* `IsC1HolderChartBall.scalarRms_comp_chartUnflatten`: `Ψ` preserves volume, so
  `‖f ∘ Ψ‖_{L̲²(O_s)} = ‖f‖_{L̲²(B_s ∩ U)}`.
* `IsC1HolderChartBall.halfBall_subset_preimage`, `preimage_subset_halfBall`:
  `E_{s/2} ⊆ O_s ⊆ E_{2s}` (from (3.124)).
* `IsC1HolderChartBall.abs_dot_chartUnflatten_sub_le`: affine functions under the chart,
  `|(Qᵀp)·Ψ(y) − p·y| ≤ |p| H s^{1+γ}` on `B_s` (from (3.124)).
* `IsC1HolderChartBall.euclideanNorm_gradient_comp_le`: `|∇(g ∘ Ψ)(y)| ≤ c_Ψ |∇g(Ψ(y))|`, the
  pointwise form of (3.127).
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Matrix

noncomputable section

namespace QSH

namespace Lemma329

variable {d : ℕ}

/-! ## The half balls -/

/-- The corkscrew balls of the half space `{y_i > 0}`: `B_{ρ/4}((ρ/2) e_i) ⊆ B_ρ ∩ {y_i > 0}`. -/
theorem halfSpace_cork (i : Fin d) (δ : ℝ) :
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ → ball ((ρ / 2) • (Pi.single i 1 : Vec d)) (ρ / (2 * (0 + 2))) ⊆
      ball 0 ρ ∩ {y | 0 < y i} := by
  intro ρ hρ _ z hz
  have hz' : euclideanNorm (z - (ρ / 2) • (Pi.single i 1 : Vec d)) < ρ / 4 := by
    have : euclideanNorm (z - (ρ / 2) • (Pi.single i 1 : Vec d)) < ρ / (2 * (0 + 2)) := hz
    linarith [show ρ / (2 * (0 + 2)) = ρ / 4 by ring]
  have hc : euclideanNorm ((ρ / 2) • (Pi.single i 1 : Vec d)) = ρ / 2 := by
    rw [euclideanNorm_smul_single, abs_of_pos (by linarith)]
  refine ⟨?_, ?_⟩
  · show euclideanNorm (z - 0) < ρ
    have htri := euclideanNorm_add_le (z - (ρ / 2) • (Pi.single i 1 : Vec d))
      ((ρ / 2) • (Pi.single i 1 : Vec d))
    rw [sub_add_cancel] at htri
    rw [sub_zero]
    linarith
  · have hi := abs_apply_le_euclideanNorm (z - (ρ / 2) • (Pi.single i 1 : Vec d)) i
    have e : (z - (ρ / 2) • (Pi.single i 1 : Vec d)) i = z i - ρ / 2 := by
      simp
    rw [e] at hi
    show 0 < z i
    linarith [(abs_le.1 (hi.trans hz'.le)).1]

/-- **The slope of a linear function from its size on a half ball**:
`(1/16) (16^{-d})^{1/2} ρ |p| ≤ ‖p·y‖_{L̲²(E_ρ)}`. -/
theorem slope_le_scalarRms_halfBall (i : Fin d) {ρ : ℝ} (hρ : 0 < ρ) (p : Vec d) :
    1 / 16 * Real.sqrt ((1 / 16) ^ d) * ρ * euclideanNorm p ≤
      scalarRms volume (ball (0 : Vec d) ρ ∩ {y | 0 < y i}) (fun y => dot p y) := by
  have h := Lemma332.slope_le_scalarRms (le_refl (0 : ℝ)) (halfSpace_cork i ρ) hρ le_rfl p 0
  have e1 : (1 : ℝ) / (8 * (0 + 2)) = 1 / 16 := by norm_num
  rw [e1] at h
  simpa only [zero_add] using h

/-- `‖f‖_{L̲²(E_r)} ≤ ((t/s)^d 4^d)^{1/2} ‖f‖_{L̲²(E_t)}` for `0 < s ≤ r ≤ t`. -/
theorem scalarRms_halfBall_ratio_le (i : Fin d) {s r t : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (hrt : r ≤ t) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (ball (0 : Vec d) t ∩ {y | 0 < y i}))) :
    scalarRms volume (ball (0 : Vec d) r ∩ {y | 0 < y i}) f ≤
      Real.sqrt ((t / s) ^ d * 4 ^ d) *
        scalarRms volume (ball (0 : Vec d) t ∩ {y | 0 < y i}) f := by
  have h := Lemma332.scalarRms_ratio_le (le_refl (0 : ℝ)) (halfSpace_cork i s) hs le_rfl hsr hrt hf
  rwa [show (2 : ℝ) * (0 + 2) = 4 by norm_num] at h

/-- `|E_t| ≤ (t/s)^d 4^d |E_r|` for `0 < s ≤ r ≤ t`. -/
theorem volume_real_halfBall_ratio (i : Fin d) {s r t : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (hrt : r ≤ t) :
    volume.real (ball (0 : Vec d) t ∩ {y | 0 < y i}) ≤
      (t / s) ^ d * 4 ^ d * volume.real (ball (0 : Vec d) r ∩ {y | 0 < y i}) := by
  have h := Lemma332.volume_real_ratio (le_refl (0 : ℝ)) (halfSpace_cork i s) hs le_rfl hsr hrt
  rwa [show (2 : ℝ) * (0 + 2) = 4 by norm_num] at h

theorem volume_halfBall_ne_zero (i : Fin d) {s : ℝ} (hs : 0 < s) :
    volume (ball (0 : Vec d) s ∩ {y | 0 < y i}) ≠ 0 :=
  Lemma332.volume_ball_inter_ne_zero (le_refl (0 : ℝ)) (halfSpace_cork i s) hs le_rfl

theorem isOpen_halfSpace (i : Fin d) : IsOpen {y : Vec d | 0 < y i} :=
  isOpen_lt continuous_const (continuous_apply i)

theorem isOpen_halfBall (i : Fin d) (s : ℝ) : IsOpen (ball (0 : Vec d) s ∩ {y | 0 < y i}) :=
  (isOpen_ball_vitali 0 s).inter (isOpen_halfSpace i)

/-! ## The chart -/

section Chart

variable {U : Set (Vec d)} {α : ℝ≥0} {H ρ ε : ℝ} {Q : Mat d} {i : Fin d}
  {ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ}

theorem coordsExcept_mulVec_zero (Q : Mat d) (i : Fin d) :
    coordsExcept i (Q *ᵥ (0 : Vec d)) = 0 := by
  rw [Matrix.mulVec_zero]; rfl

theorem _root_.QSH.IsC1HolderChartBall.differentiableOn_zero
    (h : IsC1HolderChartBall U α H 0 ρ Q i ψ ε) :
    DifferentiableOn ℝ ψ (Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) ε) := by
  have := h.differentiableOn
  rwa [coordsExcept_mulVec_zero] at this

theorem _root_.QSH.IsC1HolderChartBall.ball_subset_chartDomain
    (h : IsC1HolderChartBall U α H 0 ρ Q i ψ ε) {s : ℝ} (hs : s ≤ ρ) {V : Set (Vec d)}
    (hV : V ⊆ ball 0 s) : V ⊆ chartDomain Q i (Metric.ball 0 ε) := fun x hx => by
  have h1 : coordsExcept i (Q *ᵥ x) ∈ Metric.ball (coordsExcept i (Q *ᵥ (0 : Vec d))) ε :=
    h.2.2.1 (ball_zero_subset_ball_zero hs (hV hx))
  rw [coordsExcept_mulVec_zero] at h1
  exact h1

/-- **`Ψ` preserves volume**: `|O_s| = |B_s ∩ U|` for `s ≤ ρ`. -/
theorem _root_.QSH.IsC1HolderChartBall.volume_preimage
    (h : IsC1HolderChartBall U α H 0 ρ Q i ψ ε) (hUo : IsOpen U) {s : ℝ} (hs : s ≤ ρ) :
    volume (chartUnflatten Q i ψ ⁻¹' ball (0 : Vec d) s ∩ {y | 0 < y i}) =
      volume (ball (0 : Vec d) s ∩ U) := by
  have hV : MeasurableSet (ball (0 : Vec d) s ∩ U) :=
    ((isOpen_ball_vitali 0 s).inter hUo).measurableSet
  have hVW := h.ball_subset_chartDomain hs (inter_subset_left (s := ball (0 : Vec d) s) (t := U))
  rw [← h.preimage_chartUnflatten_ball_inter hs]
  have hmap := map_restrict_preimage_chartUnflatten h.2.1 Metric.isOpen_ball
    h.differentiableOn_zero hV hVW
  have hm := aemeasurable_chartUnflatten h.2.1 Metric.isOpen_ball h.differentiableOn_zero hV hVW
  have := congrArg (fun μ : Measure (Vec d) => μ univ) hmap
  rwa [Measure.map_apply_of_aemeasurable hm MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ] at this

/-- **`Ψ` preserves `L̲²` norms**: `‖f ∘ Ψ‖_{L̲²(O_s)} = ‖f‖_{L̲²(B_s ∩ U)}` for `s ≤ ρ`. -/
theorem _root_.QSH.IsC1HolderChartBall.scalarRms_comp_chartUnflatten
    (h : IsC1HolderChartBall U α H 0 ρ Q i ψ ε) (hUo : IsOpen U) {s : ℝ} (hs : s ≤ ρ)
    {f : Vec d → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (ball (0 : Vec d) s ∩ U))) :
    scalarRms volume (chartUnflatten Q i ψ ⁻¹' ball (0 : Vec d) s ∩ {y | 0 < y i})
        (fun y => f (chartUnflatten Q i ψ y)) =
      scalarRms volume (ball (0 : Vec d) s ∩ U) f := by
  have hvol := h.volume_preimage hUo hs
  have hV : MeasurableSet (ball (0 : Vec d) s ∩ U) :=
    ((isOpen_ball_vitali 0 s).inter hUo).measurableSet
  have hVW := h.ball_subset_chartDomain hs (inter_subset_left (s := ball (0 : Vec d) s) (t := U))
  have hmap := map_restrict_preimage_chartUnflatten h.2.1 Metric.isOpen_ball
    h.differentiableOn_zero hV hVW
  have hm := aemeasurable_chartUnflatten h.2.1 Metric.isOpen_ball h.differentiableOn_zero hV hVW
  have hf2 : AEStronglyMeasurable (fun x => f x ^ 2)
      (Measure.map (chartUnflatten Q i ψ)
        (volume.restrict (chartUnflatten Q i ψ ⁻¹' (ball (0 : Vec d) s ∩ U)))) := by
    rw [hmap]; exact hf.pow 2
  have hint := integral_map hm hf2
  rw [hmap] at hint
  rw [← h.preimage_chartUnflatten_ball_inter hs] at hvol ⊢
  unfold scalarRms
  rw [setAverage_eq, setAverage_eq, ← hint, measureReal_def, measureReal_def, hvol]

/-- **`E_{s/2} ⊆ O_s`** for `s ≤ ρ` and `H (s/2)^α ≤ 1`. -/
theorem _root_.QSH.IsC1HolderChartBall.halfBall_subset_preimage
    (h : IsC1HolderChartBall U α H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H) (hUo : IsOpen U)
    (h0 : (0 : Vec d) ∈ frontier U) (hD : fderiv ℝ ψ 0 = 0) {s : ℝ} (hs : 0 < s)
    (hsρ : s ≤ ρ) (hHs : H * (s / 2) ^ (α : ℝ) ≤ 1) :
    ball (0 : Vec d) (s / 2) ∩ {y | 0 < y i} ⊆
      chartUnflatten Q i ψ ⁻¹' ball (0 : Vec d) s ∩ {y | 0 < y i} := fun y hy => by
  have := h.chartUnflatten_mem_of_halfBall hH0 hUo h0 hD (by linarith) (by linarith) hHs hy
  rw [show 2 * (s / 2) = s by ring] at this
  exact ⟨this.1, hy.2⟩

/-- **`O_s ⊆ E_{2s}`** for `s ≤ ρ` and `H s^α ≤ 1`. -/
theorem _root_.QSH.IsC1HolderChartBall.preimage_subset_halfBall
    (h : IsC1HolderChartBall U α H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H) (hUo : IsOpen U)
    (h0 : (0 : Vec d) ∈ frontier U) (hD : fderiv ℝ ψ 0 = 0) {s : ℝ} (hs : 0 < s)
    (hsρ : s ≤ ρ) (hHs : H * s ^ (α : ℝ) ≤ 1) :
    chartUnflatten Q i ψ ⁻¹' ball (0 : Vec d) s ∩ {y | 0 < y i} ⊆
      ball (0 : Vec d) (2 * s) ∩ {y | 0 < y i} := fun y hy => by
  rw [← h.preimage_chartUnflatten_ball_inter hsρ] at hy
  have := h.chartFlatten_mem_halfBall hH0 hUo h0 hD hs hsρ hHs hy
  rwa [chartFlatten_chartUnflatten h.2.1] at this

/-- `(Qᵀp)·(Qᵀy) = p·y` for orthogonal `Q`. -/
theorem dot_transpose_mulVec_transpose_mulVec (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (p y : Vec d) : dot (Qᵀ *ᵥ p) (Qᵀ *ᵥ y) = dot p y := by
  have hQQ : Q * Qᵀ = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).1 hQ
    simpa [Matrix.star_eq_conjTranspose] using this
  show (Qᵀ *ᵥ p) ⬝ᵥ (Qᵀ *ᵥ y) = p ⬝ᵥ y
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, Matrix.vecMul_vecMul, hQQ,
    Matrix.vecMul_one]

/-- **Affine functions under the chart** (from (3.124)): for `s ≤ ρ` and `y ∈ B_s`,
`|(Qᵀp)·Ψ(y) − p·y| ≤ |p| H s^{1+α}`. -/
theorem _root_.QSH.IsC1HolderChartBall.abs_dot_chartUnflatten_sub_le
    (h : IsC1HolderChartBall U α H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H) (hUo : IsOpen U)
    (h0 : (0 : Vec d) ∈ frontier U) (hD : fderiv ℝ ψ 0 = 0) {s : ℝ} (hs : s ≤ ρ) (p : Vec d)
    {y : Vec d} (hy : y ∈ ball 0 s) :
    |dot (Qᵀ *ᵥ p) (chartUnflatten Q i ψ y) - dot p y| ≤
      euclideanNorm p * (H * s ^ (1 + (α : ℝ))) := by
  have hb := h.euclideanNorm_chartUnflatten_sub_le hH0 hUo h0 hD hs hy
  have e : dot (Qᵀ *ᵥ p) (chartUnflatten Q i ψ y) - dot p y =
      dot (Qᵀ *ᵥ p) (chartUnflatten Q i ψ y - Qᵀ *ᵥ y) := by
    rw [← dot_transpose_mulVec_transpose_mulVec h.2.1 p y]
    simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [e]
  refine (abs_dot_le_euclideanNorm_mul_euclideanNorm _ _).trans ?_
  rw [BoundaryChartNormal.euclideanNorm_mulVec (transpose_mem_orthogonalGroup h.2.1)]
  exact mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)

/-- The chart maps `0` to `0`. -/
theorem _root_.QSH.IsC1HolderChartBall.chartUnflatten_zero
    (h : IsC1HolderChartBall U α H 0 ρ Q i ψ ε) (hUo : IsOpen U)
    (h0 : (0 : Vec d) ∈ frontier U) : chartUnflatten Q i ψ 0 = 0 := by
  have hψ0 := h.apply_zero hUo h0
  simp only [chartUnflatten, chartShear, show coordsExcept i (0 : Vec d) = 0 from rfl, hψ0,
    zero_smul, add_zero, Matrix.mulVec_zero]

/-- **(3.127), pointwise**: for `Ψ(y) ∈ B_ρ` and `g` differentiable at `Ψ(y)`,
`|∇(g ∘ Ψ)(y)| ≤ c_Ψ |∇g(Ψ(y))|`, `c_Ψ = (2(1 + d (H ε^α)²))^{1/2}`. -/
theorem _root_.QSH.IsC1HolderChartBall.euclideanNorm_gradient_comp_le
    (h : IsC1HolderChartBall U α H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H) (hD : fderiv ℝ ψ 0 = 0)
    {g : Vec d → ℝ} {y : Vec d} (hy : chartUnflatten Q i ψ y ∈ ball (0 : Vec d) ρ)
    (hgd : DifferentiableAt ℝ g (chartUnflatten Q i ψ y)) :
    euclideanNorm (gradient (fun z => g (chartUnflatten Q i ψ z)) y) ≤
      Real.sqrt (2 * (1 + d * (H * ε ^ (α : ℝ)) ^ 2)) *
        euclideanNorm (gradient g (chartUnflatten Q i ψ y)) := by
  have hy' : coordsExcept i y ∈ Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) ε := by
    have h1 : coordsExcept i (Q *ᵥ chartUnflatten Q i ψ y) ∈
        Metric.ball (coordsExcept i (Q *ᵥ (0 : Vec d))) ε := h.2.2.1 hy
    rwa [coordsExcept_mulVec_zero, coordsExcept_mulVec_chartUnflatten h.2.1] at h1
  have hψd : DifferentiableAt ℝ ψ (coordsExcept i y) :=
    h.differentiableOn_zero.differentiableAt (Metric.isOpen_ball.mem_nhds hy')
  rw [gradient_comp_of_hasFDerivAt hgd (hasFDerivAt_chartUnflatten Q hψd)]
  have hM : ∀ k, |shearSlope i ψ k (coordsExcept i y)| ≤ H * ε ^ (α : ℝ) := fun k =>
    h.abs_shearSlope_le hH0 hD k _ hy'
  have hsq := euclideanSq_chartUnflattenJacobian_transpose_mulVec_le h.2.1 hM
    (gradient g (chartUnflatten Q i ψ y))
  have hc0 : 0 ≤ 2 * (1 + d * (H * ε ^ (α : ℝ)) ^ 2) := by positivity
  unfold euclideanNorm
  rw [← Real.sqrt_mul hc0]
  exact Real.sqrt_le_sqrt hsq

/-- **The images of balls under the chart**: `Ψ(B_s) ⊆ B_{2s}` for `s ≤ ρ` and `H s^α ≤ 1`. -/
theorem _root_.QSH.IsC1HolderChartBall.chartUnflatten_mem_ball
    (h : IsC1HolderChartBall U α H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H) (hUo : IsOpen U)
    (h0 : (0 : Vec d) ∈ frontier U) (hD : fderiv ℝ ψ 0 = 0) {s : ℝ} (hs : 0 < s)
    (hsρ : s ≤ ρ) (hHs : H * s ^ (α : ℝ) ≤ 1) {y : Vec d} (hy : y ∈ ball 0 s) :
    chartUnflatten Q i ψ y ∈ ball (0 : Vec d) (2 * s) := by
  have hb := h.euclideanNorm_chartUnflatten_sub_le hH0 hUo h0 hD hsρ hy
  have hy0 : euclideanNorm y < s := by
    have : euclideanNorm (y - 0) < s := hy
    rwa [sub_zero] at this
  have hQy := BoundaryChartNormal.euclideanNorm_mulVec (transpose_mem_orthogonalGroup h.2.1) y
  have hle := mul_rpow_one_add_le hs hHs
  have htri := euclideanNorm_add_le (chartUnflatten Q i ψ y - Qᵀ *ᵥ y) (Qᵀ *ᵥ y)
  rw [sub_add_cancel] at htri
  show euclideanNorm (chartUnflatten Q i ψ y - 0) < 2 * s
  rw [sub_zero]
  linarith

theorem _root_.QSH.IsC1HolderChartBall.coordsExcept_mem
    (h : IsC1HolderChartBall U α H 0 ρ Q i ψ ε) {y : Vec d}
    (hy : chartUnflatten Q i ψ y ∈ ball (0 : Vec d) ρ) :
    coordsExcept i y ∈ Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) ε := by
  have h1 : coordsExcept i (Q *ᵥ chartUnflatten Q i ψ y) ∈
      Metric.ball (coordsExcept i (Q *ᵥ (0 : Vec d))) ε := h.2.2.1 hy
  rwa [coordsExcept_mulVec_zero, coordsExcept_mulVec_chartUnflatten h.2.1] at h1

theorem _root_.QSH.IsC1HolderChartBall.differentiableAt_comp
    (h : IsC1HolderChartBall U α H 0 ρ Q i ψ ε) {g : Vec d → ℝ} (hg : Differentiable ℝ g)
    {y : Vec d} (hy : chartUnflatten Q i ψ y ∈ ball (0 : Vec d) ρ) :
    DifferentiableAt ℝ (fun z => g (chartUnflatten Q i ψ z)) y := by
  have hψd : DifferentiableAt ℝ ψ (coordsExcept i y) :=
    h.differentiableOn_zero.differentiableAt (Metric.isOpen_ball.mem_nhds (h.coordsExcept_mem hy))
  exact (hg _).comp y (hasFDerivAt_chartUnflatten Q hψd).differentiableAt

/-- **The size of `g̃ = g ∘ Ψ` on a half ball** (from (3.127), with `g(0) = 0`, `∇g(0) = 0`):
if `|∇g| ≤ M` on `B_{2s} ∩ U`, then `|g̃(y)| ≤ |y| c_Ψ M` on `E_s`. The segment `[0, y]` lies
in `E_s ∪ {0}`, whose image lies in `B_{2s} ∩ U ∪ {0}`. -/
theorem _root_.QSH.IsC1HolderChartBall.abs_comp_le
    (h : IsC1HolderChartBall U α H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H) (hUo : IsOpen U)
    (h0 : (0 : Vec d) ∈ frontier U) (hD : fderiv ℝ ψ 0 = 0) {g : Vec d → ℝ}
    (hg : Differentiable ℝ g) (hg00 : g 0 = 0) (hg0 : gradient g 0 = 0) {s M : ℝ}
    (hs : 0 < s) (h2s : 2 * s ≤ ρ) (hHs : H * s ^ (α : ℝ) ≤ 1) (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ ball (0 : Vec d) (2 * s) ∩ U, euclideanNorm (gradient g x) ≤ M) {y : Vec d}
    (hy : y ∈ ball 0 s ∩ {y | 0 < y i}) :
    |g (chartUnflatten Q i ψ y)| ≤
      euclideanNorm y * (Real.sqrt (2 * (1 + d * (H * ε ^ (α : ℝ)) ^ 2)) * M) := by
  have hsρ : s ≤ ρ := by linarith
  have hΨ0 := h.chartUnflatten_zero hUo h0
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, (0 : Vec d) + t • (y - 0) ∈ ball (0 : Vec d) s := by
    intro t ht
    rw [zero_add, sub_zero]
    show euclideanNorm (t • y - 0) < s
    have hy0 : euclideanNorm y < s := by
      have : euclideanNorm (y - 0) < s := hy.1
      rwa [sub_zero] at this
    rw [sub_zero, euclideanNorm_smul_abs, abs_of_nonneg ht.1]
    have hn : 0 ≤ euclideanNorm y := Real.sqrt_nonneg _
    calc t * euclideanNorm y ≤ 1 * euclideanNorm y := mul_le_mul_of_nonneg_right ht.2 hn
      _ < s := by rw [one_mul]; exact hy0
  have hρ : ∀ t ∈ Icc (0 : ℝ) 1,
      chartUnflatten Q i ψ ((0 : Vec d) + t • (y - 0)) ∈ ball (0 : Vec d) ρ := fun t ht =>
    ball_zero_subset_ball_zero h2s (h.chartUnflatten_mem_ball hH0 hUo h0 hD hs hsρ hHs (hpt t ht))
  have key := abs_sub_le_of_euclideanNorm_gradient_le
    (F := fun z => g (chartUnflatten Q i ψ z)) (x := 0) (y := y)
    (M := Real.sqrt (2 * (1 + d * (H * ε ^ (α : ℝ)) ^ 2)) * M)
    (fun t ht => h.differentiableAt_comp hg (hρ t ht)) (fun t ht => by
      refine (h.euclideanNorm_gradient_comp_le hH0 hD (hρ t ht) (hg _)).trans
        (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      rcases ht.1.eq_or_lt with h0t | h0t
      · rw [← h0t, zero_smul, add_zero, hΨ0, hg0]
        simpa [euclideanNorm, euclideanSq, dot] using hM0
      · refine hM _ ⟨h.chartUnflatten_mem_ball hH0 hUo h0 hD hs hsρ hHs (hpt t ht), ?_⟩
        refine (h.chartUnflatten_mem_iff (ball_zero_subset_ball_zero h2s
          (h.chartUnflatten_mem_ball hH0 hUo h0 hD hs hsρ hHs (hpt t ht)))).2 ?_
        rw [zero_add, sub_zero]
        show 0 < t * y i
        exact mul_pos h0t hy.2)
  simp only [hΨ0, hg00, sub_zero] at key
  exact key

/-- **The zero trace in the flat coordinates**: `f = 0` on `B_R ∩ ∂U` (with gradient `F`)
gives `f ∘ Ψ = 0` on `B_s ∩ {y_i = 0}` (with gradient `DΨᵀ (F ∘ Ψ)`), for `2s ≤ R ≤ ρ`. -/
theorem _root_.QSH.IsC1HolderChartBall.vanishes_comp
    (h : IsC1HolderChartBall U α H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H) (hUo : IsOpen U)
    (h0 : (0 : Vec d) ∈ frontier U) (hD : fderiv ℝ ψ 0 = 0) {R s : ℝ} (hs : 0 < s)
    (h2s : 2 * s ≤ R) (hRρ : R ≤ ρ) (hHs : H * s ^ (α : ℝ) ≤ 1) {f : Vec d → ℝ}
    {F : Vec d → Vec d} (hf : VanishesOnFrontierWithin (ball 0 R) U f F) :
    VanishesOnFrontierWithin (ball 0 s) {y | 0 < y i} (fun y => f (chartUnflatten Q i ψ y))
      (fun y => (chartUnflattenJacobian Q i ψ y)ᵀ *ᵥ F (chartUnflatten Q i ψ y)) := by
  have hψ : ContDiffOn ℝ 1 ψ (Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) ε) := by
    have := h.2.2.2.1.1
    rw [coordsExcept_mulVec_zero] at this
    exact_mod_cast this
  have hVW := h.ball_subset_chartDomain hRρ (subset_refl (ball (0 : Vec d) R))
  have hc := HasWeakGradient.comp_chartUnflatten h.2.1 Metric.isOpen_ball hψ
    (isOpen_ball_vitali 0 R) hVW hf
  have hsρ : s ≤ ρ := by linarith
  have hmem : ∀ y ∈ ball (0 : Vec d) s, chartUnflatten Q i ψ y ∈ ball (0 : Vec d) R :=
    fun y hy => ball_zero_subset_ball_zero h2s
      (h.chartUnflatten_mem_ball hH0 hUo h0 hD hs hsρ hHs hy)
  have hc' := hc.mono (fun y hy => hmem y hy)
  have hiff : ∀ y ∈ ball (0 : Vec d) s, chartUnflatten Q i ψ y ∈ U ↔ 0 < y i := fun y hy =>
    h.chartUnflatten_mem_iff (ball_zero_subset_ball_zero hRρ (hmem y hy))
  unfold VanishesOnFrontierWithin
  refine hc'.congr_ae ?_ ?_
  · refine (ae_restrict_iff' (isOpen_ball_vitali 0 s).measurableSet).2
      (Eventually.of_forall fun y hy => ?_)
    by_cases hyi : 0 < y i
    · simp [Set.indicator_of_mem ((hiff y hy).2 hyi),
        Set.indicator_of_mem (show y ∈ {y : Vec d | 0 < y i} from hyi)]
    · simp [Set.indicator_of_notMem (fun hU => hyi ((hiff y hy).1 hU)),
        Set.indicator_of_notMem (show y ∉ {y : Vec d | 0 < y i} from hyi)]
  · refine (ae_restrict_iff' (isOpen_ball_vitali 0 s).measurableSet).2
      (Eventually.of_forall fun y hy => ?_)
    by_cases hyi : 0 < y i
    · simp [Set.indicator_of_mem ((hiff y hy).2 hyi),
        Set.indicator_of_mem (show y ∈ {y : Vec d | 0 < y i} from hyi), chartUnflattenJacobian]
    · simp [Set.indicator_of_notMem (fun hU => hyi ((hiff y hy).1 hU)),
        Set.indicator_of_notMem (show y ∉ {y : Vec d | 0 < y i} from hyi)]

end Chart

/-! ## Zero traces on the flat boundary -/

/-- `z ∈ H¹₀(E_s)` vanishes on the flat part of `∂E_s`. -/
theorem vanishes_of_H01 (i : Fin d) {s : ℝ} {z : Vec d → ℝ} {Z : Vec d → Vec d}
    (hz : H01 (ball 0 s ∩ {y | 0 < y i}) z Z) :
    VanishesOnFrontierWithin (ball 0 s) {y | 0 < y i} z Z := by
  have h := (H01.h1_ball_indicator hz (isOpen_halfBall i s)
    ((isBounded_ball (0 : Vec d) s).subset inter_subset_left) 0 s).2.2
  unfold VanishesOnFrontierWithin
  have hE : ∀ y ∈ ball (0 : Vec d) s, y ∈ ball (0 : Vec d) s ∩ {y | 0 < y i} ↔ 0 < y i :=
    fun y hy => ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩
  refine h.congr_ae ?_ ?_
  · refine (ae_restrict_iff' (isOpen_ball_vitali 0 s).measurableSet).2
      (Eventually.of_forall fun y hy => ?_)
    by_cases hyi : 0 < y i
    · rw [Set.indicator_of_mem ((hE y hy).2 hyi),
        Set.indicator_of_mem (show y ∈ {y : Vec d | 0 < y i} from hyi)]
    · rw [Set.indicator_of_notMem (fun h => hyi ((hE y hy).1 h)),
        Set.indicator_of_notMem (show y ∉ {y : Vec d | 0 < y i} from hyi)]
  · refine (ae_restrict_iff' (isOpen_ball_vitali 0 s).measurableSet).2
      (Eventually.of_forall fun y hy => ?_)
    by_cases hyi : 0 < y i
    · rw [Set.indicator_of_mem ((hE y hy).2 hyi),
        Set.indicator_of_mem (show y ∈ {y : Vec d | 0 < y i} from hyi)]
    · rw [Set.indicator_of_notMem (fun h => hyi ((hE y hy).1 h)),
        Set.indicator_of_notMem (show y ∉ {y : Vec d | 0 < y i} from hyi)]

/-- The zero traces add. -/
theorem vanishes_add {V W : Set (Vec d)} {f₁ f₂ : Vec d → ℝ} {F₁ F₂ : Vec d → Vec d}
    (h₁ : VanishesOnFrontierWithin V W f₁ F₁) (h₂ : VanishesOnFrontierWithin V W f₂ F₂) :
    VanishesOnFrontierWithin V W (fun y => f₁ y + f₂ y) (fun y => F₁ y + F₂ y) := by
  unfold VanishesOnFrontierWithin at *
  have h := hasWeakGradient_add h₁ h₂
  have e1 : (fun y => W.indicator f₁ y + W.indicator f₂ y) = W.indicator (fun y => f₁ y + f₂ y) :=
    (Set.indicator_add' W f₁ f₂).symm
  have e2 : (fun y => W.indicator F₁ y + W.indicator F₂ y) = W.indicator (fun y => F₁ y + F₂ y) :=
    (Set.indicator_add' W F₁ F₂).symm
  rwa [e1, e2] at h

/-! ## The flattened coefficient -/

/-- The entries of the flattened coefficient of a constant matrix are measurable. -/
theorem measurable_flattenedCoefficient (Q : Mat d) (i : Fin d)
    (ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ) (A : Mat d) (a c : Fin d) :
    Measurable (fun y => flattenedCoefficient Q i ψ (fun _ => A) y a c) := by
  have hℓ : Measurable (fun y : Vec d => fderiv ℝ (fun z => -ψ z) (coordsExceptCLM i y)) :=
    (measurable_fderiv ℝ _).comp (coordsExceptCLM i).continuous.measurable
  have hS : Continuous (fun ℓ : ({k : Fin d // k ≠ i} → ℝ) →L[ℝ] ℝ => shearMatrixOf i ℓ) := by
    unfold shearMatrixOf
    refine continuous_const.add (continuous_matrix fun a b => ?_)
    simp only [Matrix.of_apply]
    split_ifs
    · exact continuous_eval_const _
    · exact continuous_const
  have hF : Continuous (fun ℓ : ({k : Fin d // k ≠ i} → ℝ) →L[ℝ] ℝ =>
      (shearMatrixOf i ℓ * Q * A * (shearMatrixOf i ℓ * Q)ᵀ) a c) :=
    (((hS.matrix_mul continuous_const).matrix_mul continuous_const).matrix_mul
      ((hS.matrix_mul continuous_const).matrix_transpose)).matrix_elem a c
  exact hF.measurable.comp hℓ

/-- `|Aξ| ≤ Λ|ξ|` and `|A_{ac}| ≤ Λ` for a symmetric `A` with `HomogenizedMatrixBounds A Λ`. -/
theorem euclideanNorm_mulVec_le_of_bounds {A : Mat d} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hAs : Aᵀ = A)
    (hA : HomogenizedMatrixBounds A Λ) (ξ : Vec d) :
    euclideanNorm (A *ᵥ ξ) ≤ Λ * euclideanNorm ξ := by
  refine euclideanNorm_mulVec_le_of_abs_dot_le hAs hΛ (fun u => ?_) ξ
  have h1 := hA u
  have h0 : 0 ≤ euclideanSq u := Lemma332.euclideanSq_nonneg' u
  rw [abs_le]
  constructor <;> nlinarith [h1.1, h1.2]

theorem abs_entry_le_of_bounds {A : Mat d} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hAs : Aᵀ = A)
    (hA : HomogenizedMatrixBounds A Λ) (a c : Fin d) : |A a c| ≤ Λ := by
  have h := euclideanNorm_mulVec_le_of_bounds hΛ hAs hA (Pi.single c 1)
  rw [show euclideanNorm (Pi.single c 1 : Vec d) = 1 by
    simpa using euclideanNorm_smul_single (1 : ℝ) c, mul_one] at h
  have e : (A *ᵥ (Pi.single c 1 : Vec d)) a = A a c := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← e]
  exact (abs_apply_le_euclideanNorm _ a).trans h

/-! ## Integrals -/

/-- `∫_S F ≤ M |S|` when `|F| ≤ M` on `S`. -/
theorem setIntegral_le_mul_volume {S : Set (Vec d)} (hS : volume S ≠ ⊤) {F : Vec d → ℝ}
    {M : ℝ} (hF : ∀ x ∈ S, |F x| ≤ M) : ∫ x in S, F x ≤ M * volume.real S := by
  have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := S) (f := F) hS.lt_top
    (fun x hx => by rw [Real.norm_eq_abs]; exact hF x hx)
  rw [Real.norm_eq_abs] at h2
  exact (le_abs_self _).trans h2

/-- `∫_S f² = |S| ‖f‖²_{L̲²(S)}` for `|S| ≠ 0`. -/
theorem setIntegral_sq_eq_mul_scalarRms {S : Set (Vec d)} (h0 : volume.real S ≠ 0)
    (f : Vec d → ℝ) : ∫ x in S, f x ^ 2 = volume.real S * scalarRms volume S f ^ 2 := by
  unfold scalarRms
  have hnn : 0 ≤ ⨍ x in S, f x ^ 2 ∂volume := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun _ => sq_nonneg _)
  rw [Real.sq_sqrt hnn, setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]

/-- `∫_S |G|² = |S| ‖G‖²_{L̲²(S)}` for `|S| ≠ 0`. -/
theorem setIntegral_euclideanSq_eq_mul_vectorRms {S : Set (Vec d)} (h0 : volume.real S ≠ 0)
    (G : Vec d → Vec d) :
    ∫ x in S, euclideanSq (G x) = volume.real S * vectorRms volume S G ^ 2 := by
  unfold vectorRms
  have hnn : 0 ≤ ⨍ x in S, euclideanSq (G x) ∂volume := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg fun _ => Lemma332.euclideanSq_nonneg' _)
  rw [Real.sq_sqrt hnn, setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]

section Chart

variable {U : Set (Vec d)} {α : ℝ≥0} {H ρ ε : ℝ} {Q : Mat d} {i : Fin d}
  {ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ}

/-- **`Ψ` preserves integrals**: `∫_{O_s} F ∘ Ψ = ∫_{B_s ∩ U} F` for `s ≤ ρ`. -/
theorem _root_.QSH.IsC1HolderChartBall.integral_comp_chartUnflatten
    (h : IsC1HolderChartBall U α H 0 ρ Q i ψ ε) (hUo : IsOpen U) {s : ℝ} (hs : s ≤ ρ)
    {F : Vec d → ℝ} (hF : AEStronglyMeasurable F (volume.restrict (ball (0 : Vec d) s ∩ U))) :
    ∫ y in chartUnflatten Q i ψ ⁻¹' ball (0 : Vec d) s ∩ {y | 0 < y i},
        F (chartUnflatten Q i ψ y) = ∫ x in ball (0 : Vec d) s ∩ U, F x := by
  have hV : MeasurableSet (ball (0 : Vec d) s ∩ U) :=
    ((isOpen_ball_vitali 0 s).inter hUo).measurableSet
  have hVW := h.ball_subset_chartDomain hs (inter_subset_left (s := ball (0 : Vec d) s) (t := U))
  have hmap := map_restrict_preimage_chartUnflatten h.2.1 Metric.isOpen_ball
    h.differentiableOn_zero hV hVW
  have hm := aemeasurable_chartUnflatten h.2.1 Metric.isOpen_ball h.differentiableOn_zero hV hVW
  have hF' : AEStronglyMeasurable F (Measure.map (chartUnflatten Q i ψ)
      (volume.restrict (chartUnflatten Q i ψ ⁻¹' (ball (0 : Vec d) s ∩ U)))) := by
    rw [hmap]; exact hF
  have hint := integral_map hm hF'
  rw [hmap] at hint
  rw [← h.preimage_chartUnflatten_ball_inter hs]
  exact hint.symm

/-- **`Ψ` preserves `L²`**: `G ∈ L²(B_s ∩ U)` gives `G ∘ Ψ ∈ L²(O_s)` for `s ≤ ρ`. -/
theorem _root_.QSH.IsC1HolderChartBall.memLp_comp_vec
    (h : IsC1HolderChartBall U α H 0 ρ Q i ψ ε) (hUo : IsOpen U) {s : ℝ} (hs : s ≤ ρ)
    {G : Vec d → Vec d} (hG : MemLp G 2 (volume.restrict (ball (0 : Vec d) s ∩ U))) :
    MemLp (fun y => G (chartUnflatten Q i ψ y)) 2
      (volume.restrict (chartUnflatten Q i ψ ⁻¹' ball (0 : Vec d) s ∩ {y | 0 < y i})) := by
  have hV : MeasurableSet (ball (0 : Vec d) s ∩ U) :=
    ((isOpen_ball_vitali 0 s).inter hUo).measurableSet
  have hVW := h.ball_subset_chartDomain hs (inter_subset_left (s := ball (0 : Vec d) s) (t := U))
  have hmap := map_restrict_preimage_chartUnflatten h.2.1 Metric.isOpen_ball
    h.differentiableOn_zero hV hVW
  have hm := aemeasurable_chartUnflatten h.2.1 Metric.isOpen_ball h.differentiableOn_zero hV hVW
  rw [← h.preimage_chartUnflatten_ball_inter hs]
  rw [← hmap] at hG
  exact hG.comp_of_map hm

/-- `|DΨ(y)ᵀ ξ| ≤ c_Ψ |ξ|` for `Ψ(y) ∈ B_ρ`, `c_Ψ = (2(1 + d (H ε^α)²))^{1/2}`. -/
theorem _root_.QSH.IsC1HolderChartBall.euclideanNorm_jacobian_transpose_le
    (h : IsC1HolderChartBall U α H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H) (hD : fderiv ℝ ψ 0 = 0)
    {y : Vec d} (hy : chartUnflatten Q i ψ y ∈ ball (0 : Vec d) ρ) (ξ : Vec d) :
    euclideanNorm ((chartUnflattenJacobian Q i ψ y)ᵀ *ᵥ ξ) ≤
      Real.sqrt (2 * (1 + d * (H * ε ^ (α : ℝ)) ^ 2)) * euclideanNorm ξ := by
  have hM : ∀ k, |shearSlope i ψ k (coordsExcept i y)| ≤ H * ε ^ (α : ℝ) := fun k =>
    h.abs_shearSlope_le hH0 hD k _ (h.coordsExcept_mem hy)
  have hsq := euclideanSq_chartUnflattenJacobian_transpose_mulVec_le h.2.1 hM ξ
  have hc0 : 0 ≤ 2 * (1 + d * (H * ε ^ (α : ℝ)) ^ 2) := by positivity
  unfold euclideanNorm
  rw [← Real.sqrt_mul hc0]
  exact Real.sqrt_le_sqrt hsq

end Chart

/-! ## The Caccioppoli inequality in integral form -/

/-- **The boundary Caccioppoli inequality** (p. 111, "testing the equation of `ũ` with
`(ũ − g̃)φ²`"), done in the `x` coordinates with `boundaryCaccioppoli_data` from `B_{R/2} ∩ U` to
`B_{R/4} ∩ U` (the region `B_{3R/4} ∩ U` star-shaped with respect to a ball): with `|∇g| ≤ M` on
`B_{R/2} ∩ U`,
`∫_{B_{R/4} ∩ U} |∇u − ∇g|² ≤ 2K_c (16 R⁻² ∫_{B_R ∩ U} |u − g|² + |B_R ∩ U| (ΛM)²)`. -/
theorem integral_caccioppoli (hd : 1 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {U : Set (Vec d)}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) {A : Mat d} (hAs : Aᵀ = A)
    (hA : HomogenizedMatrixBounds A Λ) {R : ℝ}
    (hR : 0 < R) {p : Vec d} (hp : ball p (3 * R / 4 / 8) ⊆ ball 0 (3 * R / 4) ∩ U)
    (hstar : ∀ y ∈ ball 0 (3 * R / 4) ∩ U, ∀ w ∈ ball p (3 * R / 4 / 8),
      segment ℝ w y ⊆ ball 0 (3 * R / 4) ∩ U)
    {u : Vec d → ℝ} {G : Vec d → Vec d} (hu : H1 (ball 0 R ∩ U) u G)
    (hdiv : HasWeakDivergence (ball 0 R ∩ U) (fun x => A.mulVec (G x)) (fun _ => 0))
    {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g)
    (hbc : VanishesOnFrontierWithin (ball 0 R) U (fun x => u x - g x)
      (fun x => G x - gradient g x))
    (hW0 : volume (ball (0 : Vec d) (R / 4) ∩ U) ≠ 0) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ ball (0 : Vec d) (R / 2) ∩ U, euclideanNorm (gradient g x) ≤ M) :
    ∫ x in ball (0 : Vec d) (R / 4) ∩ U, euclideanSq (G x - gradient g x) ≤
      2 * (2 * (256 * caccioppoliTestConstant d + 2 * caccioppoliTestConstant d ^ 2 +
          16384 * Λ)) *
        (16 / R ^ 2 * (∫ x in ball (0 : Vec d) R ∩ U, (u x - g x) ^ 2) +
          volume.real (ball (0 : Vec d) R ∩ U) * (Λ * M) ^ 2) := by
  set a := constantCoefficientField (Λ := Λ) A hAs (fun ξ => (hA ξ).1) (fun ξ => (hA ξ).2)
  set Kc := 2 * (256 * caccioppoliTestConstant d + 2 * caccioppoliTestConstant d ^ 2 +
    16384 * Λ) with hKc
  have hKc0 : 0 ≤ Kc := by
    have := caccioppoliTestConstant_nonneg d
    positivity
  have hρR : 3 * R / 4 ≤ R := by linarith
  have h2r : 2 * (R / 4) < 3 * R / 4 := by linarith
  have hcac := boundaryCaccioppoli_data hd hΛ hUo a hρR (by positivity) hp hstar hu hdiv hg hbc
    (by positivity) h2r hW0
  rw [show 2 * (R / 4) = R / 2 by ring] at hcac
  set B4 := ball (0 : Vec d) (R / 4) ∩ U with hB4
  set B2 := ball (0 : Vec d) (R / 2) ∩ U with hB2
  set B1 := ball (0 : Vec d) R ∩ U with hB1
  have hB2o : IsOpen B2 := (isOpen_ball_vitali 0 _).inter hUo
  have h42 : B4 ⊆ B2 := inter_subset_inter_left _ (ball_zero_subset_ball_zero (by linarith))
  have h21 : B2 ⊆ B1 := inter_subset_inter_left _ (ball_zero_subset_ball_zero (by linarith))
  have hB2t : volume B2 ≠ ⊤ := Lemma332.volume_ball_inter_ne_top _
  have hB1t : volume B1 ≠ ⊤ := Lemma332.volume_ball_inter_ne_top _
  have hB4t : volume B4 ≠ ⊤ := Lemma332.volume_ball_inter_ne_top _
  have hB20 : volume B2 ≠ 0 := fun h0 => hW0 (measure_mono_null h42 h0)
  -- the data term
  have hL : PDE.eLpMeanNormOn B2 2 (fun x => euclideanNorm ((a x).mulVec (gradient g x))) ≤
      ENNReal.ofReal (Λ * M) := by
    refine Lemma332.eLpMeanNormOn_le_ofReal_of_forall hB2o hB20 hB2t ?_ fun x hx => ?_
    · exact ((Real.continuous_sqrt.comp (by unfold euclideanSq dot; fun_prop)).comp
        ((continuous_const.matrix_mulVec
          (continuous_gradient_of_contDiff hg)))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (euclideanNorm_nonneg _)]
      exact (euclideanNorm_mulVec_le_of_bounds (by linarith) hAs hA _).trans
        (mul_le_mul_of_nonneg_left (hM x hx) (by linarith))
  set N := scalarRms volume B2 (fun x => u x - g x) with hN
  set k := Real.sqrt (volume.real B2 / volume.real B4 * Kc) with hk
  have hN0 : 0 ≤ N := scalarRms_nonneg _ _
  have hX0 : 0 ≤ (R / 4)⁻¹ * N := by positivity
  have hΛM : 0 ≤ Λ * M := by positivity
  have hcac' : ENNReal.ofReal (vectorRms volume B4 (fun x => G x - gradient g x)) ≤
      ENNReal.ofReal (k * ((R / 4)⁻¹ * N + Λ * M)) := by
    refine hcac.trans ?_
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_add hX0 hΛM]
    gcongr
  have hv := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hcac'
  have hv0 : 0 ≤ vectorRms volume B4 (fun x => G x - gradient g x) := Real.sqrt_nonneg _
  have hB4r : 0 < volume.real B4 := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hW0 hB4t
  have hB2r : volume.real B2 ≤ volume.real B1 := measureReal_mono h21 hB1t
  -- squares
  have hsq : vectorRms volume B4 (fun x => G x - gradient g x) ^ 2 ≤
      volume.real B2 / volume.real B4 * Kc * (2 * (((R / 4)⁻¹ * N) ^ 2 + (Λ * M) ^ 2)) := by
    have h1 := pow_le_pow_left₀ hv0 hv 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    nlinarith [sq_nonneg ((R / 4)⁻¹ * N - Λ * M)]
  have hNsq : volume.real B2 * N ^ 2 ≤ ∫ x in B1, (u x - g x) ^ 2 := by
    rw [← setIntegral_sq_eq_mul_scalarRms (ne_of_gt (lt_of_lt_of_le hB4r
      (measureReal_mono h42 hB2t)))]
    exact setIntegral_mono_set
      ((hu.1.sub (memLp_continuous_inter hUo hUb hg.continuous R)).integrable_sq)
      (Eventually.of_forall fun _ => sq_nonneg _) h21.eventuallyLE
  rw [setIntegral_euclideanSq_eq_mul_vectorRms hB4r.ne']
  calc volume.real B4 * vectorRms volume B4 (fun x => G x - gradient g x) ^ 2
      ≤ volume.real B4 * (volume.real B2 / volume.real B4 * Kc *
          (2 * (((R / 4)⁻¹ * N) ^ 2 + (Λ * M) ^ 2))) :=
        mul_le_mul_of_nonneg_left hsq hB4r.le
    _ = 2 * Kc * (16 / R ^ 2 * (volume.real B2 * N ^ 2) + volume.real B2 * (Λ * M) ^ 2) := by
        field_simp
        ring
    _ ≤ 2 * Kc * (16 / R ^ 2 * (∫ x in B1, (u x - g x) ^ 2) + volume.real B1 * (Λ * M) ^ 2) := by
        have := add_le_add (mul_le_mul_of_nonneg_left hNsq (by positivity : (0 : ℝ) ≤ 16 / R ^ 2))
          (mul_le_mul_of_nonneg_right hB2r (sq_nonneg (Λ * M)))
        exact mul_le_mul_of_nonneg_left this (by positivity)

/-! ## Step 3: the comparison estimate (3.133) -/

/-- The arithmetic of (3.128)-(3.133). -/
theorem step3_arith {Wd Wz Wgt E1 Gu Gg IG X V hh P R c Kc Dδ Kg Cp Λ : ℝ} (hR : 0 < R)
    (hc : 0 ≤ c) (hKc : 0 ≤ Kc) (hDδ : 0 ≤ Dδ) (hKg : 0 ≤ Kg) (hCp : 0 ≤ Cp) (hP : 0 ≤ P)
    (hX : 0 ≤ X) (hV : 0 ≤ V) (hhh : 0 ≤ hh)
    (h1 : Gg ≤ c * V * hh * P) (h2 : IG ≤ 2 * Kc * (16 / R ^ 2 * X + V * (Λ ^ 2 * hh)))
    (h3 : Gu ≤ c * (2 * IG + 2 * (V * hh))) (h4 : E1 ≤ Dδ * P * Gu + Kg * Gg)
    (h5 : Wz ≤ Cp * (R / 4) ^ 2 * (2 * E1 + 2 * Gg)) (h6 : Wgt ≤ c * V * hh * P * R ^ 2 / 64)
    (h7 : Wd ≤ 2 * Wz + 2 * Wgt) :
    Wd ≤ (16 * Cp * Dδ * c * Kc +
        (Cp / 4 * (4 * Dδ * c * Kc * Λ ^ 2 + 2 * Dδ * c + (Kg + 1) * c) + c / 32)) *
      P * (X + V * R ^ 2 * hh) := by
  have hGu : Gu ≤ 64 * c * Kc * (X / R ^ 2) + (4 * c * Kc * Λ ^ 2 + 2 * c) * (V * hh) := by
    calc Gu ≤ c * (2 * IG + 2 * (V * hh)) := h3
      _ ≤ c * (2 * (2 * Kc * (16 / R ^ 2 * X + V * (Λ ^ 2 * hh))) + 2 * (V * hh)) := by gcongr
      _ = _ := by ring
  have hE : E1 + Gg ≤ Dδ * P * (64 * c * Kc * (X / R ^ 2) +
      (4 * c * Kc * Λ ^ 2 + 2 * c) * (V * hh)) +
      (Kg + 1) * (c * V * hh * P) := by
    have a := mul_le_mul_of_nonneg_left hGu (mul_nonneg hDδ hP)
    have b := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ Kg + 1)
    nlinarith
  have hW : Wd ≤ Cp * R ^ 2 / 4 * (E1 + Gg) + 2 * Wgt := by
    have : 2 * Wz ≤ Cp * R ^ 2 / 4 * (E1 + Gg) := by
      calc 2 * Wz ≤ 2 * (Cp * (R / 4) ^ 2 * (2 * E1 + 2 * Gg)) := by linarith
        _ = Cp * R ^ 2 / 4 * (E1 + Gg) := by ring
    linarith
  have hW2 : Wd ≤ Cp * R ^ 2 / 4 * (Dδ * P * (64 * c * Kc * (X / R ^ 2) +
      (4 * c * Kc * Λ ^ 2 + 2 * c) * (V * hh)) + (Kg + 1) * (c * V * hh * P)) +
        2 * (c * V * hh * P * R ^ 2 / 64) := by
    have := mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ Cp * R ^ 2 / 4)
    linarith
  set k1 := 16 * Cp * Dδ * c * Kc with hk1def
  set k2 := Cp / 4 * (4 * Dδ * c * Kc * Λ ^ 2 + 2 * Dδ * c + (Kg + 1) * c) + c / 32 with hk2def
  have e : Cp * R ^ 2 / 4 * (Dδ * P * (64 * c * Kc * (X / R ^ 2) +
      (4 * c * Kc * Λ ^ 2 + 2 * c) * (V * hh)) + (Kg + 1) * (c * V * hh * P)) +
        2 * (c * V * hh * P * R ^ 2 / 64) = P * (k1 * X + k2 * (V * R ^ 2 * hh)) := by
    rw [hk1def, hk2def]
    field_simp
    ring
  rw [e] at hW2
  refine hW2.trans ?_
  have hk1 : 0 ≤ k1 := by positivity
  have hk2 : 0 ≤ k2 := by positivity
  have hY : 0 ≤ V * R ^ 2 * hh := by positivity
  have h' : (k1 + k2) * P * (X + V * R ^ 2 * hh) - P * (k1 * X + k2 * (V * R ^ 2 * hh)) =
      P * (k2 * X + k1 * (V * R ^ 2 * hh)) := by ring
  have : 0 ≤ P * (k2 * X + k1 * (V * R ^ 2 * hh)) := by positivity
  linarith

section Chart

variable {U : Set (Vec d)} {γ : ℝ≥0} {H ρ ε : ℝ} {Q : Mat d} {i : Fin d}
  {ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ}

/-- **The flattened coefficient near `0`** (p. 110, (3.126) and "the ellipticity of `b`
is dictated by `a`"): for `Ψ(y) ∈ B_{r'}`, `r' ≤ ρ`, with `δ` bounding the entries of
`b(y) − Q A Qᵀ` as in (3.126) and `dδ ≤ 1/2`: `b(y)` is symmetric,
`|ξ|²/2 ≤ ξ·b(y)ξ ≤ (Λ + 1/2)|ξ|²`, `|b(y)ξ| ≤ (Λ + 1/2)|ξ|` and
`|(QAQᵀ − b(y))ξ| ≤ dδ|ξ|`. -/
theorem coefficient_bounds (hch : IsC1HolderChartBall U γ H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H)
    (hD : fderiv ℝ ψ 0 = 0) {A : Mat d} {Λ : ℝ} (hΛ : 1 ≤ Λ) (hAs : Aᵀ = A)
    (hA : HomogenizedMatrixBounds A Λ) {r' δ : ℝ} (hr' : r' ≤ ρ) (hδ0 : 0 ≤ δ)
    (hδ4 : 2 * d ^ 2 * Λ * (1 + d * (H * r' ^ (γ : ℝ))) * (d * (H * r' ^ (γ : ℝ))) ≤ δ)
    (hdδ : (d : ℝ) * δ ≤ 1 / 2) {y : Vec d}
    (hy : chartUnflatten Q i ψ y ∈ ball (0 : Vec d) r') :
    (flattenedCoefficient Q i ψ (fun _ => A) y)ᵀ = flattenedCoefficient Q i ψ (fun _ => A) y ∧
    (∀ ξ, 1 / 2 * euclideanSq ξ ≤ dot ξ (flattenedCoefficient Q i ψ (fun _ => A) y *ᵥ ξ) ∧
      dot ξ (flattenedCoefficient Q i ψ (fun _ => A) y *ᵥ ξ) ≤ (Λ + 1 / 2) * euclideanSq ξ) ∧
    (∀ ξ, euclideanNorm (flattenedCoefficient Q i ψ (fun _ => A) y *ᵥ ξ) ≤
      (Λ + 1 / 2) * euclideanNorm ξ) ∧
    (∀ ξ, euclideanNorm ((Q * A * Qᵀ - flattenedCoefficient Q i ψ (fun _ => A) y) *ᵥ ξ) ≤
      d * δ * euclideanNorm ξ) := by
  have hbs := flattenedCoefficient_transpose (Q := Q) i ψ (fun _ => hAs) y
  have hbe : ∀ ξ, 1 / 2 * euclideanSq ξ ≤ dot ξ (flattenedCoefficient Q i ψ (fun _ => A) y *ᵥ ξ) ∧
      dot ξ (flattenedCoefficient Q i ψ (fun _ => A) y *ᵥ ξ) ≤ (Λ + 1 / 2) * euclideanSq ξ :=
    fun ξ => by
    obtain ⟨h1, h2⟩ := flattenedCoefficient_elliptic_of_chartBall hch hH0 hD hΛ hAs hA hr' hδ0
      hδ4 hy ξ
    have hξ := Lemma332.euclideanSq_nonneg' ξ
    constructor <;> nlinarith
  refine ⟨hbs, hbe, fun ξ => ?_, fun ξ => ?_⟩
  · refine euclideanNorm_mulVec_le_of_abs_dot_le hbs (by linarith) (fun v => ?_) ξ
    obtain ⟨h1, h2⟩ := hbe v
    have hv := Lemma332.euclideanSq_nonneg' v
    rw [abs_le]; constructor <;> nlinarith
  · have hAe : ∀ (x : Vec d) (a c : Fin d), |(fun _ : Vec d => A) x a c| ≤ Λ := fun _ a c =>
      abs_entry_le_of_bounds (by linarith) hAs hA a c
    have hent : ∀ a c, |(Q * A * Qᵀ - flattenedCoefficient Q i ψ (fun _ => A) y) a c| ≤ δ :=
      fun a c => by
      have := abs_flattenedCoefficient_sub_le_of_chartBall hch hH0 hD hAe hr' hy a c
      rw [Matrix.sub_apply, abs_sub_comm]
      exact this.trans hδ4
    have hAbs : (Q * A * Qᵀ)ᵀ = Q * A * Qᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hAs, Matrix.mul_assoc]
    have hsym : (Q * A * Qᵀ - flattenedCoefficient Q i ψ (fun _ => A) y)ᵀ =
        Q * A * Qᵀ - flattenedCoefficient Q i ψ (fun _ => A) y := by
      rw [Matrix.transpose_sub, hbs, hAbs]
    exact euclideanNorm_mulVec_le_of_abs_dot_le hsym (by positivity)
      (abs_dot_mulVec_le_of_abs_entry_le hδ0 hent) ξ

theorem homogenizedMatrixBounds_conj (hch : IsC1HolderChartBall U γ H 0 ρ Q i ψ ε) {A : Mat d}
    {Λ : ℝ} (hAs : Aᵀ = A) (hA : HomogenizedMatrixBounds A Λ) :
    (Q * A * Qᵀ)ᵀ = Q * A * Qᵀ ∧ HomogenizedMatrixBounds (Q * A * Qᵀ) Λ := by
  refine ⟨by simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hAs, Matrix.mul_assoc],
    fun ξ => ?_⟩
  obtain ⟨e1, e2⟩ := dot_mul_mul_transpose_mulVec hch.2.1 A ξ
  rw [e1, ← e2]; exact hA _

/-- **The two Dirichlet problems (3.128), (3.130) on `E_{R/8}`**, from `flat_comparison`, and
the zero trace of `w̃` on the flat part (from `w̃ − ũ + g̃ ∈ H¹₀(E_{R/8})` and `ũ = g̃` there). -/
theorem step3_solution {Λ : ℝ} (hΛ : 1 ≤ Λ) (hUo : IsOpen U) (h0 : (0 : Vec d) ∈ frontier U)
    (hch : IsC1HolderChartBall U γ H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H) (hD : fderiv ℝ ψ 0 = 0)
    {A : Mat d} (hAs : Aᵀ = A) (hA : HomogenizedMatrixBounds A Λ) {R δ : ℝ} (hR : 0 < R)
    (hRρ : 2 * R ≤ ρ) (hHR : H * R ^ (γ : ℝ) ≤ 1) (hδ0 : 0 ≤ δ)
    (hδ4 : 2 * d ^ 2 * Λ * (1 + d * (H * (R / 4) ^ (γ : ℝ))) * (d * (H * (R / 4) ^ (γ : ℝ))) ≤ δ)
    (hdδ : (d : ℝ) * δ ≤ 1 / 2) {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g) {S : ℝ}
    (hgS : ∀ x ∈ ball (0 : Vec d) (R / 4) ∩ U, euclideanNorm (gradient g x) ≤ S)
    {u : Vec d → ℝ} {G : Vec d → Vec d} (hu : H1 (ball 0 R ∩ U) u G)
    (hdiv : HasWeakDivergence (ball 0 R ∩ U) (fun x => A.mulVec (G x)) (fun _ => 0))
    (hbc : VanishesOnFrontierWithin (ball 0 R) U (fun x => u x - g x)
      (fun x => G x - gradient g x)) :
    ∃ (w : Vec d → ℝ) (Gw : Vec d → Vec d),
      H1 (ball 0 (R / 8) ∩ {y | 0 < y i}) w Gw ∧
      HasWeakDivergence (ball 0 (R / 8) ∩ {y | 0 < y i}) (fun y => (Q * A * Qᵀ).mulVec (Gw y))
        (fun _ => 0) ∧
      VanishesOnFrontierWithin (ball 0 (R / 8)) {y | 0 < y i} w Gw ∧
      H01 (ball 0 (R / 8) ∩ {y | 0 < y i})
        (fun y => w y - u (chartUnflatten Q i ψ y) + g (chartUnflatten Q i ψ y))
        (fun y => Gw y - (chartUnflattenJacobian Q i ψ y)ᵀ *ᵥ G (chartUnflatten Q i ψ y) +
          (chartUnflattenJacobian Q i ψ y)ᵀ *ᵥ gradient g (chartUnflatten Q i ψ y)) ∧
      (∫ y in ball 0 (R / 8) ∩ {y | 0 < y i},
          euclideanSq (Gw y - (chartUnflattenJacobian Q i ψ y)ᵀ *ᵥ G (chartUnflatten Q i ψ y))) ≤
        4 * (d * δ) ^ 2 * (∫ y in ball 0 (R / 8) ∩ {y | 0 < y i},
          euclideanSq ((chartUnflattenJacobian Q i ψ y)ᵀ *ᵥ G (chartUnflatten Q i ψ y))) +
        (4 * (d * δ) ^ 2 + 2) * (2 * (1 + (Λ + 1 / 2) ^ 2 / (1 / 2) ^ 2)) *
          (∫ y in ball 0 (R / 8) ∩ {y | 0 < y i},
            euclideanSq ((chartUnflattenJacobian Q i ψ y)ᵀ *ᵥ
              gradient g (chartUnflatten Q i ψ y))) := by
  have hR4ρ : R / 4 ≤ ρ := by linarith
  have hrpow : ∀ s : ℝ, 0 ≤ s → s ≤ R → H * s ^ (γ : ℝ) ≤ 1 := fun s hs hsR =>
    le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs hsR γ.2) hH0) hHR
  have hEO : ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i} ⊆
      chartUnflatten Q i ψ ⁻¹' ball (0 : Vec d) (R / 4) ∩ {y | 0 < y i} := by
    have := hch.halfBall_subset_preimage hH0 hUo h0 hD (s := R / 4) (by positivity) hR4ρ
      (hrpow _ (by positivity) (by linarith))
    rwa [show R / 4 / 2 = R / 8 by ring] at this
  have hEΨ : ∀ y ∈ ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i},
      chartUnflatten Q i ψ y ∈ ball (0 : Vec d) (R / 4) := fun y hy => (hEO hy).1
  have hB4B1 : ball (0 : Vec d) (R / 4) ∩ U ⊆ ball 0 R ∩ U :=
    inter_subset_inter_left _ (ball_zero_subset_ball_zero (by linarith))
  have hu4 := hu.mono hB4B1
  have huE := (hch.H1_comp_chartUnflatten hH0 hD hUo hR4ρ hu4).mono hEO
  have hdivE := ((hch.flattened_equation hUo hR4ρ (A := fun _ => A) hu4.2.2
    (hdiv.mono' hB4B1)).2).mono' hEO
  have hg4 : H1 (ball (0 : Vec d) (R / 4) ∩ U) g (gradient g) :=
    Lemma332.h1_of_contDiff ((isOpen_ball_vitali 0 _).inter hUo)
      ((isBounded_ball 0 _).subset inter_subset_left) hg hgS
  have hgE := (hch.H1_comp_chartUnflatten hH0 hD hUo hR4ρ hg4).mono hEO
  have hcb := fun y hy => coefficient_bounds hch hH0 hD hΛ hAs hA hR4ρ hδ0 hδ4 hdδ (hEΨ y hy)
  obtain ⟨hAbs, hAbB⟩ := homogenizedMatrixBounds_conj hch hAs hA
  obtain ⟨w, Gw, hw, hwdiv, hz, hen⟩ := flat_comparison (isOpen_halfBall i (R / 8))
    ((isBounded_ball (0 : Vec d) (R / 8)).subset inter_subset_left) (lam := 1 / 2)
    (Λb := Λ + 1 / 2) (by norm_num) (by linarith)
    (fun a c => (measurable_flattenedCoefficient Q i ψ A a c).aestronglyMeasurable)
    (fun y hy => (hcb y hy).1) (fun y hy => (hcb y hy).2.1) (fun y hy => (hcb y hy).2.2.1)
    hΛ hAbs hAbB (δ := d * δ) (by positivity) (fun y hy => (hcb y hy).2.2.2) huE hdivE hgE
  refine ⟨w, Gw, hw, hwdiv, ?_, hz, hen⟩
  have hv1 := vanishes_of_H01 i hz
  have hv2 := hch.vanishes_comp hH0 hUo h0 hD (R := R) (s := R / 8) (by positivity)
    (by linarith) (by linarith) (hrpow _ (by positivity) (by linarith)) hbc
  have hv := vanishes_add hv1 hv2
  convert hv using 1
  · funext y; ring
  · funext y; rw [Matrix.mulVec_sub]; abel

/-- `Ψ(E_{R/8}) ⊆ B_{R/4} ∩ U` for `2R ≤ ρ` and `H R^γ ≤ 1`. -/
theorem chartUnflatten_mem_quarter (hch : IsC1HolderChartBall U γ H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H)
    (hUo : IsOpen U) (h0 : (0 : Vec d) ∈ frontier U) (hD : fderiv ℝ ψ 0 = 0) {R : ℝ}
    (hR : 0 < R) (hRρ : 2 * R ≤ ρ) (hHR : H * R ^ (γ : ℝ) ≤ 1) {y : Vec d}
    (hy : y ∈ ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i}) :
    chartUnflatten Q i ψ y ∈ ball (0 : Vec d) (R / 4) ∩ U := by
  have hH8 : H * (R / 8) ^ (γ : ℝ) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) γ.2)
      hH0) hHR
  have := hch.chartUnflatten_mem_of_halfBall hH0 hUo h0 hD (s := R / 8) (by positivity)
    (by linarith) hH8 hy
  rwa [show 2 * (R / 8) = R / 4 by ring] at this

theorem volume_halfBall_eighth_le (hch : IsC1HolderChartBall U γ H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H)
    (hUo : IsOpen U) (h0 : (0 : Vec d) ∈ frontier U) (hD : fderiv ℝ ψ 0 = 0) {R : ℝ}
    (hR : 0 < R) (hRρ : 2 * R ≤ ρ) (hHR : H * R ^ (γ : ℝ) ≤ 1) :
    volume.real (ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i}) ≤
      volume.real (ball (0 : Vec d) R ∩ U) := by
  have hR4ρ : R / 4 ≤ ρ := by linarith
  have hEO : ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i} ⊆
      chartUnflatten Q i ψ ⁻¹' ball (0 : Vec d) (R / 4) ∩ {y | 0 < y i} := fun y hy =>
    ⟨(chartUnflatten_mem_quarter hch hH0 hUo h0 hD hR hRρ hHR hy).1, hy.2⟩
  have hO4vol := hch.volume_preimage hUo hR4ρ
  have h1 : volume.real (ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i}) ≤
      volume.real (chartUnflatten Q i ψ ⁻¹' ball (0 : Vec d) (R / 4) ∩ {y | 0 < y i}) :=
    measureReal_mono hEO (by rw [hO4vol]; exact Lemma332.volume_ball_inter_ne_top _)
  rw [measureReal_def (s := chartUnflatten Q i ψ ⁻¹' ball (0 : Vec d) (R / 4) ∩ {y | 0 < y i}),
    hO4vol, ← measureReal_def] at h1
  exact h1.trans (measureReal_mono (inter_subset_inter_left _ (ball_zero_subset_ball_zero
    (by linarith))) (Lemma332.volume_ball_inter_ne_top _))

theorem volume_halfBall_ne_top' (i : Fin d) (s : ℝ) :
    volume (ball (0 : Vec d) s ∩ {y | 0 < y i}) ≠ ⊤ :=
  ne_top_of_le_ne_top (volume_ball_ne_top' 0 s) (measure_mono inter_subset_left)

/-- **(3.127) integrated**: `∫_{E_{R/8}} |∇g̃|² ≤ c_Ψ² |B_R ∩ U| h² R^{2γ}` when
`|∇g| ≤ h R^γ` on `B_R ∩ U`. -/
theorem bound_Gg (hch : IsC1HolderChartBall U γ H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H)
    (hUo : IsOpen U) (h0 : (0 : Vec d) ∈ frontier U) (hD : fderiv ℝ ψ 0 = 0) {R : ℝ}
    (hR : 0 < R) (hRρ : 2 * R ≤ ρ) (hHR : H * R ^ (γ : ℝ) ≤ 1) {g : Vec d → ℝ}
    {h : ℝ}
    (hgM : ∀ x ∈ ball (0 : Vec d) R ∩ U, euclideanNorm (gradient g x) ≤ h * R ^ (γ : ℝ)) :
    (∫ y in ball 0 (R / 8) ∩ {y | 0 < y i},
        euclideanSq ((chartUnflattenJacobian Q i ψ y)ᵀ *ᵥ gradient g (chartUnflatten Q i ψ y))) ≤
      2 * (1 + d * (H * ε ^ (γ : ℝ)) ^ 2) * volume.real (ball (0 : Vec d) R ∩ U) * h ^ 2 *
        (R ^ (γ : ℝ)) ^ 2 := by
  set c := 2 * (1 + d * (H * ε ^ (γ : ℝ)) ^ 2) with hc
  have hc0 : 0 ≤ c := by positivity
  have hRγ0 : 0 ≤ R ^ (γ : ℝ) := Real.rpow_nonneg hR.le _
  have hpt : ∀ y ∈ ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i},
      |euclideanSq ((chartUnflattenJacobian Q i ψ y)ᵀ *ᵥ gradient g (chartUnflatten Q i ψ y))| ≤
        c * h ^ 2 * (R ^ (γ : ℝ)) ^ 2 := fun y hy => by
    have hΨ := chartUnflatten_mem_quarter hch hH0 hUo h0 hD hR hRρ hHR hy
    have hρ : chartUnflatten Q i ψ y ∈ ball (0 : Vec d) ρ :=
      ball_zero_subset_ball_zero (by linarith) hΨ.1
    have h1 := hch.euclideanNorm_jacobian_transpose_le hH0 hD hρ
      (gradient g (chartUnflatten Q i ψ y))
    have h2 := hgM _ ⟨ball_zero_subset_ball_zero (by linarith) hΨ.1, hΨ.2⟩
    have h3 : euclideanNorm ((chartUnflattenJacobian Q i ψ y)ᵀ *ᵥ
        gradient g (chartUnflatten Q i ψ y)) ≤ Real.sqrt c * (h * R ^ (γ : ℝ)) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
    rw [abs_of_nonneg (Lemma332.euclideanSq_nonneg' _), ← sq_euclideanNorm]
    calc _ ≤ (Real.sqrt c * (h * R ^ (γ : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
      _ = c * h ^ 2 * (R ^ (γ : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hc0]; ring
  refine (setIntegral_le_mul_volume (volume_halfBall_ne_top' i _) hpt).trans ?_
  have hV := volume_halfBall_eighth_le hch hH0 hUo h0 hD hR hRρ hHR (i := i)
  calc c * h ^ 2 * (R ^ (γ : ℝ)) ^ 2 * volume.real (ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i})
      ≤ c * h ^ 2 * (R ^ (γ : ℝ)) ^ 2 * volume.real (ball (0 : Vec d) R ∩ U) :=
        mul_le_mul_of_nonneg_left hV (by positivity)
    _ = _ := by ring

/-- **The size of `g̃` integrated**: `∫_{E_{R/8}} g̃² ≤ c_Ψ² |B_R ∩ U| h² R^{2γ} R²/64`. -/
theorem bound_gt (hch : IsC1HolderChartBall U γ H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H)
    (hUo : IsOpen U) (h0 : (0 : Vec d) ∈ frontier U) (hD : fderiv ℝ ψ 0 = 0) {R : ℝ}
    (hR : 0 < R) (hRρ : 2 * R ≤ ρ) (hHR : H * R ^ (γ : ℝ) ≤ 1) {g : Vec d → ℝ}
    (hg : ContDiff ℝ 1 g) (hg00 : g 0 = 0) (hg0 : gradient g 0 = 0) {h : ℝ} (hh : 0 ≤ h)
    (hgM : ∀ x ∈ ball (0 : Vec d) R ∩ U, euclideanNorm (gradient g x) ≤ h * R ^ (γ : ℝ)) :
    (∫ y in ball 0 (R / 8) ∩ {y | 0 < y i}, g (chartUnflatten Q i ψ y) ^ 2) ≤
      2 * (1 + d * (H * ε ^ (γ : ℝ)) ^ 2) * volume.real (ball (0 : Vec d) R ∩ U) * h ^ 2 *
        (R ^ (γ : ℝ)) ^ 2 * R ^ 2 / 64 := by
  set c := 2 * (1 + d * (H * ε ^ (γ : ℝ)) ^ 2) with hc
  have hc0 : 0 ≤ c := by positivity
  have hRγ0 : 0 ≤ R ^ (γ : ℝ) := Real.rpow_nonneg hR.le _
  have hH8 : H * (R / 8) ^ (γ : ℝ) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) γ.2)
      hH0) hHR
  have hpt : ∀ y ∈ ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i},
      |g (chartUnflatten Q i ψ y) ^ 2| ≤ c * h ^ 2 * (R ^ (γ : ℝ)) ^ 2 * R ^ 2 / 64 := by
    intro y hy
    have h1 := hch.abs_comp_le hH0 hUo h0 hD (hg.differentiable one_ne_zero) hg00 hg0
      (s := R / 8) (M := h * R ^ (γ : ℝ)) (by positivity) (by linarith) hH8 (by positivity)
      (fun x hx => hgM x ⟨ball_zero_subset_ball_zero (by linarith) hx.1, hx.2⟩) hy
    have hy0 : euclideanNorm y < R / 8 := by
      have : euclideanNorm (y - 0) < R / 8 := hy.1
      rwa [sub_zero] at this
    have h2 : |g (chartUnflatten Q i ψ y)| ≤ R / 8 * (Real.sqrt c * (h * R ^ (γ : ℝ))) :=
      h1.trans (mul_le_mul_of_nonneg_right hy0.le (by positivity))
    rw [abs_pow, ← sq_abs]
    rw [sq_abs]
    calc |g (chartUnflatten Q i ψ y)| ^ 2 ≤ (R / 8 * (Real.sqrt c * (h * R ^ (γ : ℝ)))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h2 2
      _ = c * h ^ 2 * (R ^ (γ : ℝ)) ^ 2 * R ^ 2 / 64 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hc0]; ring
  refine (setIntegral_le_mul_volume (volume_halfBall_ne_top' i _) hpt).trans ?_
  have hV := volume_halfBall_eighth_le hch hH0 hUo h0 hD hR hRρ hHR (i := i)
  calc c * h ^ 2 * (R ^ (γ : ℝ)) ^ 2 * R ^ 2 / 64 *
        volume.real (ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i})
      ≤ c * h ^ 2 * (R ^ (γ : ℝ)) ^ 2 * R ^ 2 / 64 * volume.real (ball (0 : Vec d) R ∩ U) :=
        mul_le_mul_of_nonneg_left hV (by positivity)
    _ = _ := by ring

/-- **The energy of `ũ` on `E_{R/8}`** from the Caccioppoli inequality in the `x` coordinates:
`∫_{E_{R/8}} |∇ũ|² ≤ c_Ψ² (2 ∫_{B_{R/4} ∩ U} |∇u − ∇g|² + 2 |B_R ∩ U| h²)` (`Ψ` preserves
volume, `|DΨᵀ| ≤ c_Ψ`, `|∇g| ≤ h R^γ ≤ h` on `B_R ∩ U`). -/
theorem bound_Gu (hch : IsC1HolderChartBall U γ H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H)
    (hUo : IsOpen U) (h0 : (0 : Vec d) ∈ frontier U) (hD : fderiv ℝ ψ 0 = 0) {R : ℝ}
    (hR : 0 < R) (hRρ : 2 * R ≤ ρ) (hR1 : R ≤ 1) (hHR : H * R ^ (γ : ℝ) ≤ 1)
    {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g) {h : ℝ} (hh : 0 ≤ h)
    (hgM : ∀ x ∈ ball (0 : Vec d) R ∩ U, euclideanNorm (gradient g x) ≤ h * R ^ (γ : ℝ))
    {u : Vec d → ℝ} {G : Vec d → Vec d} (hu : H1 (ball 0 R ∩ U) u G) :
    (∫ y in ball 0 (R / 8) ∩ {y | 0 < y i},
        euclideanSq ((chartUnflattenJacobian Q i ψ y)ᵀ *ᵥ G (chartUnflatten Q i ψ y))) ≤
      2 * (1 + d * (H * ε ^ (γ : ℝ)) ^ 2) *
        (2 * (∫ x in ball (0 : Vec d) (R / 4) ∩ U, euclideanSq (G x - gradient g x)) +
          2 * (volume.real (ball (0 : Vec d) R ∩ U) * h ^ 2)) := by
  set c := 2 * (1 + d * (H * ε ^ (γ : ℝ)) ^ 2) with hc
  have hc0 : 0 ≤ c := by positivity
  have hR4ρ : R / 4 ≤ ρ := by linarith
  set E := ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i} with hE
  set B4 := ball (0 : Vec d) (R / 4) ∩ U with hB4
  set O4 := chartUnflatten Q i ψ ⁻¹' ball (0 : Vec d) (R / 4) ∩ {y | 0 < y i} with hO4
  have hEO : E ⊆ O4 := fun y hy =>
    ⟨(chartUnflatten_mem_quarter hch hH0 hUo h0 hD hR hRρ hHR hy).1, hy.2⟩
  have hB4B1 : B4 ⊆ ball 0 R ∩ U :=
    inter_subset_inter_left _ (ball_zero_subset_ball_zero (by linarith))
  have hu4 := hu.mono hB4B1
  have hGO := hch.memLp_comp_vec hUo hR4ρ hu4.2.1
  have hGE := hGO.mono_measure (Measure.restrict_mono hEO le_rfl)
  have hJ : ∀ y ∈ E, ∀ ξ, euclideanNorm ((chartUnflattenJacobian Q i ψ y)ᵀ *ᵥ ξ) ≤
      Real.sqrt c * euclideanNorm ξ := fun y hy ξ =>
    hch.euclideanNorm_jacobian_transpose_le hH0 hD (ball_zero_subset_ball_zero hR4ρ
      (chartUnflatten_mem_quarter hch hH0 hUo h0 hD hR hRρ hHR hy).1) ξ
  have huE := (hch.H1_comp_chartUnflatten hH0 hD hUo hR4ρ hu4).mono hEO
  have h1 := integral_euclideanSq_mulVec_le (isOpen_halfBall i (R / 8)).measurableSet hJ hGE
    huE.2.1
  rw [Real.sq_sqrt hc0] at h1
  have h2 : (∫ y in E, euclideanSq (G (chartUnflatten Q i ψ y))) ≤
      ∫ y in O4, euclideanSq (G (chartUnflatten Q i ψ y)) :=
    setIntegral_mono_set (integrable_euclideanSq_of_memLp hGO)
      (Eventually.of_forall fun _ => Lemma332.euclideanSq_nonneg' _) hEO.eventuallyLE
  have h3 : (∫ y in O4, euclideanSq (G (chartUnflatten Q i ψ y))) =
      ∫ x in B4, euclideanSq (G x) :=
    hch.integral_comp_chartUnflatten hUo hR4ρ (F := fun x => euclideanSq (G x))
      (integrable_euclideanSq_of_memLp hu4.2.1).aestronglyMeasurable
  have hgB4 : ∀ x ∈ B4, euclideanNorm (gradient g x) ≤ h := fun x hx =>
    (hgM x (hB4B1 hx)).trans (mul_le_of_le_one_right hh (Real.rpow_le_one hR.le hR1 γ.2))
  have hg4 : H1 B4 g (gradient g) := Lemma332.h1_of_contDiff ((isOpen_ball_vitali 0 _).inter hUo)
    ((isBounded_ball 0 _).subset inter_subset_left) hg hgB4
  have h4 : (∫ x in B4, euclideanSq (G x)) ≤
      2 * (∫ x in B4, euclideanSq (G x - gradient g x)) +
        2 * (∫ x in B4, euclideanSq (gradient g x)) :=
    setIntegral_le_two_add (integrable_euclideanSq_of_memLp hu4.2.1)
      (integrable_euclideanSq_of_memLp (hu4.2.1.sub hg4.2.1))
      (integrable_euclideanSq_of_memLp hg4.2.1) fun x => by
        have := euclideanSq_add_le_two (G x - gradient g x) (gradient g x)
        rwa [sub_add_cancel] at this
  have h5 : (∫ x in B4, euclideanSq (gradient g x)) ≤
      volume.real (ball (0 : Vec d) R ∩ U) * h ^ 2 := by
    refine (setIntegral_le_mul_volume (Lemma332.volume_ball_inter_ne_top _)
      (M := h ^ 2) fun x hx => ?_).trans ?_
    · rw [abs_of_nonneg (Lemma332.euclideanSq_nonneg' _), ← sq_euclideanNorm]
      exact pow_le_pow_left₀ (euclideanNorm_nonneg _) (hgB4 x hx) 2
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (measureReal_mono hB4B1
        (Lemma332.volume_ball_inter_ne_top _)) (sq_nonneg _)
  calc _ ≤ c * ∫ y in E, euclideanSq (G (chartUnflatten Q i ψ y)) := h1
    _ ≤ c * ∫ x in B4, euclideanSq (G x) := by rw [← h3]; exact mul_le_mul_of_nonneg_left h2 hc0
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (h4.trans ?_) hc0
        linarith

/-- The size of `dδ` in (3.126): `dδ ≤ κ R^γ` with `κ = d · 2d²Λ(1 + d)dH`. -/
theorem delta_scalar {D δ Λ H Rγ Y : ℝ} (hD0 : 0 ≤ D) (hΛ : 1 ≤ Λ) (hH0 : 0 ≤ H)
    (hRγ0 : 0 ≤ Rγ) (hHR : H * Rγ ≤ 1)
    (hδ : δ = 2 * D ^ 2 * Λ * (1 + D * (H * Rγ)) * (D * (H * Rγ))) (hdδ : D * δ ≤ 1 / 2)
    (hY : 0 ≤ Y) :
    4 * (D * δ) ^ 2 ≤ 4 * (D * (2 * D ^ 2 * Λ * (1 + D) * (D * H))) ^ 2 * Rγ ^ 2 ∧
      (4 * (D * δ) ^ 2 + 2) * Y ≤ 3 * Y := by
  have hHRγ0 : 0 ≤ H * Rγ := mul_nonneg hH0 hRγ0
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hdδ0 : 0 ≤ D * δ := mul_nonneg hD0 hδ0
  constructor
  · have hle : D * δ ≤ D * (2 * D ^ 2 * Λ * (1 + D) * (D * H)) * Rγ := by
      rw [hδ]
      have h1' : 1 + D * (H * Rγ) ≤ 1 + D := by
        have := mul_le_mul_of_nonneg_left hHR hD0
        linarith
      calc D * (2 * D ^ 2 * Λ * (1 + D * (H * Rγ)) * (D * (H * Rγ)))
          ≤ D * (2 * D ^ 2 * Λ * (1 + D) * (D * (H * Rγ))) := by gcongr
        _ = _ := by ring
    calc 4 * (D * δ) ^ 2 ≤ 4 * (D * (2 * D ^ 2 * Λ * (1 + D) * (D * H)) * Rγ) ^ 2 := by gcongr
      _ = _ := by ring
  · have : 4 * (D * δ) ^ 2 ≤ 1 := by nlinarith
    nlinarith

/-- **Poincaré's inequality for `w̃ − ũ + g̃ ∈ H¹₀`** (AKM (3.132)), split as
`w̃ − ũ = (w̃ − ũ + g̃) − g̃`. -/
theorem step3_poincare [NeZero d] {E : Set (Vec d)} {R : ℝ} (hR : 0 < R)
    (hcube : E ⊆ cube 0 R) {w ut gt : Vec d → ℝ} {Gw Gu Gg : Vec d → Vec d} (hw : H1 E w Gw)
    (hu : H1 E ut Gu) (hg : H1 E gt Gg)
    (hz : H01 E (fun y => w y - ut y + gt y) (fun y => Gw y - Gu y + Gg y)) :
    (∫ y in E, (w y - ut y) ^ 2) ≤
      2 * (testPoincareConstant d * R ^ 2 * (2 * (∫ y in E, euclideanSq (Gw y - Gu y)) +
        2 * (∫ y in E, euclideanSq (Gg y)))) + 2 * (∫ y in E, gt y ^ 2) := by
  have h5a := setIntegral_sq_le_of_H01 (0 : Vec d) hR hcube hz
  have h5b : (∫ y in E, euclideanSq (Gw y - Gu y + Gg y)) ≤
      2 * (∫ y in E, euclideanSq (Gw y - Gu y)) + 2 * (∫ y in E, euclideanSq (Gg y)) :=
    setIntegral_le_two_add (integrable_euclideanSq_of_memLp hz.2.1)
      (integrable_euclideanSq_of_memLp (hw.2.1.sub hu.2.1))
      (integrable_euclideanSq_of_memLp hg.2.1) fun y => euclideanSq_add_le_two _ _
  have h5 := h5a.trans (mul_le_mul_of_nonneg_left h5b
    (mul_nonneg (testPoincareConstant_nonneg d) (sq_nonneg R)))
  have h7 : (∫ y in E, (w y - ut y) ^ 2) ≤
      2 * (∫ y in E, (w y - ut y + gt y) ^ 2) + 2 * (∫ y in E, gt y ^ 2) :=
    setIntegral_le_two_add (hw.1.sub hu.1).integrable_sq hz.1.integrable_sq
      hg.1.integrable_sq fun y => by nlinarith [sq_nonneg (w y - ut y + 2 * gt y)]
  linarith

/-- **Step 3 of the proof of Lemma 3.29** (pp. 110–111, (3.128)-(3.133)) in a chart ball at
`0 ∈ ∂U` with `∇ψ(0) = 0`: for `R` below the chart scale, `g` with `g(0) = 0`, `∇g(0) = 0` and
`|∇g| ≤ h R^γ` on `B_R ∩ U`, and `u` as in (3.118), there is an `ā`-harmonic `w̃ ∈ H¹(E_{R/8})`,
`ā = Q A Qᵀ`, vanishing on the flat part of `∂E_{R/8}`, with
`∫_{E_{R/8}} |w̃ − ũ|² ≤ K R^{2γ} (∫_{B_R ∩ U} |u − g|² + |B_R ∩ U| R² h²)`, `ũ = u ∘ Ψ`.
The Caccioppoli step is done in the `x` coordinates (`integral_caccioppoli`) and transported by
the volume-preserving `Ψ`; Poincaré's inequality is `setIntegral_sq_le_of_H01` on a cube
containing `E_{R/8}`. `K` depends on `d`, `Λ` and the chart (`H`, `ε`), not on `U`: it is chosen
before `U` and the chart ball. -/
theorem step3_uniform (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) (hH0 : 0 ≤ H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {U : Set (Vec d)} {ρ : ℝ} {Q : Mat d} {i : Fin d}
      {ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ}, IsOpen U → Bornology.IsBounded U →
      (0 : Vec d) ∈ frontier U → IsC1HolderChartBall U γ H 0 ρ Q i ψ ε → fderiv ℝ ψ 0 = 0 →
    ∀ A : Mat d, Aᵀ = A → HomogenizedMatrixBounds A Λ →
    ∀ R : ℝ, 0 < R → 2 * R ≤ ρ → R ≤ 1 → H * R ^ (γ : ℝ) ≤ 1 →
      d * (2 * d ^ 2 * Λ * (1 + d * (H * R ^ (γ : ℝ))) * (d * (H * R ^ (γ : ℝ)))) ≤ 1 / 2 →
    ∀ p : Vec d, ball p (3 * R / 4 / 8) ⊆ ball 0 (3 * R / 4) ∩ U →
      (∀ y ∈ ball 0 (3 * R / 4) ∩ U, ∀ w ∈ ball p (3 * R / 4 / 8),
        segment ℝ w y ⊆ ball 0 (3 * R / 4) ∩ U) →
    ∀ g : Vec d → ℝ, ContDiff ℝ 1 g → g 0 = 0 → gradient g 0 = 0 →
    ∀ h : ℝ, 0 ≤ h →
      (∀ x ∈ ball (0 : Vec d) R ∩ U, euclideanNorm (gradient g x) ≤ h * R ^ (γ : ℝ)) →
    ∀ (u : Vec d → ℝ) (G : Vec d → Vec d), H1 (ball 0 R ∩ U) u G →
      HasWeakDivergence (ball 0 R ∩ U) (fun x => A.mulVec (G x)) (fun _ => 0) →
      VanishesOnFrontierWithin (ball 0 R) U (fun x => u x - g x) (fun x => G x - gradient g x) →
    ∃ (w : Vec d → ℝ) (Gw : Vec d → Vec d),
      H1 (ball 0 (R / 8) ∩ {y | 0 < y i}) w Gw ∧
      HasWeakDivergence (ball 0 (R / 8) ∩ {y | 0 < y i}) (fun y => (Q * A * Qᵀ).mulVec (Gw y))
        (fun _ => 0) ∧
      VanishesOnFrontierWithin (ball 0 (R / 8)) {y | 0 < y i} w Gw ∧
      (∫ y in ball 0 (R / 8) ∩ {y | 0 < y i}, (w y - u (chartUnflatten Q i ψ y)) ^ 2) ≤
        K * (R ^ (γ : ℝ)) ^ 2 * ((∫ x in ball 0 R ∩ U, (u x - g x) ^ 2) +
          volume.real (ball (0 : Vec d) R ∩ U) * R ^ 2 * h ^ 2) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * (1 + d * (H * ε ^ (γ : ℝ)) ^ 2) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = 2 * (256 * caccioppoliTestConstant d +
    2 * caccioppoliTestConstant d ^ 2 + 16384 * Λ) := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by
    have := caccioppoliTestConstant_nonneg d
    rw [hKc]; positivity
  obtain ⟨Cp, hCp⟩ : ∃ Cp : ℝ, Cp = testPoincareConstant d := ⟨_, rfl⟩
  have hCp0 : 0 ≤ Cp := hCp ▸ testPoincareConstant_nonneg d
  obtain ⟨Kg, hKg⟩ : ∃ Kg : ℝ, Kg = 3 * (2 * (1 + (Λ + 1 / 2) ^ 2 / (1 / 2) ^ 2)) := ⟨_, rfl⟩
  have hKg0 : 0 ≤ Kg := by rw [hKg]; positivity
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = d * (2 * d ^ 2 * Λ * (1 + d) * (d * H)) := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  obtain ⟨Dδ, hDδ⟩ : ∃ Dδ : ℝ, Dδ = 4 * κ ^ 2 := ⟨_, rfl⟩
  have hDδ0 : 0 ≤ Dδ := by rw [hDδ]; positivity
  refine ⟨16 * Cp * Dδ * c * Kc +
    (Cp / 4 * (4 * Dδ * c * Kc * Λ ^ 2 + 2 * Dδ * c + (Kg + 1) * c) + c / 32), by positivity, ?_⟩
  intro U ρ Q i ψ hUo hUb h0 hch hD A hAs hA R hR hRρ hR1 hHR hδR p hp hstar g hg hg00 hg0 h hh hgM u G hu hdiv hbc
  have hRγ0 : 0 ≤ R ^ (γ : ℝ) := Real.rpow_nonneg hR.le _
  have hRγ1 : R ^ (γ : ℝ) ≤ 1 := Real.rpow_le_one hR.le hR1 γ.2
  have hP1 : (R ^ (γ : ℝ)) ^ 2 ≤ 1 := pow_le_one₀ hRγ0 hRγ1
  have hR4ρ : R / 4 ≤ ρ := by linarith
  have hHRγ0 : 0 ≤ H * R ^ (γ : ℝ) := mul_nonneg hH0 hRγ0
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ,
    δ = 2 * d ^ 2 * Λ * (1 + d * (H * R ^ (γ : ℝ))) * (d * (H * R ^ (γ : ℝ))) := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hδ4 : 2 * d ^ 2 * Λ * (1 + d * (H * (R / 4) ^ (γ : ℝ))) * (d * (H * (R / 4) ^ (γ : ℝ))) ≤
      δ := by
    have h1 : H * (R / 4) ^ (γ : ℝ) ≤ H * R ^ (γ : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) γ.2) hH0
    have h0' : 0 ≤ H * (R / 4) ^ (γ : ℝ) := by positivity
    rw [hδ]
    gcongr
  have hdδ : (d : ℝ) * δ ≤ 1 / 2 := by rw [hδ]; exact hδR
  have hB4B1 : ball (0 : Vec d) (R / 4) ∩ U ⊆ ball 0 R ∩ U :=
    inter_subset_inter_left _ (ball_zero_subset_ball_zero (by linarith))
  obtain ⟨w, Gw, hw, hwdiv, hv, hz, hen⟩ := step3_solution hΛ hUo h0 hch hH0 hD hAs hA hR hRρ
    hHR hδ0 hδ4 hdδ hg (S := h * R ^ (γ : ℝ)) (fun x hx => hgM x (hB4B1 hx)) hu hdiv hbc
  refine ⟨w, Gw, hw, hwdiv, hv, ?_⟩
  -- the flattened data again
  have hEO : ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i} ⊆
      chartUnflatten Q i ψ ⁻¹' ball (0 : Vec d) (R / 4) ∩ {y | 0 < y i} := fun y hy =>
    ⟨(chartUnflatten_mem_quarter hch hH0 hUo h0 hD hR hRρ hHR hy).1, hy.2⟩
  have hu4 := hu.mono hB4B1
  have huE := (hch.H1_comp_chartUnflatten hH0 hD hUo hR4ρ hu4).mono hEO
  have hgS : ∀ x ∈ ball (0 : Vec d) (R / 4) ∩ U, euclideanNorm (gradient g x) ≤ h * R ^ (γ : ℝ) :=
    fun x hx => hgM x (hB4B1 hx)
  have hg4 : H1 (ball (0 : Vec d) (R / 4) ∩ U) g (gradient g) :=
    Lemma332.h1_of_contDiff ((isOpen_ball_vitali 0 _).inter hUo)
      ((isBounded_ball 0 _).subset inter_subset_left) hg hgS
  have hgE := (hch.H1_comp_chartUnflatten hH0 hD hUo hR4ρ hg4).mono hEO
  -- (3.127) and the Caccioppoli inequality
  have h1 := bound_Gg hch hH0 hUo h0 hD hR hRρ hHR hgM (i := i)
  rw [← hc] at h1
  have hW0 : volume (ball (0 : Vec d) (R / 4) ∩ U) ≠ 0 := by
    rw [← hch.volume_preimage hUo hR4ρ]
    exact fun h0' => volume_halfBall_ne_zero i (by positivity : (0 : ℝ) < R / 8)
      (measure_mono_null hEO h0')
  have h2 := integral_caccioppoli (by omega) hΛ hUo hUb hAs hA hR hp hstar hu hdiv hg hbc hW0
    (M := h * R ^ (γ : ℝ)) (by positivity)
    (fun x hx => hgM x ⟨ball_zero_subset_ball_zero (by linarith) hx.1, hx.2⟩)
  rw [← hKc] at h2
  have h2' : (∫ x in ball (0 : Vec d) (R / 4) ∩ U, euclideanSq (G x - gradient g x)) ≤
      2 * Kc * (16 / R ^ 2 * (∫ x in ball (0 : Vec d) R ∩ U, (u x - g x) ^ 2) +
        volume.real (ball (0 : Vec d) R ∩ U) * (Λ ^ 2 * h ^ 2)) := by
    refine h2.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg)) (by positivity))
    rw [mul_pow, mul_pow]
    have : 0 ≤ Λ ^ 2 * h ^ 2 := by positivity
    nlinarith
  have h3 := bound_Gu hch hH0 hUo h0 hD hR hRρ hR1 hHR hg hh hgM hu (i := i)
  rw [← hc] at h3
  have h6 := bound_gt hch hH0 hUo h0 hD hR hRρ hHR hg hg00 hg0 hh hgM (i := i)
  rw [← hc] at h6
  -- (3.129), (3.131)
  have hGu0 : 0 ≤ ∫ y in ball 0 (R / 8) ∩ {y | 0 < y i},
      euclideanSq ((chartUnflattenJacobian Q i ψ y)ᵀ *ᵥ G (chartUnflatten Q i ψ y)) :=
    integral_nonneg fun _ => Lemma332.euclideanSq_nonneg' _
  have hGg0 : 0 ≤ ∫ y in ball 0 (R / 8) ∩ {y | 0 < y i},
      euclideanSq ((chartUnflattenJacobian Q i ψ y)ᵀ *ᵥ gradient g (chartUnflatten Q i ψ y)) :=
    integral_nonneg fun _ => Lemma332.euclideanSq_nonneg' _
  obtain ⟨hdδ2', hKg''⟩ := delta_scalar (D := (d : ℝ)) (Nat.cast_nonneg d) hΛ hH0 hRγ0 hHR hδ
    hdδ (Y := 2 * (1 + (Λ + 1 / 2) ^ 2 / (1 / 2) ^ 2)) (by positivity)
  have hdδ2 : 4 * (d * δ) ^ 2 ≤ Dδ * (R ^ (γ : ℝ)) ^ 2 := by rw [hDδ, hκ]; exact hdδ2'
  have hKg' : (4 * (d * δ) ^ 2 + 2) * (2 * (1 + (Λ + 1 / 2) ^ 2 / (1 / 2) ^ 2)) ≤ Kg := by
    rw [hKg]; exact hKg''
  have h4 : (∫ y in ball 0 (R / 8) ∩ {y | 0 < y i},
      euclideanSq (Gw y - (chartUnflattenJacobian Q i ψ y)ᵀ *ᵥ G (chartUnflatten Q i ψ y))) ≤
      Dδ * (R ^ (γ : ℝ)) ^ 2 * (∫ y in ball 0 (R / 8) ∩ {y | 0 < y i},
        euclideanSq ((chartUnflattenJacobian Q i ψ y)ᵀ *ᵥ G (chartUnflatten Q i ψ y))) +
      Kg * (∫ y in ball 0 (R / 8) ∩ {y | 0 < y i},
        euclideanSq ((chartUnflattenJacobian Q i ψ y)ᵀ *ᵥ gradient g (chartUnflatten Q i ψ y))) :=
    hen.trans (add_le_add (mul_le_mul_of_nonneg_right hdδ2 hGu0)
      (mul_le_mul_of_nonneg_right hKg' hGg0))
  -- Poincaré's inequality
  have hcube : ball (0 : Vec d) (R / 8) ∩ {y | 0 < y i} ⊆ cube 0 (R / 4) := fun y hy k => by
    have hy0 : euclideanNorm y < R / 8 := by
      have : euclideanNorm (y - 0) < R / 8 := hy.1
      rwa [sub_zero] at this
    rw [Pi.zero_apply, sub_zero]
    have := abs_apply_le_euclideanNorm y k
    linarith
  have h57 := step3_poincare (by positivity) hcube hw huE hgE hz
  rw [← hCp] at h57
  exact step3_arith (Wz := (Cp * (R / 4) ^ 2 * (2 * (∫ y in ball 0 (R / 8) ∩ {y | 0 < y i},
        euclideanSq (Gw y - (chartUnflattenJacobian Q i ψ y)ᵀ *ᵥ G (chartUnflatten Q i ψ y))) +
      2 * (∫ y in ball 0 (R / 8) ∩ {y | 0 < y i},
        euclideanSq ((chartUnflattenJacobian Q i ψ y)ᵀ *ᵥ gradient g (chartUnflatten Q i ψ y))))))
    hR hc0 hKc0 hDδ0 hKg0 hCp0 (sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _) measureReal_nonneg (sq_nonneg h) h1 h2' h3 h4 le_rfl h6
    h57

/-- **Step 3 of the proof of Lemma 3.29** (`step3_uniform` for the chart ball of `U`). -/
theorem step3 (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (h0 : (0 : Vec d) ∈ frontier U)
    (hch : IsC1HolderChartBall U γ H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H) (hD : fderiv ℝ ψ 0 = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ A : Mat d, Aᵀ = A → HomogenizedMatrixBounds A Λ →
    ∀ R : ℝ, 0 < R → 2 * R ≤ ρ → R ≤ 1 → H * R ^ (γ : ℝ) ≤ 1 →
      d * (2 * d ^ 2 * Λ * (1 + d * (H * R ^ (γ : ℝ))) * (d * (H * R ^ (γ : ℝ)))) ≤ 1 / 2 →
    ∀ p : Vec d, ball p (3 * R / 4 / 8) ⊆ ball 0 (3 * R / 4) ∩ U →
      (∀ y ∈ ball 0 (3 * R / 4) ∩ U, ∀ w ∈ ball p (3 * R / 4 / 8),
        segment ℝ w y ⊆ ball 0 (3 * R / 4) ∩ U) →
    ∀ g : Vec d → ℝ, ContDiff ℝ 1 g → g 0 = 0 → gradient g 0 = 0 →
    ∀ h : ℝ, 0 ≤ h →
      (∀ x ∈ ball (0 : Vec d) R ∩ U, euclideanNorm (gradient g x) ≤ h * R ^ (γ : ℝ)) →
    ∀ (u : Vec d → ℝ) (G : Vec d → Vec d), H1 (ball 0 R ∩ U) u G →
      HasWeakDivergence (ball 0 R ∩ U) (fun x => A.mulVec (G x)) (fun _ => 0) →
      VanishesOnFrontierWithin (ball 0 R) U (fun x => u x - g x) (fun x => G x - gradient g x) →
    ∃ (w : Vec d → ℝ) (Gw : Vec d → Vec d),
      H1 (ball 0 (R / 8) ∩ {y | 0 < y i}) w Gw ∧
      HasWeakDivergence (ball 0 (R / 8) ∩ {y | 0 < y i}) (fun y => (Q * A * Qᵀ).mulVec (Gw y))
        (fun _ => 0) ∧
      VanishesOnFrontierWithin (ball 0 (R / 8)) {y | 0 < y i} w Gw ∧
      (∫ y in ball 0 (R / 8) ∩ {y | 0 < y i}, (w y - u (chartUnflatten Q i ψ y)) ^ 2) ≤
        K * (R ^ (γ : ℝ)) ^ 2 * ((∫ x in ball 0 R ∩ U, (u x - g x) ^ 2) +
          volume.real (ball (0 : Vec d) R ∩ U) * R ^ 2 * h ^ 2) :=
  let ⟨K, hK, h⟩ := step3_uniform (γ := γ) (ε := ε) hd hΛ hH0
  ⟨K, hK, h hUo hUb h0 hch hD⟩

end Chart

end Lemma329

end QSH
