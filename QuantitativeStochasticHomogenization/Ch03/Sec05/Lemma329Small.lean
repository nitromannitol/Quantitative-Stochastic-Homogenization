import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma329Core
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma329FlatDecayStatement
import QuantitativeStochasticHomogenization.Ch03.Sec05.BoundaryCaccioppoliData
import QuantitativeStochasticHomogenization.Ch03.Sec05.BoundaryStarShaped
import QuantitativeStochasticHomogenization.Ch01.Sec02.TestPoincare

/-!
# Lemma 3.29 below the chart scale: the half balls, the chart transfer and `g̃`

Armstrong–Kuusi–Mourrat, proof of Lemma 3.29, Steps 1-4 (AKM 7514-7642), in a chart ball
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

end Chart

end Lemma329

end QSH
