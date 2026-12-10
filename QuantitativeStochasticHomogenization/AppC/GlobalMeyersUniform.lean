import QuantitativeStochasticHomogenization.AppC.GlobalMeyers
import QuantitativeStochasticHomogenization.AppC.BallIntegralContinuity
import QuantitativeStochasticHomogenization.Ch01.Sec05.ConvexMeyers
import QuantitativeStochasticHomogenization.Ch03.Sec05.GraphCylinderDensity

/-!
# Theorem C.7 with the constants before the domain, on the class `G_η`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix C, Theorem C.7. Filled gap (L331-unif): the proof of Lemma 3.31 applies Theorem C.7 on a
family of domains with constants that must not depend on the domain. The uniform forms
`theorem_C_7_zero_uniform` and `theorem_C_7_of_boundaryDensity_uniform` (`GlobalMeyers`) choose
`δ(d, Λ, c)` first and `C(d, Λ, c, R, v)` before the domain `U ⊆ B_R` with `|U| ≥ v` and boundary
density `c` up to `2R`. This file applies them on the class `G_η` of graph cylinders
(`InGraphClass η a`, rotated charts):

* `HasBoundaryDensity.of_le_scale`: boundary density `c` up to `R₀` gives boundary density
  `c (R₀/R₁)^d` up to `R₁ ≥ R₀`;
* `theorem_C_7_of_inGraphClass`: (C.15) on every `W ∈ G_η` of side `a`, with `δ(d, Λ, η)` chosen
  before `a` and `C(d, Λ, η, a)` before `W`. The inputs: `W` is open, `W ⊆ B_{4 a s}` with
  `s = (1 + (1 + η)²)^{1/2}`, `|W| = a^{d-1} ω_{d-1} a`, and the boundary density `κ^d` of the class
  up to `8a` (`hasBoundaryDensity_of_inGraphClass`), extended to the scale `8 a s`;
* `meyers_constantCoefficient_of_inGraphClass`: (1.62) on `G_η` (constant matrices, `f = F = 0`).
-/

open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Boundary density at a larger scale**: if `U` has boundary density `c` up to the scale `R₀`,
it has boundary density `c (R₀/R₁)^d` up to every scale `R₁ ≥ R₀` (for `r ∈ (R₀, R₁]` compare
`B_r(z)` with `B_{R₀}(z)`). -/
theorem HasBoundaryDensity.of_le_scale {U : Set (Vec d)} {c R₀ R₁ : ℝ}
    (h : HasBoundaryDensity U c R₀) (hc : 0 ≤ c) (hR₀ : 0 < R₀) (hR : R₀ ≤ R₁) :
    HasBoundaryDensity U (c * (R₀ / R₁) ^ d) R₁ := by
  have hR₁ : 0 < R₁ := hR₀.trans_le hR
  have hq1 : (R₀ / R₁) ^ d ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hR₁).2 hR)
  intro z hz r hr hrR
  rcases le_or_gt r R₀ with hr0 | hr0
  · obtain ⟨h1, h2⟩ := h z hz r hr hr0
    have hle : c * (R₀ / R₁) ^ d * volume.real (ball z r) ≤ c * volume.real (ball z r) := by
      have hb : 0 ≤ volume.real (ball z r) := measureReal_nonneg
      have := mul_le_mul_of_nonneg_left hq1 hc
      nlinarith
    exact ⟨hle.trans h1, hle.trans h2⟩
  · obtain ⟨h1, h2⟩ := h z hz R₀ hR₀ le_rfl
    have hsub : ball z R₀ ⊆ ball z r := fun y hy =>
      (show euclideanNorm (y - z) < R₀ from hy).trans hr0
    have hω : 0 ≤ volume.real (ball (0 : Vec d) 1) := measureReal_nonneg
    have hpow : (R₀ / R₁) ^ d * r ^ d ≤ R₀ ^ d := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ d
      rw [div_mul_eq_mul_div, div_le_iff₀ hR₁]
      exact mul_le_mul_of_nonneg_left hrR hR₀.le
    have hle : c * (R₀ / R₁) ^ d * volume.real (ball z r) ≤ c * volume.real (ball z R₀) := by
      rw [volume_real_ball_eq_pow_mul z hr, volume_real_ball_eq_pow_mul z hR₀]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hω) hc
      linarith
    have hfin : volume (ball z r) ≠ ⊤ := volume_ball_ne_top' z r
    refine ⟨hle.trans (h1.trans ?_), hle.trans (h2.trans ?_)⟩
    · exact measureReal_mono (inter_subset_inter_left _ hsub)
        (measure_ne_top_of_subset inter_subset_left hfin)
    · exact measureReal_mono (sdiff_subset_sdiff_left hsub)
        (measure_ne_top_of_subset sdiff_subset hfin)

open GraphCylinderGeometry in
/-- **Theorem C.7 on the class `G_η`, with the constants before the domain** (Filled gap
(L331-unif)). For `d ≥ 2` and `η ≥ 0` there is `δ(d, Λ, η) > 0`, and for every `a > 0` a constant
`C(d, Λ, η, a)`, such that (C.15) holds with these `δ, C` on every `W ∈ G_η` of side `a`: for
`p ∈ (2, ∞)`, `h = f + ∇·F`, a boundary datum `w ∈ W^{1,p}(W)` with gradient `G` and
`u ∈ w + H¹₀(W)` with gradient `g` solving `-∇·(a∇u) = h`,
`‖∇u‖_{L̲^{(2+δ)∧p}(W)} ≤ C (‖∇w‖_{L̲^{(2+δ)∧p}(W)} + ‖h‖_{W̲^{-1,(2+δ)∧p}(W)})`. -/
theorem theorem_C_7_of_inGraphClass (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {η : ℝ} (hη : 0 ≤ η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {a : ℝ}, 0 < a → ∃ C : ℝ, 0 ≤ C ∧
      ∀ W : Set (Vec d), InGraphClass η a W →
        ∀ p : ℝ, 2 < p → ∀ (A : CoefficientField d Λ)
        (u w : Vec d → ℝ) (g G : Vec d → Vec d) (f : Vec d → ℝ) (F : Vec d → Vec d),
        IsW1p W (ENNReal.ofReal p) w G →
        H01 W (fun x => u x - w x) (fun x => g x - G x) →
        MemLp f 2 (volume.restrict W) →
        (∀ i, MemLp (fun x => F x i) 2 (volume.restrict W)) →
        negativeSobolevOneNorm p W f F ≠ ⊤ →
        HasWeakDivergence W (fun x => (A x).mulVec (g x) + F x) (fun x => -f x) →
        PDE.eLpMeanNormOn W (ENNReal.ofReal (min (2 + δ) p)) (fun x => euclideanNorm (g x)) ≤
          ENNReal.ofReal C * (PDE.eLpMeanNormOn W (ENNReal.ofReal (min (2 + δ) p))
              (fun x => euclideanNorm (G x)) +
            negativeSobolevOneNorm (min (2 + δ) p) W f F) := by
  set σ : ℝ := Real.sqrt (1 + (1 + η) ^ 2) with hσ
  have hσ1 : 1 ≤ σ := Real.le_sqrt_of_sq_le (by nlinarith)
  have hσ0 : 0 < σ := by linarith
  have hκ0 : 0 < densityRatio η := densityRatio_pos hη
  have hκ1 : densityRatio η ≤ 1 := by
    unfold densityRatio
    rw [div_le_one (by positivity)]
    linarith
  set c : ℝ := densityRatio η ^ d * (1 / σ) ^ d with hcdef
  have hc : 0 < c := by positivity
  have hc1 : c ≤ 1 := (mul_le_mul (pow_le_one₀ hκ0.le hκ1)
    (pow_le_one₀ (by positivity) ((div_le_one hσ0).2 hσ1)) (by positivity) zero_le_one).trans_eq
    (one_mul 1)
  obtain ⟨δ, hδ, h⟩ := theorem_C_7_of_boundaryDensity_uniform (d := d) hd hΛ hc hc1
  refine ⟨δ, hδ, fun {a} ha => ?_⟩
  set V : ℝ≥0∞ := ENNReal.ofReal a ^ (d - 1) * diskConst d * ENNReal.ofReal a with hVdef
  have hV0 : V ≠ 0 := by
    have := diskConst_pos d
    have : 0 < ENNReal.ofReal a := ENNReal.ofReal_pos.2 ha
    rw [hVdef]
    positivity
  have hVt : V ≠ ⊤ := by
    rw [hVdef]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (diskConst_ne_top d)) ENNReal.ofReal_ne_top
  obtain ⟨C, hC, hU⟩ := h (R := 4 * a * σ) (v := V.toReal) (by positivity)
    (ENNReal.toReal_pos hV0 hVt)
  refine ⟨C, hC, fun W hW => ?_⟩
  have hden : HasBoundaryDensity W c (2 * (4 * a * σ)) := by
    have h8 : 8 * a ≤ 2 * (4 * a * σ) := by nlinarith
    have hext := (hasBoundaryDensity_of_inGraphClass hη ha hW).of_le_scale
      (pow_pos hκ0 d).le (by positivity) h8
    have e : 8 * a / (2 * (4 * a * σ)) = 1 / σ := by field_simp; ring
    rwa [e] at hext
  have hsub : W ⊆ ball 0 (4 * a * σ) := fun x hx => by
    have h1 := euclideanNorm_lt_of_inGraphClass hη ha hW hx
    show euclideanNorm (x - 0) < 4 * a * σ
    rw [sub_zero]
    nlinarith
  have hvol : V.toReal ≤ volume.real W := by
    rw [measureReal_def, volume_of_inGraphClass hd ha.le hW]
  exact hU W (isOpen_of_inGraphClass hW) hsub hvol hden

open GraphCylinderGeometry in
/-- **(1.62) on the class `G_η`** (Filled gap (L331-unif)): for `d ≥ 2` and `η ≥ 0` there is
`δ(d, Λ, η) > 0`, and for every `a > 0` a constant `C(d, Λ, η, a)`, such that for every `W ∈ G_η`
of side `a`, `p > 2`, every constant symmetric matrix `A` with `Id ≤ A ≤ Λ Id`,
`w ∈ W^{1,p}(W)` of gradient `G` and every solution `u` of `-∇·(A∇u) = 0` in `W` with
`u - w ∈ H¹₀(W)`, of gradient `g`, `‖∇u‖_{L̲^{(2+δ)∧p}(W)} ≤ C ‖∇w‖_{L̲^{(2+δ)∧p}(W)}`. -/
theorem meyers_constantCoefficient_of_inGraphClass (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {η : ℝ}
    (hη : 0 ≤ η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {a : ℝ}, 0 < a → ∃ C : ℝ, 0 ≤ C ∧
      ∀ W : Set (Vec d), InGraphClass η a W →
        ∀ p : ℝ, 2 < p → ∀ A : Mat d, A.transpose = A →
        (∀ ξ, euclideanSq ξ ≤ dot ξ (A.mulVec ξ)) →
        (∀ ξ, dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ) →
        ∀ (u w : Vec d → ℝ) (g G : Vec d → Vec d),
        IsW1p W (ENNReal.ofReal p) w G →
        H01 W (fun x => u x - w x) (fun x => g x - G x) →
        HasWeakDivergence W (fun x => A.mulVec (g x)) (fun _ => 0) →
        PDE.eLpMeanNormOn W (ENNReal.ofReal (min (2 + δ) p)) (fun x => euclideanNorm (g x)) ≤
          ENNReal.ofReal C * PDE.eLpMeanNormOn W (ENNReal.ofReal (min (2 + δ) p))
            (fun x => euclideanNorm (G x)) := by
  obtain ⟨δ, hδ, h⟩ := theorem_C_7_of_inGraphClass hd hΛ hη
  refine ⟨δ, hδ, fun {a} ha => ?_⟩
  obtain ⟨C, hC, hW⟩ := h ha
  refine ⟨C, hC, fun W hWc p hp A hA hA0 hA1 u w g G hw hu hdiv => ?_⟩
  have hUt : volume W ≠ ⊤ := (isBounded_of_inGraphClass hη ha hWc).measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.mpr hUt
  have key := hW W hWc p hp (constantCoefficientField A hA hA0 hA1) u w g G (fun _ => 0)
    (fun _ => 0) hw hu (memLp_const 0) (fun _ => memLp_const 0)
    (by rw [negativeSobolevOneNorm_zero_zero]; exact ENNReal.zero_ne_top)
    (by
      convert hdiv using 1
      · funext x
        simp [constantCoefficientField]
      · funext x
        simp)
  rwa [negativeSobolevOneNorm_zero_zero, add_zero] at key

end QSH
