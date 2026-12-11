import QuantitativeStochasticHomogenization.Ch08.Sec06.Corollary821LargeRadius
import QuantitativeStochasticHomogenization.Ch08.Sec06.Corollary821GreenBar
import QuantitativeStochasticHomogenization.Ch08.Sec06.Corollary821GreenEquation
import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma420Steps
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38RoundIII
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximationProof
import QuantitativeStochasticHomogenization.Ch03.Sec02.HarmonicGrowth
import QuantitativeStochasticHomogenization.AppC.InteriorMeyers
import QuantitativeStochasticHomogenization.Ch04.Sec04.HarmonicPairSpace
import QuantitativeStochasticHomogenization.Ch03.Sec04.GaussianTestExtension
import QuantitativeStochasticHomogenization.Ch06.Sec02.FracPoincare
import QuantitativeStochasticHomogenization.Ch04.Sec04.SlopeFromObservation
import QuantitativeStochasticHomogenization.Ch03.Sec04.WeakGradientSub
import QuantitativeStochasticHomogenization.Ch08.Sec05.Remark814
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma329FlatDecay

/-!
# Corollary 8.21, (8.75): the combination of small and large radii for one coefficient field

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.6. The print (AKM.txt 21443–21445): "Alternatively, we can obtain (8.75) from (8.74) by
repeating the argument of Step 2 in the proof of Theorem 8.20 above, using the (elliptic) `C^{1,1}`
regularity estimate. The details are left to the reader." Step 3 of the proof of Theorem 8.20
(the gradient step, AKM.txt 21270–21432) splits the radii at `r = t^{1/2−δ(d−σ)/2}` (`δ₁` here)
(AKM.txt 21418–21432): small radii by the `C^{1,1}` estimate and the two-scale expansion, large
radii by "the Caccioppoli inequality, (8.70) and Lemma 8.24". In elliptic form the split is at
`r = R^{1 - δ₁}`, `R = |x - y|`.

* `scalarRms_sub_le_of_shift`: the `C^{1,1}` estimate at a centre `z` moved to a centre `x` with
  `|x - z| ⩽ ρ` (the lattice centre of the scale, `ρ = √d`).
* `corollary821Exponent`: `min(θ', δ - θ', θ(1 - θ'), δ₁)` (small radii) and
  `min(δ, θ) - δ₁ d/2` (large radii; the factor `(R/r)^{d/2} ⩽ R^{δ₁ d/2}` of the cover). It is
  positive exactly under the condition `δ₁ d/2 < min(δ, θ)` together with `0 < θ' < δ`, `θ' < 1`,
  `δ₁ > 0` (`corollary821Exponent_pos`).
* `vectorRms_grad_sub_ellipticTwoScale_le`: (8.75) for one coefficient field, `d > 2` (proved
  through the `d ⩾ 2` form `vectorRms_grad_sub_ellipticTwoScale_le_uniform_of_two_le`). Small radii
  `r ⩽ R^{1 - δ₁}`: `vectorRms_grad_sub_ellipticTwoScale_small_le_of_scales` with the `C^{1,1}`
  estimate for `G(·, y) - Ḡ(x - y)` on `B_{3R/4 - √d}(z)` (Theorem 3.8 `(iii)₁`), the element of
  `A₁` written as a corrected affine function (first-order Liouville), and the bounds of `Ḡ` on
  `B_{R/2}(x)`. Large radii `r ⩾ R^{1 - δ₁}`: `vectorRms_grad_sub_ellipticTwoScale_large_le`.
  `vectorRms_grad_sub_ellipticTwoScale_le_uniform_of_two_le` (`d ⩾ 2`; its case `d > 2` is
  `vectorRms_grad_sub_ellipticTwoScale_le_uniform`) is the same theorem with the constant `K₀`
  (depending only on `d`) chosen before `Λ` and the other constants.
  Both regimes use the same scale `X(y)` at `y` for (3.94) (Remark 3.19) and (6.13)
  (Proposition 6.2): `X(y) ⩽ R^{1 - θ'} ⩽ R/2`.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Auxiliary bounds -/

/-- **The `C^{1,1}` estimate moved from a centre `z` to a centre `x`** with `|x - z| ⩽ ρ`: from
`‖v - φ‖_{L̲²(B_t(z))} ⩽ C (t/R)² ‖v‖_{L̲²(B_R(z))}` for `t ∈ [X, R]`, at `t = s + ρ`. -/
theorem scalarRms_sub_le_of_shift {f : Vec d → ℝ} {x z : Vec d} {ρ R X s B : ℝ}
    (hxz : euclideanNorm (x - z) ≤ ρ) (hs : 0 < s) (hXs : X ≤ s + ρ)
    (hsR : s + ρ ≤ R) (hf : MemLp f 2 (volume.restrict (ball z R)))
    (h : ∀ t : ℝ, X ≤ t → t ≤ R → scalarRms volume (ball z t) f ≤ B * (t / R) ^ 2) :
    scalarRms volume (ball x s) f ≤ Real.sqrt ((s + ρ) ^ d / s ^ d) * (B * ((s + ρ) / R) ^ 2) := by
  have hsub : ball x s ⊆ ball z (s + ρ) := fun w hw => by
    have hw' : euclideanNorm (w - x) < s := hw
    have h3 := euclideanNorm_add_le (w - x) (x - z)
    rw [sub_add_sub_cancel] at h3
    show euclideanNorm (w - z) < s + ρ
    linarith
  have hsub' : ball z (s + ρ) ⊆ ball z R := fun w hw => by
    have hw' : euclideanNorm (w - z) < s + ρ := hw
    show euclideanNorm (w - z) < R
    linarith
  refine (scalarRms_ball_le_of_subset hs hsub
    (hf.mono_measure (Measure.restrict_mono hsub' le_rfl))).trans ?_
  exact mul_le_mul_of_nonneg_left (h _ hXs hsR) (Real.sqrt_nonneg _)

private theorem norm_sub_le_c821c (u v w : Vec d) :
    euclideanNorm (u - w) ≤ euclideanNorm (u - v) + euclideanNorm (v - w) := by
  have h := euclideanNorm_add_le (u - v) (v - w)
  rwa [show u - v + (v - w) = u - w by abel] at h

private theorem norm_le_sum_abs_c821c (v : Vec d) : euclideanNorm v ≤ ∑ j, |v j| := by
  rw [euclideanNorm, Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun j _ => abs_nonneg _, ?_⟩
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun j => |v j|)
    fun j _ => abs_nonneg _
  simp only [sq_abs] at h
  simpa [euclideanSq, dot, pow_two] using h

private theorem memLp_ball_of_isH1Loc_c821c {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (h : IsH1Loc u Du) (z : Vec d) (ρ : ℝ) :
    MemLp u 2 (volume.restrict (ball z ρ)) ∧ MemLp Du 2 (volume.restrict (ball z ρ)) := by
  have h0 : 0 ≤ euclideanNorm (z - 0) := Real.sqrt_nonneg _
  have hR : 0 < euclideanNorm (z - 0) + |ρ| + 1 := by positivity
  obtain ⟨h1, h2⟩ := h.1 _ hR
  have hsub : ball z ρ ⊆ ball 0 (euclideanNorm (z - 0) + |ρ| + 1) := fun w hw => by
    have hw' : euclideanNorm (w - z) < ρ := hw
    have := norm_sub_le_c821c w z 0
    show euclideanNorm (w - 0) < _
    linarith [le_abs_self ρ]
  exact ⟨h1.mono_measure (Measure.restrict_mono hsub le_rfl),
    h2.mono_measure (Measure.restrict_mono hsub le_rfl)⟩

/-- An element of `A₁` is in `L²` of every ball. -/
private theorem memLp_ball_of_mem_solutionGrowthSpace_c821c {Λ : ℝ} {a : CoefficientField d Λ}
    {φ : Vec d → ℝ} (hφ : φ ∈ solutionGrowthSpace a 1) (z : Vec d) (ρ : ℝ) :
    MemLp φ 2 (volume.restrict (ball z ρ)) := by
  have h0 : 0 ≤ euclideanNorm (z - 0) := Real.sqrt_nonneg _
  have hR : 0 < euclideanNorm (z - 0) + |ρ| + 1 := by positivity
  have hsub : ball z ρ ⊆ ball 0 (euclideanNorm (z - 0) + |ρ| + 1) := fun w hw => by
    have hw' : euclideanNorm (w - z) < ρ := hw
    have := norm_sub_le_c821c w z 0
    show euclideanNorm (w - 0) < _
    linarith [le_abs_self ρ]
  exact (hφ.1 _ hR).1.mono_measure (Measure.restrict_mono hsub le_rfl)

/-- `t^e ⩽ c^{-e} R^e` for `t ⩾ R/c`, `e ⩽ 0`. -/
private theorem rpow_le_of_div_le_c821c {R t c e : ℝ} (hR : 0 < R) (hc : 0 < c) (ht : R / c ≤ t)
    (he : e ≤ 0) : t ^ e ≤ c ^ (-e) * R ^ e := by
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) ht he).trans (le_of_eq ?_)
  rw [Real.div_rpow hR.le hc.le, Real.rpow_neg hc.le]
  ring

private theorem ball_subset_compl_c821c {x y : Vec d} {ρ : ℝ} (hρ : ρ ≤ euclideanNorm (x - y)) :
    ball x ρ ⊆ ({y}ᶜ : Set (Vec d)) := fun w hw hwy => by
  have hw' : euclideanNorm (w - x) < ρ := hw
  rw [mem_singleton_iff.1 hwy, euclideanNorm_sub_symm] at hw'
  linarith

/-! ## The combination for one coefficient field -/

/-- The exponent of the combination: `min(θ', δ - θ', θ(1 - θ'), δ₁)` of the small radii and
`min(δ, θ) - δ₁ d/2` of the large radii. -/
def corollary821Exponent (d : ℕ) (θ θ' δ δ₁ : ℝ) : ℝ :=
  min (min θ' (min (δ - θ') (min (θ * (1 - θ')) δ₁))) (min δ θ - δ₁ * d / 2)

/-- The exponent of the combination is positive when `0 < θ`, `0 < θ' < min(δ, 1)`, `0 < δ₁` and
`δ₁ d/2 < min(δ, θ)`. -/
theorem corollary821Exponent_pos {θ θ' δ δ₁ : ℝ} (hθ : 0 < θ) (hθ' : 0 < θ') (hθ'δ : θ' < δ)
    (hθ'1 : θ' < 1) (hδ₁ : 0 < δ₁) (hδ₁d : δ₁ * d / 2 < min δ θ) :
    0 < corollary821Exponent d θ θ' δ δ₁ := by
  unfold corollary821Exponent
  refine lt_min (lt_min hθ' (lt_min (by linarith) (lt_min (mul_pos hθ (by linarith)) hδ₁)))
    (by linarith)

/-- **`vectorRms_grad_sub_ellipticTwoScale_le` with `K₀` first**, `d ⩾ 2`: the same proof; the
constant `K₀` depends only on `d` (that of
`vectorRms_grad_sub_ellipticTwoScale_small_le_of_scales_uniform`), and it is chosen before `Λ` and
the constants `θ, θ', δ, δ₁, K, C_E, C₁₁` (a quantifier reorder, no route change). For `d = 2`, `u` is `G(·, y) − c(y)` (erratum E3; same weak gradient) and
`R^{2-d} = 1`. -/
theorem vectorRms_grad_sub_ellipticTwoScale_le_uniform_of_two_le (hd : 2 ≤ d) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ (Λ θ θ' δ δ₁ K CE C₁₁ : ℝ), 1 < Λ → 0 < θ → θ ≤ 1 → 0 ≤ θ' → 0 ≤ δ →
      0 ≤ K → 0 ≤ CE → 0 ≤ C₁₁ →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : CoefficientField d Λ) (A : Mat d), A.transpose = A →
      HomogenizedMatrixBounds A Λ → ∀ (D : CorrectorData a A) (X X₁₁ : Vec d → ℝ)
      (u : Vec d → ℝ) (g : Vec d → Vec d) (x y : Vec d) (R r : ℝ),
      (∀ w, 1 ≤ X w) →
      (∀ w, CorrectorOscillationAbove D.φ w (X w) θ K ∧ CorrectorL2Above D.φ w (X w) θ K ∧
        FluxCorrectorL2Above D.S w (X w) θ K) →
      (∀ w, ∃ z, euclideanNorm (w - z) ≤ Real.sqrt d ∧ X₁₁ z ≤ X w) →
      (∀ (z : Vec d) (R' : ℝ), X₁₁ z ≤ R' → ∀ v, IsSolutionBallAt a z R' v →
        ∃ φ ∈ solutionGrowthSpace a 1, ∀ s : ℝ, X₁₁ z ≤ s → s ≤ R' →
          scalarRms volume (ball z s) (fun w => v w - φ w) ≤
            C₁₁ * (s / R') ^ 2 * scalarRms volume (ball z R') v) →
      (∀ v ∈ solutionGrowthSpace a 1, ∃ (c : ℝ) (p : Vec d), ∀ᵐ w ∂(volume : Measure (Vec d)),
        v w = c + dot p w + ∑ i, p i * D.φ (unitVector i) w) →
      (∀ k, Measurable (D.φ (unitVector k))) →
      HasWeakGradient {y}ᶜ u g →
      HasWeakDivergence {y}ᶜ (fun w => (a w).mulVec (g w)) (fun _ => 0) →
      (∀ (z : Vec d) (ρ : ℝ), ρ < euclideanNorm (z - y) → ∀ i,
        MemLp (fun w => g w i) 2 (volume.restrict (ball z ρ))) →
      (∀ w, R / 4 ≤ euclideanNorm (w - y) →
        |u w - homogenizedEllipticGreen A (w - y)| ≤
          CE * euclideanNorm (w - y) ^ (-δ) * euclideanNorm (w - y) ^ (2 - (d : ℝ))) →
      R = euclideanNorm (x - y) → 1 ≤ R → 8 * Real.sqrt d ≤ R → 4 * R ^ (1 - δ₁) ≤ R →
      2 * R ^ (1 - θ') ≤ R → 2 * K₀ * d * K ≤ (R ^ (1 - θ')) ^ θ →
      X x ≤ R ^ (1 - θ') → X y ≤ R ^ (1 - θ') → X x ≤ r → r ≤ R / 2 →
      MemLp (fun w => g w - ellipticGreenTwoScaleExpansionGrad A D.φ D.Dφ w y) 2
          (volume.restrict (ball x r)) ∧
        vectorRms volume (ball x r)
            (fun w => g w - ellipticGreenTwoScaleExpansionGrad A D.φ D.Dφ w y) ≤
          C * R ^ (-corollary821Exponent d θ θ' δ δ₁) * R ^ (1 - (d : ℝ)) := by
  obtain ⟨K₀, hK₀, hU⟩ := vectorRms_grad_sub_ellipticTwoScale_small_le_of_scales_uniform (d := d)
  refine ⟨K₀, hK₀, fun Λ θ θ' δ δ₁ K CE C₁₁ hΛ hθ hθ1 hθ' hδ hK hCE hC₁₁ => ?_⟩
  have hd0 : 0 < d := by omega
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hΛ0 : 0 < Λ := by linarith
  have hα : (2 * Λ)⁻¹ ∈ Ioo (0 : ℝ) Λ⁻¹ := ⟨by positivity, inv_strictAnti₀ hΛ0 (by linarith)⟩
  obtain ⟨M₁, M₂, hM₁, hM₂, hseg⟩ := homogenizedEllipticGreen_segment_bounds hd hα
  obtain ⟨N₁, hN₁, hb1⟩ := abs_coordinateDerivative_homogenizedEllipticGreen_le hd hα
  obtain ⟨N₂, hN₂, hb2⟩ := abs_coordinateDerivative_two_homogenizedEllipticGreen_le hd hα
  set sd := Real.sqrt d with hsd
  have hsd0 : 0 ≤ sd := Real.sqrt_nonneg _
  set CE₁ := CE * (4 : ℝ) ^ δ * (4 : ℝ) ^ (-(2 - (d : ℝ))) with hCE₁
  have hCE₁0 : 0 ≤ CE₁ := by positivity
  set G₂ := (d : ℝ) * d * (2 : ℝ) ^ (d : ℝ) * (M₂ + N₂) with hG₂
  have hG₂0 : 0 ≤ G₂ := by positivity
  set Mu := CE₁ + d * N₁ * (4 : ℝ) ^ (-(1 - (d : ℝ))) with hMu
  have hMu0 : 0 ≤ Mu := by positivity
  set C₁ := Real.sqrt ((1 + sd) ^ d) * (C₁₁ * Mu * (4 * (1 + sd) ^ 2)) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  obtain ⟨CS, hCS, hS⟩ := hU Λ θ θ' δ δ₁ K C₁ CE₁ N₁ G₂ hΛ.le hθ hθ1 hθ' hK hC₁0 hCE₁0 hN₁ hG₂0
  obtain ⟨CL, hCL, hL⟩ :=
    vectorRms_grad_sub_ellipticTwoScale_large_le_of_two_le (δ := δ) hd hΛ.le hα
    hθ.le hθ1 hK hCE₁0
  refine ⟨CS + 2 * CL, by positivity, ?_⟩
  intro a A hsymm hA D X X₁₁ u g x y R r hX1 hXc hlat h11 hLiou hφm hug hdiv hgL h74 hRdef hR1
    hR8 hR4 hR2 habs hXx hXy hXr hrR
  have hR0 : 0 < R := by linarith
  have hr0 : 0 < r := by linarith [hX1 x]
  have hsdR : sd ≤ R / 8 := by linarith
  have hRθ0 : 0 < R ^ (1 - θ') := by positivity
  set e := corollary821Exponent d θ θ' δ δ₁ with he
  have heS : e ≤ min θ' (min (δ - θ') (min (θ * (1 - θ')) δ₁)) := min_le_left _ _
  have heL : e ≤ min δ θ - δ₁ * d / 2 := min_le_right _ _
  have hP0 : 0 ≤ R ^ (1 - (d : ℝ)) := by positivity
  have hRe0 : 0 ≤ R ^ (-e) := by positivity
  -- geometry: points of `B_{3R/4}(x)` are at distance `⩾ R/4` from `y`
  have hfar : ∀ w ∈ ball x (3 * R / 4), R / 4 ≤ euclideanNorm (w - y) := fun w hw => by
    have hw' : euclideanNorm (w - x) < 3 * R / 4 := hw
    have h1 := norm_sub_le_c821c x w y
    rw [euclideanNorm_sub_symm x w] at h1
    linarith
  -- (8.74) in powers of `R` on `B_{3R/4}(x)`
  have h74R : ∀ w ∈ ball x (3 * R / 4),
      |u w - homogenizedEllipticGreen A (w - y)| ≤ CE₁ * R ^ (-δ) * R ^ (2 - (d : ℝ)) := by
    intro w hw
    have hwy := hfar w hw
    refine (h74 w hwy).trans ?_
    have h1 := rpow_le_of_div_le_c821c hR0 (by norm_num : (0 : ℝ) < 4) hwy
      (by linarith : -δ ≤ 0)
    have h2 := rpow_le_of_div_le_c821c hR0 (by norm_num : (0 : ℝ) < 4) hwy
      (by linarith : 2 - (d : ℝ) ≤ 0)
    rw [neg_neg] at h1
    have hpos : 0 < euclideanNorm (w - y) := by linarith
    calc CE * euclideanNorm (w - y) ^ (-δ) * euclideanNorm (w - y) ^ (2 - (d : ℝ))
        ≤ CE * ((4 : ℝ) ^ δ * R ^ (-δ)) * ((4 : ℝ) ^ (-(2 - (d : ℝ))) * R ^ (2 - (d : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hCE) h2 (by positivity) (by positivity)
      _ = CE₁ * R ^ (-δ) * R ^ (2 - (d : ℝ)) := by rw [hCE₁]; ring
  -- `|u - Ḡ(x - y)| ⩽ Mu R^{2-d}` on `B_{3R/4}(x)`
  set c := homogenizedEllipticGreen A (x - y) with hc
  have hRδ : R ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith)
  have hubd : ∀ w ∈ ball x (3 * R / 4), |u w - c| ≤ Mu * R ^ (2 - (d : ℝ)) := by
    intro w hw
    have hw' : euclideanNorm (w - x) < 3 * R / 4 := hw
    have hseg' : ∀ s ∈ Icc (0 : ℝ) 1, R / 4 ≤ euclideanNorm (x - y + s • (w - x)) := by
      intro s hs
      have h1 := euclideanNorm_add_le (x - y + s • (w - x)) (-(s • (w - x)))
      rw [add_neg_cancel_right, euclideanNorm_neg_vec, euclideanNorm_smul,
        abs_of_nonneg hs.1, ← hRdef] at h1
      have h2 : s * euclideanNorm (w - x) ≤ euclideanNorm (w - x) :=
        mul_le_of_le_one_left (Real.sqrt_nonneg _) hs.2
      linarith
    have hGd := abs_sub_le_of_coordinateDerivative_le_segment
      (f := homogenizedEllipticGreen A) (w := x - y) (v := w - x)
      (B := N₁ * ((4 : ℝ) ^ (-(1 - (d : ℝ))) * R ^ (1 - (d : ℝ))))
      (fun s hs => (coordinateDerivative_homogenizedEllipticGreen_of_two_le hd hsymm hA hα
        (by linarith [hseg' s hs])).1)
      (fun s hs k => (hb1 A hsymm hA _ (by linarith [hseg' s hs]) k).trans
        (mul_le_mul_of_nonneg_left (rpow_le_of_div_le_c821c hR0 (by norm_num) (hseg' s hs)
          (by linarith)) hN₁))
    rw [show x - y + (w - x) = w - y by abel] at hGd
    have h1 := h74R w hw
    have h3 : (d : ℝ) * (N₁ * ((4 : ℝ) ^ (-(1 - (d : ℝ))) * R ^ (1 - (d : ℝ)))) *
        euclideanNorm (w - x) ≤ d * N₁ * (4 : ℝ) ^ (-(1 - (d : ℝ))) * R ^ (2 - (d : ℝ)) := by
      have hRR : R ^ (1 - (d : ℝ)) * R = R ^ (2 - (d : ℝ)) := by
        rw [← Real.rpow_add_one hR0.ne']
        ring_nf
      have : euclideanNorm (w - x) ≤ R := by linarith
      calc (d : ℝ) * (N₁ * ((4 : ℝ) ^ (-(1 - (d : ℝ))) * R ^ (1 - (d : ℝ)))) *
            euclideanNorm (w - x)
          ≤ (d : ℝ) * (N₁ * ((4 : ℝ) ^ (-(1 - (d : ℝ))) * R ^ (1 - (d : ℝ)))) * R :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = d * N₁ * (4 : ℝ) ^ (-(1 - (d : ℝ))) * R ^ (2 - (d : ℝ)) := by rw [← hRR]; ring
    have h4 : CE₁ * R ^ (-δ) * R ^ (2 - (d : ℝ)) ≤ CE₁ * R ^ (2 - (d : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hCE₁0 hRδ) (by positivity)
    have hGd' : |homogenizedEllipticGreen A (w - y) - c| ≤
        d * N₁ * (4 : ℝ) ^ (-(1 - (d : ℝ))) * R ^ (2 - (d : ℝ)) := by
      rw [hc]
      exact hGd.trans h3
    have hMuR : Mu * R ^ (2 - (d : ℝ)) = CE₁ * R ^ (2 - (d : ℝ)) +
        d * N₁ * (4 : ℝ) ^ (-(1 - (d : ℝ))) * R ^ (2 - (d : ℝ)) := by
      rw [hMu]; ring
    calc |u w - c| = |(u w - homogenizedEllipticGreen A (w - y)) +
          (homogenizedEllipticGreen A (w - y) - c)| := by congr 1; ring
      _ ≤ |u w - homogenizedEllipticGreen A (w - y)| +
          |homogenizedEllipticGreen A (w - y) - c| := abs_add_le _ _
      _ ≤ Mu * R ^ (2 - (d : ℝ)) := by rw [hMuR]; linarith
  -- measurability of `u` on the balls away from `y`
  have hum : ∀ (z : Vec d) (ρ : ℝ), ρ ≤ euclideanNorm (z - y) →
      AEStronglyMeasurable u (volume.restrict (ball z ρ)) := fun z ρ hρ =>
    (hug ⟨0, hd0⟩).1.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (ball_subset_compl_c821c hρ) le_rfl)
  have hXyR : X y ≤ R / 2 := by linarith
  have hsub34 : ∀ ρ, ρ ≤ 3 * R / 4 → ball x ρ ⊆ ball x (3 * R / 4) := fun ρ hρ w hw => by
    have hw' : euclideanNorm (w - x) < ρ := hw
    show euclideanNorm (w - x) < 3 * R / 4
    linarith
  rcases le_or_gt r (R ^ (1 - δ₁)) with hrs | hrl
  · ------------------------------------------------------------------
    -- small radii
    obtain ⟨z, hxz, hXz⟩ := hlat x
    set R' := 3 * R / 4 - sd with hR'
    have hzx : ∀ w ∈ ball z R', w ∈ ball x (3 * R / 4) := fun w hw => by
      have hw' : euclideanNorm (w - z) < R' := hw
      have h1 := norm_sub_le_c821c w z x
      rw [euclideanNorm_sub_symm z x] at h1
      show euclideanNorm (w - x) < 3 * R / 4
      linarith
    have hzy : R' ≤ euclideanNorm (z - y) := by
      have h1 := norm_sub_le_c821c x z y
      linarith
    have hzc := ball_subset_compl_c821c hzy
    set v : Vec d → ℝ := fun w => u w - c with hv
    have hvm : MemLp v 2 (volume.restrict (ball z R')) := by
      refine MemLp.of_bound ((hum z R' hzy).sub aestronglyMeasurable_const)
        (Mu * R ^ (2 - (d : ℝ))) ?_
      refine (ae_restrict_iff' (measurableSet_ball z R')).2 (Eventually.of_forall fun w hw => ?_)
      rw [Real.norm_eq_abs]
      exact hubd w (hzx w hw)
    have hvsol : IsSolutionBallAt a z R' v := ⟨hvm, g,
      hgL z R' (by linarith [norm_sub_le_c821c x z y]),
      hasWeakGradient_sub_const_on (hasWeakGradient_mono hzc hug) c,
      hasWeakDivergence_mono_set hzc hdiv⟩
    have hX11 : X₁₁ z ≤ R' := by linarith
    obtain ⟨φ, hφA, hφb⟩ := h11 z R' hX11 v hvsol
    obtain ⟨c', p, hcp⟩ := hLiou φ hφA
    set cS := c + c' + dot p x with hcS
    have hdotsub : ∀ w, dot p (w - x) = dot p w - dot p x := fun w => by
      simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    have hrmsv : scalarRms volume (ball z R') v ≤ Mu * R ^ (2 - (d : ℝ)) :=
      Lemma329.scalarRms_le_of_ae_abs_le (volBallPos_t815 z (by linarith))
        (volume_ball_lt_top z R') (by positivity)
        ((ae_restrict_iff' (measurableSet_ball z R')).2
          (Eventually.of_forall fun w hw => hubd w (hzx w hw)))
    -- the `C^{1,1}` estimate at the centre `x`
    have hC : ∀ s, X x ≤ s → s ≤ R / 2 → scalarRms volume (ball x s)
        (fun w => u w - (cS + dot p (w - x) + ∑ k, p k * D.φ (unitVector k) w)) ≤
          C₁ * (s / R) ^ 2 * R ^ (2 - (d : ℝ)) := by
      intro s hs1 hs2
      have hs0 : 1 ≤ s := (hX1 x).trans hs1
      rw [scalarRms_congr_ae (g := fun w => v w - φ w) (ae_restrict_of_ae (hcp.mono
        fun w hw => by rw [hw, hdotsub, hv, hcS]; ring))]
      have hsh := scalarRms_sub_le_of_shift (f := fun w => v w - φ w) (X := X₁₁ z)
        (B := C₁₁ * scalarRms volume (ball z R') v) hxz (by linarith)
        (by linarith) (by linarith)
        (hvm.sub (memLp_ball_of_mem_solutionGrowthSpace_c821c hφA z R'))
        (fun t ht1 ht2 => (hφb t ht1 ht2).trans (le_of_eq (by ring)))
      refine hsh.trans ?_
      have hR'0 : R / 2 ≤ R' := by linarith
      have hss : sd * 1 ≤ sd * s := mul_le_mul_of_nonneg_left hs0 hsd0
      have h1 : Real.sqrt ((s + sd) ^ d / s ^ d) ≤ Real.sqrt ((1 + sd) ^ d) := by
        rw [← div_pow]
        refine Real.sqrt_le_sqrt (pow_le_pow_left₀ (by positivity) ?_ d)
        rw [div_le_iff₀ (by linarith)]
        linarith
      have h2 : ((s + sd) / R') ^ 2 ≤ 4 * (1 + sd) ^ 2 * (s / R) ^ 2 := by
        have h3 : (s + sd) / R' ≤ 2 * (1 + sd) * (s / R) := by
          rw [div_le_iff₀ (by linarith)]
          have : 2 * (1 + sd) * (s / R) * R' ≥ 2 * (1 + sd) * (s / R) * (R / 2) :=
            mul_le_mul_of_nonneg_left hR'0 (by positivity)
          have e1 : 2 * (1 + sd) * (s / R) * (R / 2) = (1 + sd) * s := by field_simp
          linarith
        calc ((s + sd) / R') ^ 2 ≤ (2 * (1 + sd) * (s / R)) ^ 2 :=
              pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) h3 2
          _ = 4 * (1 + sd) ^ 2 * (s / R) ^ 2 := by ring
      have h4 : C₁₁ * scalarRms volume (ball z R') v ≤ C₁₁ * (Mu * R ^ (2 - (d : ℝ))) :=
        mul_le_mul_of_nonneg_left hrmsv hC₁₁
      calc Real.sqrt ((s + sd) ^ d / s ^ d) *
            (C₁₁ * scalarRms volume (ball z R') v * ((s + sd) / R') ^ 2)
          ≤ Real.sqrt ((1 + sd) ^ d) *
            (C₁₁ * (Mu * R ^ (2 - (d : ℝ))) * (4 * (1 + sd) ^ 2 * (s / R) ^ 2)) :=
            mul_le_mul h1 (mul_le_mul h4 h2 (sq_nonneg _) (by positivity))
              (mul_nonneg (mul_nonneg hC₁₁ (Real.sqrt_nonneg _)) (sq_nonneg _))
              (Real.sqrt_nonneg _)
        _ = C₁ * (s / R) ^ 2 * R ^ (2 - (d : ℝ)) := by rw [hC₁]; ring
    -- the equation of `u - ψ`
    have hR2c := ball_subset_compl_c821c (x := x) (y := y) (ρ := R / 2)
      (by rw [← hRdef]; linarith)
    have hφw : ∀ k, HasWeakGradient univ (D.φ (unitVector k)) (D.Dφ (unitVector k)) := fun k =>
      (D.corrector_h1 (unitVector k) (euclideanNorm_unitVector k)).2
    have hφdiv : ∀ k, HasWeakDivergence univ
        (fun z => (a z).mulVec (unitVector k + D.Dφ (unitVector k) z)) (fun _ => 0) := fun k =>
      D.corrector_divergence (unitVector k) (euclideanNorm_unitVector k)
    have hψ : HasWeakGradient univ
        (fun w => cS + dot p (w - x) + ∑ k, p k * D.φ (unitVector k) w)
        (fun w => p + ∑ k, p k • D.Dφ (unitVector k) w) := by
      have h3 := hasWeakGradient_add (hasWeakGradient_dot p)
        (hasWeakGradient_finset_sum_const_mul Finset.univ p (f := fun k => D.φ (unitVector k))
          (g := fun k => D.Dφ (unitVector k)) fun k _ => hφw k)
      refine (HasWeakGradient.sub_const h3 (dot p x - cS)).congr_ae
        (Eventually.of_forall fun w => ?_) (Eventually.of_forall fun w => rfl)
      simp only [hdotsub]
      ring
    have hw := hasWeakGradient_sub (hasWeakGradient_mono hR2c hug)
      (hasWeakGradient_mono (subset_univ _) hψ)
    have hp : (∑ k, p k • unitVector k : Vec d) = p := by
      funext j
      simp [unitVector, Pi.single_apply]
    have hsumdiv : HasWeakDivergence univ
        (fun w => ∑ k, p k • (a w).mulVec (unitVector k + D.Dφ (unitVector k) w))
        (fun _ => 0) :=
      hasWeakDivergence_finset_sum Finset.univ
        (F := fun k w => p k • (a w).mulVec (unitVector k + D.Dφ (unitVector k) w))
        (fun k _ => by simpa only [mul_zero] using hasWeakDivergence_const_smul (hφdiv k) (p k))
    have hdiv' : HasWeakDivergence (ball x (R / 2)) (fun w => (a w).mulVec (g w) -
        ∑ k, p k • (a w).mulVec (unitVector k + D.Dφ (unitVector k) w)) (fun _ => 0) := by
      simpa only [sub_zero] using hasWeakDivergence_sub (hasWeakDivergence_mono_set hR2c hdiv)
        (hasWeakDivergence_mono_set (subset_univ _) hsumdiv)
    have heq : (fun w => (a w).mulVec (g w) -
        ∑ k, p k • (a w).mulVec (unitVector k + D.Dφ (unitVector k) w)) =
        fun w => (a w).mulVec (g w - (p + ∑ k, p k • D.Dφ (unitVector k) w)) := by
      funext w
      have hpe : ∑ k, p k • (a w).mulVec (unitVector k) = (a w).mulVec p := by
        conv_rhs => rw [← hp]
        rw [Matrix.mulVec_sum]
        simp only [Matrix.mulVec_smul]
      simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul,
        smul_add, Finset.sum_add_distrib, hpe]
    rw [heq] at hdiv'
    -- the `L²` bounds
    have hgv : MemLp g 2 (volume.restrict (ball x (R / 2))) :=
      memLp_pi_iff.2 (hgL x (R / 2) (by rw [← hRdef]; linarith))
    have hDv : ∀ k, MemLp (D.Dφ (unitVector k)) 2 (volume.restrict (ball x (R / 2))) := fun k =>
      (memLp_ball_of_isH1Loc_c821c (D.corrector_h1 _ (euclideanNorm_unitVector k)) x (R / 2)).2
    have hgLS : ∀ i, MemLp (fun z => (g z - (p + ∑ k, p k • D.Dφ (unitVector k) z)) i) 2
        (volume.restrict (ball x (R / 2))) := fun i =>
      (hgv.sub ((memLp_const p).add
        (memLp_finsetSum _ fun k _ => (hDv k).const_smul (p k)))).eval i
    have hu : MemLp u 2 (volume.restrict (ball x (R / 2))) := by
      refine MemLp.of_bound (hum x (R / 2) (by rw [← hRdef]; linarith))
        (Mu * R ^ (2 - (d : ℝ)) + |c|) ?_
      refine (ae_restrict_iff' (measurableSet_ball x _)).2 (Eventually.of_forall fun w hw => ?_)
      rw [Real.norm_eq_abs]
      have h1 := hubd w (hsub34 _ (by linarith) hw)
      have h2 := abs_add_le (u w - c) c
      rw [sub_add_cancel] at h2
      linarith
    have hE : ∀ᵐ z ∂(volume.restrict (ball x (R / 2))),
        |homogenizedEllipticGreen A (z - y) - u z| ≤ CE₁ * R ^ (-δ) * R ^ (2 - (d : ℝ)) :=
      (ae_restrict_iff' (measurableSet_ball x _)).2 (Eventually.of_forall fun z hz => by
        rw [abs_sub_comm]
        exact h74R z (hsub34 _ (by linarith) hz))
    -- the bounds of `Ḡ` on `B_{R/2}(x)`
    have hxy0 : 0 < euclideanNorm (x - y) := by rw [← hRdef]; exact hR0
    have hR2' : (R / 2) ^ (-(d : ℝ)) = (2 : ℝ) ^ (d : ℝ) * R ^ (-(d : ℝ)) := by
      rw [Real.div_rpow hR0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        div_inv_eq_mul]
      ring
    have hX2 : 0 ≤ (2 : ℝ) ^ (d : ℝ) * R ^ (-(d : ℝ)) := by positivity
    have hkey : ∀ M, 0 ≤ M → M ≤ M₂ + N₂ →
        (d : ℝ) * ((d : ℝ) * (M * (R / 2) ^ (-(d : ℝ)))) ≤ G₂ * R ^ (-(d : ℝ)) := by
      intro M hM0 hM
      rw [hR2', hG₂]
      have := mul_le_mul_of_nonneg_left hM (by positivity :
        (0 : ℝ) ≤ (d : ℝ) * d * ((2 : ℝ) ^ (d : ℝ) * R ^ (-(d : ℝ))))
      linarith
    have hkey1 : ∀ M, 0 ≤ M → M ≤ M₂ + N₂ →
        (d : ℝ) * (M * (R / 2) ^ (-(d : ℝ))) ≤ G₂ * R ^ (-(d : ℝ)) := fun M hM0 hM =>
      (le_mul_of_one_le_left (by positivity) hd1).trans (hkey M hM0 hM)
    have hzseg : ∀ z ∈ ball x (R / 2), 2 * euclideanNorm (z - x) ≤ euclideanNorm (x - y) :=
      fun z hz => by
        have hz' : euclideanNorm (z - x) < R / 2 := hz
        rw [← hRdef]
        linarith
    have hhalf : euclideanNorm (x - y) / 2 = R / 2 := by rw [← hRdef]
    have hB1 : ∀ z ∈ ball x (R / 2), ∀ k,
        |coordinateDerivative k (homogenizedEllipticGreen A) (x - y) -
          coordinateDerivative k (homogenizedEllipticGreen A) (z - y)| ≤
            G₂ * R ^ (-(d : ℝ)) * euclideanNorm (z - x) := by
      intro z hz k
      obtain ⟨-, hk, -⟩ := hseg A hsymm hA (x - y) (z - x) hxy0 (hzseg z hz)
      have h := hk k
      rw [show x - y + (z - x) = z - y by abel, abs_sub_comm, hhalf] at h
      exact h.trans (mul_le_mul_of_nonneg_right (hkey1 M₂ hM₂ (by linarith))
        (Real.sqrt_nonneg _))
    have hB2 : ∀ z ∈ ball x (R / 2), |homogenizedEllipticGreen A (z - y) -
        homogenizedEllipticGreen A (x - y) -
          dot (gradient (homogenizedEllipticGreen A) (x - y)) (z - x)| ≤
            G₂ * R ^ (-(d : ℝ)) * euclideanNorm (z - x) ^ 2 := by
      intro z hz
      obtain ⟨-, -, h⟩ := hseg A hsymm hA (x - y) (z - x) hxy0 (hzseg z hz)
      rw [show x - y + (z - x) = z - y by abel, fderiv_apply_eq_dot_gradient, hhalf] at h
      refine h.trans (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right
        (hkey M₂ hM₂ (by linarith)) (sq_nonneg _)))
    have hB3 : ∀ z ∈ ball x (R / 2), ∀ k,
        euclideanNorm (gradient (coordinateDerivative k (homogenizedEllipticGreen A)) (z - y)) ≤
          G₂ * R ^ (-(d : ℝ)) := by
      intro z hz k
      have hz' : euclideanNorm (z - x) < R / 2 := hz
      have hzy2 : R / 2 ≤ euclideanNorm (z - y) := by
        have h1 := norm_sub_le_c821c x z y
        rw [euclideanNorm_sub_symm x z] at h1
        linarith
      have hzy0 : 0 < euclideanNorm (z - y) := by linarith
      have hpow := rpow_le_of_div_le_c821c hR0 (by norm_num : (0 : ℝ) < 2) hzy2
        (by linarith : -(d : ℝ) ≤ 0)
      rw [neg_neg, ← hR2'] at hpow
      refine (norm_le_sum_abs_c821c _).trans ?_
      calc ∑ i, |gradient (coordinateDerivative k (homogenizedEllipticGreen A)) (z - y) i|
          ≤ ∑ _i : Fin d, N₂ * (R / 2) ^ (-(d : ℝ)) := Finset.sum_le_sum fun i _ =>
            (hb2 A hsymm hA _ hzy0 i k).trans (mul_le_mul_of_nonneg_left hpow hN₂)
        _ = (d : ℝ) * (N₂ * (R / 2) ^ (-(d : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ G₂ * R ^ (-(d : ℝ)) := hkey1 N₂ hN₂ (by linarith)
    have hB4 : ‖gradient (homogenizedEllipticGreen A) (x - y)‖ ≤ N₁ * R ^ (1 - (d : ℝ)) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
      rw [Real.norm_eq_abs, hRdef]
      exact hb1 A hsymm hA (x - y) hxy0 k
    obtain ⟨hm, hb⟩ := hS a x y p R cS (X x) (X y) r (homogenizedEllipticGreen A) u g D.φ D.Dφ
      hRdef hR1 (hX1 x) hXr hrs hR4 hXx hR2 habs hXyR hu hgLS hw hdiv' hC hE hB1 hB2 hB3 hB4
      hφw hφdiv (fun k i => (hDv k).eval i) (hXc x).2.1 (hXc y).1 hφm
    refine ⟨hm, hb.trans ?_⟩
    have h1 : R ^ (-min θ' (min (δ - θ') (min (θ * (1 - θ')) δ₁))) ≤ R ^ (-e) :=
      Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
    calc CS * R ^ (-min θ' (min (δ - θ') (min (θ * (1 - θ')) δ₁))) * R ^ (1 - (d : ℝ))
        ≤ CS * R ^ (-e) * R ^ (1 - (d : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hCS) hP0
      _ ≤ (CS + 2 * CL) * R ^ (-e) * R ^ (1 - (d : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hRe0) hP0
  · ------------------------------------------------------------------
    -- large radii
    have h11c := ball_subset_compl_c821c (x := x) (y := y) (ρ := 11 * R / 16)
      (by rw [← hRdef]; linarith)
    have hE : ∀ᵐ w ∂(volume.restrict (ball x (11 * R / 16))),
        |u w - homogenizedEllipticGreen A (w - y)| ≤ CE₁ * R ^ (-δ) * R ^ (2 - (d : ℝ)) :=
      (ae_restrict_iff' (measurableSet_ball x _)).2 (Eventually.of_forall fun w hw =>
        h74R w (hsub34 _ (by linarith) hw))
    obtain ⟨hm, hb⟩ := hL a A hsymm hA D x y R (X y) r u g hRdef hR0 hXyR hr0 hrR (hXc y).1
      (hXc y).2.2 hφm (hasWeakGradient_mono h11c hug) (hasWeakDivergence_mono_set h11c hdiv)
      (hgL x _ (by rw [← hRdef]; linarith)) (hum x _ (by rw [← hRdef]; linarith)) hE
    refine ⟨hm, hb.trans ?_⟩
    have hRr : R / r ≤ R ^ δ₁ := by
      have h1 : R ^ δ₁ = R / R ^ (1 - δ₁) := by
        rw [Real.rpow_sub hR0, Real.rpow_one]
        field_simp
      rw [h1]
      exact div_le_div_of_nonneg_left hR0.le (by positivity) hrl.le
    have hsq : Real.sqrt ((R / r) ^ d) ≤ R ^ (δ₁ * d / 2) := by
      calc Real.sqrt ((R / r) ^ d) ≤ Real.sqrt ((R ^ δ₁) ^ d) :=
            Real.sqrt_le_sqrt (pow_le_pow_left₀ (by positivity) hRr d)
        _ = R ^ (δ₁ * d / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le, Real.sqrt_eq_rpow,
              ← Real.rpow_mul hR0.le]
            ring_nf
    have hm2 : R ^ (-δ) + R ^ (-θ) ≤ 2 * R ^ (-min δ θ) := by
      have h1 : R ^ (-δ) ≤ R ^ (-min δ θ) :=
        Real.rpow_le_rpow_of_exponent_le hR1 (neg_le_neg (min_le_left _ _))
      have h2 : R ^ (-θ) ≤ R ^ (-min δ θ) :=
        Real.rpow_le_rpow_of_exponent_le hR1 (neg_le_neg (min_le_right _ _))
      linarith
    have hprod : R ^ (δ₁ * d / 2) * R ^ (-min δ θ) ≤ R ^ (-e) := by
      rw [← Real.rpow_add hR0]
      exact Real.rpow_le_rpow_of_exponent_le hR1 (by linarith [heL])
    calc CL * Real.sqrt ((R / r) ^ d) * (R ^ (-δ) + R ^ (-θ)) * R ^ (1 - (d : ℝ))
        ≤ CL * R ^ (δ₁ * d / 2) * (2 * R ^ (-min δ θ)) * R ^ (1 - (d : ℝ)) := by
          gcongr
      _ = 2 * CL * (R ^ (δ₁ * d / 2) * R ^ (-min δ θ)) * R ^ (1 - (d : ℝ)) := by ring
      _ ≤ 2 * CL * R ^ (-e) * R ^ (1 - (d : ℝ)) := by gcongr
      _ ≤ (CS + 2 * CL) * R ^ (-e) * R ^ (1 - (d : ℝ)) := by gcongr; linarith

/-- **(8.75) for one coefficient field, `d > 2`** (filled gap: the combination of Step 3 in
elliptic form, AKM.txt 21443–21445). Constants `K₀`, `C` depending on `d, Λ, θ, θ', δ, δ₁, K, C_E`
and the `C^{1,1}` constant. Data: a `CorrectorData` with (3.94), (3.85), (6.13) above a scale
`X ⩾ 1` at every centre; a scale `X₁₁` of the `C^{1,1}` estimate (Theorem 3.8 (iii)₁) at the
centres `z` with `|w - z| ⩽ √d`, `X₁₁(z) ⩽ X(w)` (the lattice); first-order Liouville for `D.φ`;
`u` with the weak gradient `g` solving the equation on `ℝ^d \ {y}`, `g ∈ L²` of the balls away from
`y`, and (8.74) at distance `⩾ R/4` from `y`. Then for `R = |x - y|` large (four conditions), the
scales `X(x), X(y) ⩽ R^{1-θ'}` and `r ∈ [X(x), R/2]`:
`‖g - ∇F‖_{L̲²(B_r(x))} ⩽ C R^{-e} R^{1-d}`, `e = corollary821Exponent d θ θ' δ δ₁`.

Small radii `r ⩽ R^{1-δ₁}`: `vectorRms_grad_sub_ellipticTwoScale_small_le_of_scales`, with the
`C^{1,1}` estimate for `G(·, y) - Ḡ(x - y)` on `B_{3R/4 - √d}(z)`, moved to the centre `x`
(`scalarRms_sub_le_of_shift`), and the element of `A₁` written as a corrected affine function.
Large radii: `vectorRms_grad_sub_ellipticTwoScale_large_le`, with `(R/r)^{d/2} ⩽ R^{δ₁ d/2}`, at
the same scale `X(y)` at `y` as the small radii. The exponent is positive under the condition
`δ₁ d/2 < min(δ, θ)` (with `0 < θ' < min(δ, 1)`, `δ₁ > 0`; `corollary821Exponent_pos`). -/
theorem vectorRms_grad_sub_ellipticTwoScale_le (hd : 2 < d) {Λ : ℝ} (hΛ : 1 < Λ)
    {θ θ' δ δ₁ K CE C₁₁ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hθ' : 0 ≤ θ') (hδ : 0 ≤ δ)
    (hK : 0 ≤ K) (hCE : 0 ≤ CE) (hC₁₁ : 0 ≤ C₁₁) :
    ∃ K₀ C : ℝ, 0 < K₀ ∧ 0 ≤ C ∧ ∀ (a : CoefficientField d Λ) (A : Mat d), A.transpose = A →
      HomogenizedMatrixBounds A Λ → ∀ (D : CorrectorData a A) (X X₁₁ : Vec d → ℝ)
      (u : Vec d → ℝ) (g : Vec d → Vec d) (x y : Vec d) (R r : ℝ),
      (∀ w, 1 ≤ X w) →
      (∀ w, CorrectorOscillationAbove D.φ w (X w) θ K ∧ CorrectorL2Above D.φ w (X w) θ K ∧
        FluxCorrectorL2Above D.S w (X w) θ K) →
      (∀ w, ∃ z, euclideanNorm (w - z) ≤ Real.sqrt d ∧ X₁₁ z ≤ X w) →
      (∀ (z : Vec d) (R' : ℝ), X₁₁ z ≤ R' → ∀ v, IsSolutionBallAt a z R' v →
        ∃ φ ∈ solutionGrowthSpace a 1, ∀ s : ℝ, X₁₁ z ≤ s → s ≤ R' →
          scalarRms volume (ball z s) (fun w => v w - φ w) ≤
            C₁₁ * (s / R') ^ 2 * scalarRms volume (ball z R') v) →
      (∀ v ∈ solutionGrowthSpace a 1, ∃ (c : ℝ) (p : Vec d), ∀ᵐ w ∂(volume : Measure (Vec d)),
        v w = c + dot p w + ∑ i, p i * D.φ (unitVector i) w) →
      (∀ k, Measurable (D.φ (unitVector k))) →
      HasWeakGradient {y}ᶜ u g →
      HasWeakDivergence {y}ᶜ (fun w => (a w).mulVec (g w)) (fun _ => 0) →
      (∀ (z : Vec d) (ρ : ℝ), ρ < euclideanNorm (z - y) → ∀ i,
        MemLp (fun w => g w i) 2 (volume.restrict (ball z ρ))) →
      (∀ w, R / 4 ≤ euclideanNorm (w - y) →
        |u w - homogenizedEllipticGreen A (w - y)| ≤
          CE * euclideanNorm (w - y) ^ (-δ) * euclideanNorm (w - y) ^ (2 - (d : ℝ))) →
      R = euclideanNorm (x - y) → 1 ≤ R → 8 * Real.sqrt d ≤ R → 4 * R ^ (1 - δ₁) ≤ R →
      2 * R ^ (1 - θ') ≤ R → 2 * K₀ * d * K ≤ (R ^ (1 - θ')) ^ θ →
      X x ≤ R ^ (1 - θ') → X y ≤ R ^ (1 - θ') → X x ≤ r → r ≤ R / 2 →
      MemLp (fun w => g w - ellipticGreenTwoScaleExpansionGrad A D.φ D.Dφ w y) 2
          (volume.restrict (ball x r)) ∧
        vectorRms volume (ball x r)
            (fun w => g w - ellipticGreenTwoScaleExpansionGrad A D.φ D.Dφ w y) ≤
          C * R ^ (-corollary821Exponent d θ θ' δ δ₁) * R ^ (1 - (d : ℝ)) := by
  obtain ⟨K₀, hK₀, h⟩ := vectorRms_grad_sub_ellipticTwoScale_le_uniform_of_two_le hd.le
  obtain ⟨C, hC, h'⟩ := h Λ θ θ' δ δ₁ K CE C₁₁ hΛ hθ hθ1 hθ' hδ hK hCE hC₁₁
  exact ⟨K₀, C, hK₀, hC, h'⟩

/-! ## The statements for `d > 2` -/

/-- The case `d > 2` of `vectorRms_grad_sub_ellipticTwoScale_le_uniform_of_two_le`. -/
theorem vectorRms_grad_sub_ellipticTwoScale_le_uniform (hd : 2 < d) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ (Λ θ θ' δ δ₁ K CE C₁₁ : ℝ), 1 < Λ → 0 < θ → θ ≤ 1 → 0 ≤ θ' → 0 ≤ δ →
      0 ≤ K → 0 ≤ CE → 0 ≤ C₁₁ →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : CoefficientField d Λ) (A : Mat d), A.transpose = A →
      HomogenizedMatrixBounds A Λ → ∀ (D : CorrectorData a A) (X X₁₁ : Vec d → ℝ)
      (u : Vec d → ℝ) (g : Vec d → Vec d) (x y : Vec d) (R r : ℝ),
      (∀ w, 1 ≤ X w) →
      (∀ w, CorrectorOscillationAbove D.φ w (X w) θ K ∧ CorrectorL2Above D.φ w (X w) θ K ∧
        FluxCorrectorL2Above D.S w (X w) θ K) →
      (∀ w, ∃ z, euclideanNorm (w - z) ≤ Real.sqrt d ∧ X₁₁ z ≤ X w) →
      (∀ (z : Vec d) (R' : ℝ), X₁₁ z ≤ R' → ∀ v, IsSolutionBallAt a z R' v →
        ∃ φ ∈ solutionGrowthSpace a 1, ∀ s : ℝ, X₁₁ z ≤ s → s ≤ R' →
          scalarRms volume (ball z s) (fun w => v w - φ w) ≤
            C₁₁ * (s / R') ^ 2 * scalarRms volume (ball z R') v) →
      (∀ v ∈ solutionGrowthSpace a 1, ∃ (c : ℝ) (p : Vec d), ∀ᵐ w ∂(volume : Measure (Vec d)),
        v w = c + dot p w + ∑ i, p i * D.φ (unitVector i) w) →
      (∀ k, Measurable (D.φ (unitVector k))) →
      HasWeakGradient {y}ᶜ u g →
      HasWeakDivergence {y}ᶜ (fun w => (a w).mulVec (g w)) (fun _ => 0) →
      (∀ (z : Vec d) (ρ : ℝ), ρ < euclideanNorm (z - y) → ∀ i,
        MemLp (fun w => g w i) 2 (volume.restrict (ball z ρ))) →
      (∀ w, R / 4 ≤ euclideanNorm (w - y) →
        |u w - homogenizedEllipticGreen A (w - y)| ≤
          CE * euclideanNorm (w - y) ^ (-δ) * euclideanNorm (w - y) ^ (2 - (d : ℝ))) →
      R = euclideanNorm (x - y) → 1 ≤ R → 8 * Real.sqrt d ≤ R → 4 * R ^ (1 - δ₁) ≤ R →
      2 * R ^ (1 - θ') ≤ R → 2 * K₀ * d * K ≤ (R ^ (1 - θ')) ^ θ →
      X x ≤ R ^ (1 - θ') → X y ≤ R ^ (1 - θ') → X x ≤ r → r ≤ R / 2 →
      MemLp (fun w => g w - ellipticGreenTwoScaleExpansionGrad A D.φ D.Dφ w y) 2
          (volume.restrict (ball x r)) ∧
        vectorRms volume (ball x r)
            (fun w => g w - ellipticGreenTwoScaleExpansionGrad A D.φ D.Dφ w y) ≤
          C * R ^ (-corollary821Exponent d θ θ' δ δ₁) * R ^ (1 - (d : ℝ)) :=
  vectorRms_grad_sub_ellipticTwoScale_le_uniform_of_two_le hd.le

end QSH
