import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38RoundIII
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximationProof
import QuantitativeStochasticHomogenization.Ch03.Sec03.DimensionA1
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorLinearCombination
import QuantitativeStochasticHomogenization.Ch04.Sec01.BaseExponent
import QuantitativeStochasticHomogenization.Ch04.Sec01.HomogenizedBoundsFromMeasurability
import QuantitativeStochasticHomogenization.Ch04.Sec01.UniformGaussianRate
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma316Liouville

/-!
# Definition 4.5: the minimal scale `𝒴ₛ`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.1, Definition 4.5: `𝒴ₛ` is the maximum of the random scales of Theorem 3.8 (for `k = 1`),
Proposition 3.21 and Proposition 4.3; it is `O_s(C(s, d, Λ))`, and `r ≥ 𝒴ₛ` implies each of their
conclusions. `𝒴ₛ(x)` is the same scale at the centre `x` (Remark 3.13).

`IsMinimalScale P S s δ μ C Y` records these properties of `Y`; `exists_isMinimalScale` gives one,
with exponents and constant chosen before the law: `Y(a, x)` is the maximum of the scales of
`theorem_3_8_i_one_at`, `theorem_3_8_ii_one_at`, `theorem_3_8_iii_one_at`, of Proposition 3.21 at
`τ = s` (`uniformGaussianCorrectorRate`) and of Proposition 4.3 (`proposition43_at`). Every
conclusion is kept when the scale grows, when the constant grows and, as `Y ≥ 1`, when the exponent
decreases; so `δ` is the smaller of the exponents of `(i)₁` and `(ii)₁`, `μ` is the rate of
Proposition 3.21 (which is also the rate of Proposition 4.3), and `C` is the largest of the
constants.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

/-! ## Definition 4.5 -/

/-- **Definition 4.5 (minimal scale 𝒴ₛ)**, `k = 1` of Theorem 3.8: `Y` is a minimal scale at exponent `s` with
exponents `δ, μ` and constant `C` if it is jointly measurable in `(a, x)`, at least `1`, `O_s(C)` at every centre
`x`, and `r ≥ Y(a, x)` implies the conclusions of Theorem 3.8 `(i)₁–(iii)₁` (balls centred at `x`), Proposition 3.21
(the bounds (3.101)–(3.103) at the mask `Φ_{x,r}`) and Proposition 4.3 (at `Φ_{x,r}`). The book's 𝒴ₛ is the maximum of
the scales of these results; `exists_isMinimalScale` gives one. -/
structure IsMinimalScale (P : Measure (CoefficientField d Λ)) (S : HomogenizationData P) (s δ μ C : ℝ)
    (Y : CoefficientField d Λ → Vec d → ℝ) : Prop where
  measurable : Measurable (Function.uncurry Y)
  one_le : ∀ a x, 1 ≤ Y a x
  osBound : ∀ x, OsBound P (fun a => Y a x) s C
  homogenized : S.homogenized = homogenizedMatrix P
  thm38_i : ∀ᵐ a ∂P, ∀ x : Vec d, ∀ u ∈ solutionGrowthSpace a 1,
    ∃ p ∈ harmonicPolys (homogenizedMatrix P) 1, ∀ R : ℝ, Y a x ≤ R →
      scalarRms volume (ball x R) (fun y => u y - p y) ≤ C * R ^ (-δ) * scalarRms volume (ball x R) p
  thm38_ii : ∀ᵐ a ∂P, ∀ x : Vec d, ∀ p ∈ harmonicPolys (homogenizedMatrix P) 1,
    ∃ u ∈ solutionGrowthSpace a 1, ∀ R : ℝ, Y a x ≤ R →
      scalarRms volume (ball x R) (fun y => u y - p y) ≤ C * R ^ (-δ) * scalarRms volume (ball x R) p
  thm38_iii : ∀ᵐ a ∂P, ∀ x : Vec d, ∀ R : ℝ, Y a x ≤ R → ∀ u, IsSolutionBallAt a x R u →
    ∃ φ ∈ solutionGrowthSpace a 1, ∀ r : ℝ, Y a x ≤ r → r ≤ R →
      scalarRms volume (ball x r) (fun y => u y - φ y) ≤ C * (r / R) ^ 2 * scalarRms volume (ball x R) u
  prop321 : ∀ x : Vec d, ∀ᵐ a ∂P, ∀ r : ℝ, Y a x ≤ r →
    GaussianAverageBounds a S.homogenized (correctedField S a) x r (C * r ^ (-μ))
  prop43 : ∀ x : Vec d, ∀ᵐ a ∂P, ∀ r : ℝ, Y a x ≤ r → ∀ p q : Vec d,
    |J1Heat a x r p q - homogenizedJ1 S.homogenized p q| ≤
      C * r ^ (-μ) * (euclideanNorm p ^ 2 + euclideanNorm q ^ 2)

/-! ## The ingredients -/

/-- The homogenized matrix of a homogenization datum is the homogenized matrix `ā` of Definition 1.2:
both quadratic forms are the limit (1.22), and both matrices are symmetric. -/
private theorem homogenized_eq_homogenizedMatrix {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) (hΛ : 0 ≤ Λ) (S : HomogenizationData P) :
    S.homogenized = homogenizedMatrix P := by
  have hq : ∀ e : Vec d,
      dot e (S.homogenized.mulVec e) = dot e ((homogenizedMatrix P).mulVec e) := by
    intro e
    have h := tendsto_nhds_unique (S.variational_limit e) (tendsto_expectedDirichletEnergy hP hΛ e)
    rw [limitDirichletEnergy_eq_homogenizedMatrix hP hΛ e] at h
    linarith
  have hpol : ∀ (M : Mat d) (i j : Fin d),
      dot (unitVector i + unitVector j) (M.mulVec (unitVector i + unitVector j)) =
        M i i + M i j + M j i + M j j := by
    intro M i j
    have e : dot (unitVector i + unitVector j) (M.mulVec (unitVector i + unitVector j)) =
        dot (unitVector i) (M.mulVec (unitVector i)) +
          dot (unitVector i) (M.mulVec (unitVector j)) +
          dot (unitVector j) (M.mulVec (unitVector i)) +
          dot (unitVector j) (M.mulVec (unitVector j)) := by
      simp only [dot_eq_dotProduct, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
      ring
    rw [e, dot_unitVector_mulVec, dot_unitVector_mulVec, dot_unitVector_mulVec,
      dot_unitVector_mulVec]
  ext i j
  have h1 := hq (unitVector i + unitVector j)
  rw [hpol, hpol] at h1
  have h2 := hq (unitVector i)
  have h3 := hq (unitVector j)
  rw [dot_unitVector_mulVec, dot_unitVector_mulVec] at h2 h3
  have hs : S.homogenized j i = S.homogenized i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun S.symmetric i) j
  have hs' : homogenizedMatrix P j i = homogenizedMatrix P i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (homogenizedMatrix_transpose hP hΛ) i) j
  linarith

/-- (4.12) almost surely, from Theorem 3.8 for `k = 1` (`ae_gradients_harmonicA1` with the
first-order Liouville theorem). -/
private theorem ae_gradientsOfA1AreCorrected (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) (S : HomogenizationData P) :
    ∀ᵐ a ∂P, GradientsOfA1AreCorrected S a := by
  have hcf : ∀ (a : CoefficientField d Λ) (p : Vec d),
      correctedAffineGrad S a p = correctedField S a p := fun a p => by
    funext x
    rw [correctedAffineGrad, correctedField]
    simp only [correctedCoordinate, smul_add, Finset.sum_add_distrib, sum_smul_unitVector_eq]
  filter_upwards [ae_gradients_harmonicA1 firstOrderLiouville_printed hd hΛ hP S] with a ha
  refine ⟨fun w => ?_, fun ξ => ?_⟩
  · obtain ⟨c, hc, -⟩ := ha.1 w
    refine ⟨c, ?_⟩
    filter_upwards [hc] with x hx
    rw [hx, hcf]
  · obtain ⟨w, -, hw⟩ := ha.2 ξ
    exact ⟨w, Eventually.of_forall fun x => by rw [hw, hcf]⟩

/-- A bound `C R^{-δ} N` is kept for a larger constant and a smaller exponent when `R ≥ 1`. -/
private theorem mul_rpow_neg_mul_le {C C' δ δ' R N : ℝ} (hC : 0 ≤ C) (hCC : C ≤ C')
    (hδ : δ' ≤ δ) (hR : 1 ≤ R) (hN : 0 ≤ N) : C * R ^ (-δ) * N ≤ C' * R ^ (-δ') * N := by
  have h1 : R ^ (-δ) ≤ R ^ (-δ') := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have h0 : 0 ≤ R ^ (-δ) := Real.rpow_nonneg (zero_le_one.trans hR) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul hCC h1 h0 (hC.trans hCC)) hN

/-! ## Existence of the minimal scale -/

/-- Existence of the minimal scale, with exponents and constant chosen before the law. -/
theorem exists_isMinimalScale (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ δ μ C : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < μ ∧ 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
        ∃ (S : HomogenizationData P) (Y : CoefficientField d Λ → Vec d → ℝ), IsMinimalScale P S s δ μ C Y := by
  obtain ⟨δ₁, hδ₁0, hδ₁1, C₁, CX₁, hC₁, hCX₁, h1⟩ := theorem_3_8_i_one_at hd hΛ hs hsd
  obtain ⟨δ₂, hδ₂0, -, C₂, CX₂, hC₂, hCX₂, h2⟩ := theorem_3_8_ii_one_at hd hΛ hs hsd
  obtain ⟨C₃, CX₃, hC₃, hCX₃, h3⟩ := theorem_3_8_iii_one_at hd hΛ hs hsd
  obtain ⟨Cg, μg, hCμ, hG⟩ := uniformGaussianCorrectorRate d hd Λ hΛ
  obtain ⟨hC₄, hμ⟩ := hCμ s hs hsd
  obtain ⟨K₄, hK₄⟩ : ∃ K₄ : ℝ,
      K₄ = (2 : ℝ) ^ s⁻¹ * max (Cg s) (max 1 ((5 * Cg s) ^ (μg s)⁻¹) / Real.log 2 ^ s⁻¹) :=
    ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (2 : ℝ) ^ s⁻¹ * max ((2 : ℝ) ^ s⁻¹ * max ((2 : ℝ) ^ s⁻¹ *
      max ((2 : ℝ) ^ s⁻¹ * max CX₁ CX₂) CX₃) (Cg s)) K₄ := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = max (max (max C₁ C₂) (max C₃ (7 * Cg s))) K := ⟨_, rfl⟩
  have h2s : 0 < (2 : ℝ) ^ s⁻¹ := Real.rpow_pos_of_pos two_pos _
  have hK₄0 : 0 < K₄ := hK₄ ▸ mul_pos h2s (lt_max_of_lt_left hC₄)
  have hK0 : 0 < K := hK ▸ mul_pos h2s (lt_max_of_lt_right hK₄0)
  have hCK : K ≤ C := hC ▸ le_max_right _ _
  have hC1 : C₁ ≤ C := hC ▸ le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have hC2 : C₂ ≤ C := hC ▸ le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have hC3 : C₃ ≤ C := hC ▸ le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
  have hC7 : 7 * Cg s ≤ C := hC ▸ le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  have hC4 : Cg s ≤ C := by linarith
  refine ⟨min δ₁ δ₂, μg s, C, lt_min hδ₁0 hδ₂0, (min_le_left _ _).trans hδ₁1, hμ,
    hK0.trans_le hCK, fun P hP => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨S, hS⟩ := hG P hP
  have hrate := hS s hs hsd
  have hA := S.homogenizedMatrixBounds (by linarith : (0 : ℝ) ≤ Λ)
  obtain ⟨X₄, hX₄m, -, hX₄⟩ :=
    proposition43_at S hA (ae_gradientsOfA1AreCorrected hd hΛ hP S) hs hμ hrate
  obtain ⟨Xg, hXgm, hXg⟩ := hrate
  obtain ⟨X₁, hX₁m, hX₁os, hX₁1, hX₁⟩ := h1 P hP
  obtain ⟨X₂, hX₂m, hX₂os, -, hX₂⟩ := h2 P hP
  obtain ⟨X₃, hX₃m, hX₃os, -, hX₃⟩ := h3 P hP
  obtain ⟨Y, hY⟩ : ∃ Y : CoefficientField d Λ → Vec d → ℝ,
      Y = fun a x => max (max (max (max (X₁ a x) (X₂ a x)) (X₃ a x)) (Xg a x)) (X₄ a x) :=
    ⟨_, rfl⟩
  have l1 : ∀ a x, X₁ a x ≤ Y a x := fun a x => by
    subst hY
    exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_left _ _)))
  have l2 : ∀ a x, X₂ a x ≤ Y a x := fun a x => by
    subst hY
    exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
  have l3 : ∀ a x, X₃ a x ≤ Y a x := fun a x => by
    subst hY
    exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have lg : ∀ a x, Xg a x ≤ Y a x := fun a x => by
    subst hY
    exact le_max_of_le_left (le_max_right _ _)
  have l4 : ∀ a x, X₄ a x ≤ Y a x := fun a x => by
    subst hY
    exact le_max_right _ _
  have hY1 : ∀ a x, 1 ≤ Y a x := fun a x => (hX₁1 a x).trans (l1 a x)
  refine ⟨S, Y, ⟨?_, hY1, fun x => ?_,
    homogenized_eq_homogenizedMatrix hP (by linarith) S, ?_, ?_, ?_, fun x => ?_, fun x => ?_⟩⟩
  · subst hY
    exact (((hX₁m.max hX₂m).max hX₃m).max hXgm).max hX₄m
  · have h := osBound_max (osBound_max (osBound_max (osBound_max (hX₁os x) (hX₂os x)) (hX₃os x))
      (hXg x).1) (hX₄ x).1
    rw [← hK₄, ← hK] at h
    subst hY
    exact h.mono_scale hCK
  · filter_upwards [hX₁] with a ha x u hu
    obtain ⟨p, hp, hb⟩ := ha x u hu
    refine ⟨p, hp, fun R hR => (hb R ((l1 a x).trans hR)).trans ?_⟩
    exact mul_rpow_neg_mul_le hC₁ hC1 (min_le_left _ _) ((hY1 a x).trans hR)
      (scalarRms_nonneg _ _)
  · filter_upwards [hX₂] with a ha x p hp
    obtain ⟨u, hu, hb⟩ := ha x p hp
    refine ⟨u, hu, fun R hR => (hb R ((l2 a x).trans hR)).trans ?_⟩
    exact mul_rpow_neg_mul_le hC₂ hC2 (min_le_right _ _) ((hY1 a x).trans hR)
      (scalarRms_nonneg _ _)
  · filter_upwards [hX₃] with a ha x R hR u hu
    obtain ⟨φ, hφ, hb⟩ := ha x R ((l3 a x).trans hR) u hu
    refine ⟨φ, hφ, fun r hr hrR => (hb r ((l3 a x).trans hr) hrR).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC3 (sq_nonneg _))
      (scalarRms_nonneg _ _)
  · filter_upwards [(hXg x).2] with a ha r hr
    have hr1 : 1 ≤ r := (hY1 a x).trans hr
    exact (ha r hr1 ((lg a x).trans hr)).mono
      (mul_le_mul_of_nonneg_right hC4 (Real.rpow_nonneg (zero_le_one.trans hr1) _))
  · filter_upwards [(hX₄ x).2] with a ha r hr p q
    have hr1 : 1 ≤ r := (hY1 a x).trans hr
    refine (ha r ((l4 a x).trans hr) p q).trans ?_
    have e : 7 * (Cg s * r ^ (-μg s)) = 7 * Cg s * r ^ (-μg s) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC7 (Real.rpow_nonneg (zero_le_one.trans hr1) _))
      (by positivity)

end QSH

end
