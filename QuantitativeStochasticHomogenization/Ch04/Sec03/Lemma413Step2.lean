import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma413Step1Matrix

/-!
# Lemma 4.13, Step 2: (4.37), (4.38), (4.39)

Armstrong–Kuusi–Mourrat, Section 4.3, proof of Lemma 4.13, Step 2 (AKM 8850-8903): for `q ∈ B₁`
and `r ≥ r₀`, `|∫ Φ_{x,r}(a - a_{x,r})∇v(·, Φ_{x,r}, 0, q)| = O_s(C r^{-α})` (4.37). By (4.35) it
suffices that the averages of the gradient (4.38) and of the flux (4.39) are within `O_s(C r^{-α})`
of their expectations; for the flux,
`p·∫ Φ a∇v(·, Φ, 0, q) = -J₁(Φ, p, q) + J₁(Φ, 0, q) + J₁(Φ, p, 0)` (4.16), `Fluc(s, α)` on each term, and the supremum over `p ∈ B₁` bounded by
the sum over `eᵢ`.

The averages are, as in Step 1, the polarizations `polarizationVectorOf`,
`fluxPolarizationVectorOf` of a jointly measurable version `J` of `J₁`; the sum over `eᵢ` of the
fluctuations under `Fluc(s, α)` is `polarization_sum_fluctuation`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

theorem euclideanNorm_sub_le_l413 (x y : Vec d) :
    euclideanNorm (x - y) ≤ euclideanNorm x + euclideanNorm y := by
  have h := euclideanNorm_add_le x ((-1 : ℝ) • y)
  rw [euclideanNorm_smul, abs_neg, abs_one, one_mul, neg_one_smul, ← sub_eq_add_neg] at h
  exact h

theorem abs_apply_le_euclideanNorm_l413 (q : Vec d) (j : Fin d) : |q j| ≤ euclideanNorm q := by
  unfold euclideanNorm
  refine Real.abs_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun i => q i * q i) (fun i _ => mul_self_nonneg (q i))
    (Finset.mem_univ j)

section Homogeneity

variable {J : CoefficientField d Λ → Vec d → ℝ → Vec d → Vec d → ℝ} {a : CoefficientField d Λ}
  {z : Vec d} {r : ℝ} {V U M : Mat d}

theorem polarizationVectorOf_smul_l413
    (hQ : ∀ p q, J a z r p q =
      1 / 2 * dot (V.mulVec p + U.mulVec q) (M.mulVec (V.mulVec p + U.mulVec q)))
    (c : ℝ) (q : Vec d) (i : Fin d) :
    polarizationVectorOf J a z r 0 (c • q) i = c * polarizationVectorOf J a z r 0 q i := by
  rw [polarizationVectorOf_eq_of_quadratic_l413 hQ, polarizationVectorOf_eq_of_quadratic_l413 hQ]
  simp only [Matrix.mulVec_smul, dot_eq_dotProduct_l413, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  ring

theorem fluxPolarizationVectorOf_smul_l413
    (hQ : ∀ p q, J a z r p q =
      1 / 2 * dot (V.mulVec p + U.mulVec q) (M.mulVec (V.mulVec p + U.mulVec q)))
    (c : ℝ) (q : Vec d) (i : Fin d) :
    fluxPolarizationVectorOf J a z r 0 (c • q) i = c * fluxPolarizationVectorOf J a z r 0 q i := by
  rw [fluxPolarizationVectorOf_eq_of_quadratic_l413 hQ,
    fluxPolarizationVectorOf_eq_of_quadratic_l413 hQ]
  simp only [Matrix.mulVec_smul, dot_eq_dotProduct_l413, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  ring

end Homogeneity

section Fluctuations

variable {P : Measure (CoefficientField d Λ)}
  {J : CoefficientField d Λ → Vec d → ℝ → Vec d → Vec d → ℝ}

theorem measurable_J_l413 (hJ : IsBoundedJointVersion P J) (z : Vec d) (r : ℝ) (p q : Vec d) :
    Measurable fun a => J a z r p q := by
  have hg : Measurable fun a : CoefficientField d Λ =>
      ((a, (z, r, p, q)) : CoefficientField d Λ × HeatObservationIndex d) :=
    measurable_id.prodMk measurable_const
  exact hJ.1.comp hg

theorem measurable_J_pair_l413 (hJ : IsBoundedJointVersion P J) (r : ℝ) (p q : Vec d) :
    Measurable fun w : CoefficientField d Λ × Vec d => J w.1 w.2 r p q := by
  have hg : Measurable fun w : CoefficientField d Λ × Vec d =>
      ((w.1, (w.2, r, p, q)) : CoefficientField d Λ × HeatObservationIndex d) :=
    measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  exact hJ.1.comp hg

theorem measurable_polarizationVectorOf_l413 (hJ : IsBoundedJointVersion P J) (z : Vec d)
    (r : ℝ) (p q : Vec d) : Measurable fun a => polarizationVectorOf J a z r p q := by
  refine measurable_pi_iff.mpr fun i => ?_
  have hm := fun p q => measurable_J_l413 hJ z r p q
  simp only [polarizationVectorOf]
  exact (((hm _ _).sub (hm _ _)).sub (hm _ _)).const_mul 4

theorem measurable_fluxPolarizationVectorOf_l413 (hJ : IsBoundedJointVersion P J) (z : Vec d)
    (r : ℝ) (p q : Vec d) : Measurable fun a => fluxPolarizationVectorOf J a z r p q := by
  refine measurable_pi_iff.mpr fun i => ?_
  have hm := fun p q => measurable_J_l413 hJ z r p q
  simp only [fluxPolarizationVectorOf]
  exact (((hm _ _).sub (hm _ _)).sub (hm _ _)).const_mul (-4)

/-- **(4.38), pathwise**: for `|q| ≤ 1`, almost surely the average of `∇v(·, Φ_{z,r}, 0, q)` minus
its expectation is at most `∑ⱼ` the same quantity at `q = eⱼ`, by the linearity of
`q ↦ ∇v(·, Φ_{z,r}, 0, q)` (in the polarization form (4.20)). -/
theorem ae_norm_polarizationVectorOf_sub_le [IsProbabilityMeasure P]
    (hJ : IsBoundedJointVersion P J) (hQ : IsQuadraticInLoads P J) (z : Vec d) {r : ℝ}
    (hr : 0 < r) (q : Vec d) (hq : euclideanNorm q ≤ 1) :
    ∀ᵐ a ∂P, euclideanNorm (polarizationVectorOf J a z r 0 q -
        fun k => ∫ a', polarizationVectorOf J a' z r 0 q k ∂P) ≤
      ∑ j, euclideanNorm (polarizationVectorOf J a z r 0 (unitVector j) -
        fun k => ∫ a', polarizationVectorOf J a' z r 0 (unitVector j) k ∂P) := by
  filter_upwards [hQ] with a ha
  obtain ⟨V, U, M, hVUM⟩ := ha z r hr
  have heq : polarizationVectorOf J a z r 0 q -
      (fun k => ∫ a', polarizationVectorOf J a' z r 0 q k ∂P) =
      ∑ j, q j • (polarizationVectorOf J a z r 0 (unitVector j) -
        fun k => ∫ a', polarizationVectorOf J a' z r 0 (unitVector j) k ∂P) := by
    rw [integral_polarizationVectorOf_eq_mulVec hJ hQ z hr q]
    funext i
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib]
    rw [polarizationVectorOf_linear_l413 hVUM q i]
    simp only [Matrix.mulVec, dotProduct, expectedGradMatrix]
    congr 1
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [heq]
  refine (euclideanNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [euclideanNorm_smul]
  exact mul_le_of_le_one_left (euclideanNorm_nonneg _)
    ((abs_apply_le_euclideanNorm_l413 q j).trans hq)

/-- **(4.39), pathwise**: the same for the flux `∫ Φ_{z,r} a∇v(·, Φ_{z,r}, 0, q)`, in the
polarization form (4.16). -/
theorem ae_norm_fluxPolarizationVectorOf_sub_le [IsProbabilityMeasure P]
    (hJ : IsBoundedJointVersion P J) (hQ : IsQuadraticInLoads P J) (z : Vec d) {r : ℝ}
    (hr : 0 < r) (q : Vec d) (hq : euclideanNorm q ≤ 1) :
    ∀ᵐ a ∂P, euclideanNorm (fluxPolarizationVectorOf J a z r 0 q -
        fun k => ∫ a', fluxPolarizationVectorOf J a' z r 0 q k ∂P) ≤
      ∑ j, euclideanNorm (fluxPolarizationVectorOf J a z r 0 (unitVector j) -
        fun k => ∫ a', fluxPolarizationVectorOf J a' z r 0 (unitVector j) k ∂P) := by
  filter_upwards [hQ] with a ha
  obtain ⟨V, U, M, hVUM⟩ := ha z r hr
  have heq : fluxPolarizationVectorOf J a z r 0 q -
      (fun k => ∫ a', fluxPolarizationVectorOf J a' z r 0 q k ∂P) =
      ∑ j, q j • (fluxPolarizationVectorOf J a z r 0 (unitVector j) -
        fun k => ∫ a', fluxPolarizationVectorOf J a' z r 0 (unitVector j) k ∂P) := by
    rw [integral_fluxPolarizationVectorOf_eq_mulVec hJ hQ z hr q]
    funext i
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib]
    rw [fluxPolarizationVectorOf_linear_l413 hVUM q i]
    simp only [Matrix.mulVec, dotProduct, expectedFluxMatrix]
    congr 1
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [heq]
  refine (euclideanNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [euclideanNorm_smul]
  exact mul_le_of_le_one_left (euclideanNorm_nonneg _)
    ((abs_apply_le_euclideanNorm_l413 q j).trans hq)

/-- **(4.37) at a scale** (AKM 8850-8903): under `Fluc(s, α)`, if the expected gradient matrix is
invertible and `|a_{z,r} v| ≤ K₀ |v|`, then for `|q| ≤ 1`,
`|∫ Φ_{z,r} a∇v(·, Φ_{z,r}, 0, q) - a_{z,r} ∫ Φ_{z,r} ∇v(·, Φ_{z,r}, 0, q)| = O_s(C r^{-α})`. By
(4.35) the difference is the fluctuation of the flux (4.39) minus `a_{z,r}` times that of the
gradient (4.38); both are bounded by the sums over `eᵢ` of `polarization_sum_fluctuation`. -/
theorem lemma_4_13_step_2_at [IsProbabilityMeasure P] (hJ : IsBoundedJointVersion P J)
    (hQ : IsQuadraticInLoads P J) {s α CF : ℝ} (hs0 : 0 < s) (hCF : 0 < CF)
    (hF : FlucEstimateAt P J s α CF) (z : Vec d) {r : ℝ} (hr : 1 ≤ r)
    (hdet : IsUnit (expectedGradMatrix P J z r).det) {K₀ : ℝ} (hK₀ : 0 < K₀)
    (hM : ∀ v : Vec d, euclideanNorm ((lemma413Matrix P J z r).mulVec v) ≤ K₀ * euclideanNorm v)
    (q : Vec d) (hq : euclideanNorm q ≤ 1) :
    OsBound P (fun a => euclideanNorm (fluxPolarizationVectorOf J a z r 0 q -
        (lemma413Matrix P J z r).mulVec (polarizationVectorOf J a z r 0 q))) s
      ((2 * (2 : ℝ) ^ s⁻¹) ^ d * (2 * (2 : ℝ) ^ s⁻¹ * (1 + K₀)) *
        (((2 * (2 : ℝ) ^ (s / 2)⁻¹) ^ d * 8 ^ 2) ^ (1 / 2 : ℝ) * ((2 * (2 : ℝ) ^ s⁻¹) ^ 2 * CF)) *
        r ^ (-α)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hPS := polarization_sum_fluctuation (P := P) J hs0 hCF (measurable_J_pair_l413 hJ) hF z
    hr hK₀ one_pos
  dsimp only at hPS
  obtain ⟨hY, -, -, -⟩ := hPS
  have hBeq : ∀ᵐ a ∂P, ∀ j : Fin d,
      (2 : ℝ) • polarizationVectorOf J a z r 0 ((1 / 2 : ℝ) • unitVector j) =
        polarizationVectorOf J a z r 0 (unitVector j) := by
    filter_upwards [hQ] with a ha
    obtain ⟨V, U, M, hVUM⟩ := ha z r hr0
    intro j
    funext i
    rw [Pi.smul_apply, smul_eq_mul, polarizationVectorOf_smul_l413 hVUM]
    ring
  have hCeq : ∀ᵐ a ∂P, ∀ j : Fin d,
      (2 : ℝ) • fluxPolarizationVectorOf J a z r 0 ((1 / 2 : ℝ) • unitVector j) =
        fluxPolarizationVectorOf J a z r 0 (unitVector j) := by
    filter_upwards [hQ] with a ha
    obtain ⟨V, U, M, hVUM⟩ := ha z r hr0
    intro j
    funext i
    rw [Pi.smul_apply, smul_eq_mul, fluxPolarizationVectorOf_smul_l413 hVUM]
    ring
  have hEB : ∀ j : Fin d, (fun k => ∫ a', ((2 : ℝ) • polarizationVectorOf J a' z r 0
      ((1 / 2 : ℝ) • unitVector j)) k ∂P) =
      fun k => ∫ a', polarizationVectorOf J a' z r 0 (unitVector j) k ∂P := fun j =>
    funext fun k => integral_congr_ae (by filter_upwards [hBeq] with a ha; rw [ha j])
  have hEC : ∀ j : Fin d, (fun k => ∫ a', ((2 : ℝ) • fluxPolarizationVectorOf J a' z r 0
      ((1 / 2 : ℝ) • unitVector j)) k ∂P) =
      fun k => ∫ a', fluxPolarizationVectorOf J a' z r 0 (unitVector j) k ∂P := fun j =>
    funext fun k => integral_congr_ae (by filter_upwards [hCeq] with a ha; rw [ha j])
  have h435 := integral_flux_eq_lemma413Matrix_mulVec hJ hQ z hr0 hdet q
  refine (hY.of_le_ae (measurable_commutator _ (measurable_polarizationVectorOf_l413 hJ z r 0 q)
    (measurable_fluxPolarizationVectorOf_l413 hJ z r 0 q)) ?_).mono_scale ?_
  · filter_upwards [ae_norm_polarizationVectorOf_sub_le hJ hQ z hr0 q hq,
      ae_norm_fluxPolarizationVectorOf_sub_le hJ hQ z hr0 q hq, hBeq, hCeq] with a h1 h2 hB hC
    simp only [hB, hC, hEB, hEC]
    have hdec : fluxPolarizationVectorOf J a z r 0 q -
        (lemma413Matrix P J z r).mulVec (polarizationVectorOf J a z r 0 q) =
        (fluxPolarizationVectorOf J a z r 0 q -
          fun k => ∫ a', fluxPolarizationVectorOf J a' z r 0 q k ∂P) -
        (lemma413Matrix P J z r).mulVec (polarizationVectorOf J a z r 0 q -
          fun k => ∫ a', polarizationVectorOf J a' z r 0 q k ∂P) := by
      rw [Matrix.mulVec_sub, ← h435]
      abel
    rw [hdec]
    calc _ ≤ euclideanNorm (fluxPolarizationVectorOf J a z r 0 q -
          fun k => ∫ a', fluxPolarizationVectorOf J a' z r 0 q k ∂P) +
          euclideanNorm ((lemma413Matrix P J z r).mulVec (polarizationVectorOf J a z r 0 q -
            fun k => ∫ a', polarizationVectorOf J a' z r 0 q k ∂P)) :=
          euclideanNorm_sub_le_l413 _ _
      _ ≤ (∑ j, euclideanNorm (fluxPolarizationVectorOf J a z r 0 (unitVector j) -
            fun k => ∫ a', fluxPolarizationVectorOf J a' z r 0 (unitVector j) k ∂P)) +
          K₀ * ∑ j, euclideanNorm (polarizationVectorOf J a z r 0 (unitVector j) -
            fun k => ∫ a', polarizationVectorOf J a' z r 0 (unitVector j) k ∂P) :=
          add_le_add h2 ((hM _).trans (mul_le_mul_of_nonneg_left h1 hK₀.le))
      _ = _ := by rw [one_mul, Finset.sum_add_distrib, Finset.mul_sum]
  · have hσ : ((2 * (2 : ℝ) ^ (s / 2)⁻¹) ^ d *
        (8 ^ 2 * ((2 * (2 : ℝ) ^ s⁻¹) ^ 2 * (CF * r ^ (-α))) ^ 2)) ^ (1 / 2 : ℝ) =
        ((2 * (2 : ℝ) ^ (s / 2)⁻¹) ^ d * 8 ^ 2) ^ (1 / 2 : ℝ) * ((2 * (2 : ℝ) ^ s⁻¹) ^ 2 * CF) *
          r ^ (-α) := by
      rw [show (2 * (2 : ℝ) ^ (s / 2)⁻¹) ^ d *
          (8 ^ 2 * ((2 * (2 : ℝ) ^ s⁻¹) ^ 2 * (CF * r ^ (-α))) ^ 2) =
          ((2 * (2 : ℝ) ^ (s / 2)⁻¹) ^ d * 8 ^ 2) *
            (((2 * (2 : ℝ) ^ s⁻¹) ^ 2 * CF) * r ^ (-α)) ^ 2 by ring]
      exact rpow_half_mul_sq_rpow (by positivity) (by positivity) hr0
    rw [hσ]
    exact le_of_eq (by ring)

/-- **Lemma 4.13, Step 2** (AKM 8850-8903): with the inputs of Step 1 (`lemma_4_13_step_1`) and
`Fluc(s, α)`, there is a deterministic `r₀ ≥ 1` such that for every `z`, `r ≥ r₀` and `|q| ≤ 1`,
(4.37) `|∫ Φ_{z,r}(a - a_{z,r})∇v(·, Φ_{z,r}, 0, q)| = O_s(C r^{-α})`, with `C` depending only on
`d, Λ, s, C_F` and the constants of Proposition 4.3. The bound `|a_{z,r}| ≤ Λ + K` comes from (4.36)
(fill). -/
theorem lemma_4_13_step_2 [IsProbabilityMeasure P] (hJ : IsBoundedJointVersion P J)
    (hQ : IsQuadraticInLoads P J) {A : Mat d} (hA : HomogenizedMatrixBounds A Λ)
    (hsym : A.transpose = A) (hΛ : 1 ≤ Λ) {X : CoefficientField d Λ → Vec d → ℝ}
    (hXm : Measurable (Function.uncurry X)) (hX0 : ∀ a z, 0 ≤ X a z) {τ C' C μ : ℝ}
    (hX : ∀ z, OsBound P (fun a => X a z) τ C') (hC : 0 ≤ C) (hC' : 0 ≤ C') (hμ : 0 < μ)
    (hgood : ∀ z, ∀ᵐ a ∂P, ∀ r : ℝ, X a z ≤ r → ∀ p q : Vec d,
      |J1Heat a z r p q - homogenizedJ1 A p q| ≤
        7 * (C * r ^ (-μ)) * (euclideanNorm p ^ 2 + euclideanNorm q ^ 2))
    {s α CF : ℝ} (hs0 : 0 < s) (hCF : 0 < CF) (hF : FlucEstimateAt P J s α CF) :
    ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ (z : Vec d) (r : ℝ), r₀ ≤ r → ∀ q : Vec d, euclideanNorm q ≤ 1 →
      OsBound P (fun a => euclideanNorm (fluxPolarizationVectorOf J a z r 0 q -
          (lemma413Matrix P J z r).mulVec (polarizationVectorOf J a z r 0 q))) s
        ((2 * (2 : ℝ) ^ s⁻¹) ^ d * (2 * (2 : ℝ) ^ s⁻¹ * (1 + (24 * d * Λ * (1 + Λ) *
          (7 * C + (|Λ| + Λ + 2) * momentConstant τ * C') + Λ))) *
          (((2 * (2 : ℝ) ^ (s / 2)⁻¹) ^ d * 8 ^ 2) ^ (1 / 2 : ℝ) *
            ((2 * (2 : ℝ) ^ s⁻¹) ^ 2 * CF)) * r ^ (-α)) := by
  obtain ⟨r₀, hr₀, h1⟩ :=
    lemma_4_13_step_1 hJ hQ hA hsym hΛ hXm hX0 hX hC hC' hμ hgood
  refine ⟨r₀, hr₀, fun z r hr q hq => ?_⟩
  obtain ⟨hdet, -, h436⟩ := h1 z r hr
  have hr1 : 1 ≤ r := hr₀.trans hr
  have hm := momentConstant_pos τ
  have hΛ0 : 0 < Λ := by linarith
  have hK1 : 0 ≤ 24 * d * Λ * (1 + Λ) * (7 * C + (|Λ| + Λ + 2) * momentConstant τ * C') := by
    positivity
  have hrp : r ^ (-min μ 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hr1 (by have := le_min hμ.le zero_le_one; linarith)
  have hM : ∀ v : Vec d, euclideanNorm ((lemma413Matrix P J z r).mulVec v) ≤
      (24 * d * Λ * (1 + Λ) * (7 * C + (|Λ| + Λ + 2) * momentConstant τ * C') + Λ) *
        euclideanNorm v := by
    intro v
    have e : (lemma413Matrix P J z r).mulVec v =
        (lemma413Matrix P J z r - A).mulVec v + A.mulVec v := by
      rw [Matrix.sub_mulVec, sub_add_cancel]
    have h3 := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hrp hK1).trans (le_of_eq (mul_one _)))
      (euclideanNorm_nonneg v)
    have h4 := euclideanNorm_homogenized_mulVec_le hsym hA hΛ0.le v
    rw [e]
    refine (euclideanNorm_add_le _ _).trans ?_
    have h5 := h436 v
    nlinarith
  exact lemma_4_13_step_2_at hJ hQ hs0 hCF hF z hr1 hdet (by linarith) hM q hq

end Fluctuations

end QSH
