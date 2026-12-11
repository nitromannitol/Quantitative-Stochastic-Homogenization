import QuantitativeStochasticHomogenization.Ch08.Sec06.Corollary821Two
import QuantitativeStochasticHomogenization.Ch08.Sec06.HomogenizedHeatKernel
import QuantitativeStochasticHomogenization.Ch02.Sec01.Theorem24Prelim
import QuantitativeStochasticHomogenization.Ch02.Sec03.HomogenizedInverse

/-!
# Corollary 8.21: the random assembly

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.6, proof of Corollary 8.21 (AKM.txt 21433–21445): "We can immediately pass from (8.70)
to (8.74) by integration in time" and "Alternatively, we can obtain (8.75) from (8.74) by repeating
the argument of Step 2 in the proof of Theorem 8.20 above, using the (elliptic) `C^{1,1}`
regularity estimate" (the print's "Step 2" is the gradient step, Step 3 at AKM.txt 21270).

ROUTE DEVIATION (erratum 8.21-small): the scale of the corollary is Theorem 8.20's field at
`σ' = (σ + d)/2` raised to the power `q = σ'/σ`, and `δ = δ₂₀/2`, so that the rate of (8.70) at `σ'`
is the rate `δ(d − σ)` of the statement and the small times `t ⩽ ρ²` are absorbed by (8.47)
(`setIntegral_gaussianDecay_Ioc_le_of_rpow_le`); see `coord-check-q31g12` and DEVIATIONS.md.

* `Corollary821GradientInputs`: the named input of the assembly, (8.75) almost surely above a random
  field `Y_g ⩽ O_σ(C)`. It is the content of Step 3 in elliptic form, still to be discharged: the
  small radii (`vectorRms_grad_sub_ellipticTwoScale_small_le`), the large radii (regime L, items
  L1-L4 of the plan of q31g12d), the equation of `G(·, y)` (`greenGradient_equation_of_nashAronson`,
  `d ⩾ 3`) and the minimal scales of Lemma 3.17, Remark 3.19, Proposition 6.2 and the `C^{1,1}`
  estimate (Theorem 3.8 with Remark 3.13) at every centre.
* `corollary_8_21_of_gradientInputs`: `corollary_8_21_statement` from `theorem_8_20_statement` and
  `Corollary821GradientInputs`, with `Y = max(Y₂₀,σ'^q, Y_g)`; (8.74) from
  `ellipticGreen_sub_homogenizedEllipticGreen_le_of_rpow_le` (`d > 2`) and
  `ellipticGreen_sub_const_sub_homogenizedEllipticGreen_le_two_of_rpow_le` (`d = 2`, erratum E3)
  at `α₀ = (2Λ)⁻¹`, with `ρ = Y₂₀,σ'(y)`.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The named input of the assembly of Corollary 8.21: (8.75) above a random field.** For
`d ≥ 2`, `Λ > 1` and `σ ∈ (0, d)` there are `δ_g > 0` and `C₀ > 0` and, after the Nash–Aronson
constants, `C_g > 0` such that for every law, homogenization data and family `P_a` as in
`corollary_8_21_statement` there is a random field `Y_g(y) ⩽ O_σ(C₀)` (jointly measurable,
continuous in `y`) with, almost surely, for every weak gradient `DG(·, y)` of `G(·, y)` on
`ℝ^d \ {y}`, every `x, y` with `|x − y| ⩾ Y_g(y)` and `r ∈ [Y_g(x), |x − y|/2]`:
`‖DG(·, y) − ∇F(·, y)‖_{L̲²(B_r(x))} ⩽ C_g |x − y|^{−δ_g} |x − y|^{1−d}` (with `MemLp`), `∇F` the
gradient of the two-scale expansion (`ellipticGreenTwoScaleExpansionGrad`). Its proof is Step 3 of
the proof of Theorem 8.20 in elliptic form (AKM.txt 21270–21432); see the module docstring. -/
def Corollary821GradientInputs : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ → ∀ σ : ℝ, 0 < σ → σ < d →
  ∃ δg C₀g : ℝ, 0 < δg ∧ 0 < C₀g ∧ ∀ CA : ℝ → ℝ, ∃ Cg : ℝ, 0 < Cg ∧
  ∀ Pr : Measure (CoefficientField d Λ), LawHypotheses Pr →
  ∀ (S : HomogenizationData Pr) (Pg : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DPg DyPg : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
    (∀ e, ∀ᵐ a ∂Pr, Continuous ((S.corrector e).potential a)) →
    (∀ a, IsParabolicGreenFunction a (Pg a) (DPg a) (DyPg a)) →
    (∀ a t, 0 < t → ∀ y, HasWeakGradient univ (fun x => Pg a t x y) (fun x => DPg a t x y)) →
    (∀ a, HasGreenSemigroupProperty (Pg a)) →
    (∀ a, IsNashAronsonBounded Λ (Pg a) CA) →
  ∃ Yg : Vec d → CoefficientField d Λ → ℝ,
    Measurable (fun p : Vec d × CoefficientField d Λ => Yg p.1 p.2) ∧
    (∀ a, Continuous (fun y => Yg y a)) ∧ (∀ y, OsBound Pr (Yg y) σ C₀g) ∧
    ∀ᵐ a ∂Pr,
      ∀ DG : Vec d → Vec d → Vec d,
      (∀ y : Vec d, HasWeakGradient ({y}ᶜ) (fun x => ellipticGreenOf (Pg a) x y)
        (fun x => DG x y)) →
      ∀ x y : Vec d, Yg y a ≤ euclideanNorm (x - y) →
        ∀ r : ℝ, Yg x a ≤ r → r ≤ euclideanNorm (x - y) / 2 →
          MemLp (fun z => DG z y -
            ellipticGreenTwoScaleExpansionGrad (homogenizedMatrix Pr)
              (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) z y) 2
            (volume.restrict (ball x r)) ∧
          vectorRms volume (ball x r) (fun z => DG z y -
            ellipticGreenTwoScaleExpansionGrad (homogenizedMatrix Pr)
              (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) z y) ≤
          Cg * euclideanNorm (x - y) ^ (-δg) * euclideanNorm (x - y) ^ (1 - (d : ℝ))

/-- `A R^{-m} R^e ⩽ B R^{-δ} R^e` for `A ⩽ B`, `0 ⩽ B`, `R ⩾ 1` and `δ ⩽ m`. -/
theorem mul_rpow_neg_mul_rpow_le {A B R m δ e : ℝ} (hAB : A ≤ B) (hB : 0 ≤ B) (hR : 1 ≤ R)
    (hm : δ ≤ m) : A * R ^ (-m) * R ^ e ≤ B * R ^ (-δ) * R ^ e := by
  have hR0 : 0 < R := by linarith
  have h1 : R ^ (-m) ≤ R ^ (-δ) := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have h2 : A * R ^ (-m) ≤ B * R ^ (-δ) :=
    mul_le_mul hAB h1 (Real.rpow_nonneg hR0.le _) hB
  exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hR0.le _)

/-- ROUTE DEVIATION (erratum 8.21-small): **Corollary 8.21 from Theorem 8.20 and the named input
(8.75)**. `δ = δ₂₀/2`; for `σ`, Theorem 8.20 at `σ' = (σ + d)/2` gives `Y₂₀ ⩾ 1`, `O_{σ'}(C₀)`, and
the corollary's field is `Y = max(Y₂₀^q, Y_g)`, `q = σ'/σ` (`Y₂₀^q ⩽ O_σ(C₀^q)` by `OsBound.rpow`,
the maximum by `osBound_max`). (8.70)-(8.71) and (8.76) hold above `Y ⩾ Y₂₀` with the rate
`δ₂₀(d − σ') = δ(d − σ)`. (8.74) at `α₀ = (2Λ)⁻¹`, `ρ = Y₂₀(y)`, `ρ^q ⩽ Y(y) ⩽ |x − y|`:
`ellipticGreen_sub_homogenizedEllipticGreen_le_of_rpow_le` for `d > 2` (`c = 0`) and
`ellipticGreen_sub_const_sub_homogenizedEllipticGreen_le_two_of_rpow_le` for `d = 2`
(`c = ellipticGreenConstantTwo`, erratum E3), with (8.47) and `P̄ ⩽ C gaussianDecay`
(`exists_homogenizedHeatKernel_le_gaussianDecay`, `ā` symmetric with `|ξ|² ⩽ ξ·āξ ⩽ Λ|ξ|²`).
(8.75) from the input above `Y ⩾ Y_g`. `δ' = min(2δ₂₀(d − σ'), 2(1 − 1/q), δ_g)`. -/
theorem corollary_8_21_of_gradientInputs (h820 : theorem_8_20_statement)
    (hG : Corollary821GradientInputs) : corollary_8_21_statement := by
  intro d Λ hd hΛ
  obtain ⟨δ₂₀, hδ₂₀, h1⟩ := h820 d Λ hd hΛ
  refine ⟨δ₂₀ / 2, by positivity, fun σ hσ hσd => ?_⟩
  obtain ⟨σ', hσ'⟩ : ∃ σ', σ' = (σ + d) / 2 := ⟨_, rfl⟩
  have hσ'0 : 0 < σ' := by rw [hσ']; linarith
  have hσ'd : σ' < d := by rw [hσ']; linarith
  have hσσ' : σ < σ' := by rw [hσ']; linarith
  obtain ⟨q, hq⟩ : ∃ q, q = σ' / σ := ⟨_, rfl⟩
  have hq1 : 1 < q := by rw [hq]; exact (one_lt_div hσ).2 hσσ'
  have hq0 : 0 < q := by linarith
  have hσq : σ' / q = σ := by
    rw [hq]
    field_simp
  obtain ⟨C₀', θ, hC₀', -, h2⟩ := h1 σ' hσ'0 hσ'd
  obtain ⟨δg, C₀g, hδg, hC₀g, h3⟩ := hG d Λ hd hΛ σ hσ hσd
  obtain ⟨β, hβ⟩ : ∃ β, β = δ₂₀ * ((d : ℝ) - σ') := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; exact mul_pos hδ₂₀ (by linarith)
  have hq1' : 0 < 2 * (1 - 1 / q) := by
    have : 1 / q < 1 := (div_lt_one hq0).2 hq1
    linarith
  obtain ⟨δ', hδ'⟩ : ∃ δ', δ' = min (min (2 * β) (2 * (1 - 1 / q))) δg := ⟨_, rfl⟩
  have hδ'0 : 0 < δ' := by
    rw [hδ']
    exact lt_min (lt_min (by linarith) hq1') hδg
  have hδ'm : δ' ≤ min (2 * β) (2 * (1 - 1 / q)) := by rw [hδ']; exact min_le_left _ _
  have hδ'g : δ' ≤ δg := by rw [hδ']; exact min_le_right _ _
  refine ⟨δ', (2 : ℝ) ^ σ⁻¹ * max (C₀' ^ q) C₀g, hδ'0,
    mul_pos (Real.rpow_pos_of_pos two_pos _) (lt_max_of_lt_right hC₀g), fun CA => ?_⟩
  obtain ⟨C, hC, h4⟩ := h2 CA
  obtain ⟨Cg, hCg, h5⟩ := h3 CA
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : ℝ, α₀ = (2 * Λ)⁻¹ := ⟨_, rfl⟩
  have hα₀0 : 0 < α₀ := by rw [hα₀]; positivity
  have hα₀Λ : α₀ < Λ⁻¹ := by rw [hα₀]; exact inv_strictAnti₀ hΛ0 (by linarith)
  obtain ⟨Kb, hKb, hbar⟩ :=
    exists_homogenizedHeatKernel_le_gaussianDecay (d := d) (Λ := Λ) (α := α₀) ⟨hα₀0, hα₀Λ⟩
  obtain ⟨KA, hKA⟩ : ∃ KA, KA = max (CA α₀) 0 := ⟨_, rfl⟩
  obtain ⟨C74, hC74⟩ : ∃ C74 : ℝ, C74 =
      C α₀ * (4 / α₀) ^ ((d : ℝ) / 2 + β - 1) * Real.Gamma ((d : ℝ) / 2 + β - 1) +
        (KA + Kb) * ((4 / α₀) ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2)) := ⟨_, rfl⟩
  have hC'0 : 0 ≤ max C74 Cg := (lt_max_of_lt_right hCg).le
  refine ⟨C, hC, max C74 Cg, lt_max_of_lt_right hCg,
    fun Pr hLaw S Pg DPg DyPg hcont hgreen hgrad hsemi hNA => ?_⟩
  obtain ⟨Y, hYm, hYc, hYos, hY1, -, hb⟩ := h4 Pr hLaw S Pg DPg DyPg hcont hgreen hgrad hsemi hNA
  obtain ⟨Yg, hYgm, hYgc, hYgos, hbg⟩ := h5 Pr hLaw S Pg DPg DyPg hcont hgreen hgrad hsemi hNA
  have hsymm := homogenizedMatrix_transpose hLaw hΛ0.le
  have hbd : HomogenizedMatrixBounds (homogenizedMatrix Pr) Λ := fun ξ =>
    ⟨euclideanSq_le_dot_homogenizedMatrix hLaw hΛ0.le ξ,
      (homogenizedMatrix_dot_bounds hLaw hΛ0.le ξ).2⟩
  have hYq : ∀ y a, Y y a ≤ Y y a ^ q := fun y a => by
    have h := Real.rpow_le_rpow_of_exponent_le (hY1 y a) hq1.le
    rwa [Real.rpow_one] at h
  have hle : ∀ y a, Y y a ≤ max (Y y a ^ q) (Yg y a) := fun y a =>
    (hYq y a).trans (le_max_left _ _)
  have hexp : -(δ₂₀ / 2) * ((d : ℝ) - σ) = -δ₂₀ * ((d : ℝ) - σ') := by rw [hσ']; ring
  refine ⟨fun y a => max (Y y a ^ q) (Yg y a), (hYm.pow_const q).max hYgm,
    fun a => ((hYc a).rpow_const fun _ => Or.inr hq0.le).max (hYgc a), fun y => ?_,
    fun α hα hαΛ => ?_, ?_⟩
  · have h1 := (hYos y).rpow (fun a => zero_le_one.trans (hY1 y a)) hq0
    rw [hσq] at h1
    exact osBound_max h1 (hYgos y)
  · filter_upwards [hb α hα hαΛ] with a ha
    intro x y t ht
    obtain ⟨hH, h870, h871, h876⟩ := ha x y t ht
    rw [hexp]
    exact ⟨hH, fun hy => h870 ((hle y a).trans hy),
      fun hy r hr1 hr2 => h871 ((hle y a).trans hy) r ((hle x a).trans hr1) hr2,
      fun hmin => h876 ((min_le_min (hle x a) (hle y a)).trans hmin)⟩
  filter_upwards [hb α₀ hα₀0 hα₀Λ, hbg] with a ha hga
  intro DG hDG y
  refine ⟨fun t ht k => (ha y y t ht).1 k, ?_⟩
  have hP := hgreen a
  have hNAa : ∀ x : Vec d, ∀ t : ℝ, 0 < t → |Pg a t x y| ≤ KA * gaussianDecay α₀ t (x - y) :=
    fun x t ht => (hNA a α₀ hα₀0 hα₀Λ t ht x y).trans
      (mul_le_mul_of_nonneg_right (by rw [hKA]; exact le_max_left _ _)
        (gaussianDecay_nonneg ht _))
  have hKA0 : 0 ≤ KA := by rw [hKA]; exact le_max_right _ _
  have hbar' : ∀ x : Vec d, ∀ t : ℝ, 0 < t →
      |homogenizedHeatKernel (homogenizedMatrix Pr) t (x - y)| ≤
        Kb * gaussianDecay α₀ t (x - y) := fun x t ht => by
    obtain ⟨h0, h1⟩ := hbar _ hsymm hbd t ht (x - y)
    rwa [abs_of_nonneg h0]
  have h870 : ∀ t : ℝ, 0 < t → Y y a ≤ Real.sqrt t → ∀ z : Vec d,
      |Pg a t z y - homogenizedHeatKernel (homogenizedMatrix Pr) t (z - y)| ≤
        C α₀ * t ^ (-β) * gaussianDecay α₀ t (z - y) := by
    intro t ht hYt z
    have h := (ha z y t ht).2.1 hYt
    have h0 := abs_nonneg (greenTwoScaleExpansion (homogenizedMatrix Pr)
      (fun e => (S.corrector e).potential a) t z y - Pg a t z y)
    rw [hβ, show -(δ₂₀ * ((d : ℝ) - σ')) = -δ₂₀ * ((d : ℝ) - σ') by ring]
    linarith
  -- (8.75) from the input
  have hgradb : ∀ x : Vec d, max (Y y a ^ q) (Yg y a) ≤ euclideanNorm (x - y) →
      ∀ r : ℝ, max (Y x a ^ q) (Yg x a) ≤ r → r ≤ euclideanNorm (x - y) / 2 →
        MemLp (fun z => DG z y -
          ellipticGreenTwoScaleExpansionGrad (homogenizedMatrix Pr)
            (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) z y) 2
          (volume.restrict (ball x r)) ∧
        vectorRms volume (ball x r) (fun z => DG z y -
          ellipticGreenTwoScaleExpansionGrad (homogenizedMatrix Pr)
            (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) z y) ≤
        max C74 Cg * euclideanNorm (x - y) ^ (-δ') * euclideanNorm (x - y) ^ (1 - (d : ℝ)) := by
    intro x hx r hr1 hr2
    have hR1 : 1 ≤ euclideanNorm (x - y) :=
      (Real.one_le_rpow (hY1 y a) hq0.le).trans ((le_max_left _ _).trans hx)
    obtain ⟨hm, hrms⟩ := hga (fun x' y' => DG x' y') hDG x y ((le_max_right _ _).trans hx) r
      ((le_max_right _ _).trans hr1) hr2
    exact ⟨hm, hrms.trans (mul_rpow_neg_mul_rpow_le (le_max_right _ _) hC'0 hR1 hδ'g)⟩
  have hdist : ∀ x : Vec d, max (Y y a ^ q) (Yg y a) ≤ euclideanNorm (x - y) →
      Y y a ^ q ≤ euclideanNorm (x - y) ∧ 0 < euclideanNorm (x - y) ∧
        1 ≤ euclideanNorm (x - y) := fun x hx => by
    have h1 := (le_max_left _ _).trans hx
    have h2 := (Real.one_le_rpow (hY1 y a) hq0.le).trans h1
    exact ⟨h1, by linarith, h2⟩
  have hC74le : C74 ≤ max C74 Cg := le_max_left _ _
  rcases Nat.lt_or_ge 2 d with hd2 | hd2
  · refine ⟨0, fun _ => rfl, fun x hx => ?_⟩
    obtain ⟨hρR, hR, hR1⟩ := hdist x hx
    have hcontP : ContinuousOn (fun t => Pg a t x y) (Ioi 0) :=
      hP.continuousOn.comp (f := fun t : ℝ => (t, x, y)) (by fun_prop)
        (fun t ht => ⟨ht, mem_univ _⟩)
    obtain ⟨hG1, hG2, hG3⟩ := ellipticGreen_sub_homogenizedEllipticGreen_le_of_rpow_le hd2
      hcontP hα₀0 hR hβ0 (hY1 y a) hq1 hρR hKA0 hKb (hC α₀).le (hNAa x) (hbar' x)
      (fun t ht hYt => h870 t ht hYt x)
    refine ⟨hG1, hG2, ?_, hgradb x hx⟩
    rw [sub_zero]
    refine hG3.trans (mul_rpow_neg_mul_rpow_le ?_ hC'0 hR1 hδ'm)
    rw [← hC74]
    exact hC74le
  · have hd2' : d = 2 := by omega
    refine ⟨ellipticGreenConstantTwo (Pg a) (homogenizedMatrix Pr) y, fun h => by omega,
      fun x hx => ?_⟩
    obtain ⟨hρR, hR, hR1⟩ := hdist x hx
    obtain ⟨hG1, hG3⟩ := ellipticGreen_sub_const_sub_homogenizedEllipticGreen_le_two_of_rpow_le
      hd2' hP hsymm hbd ⟨hα₀0, hα₀Λ⟩ hR hβ0 (hY1 y a) hq1 hρR hKA0 hKb (hC α₀).le (hNAa x)
      (hbar' x) h870
    refine ⟨hG1, hasHomogenizedEllipticGreen_of_two hd2' hsymm hbd ⟨hα₀0, hα₀Λ⟩ hR, ?_,
      hgradb x hx⟩
    refine hG3.trans (mul_rpow_neg_mul_rpow_le ?_ hC'0 hR1 hδ'm)
    rw [← hC74]
    exact hC74le

end QSH
