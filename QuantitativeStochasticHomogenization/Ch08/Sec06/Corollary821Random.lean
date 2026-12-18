import QuantitativeStochasticHomogenization.Ch08.Sec06.Corollary821Combination
import QuantitativeStochasticHomogenization.Ch08.Sec06.Corollary821Assembly
import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820Instantiation
import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820Random
import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820CorrectorScale
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma316Liouville
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38RoundIII
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximationProof
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma316Bridge
import QuantitativeStochasticHomogenization.Ch03.Sec03.LatticeRound
import QuantitativeStochasticHomogenization.Ch04.Sec03.TrialGapCore
import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820GreenInputs

/-!
# Corollary 8.21, (8.75): the random layer

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.6, proof of Corollary 8.21 (p. 345): "Alternatively, we can obtain (8.75)
from (8.74) by repeating the argument of Step 2 in the proof of Theorem 8.20 above, using the
(elliptic) `C^{1,1}` regularity estimate." The deterministic argument is
`vectorRms_grad_sub_ellipticTwoScale_le_uniform` (`Corollary821Combination.lean`). This module
places it above a random scale, as the random layer of Theorem 8.20 does
(`theorem820Inputs_of_lemmas`, the scale `Y_σ = X^p` of p. 341; the print writes
`X^{1+θ}`, and `p = 1/(1 − θ')` is that exponent with `θ = θ'/(1 − θ')`).

* `Corollary821GradientInputsAt`: the body of `Corollary821GradientInputs` at fixed `d, Λ, σ`;
  `Corollary821GradientInputsTwo`: its case `d = 2`.
* `corollary_8_21_of_scaleInputs`: `corollary_8_21_statement` from the same inputs, through
  `corollary_8_21_of_gradientInputs` (erratum 8.21-small).
* `corollary821GradientInputs_of_scaleInputs`: `Corollary821GradientInputs` from
  `theorem_8_20_statement` ((8.70), hence (8.74)), `Theorem820ScaleInputs` (the lattice family of
  the minimal scales of Remark 3.19 (3.94), Lemma 3.17 (3.85) and Proposition 6.2 (6.13)) and the
  case `d = 2`. For `d > 2`:
  - the lattice family `Y'(z) = max(Y_l(z), X₁₁(z))`, `X₁₁` the scale of the `C^{1,1}` estimate
    (Theorem 3.8 `(iii)₁` with Remark 3.13, `theorem_3_8_iii_one_at`) at the lattice points, and
    `X = latticeSupScale Y'` (Remark 8.14); the bounds above `latticeSupScale Y_l` hold above `X`;
    `X₁₁(z) ⩽ X(w)` at the lattice point `z` nearest to `w`, `|w − z| ⩽ √d`;
  - first-order Liouville (`firstOrderLiouville_printed`, Theorem 3.8 for `k = 1`) for the elements of `A₁`
    (`exists_harmonicA1_of_mem_solutionGrowthSpace`);
  - the equation of `G(·, y)` off `y` and `DG ∈ L²` of the balls away from `y`
    (`greenGradient_equation_of_nashAronson`, `memLp_greenGradOf_ball`);
  - (8.74) at every `w` with `|w − y| ⩾ R/4`
    (`ellipticGreen_sub_homogenizedEllipticGreen_le_of_rpow_le` at `α₀ = (2Λ)⁻¹`, `ρ = Y₂₀(y)`,
    `σ' = (σ + d)/2`, `q = σ'/σ`), so `4 Y₂₀(y)^q ⩽ |x − y|`;
  - `Y_g = max(R₀, X^p, 4 Y₂₀^q)`, `p = 1/(1 − θ')`, `θ' = min(δ₇₄/2, (d − σ)/(2d))`, so that
    `X^p ⩽ O_σ` (`osBound_theorem820Scale`, `pσ ⩽ σ'`) and `X ⩽ R^{1−θ'}` above `Y_g`; `R₀` makes
    the four conditions "`R` large" of the combination hold;
  - `δ₁ = min(δ₇₄, θ)/d`, so `δ₁ d/2 < min(δ₇₄, θ)`, and the exponent
    `δ_g = corollary821Exponent d θ θ' δ₇₄ δ₁ > 0`;
  - the weak gradients of the correctors of `S` and of the `CorrectorData` agree almost everywhere.
* `corollary821GradientInputsTwo_of_holder` (departure from the printed proof, erratum E3): the case `d = 2` from
  the same inputs, Proposition E.1 and `NashHolderOscillationPar`, by the `d > 2` proof with the
  combination `…_uniform_of_two_le` applied to `u = G(·, y) − c(y)` (erratum E3), (8.74) up to
  `c(y)` and the equation `greenGradient_equation_of_holder_two`;
  `corollary_8_21_of_scaleInputs_holder`: `corollary_8_21_statement` without the named case
  `d = 2`.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The body of `Corollary821GradientInputs` at fixed `d`, `Λ`, `σ`.**
`Corollary821GradientInputs` is definitionally
`∀ d Λ, 2 ≤ d → 1 < Λ → ∀ σ, 0 < σ → σ < d → Corollary821GradientInputsAt d Λ σ`
(`corollary821GradientInputs_iff`, `Iff.rfl`). -/
def Corollary821GradientInputsAt (d : ℕ) (Λ σ : ℝ) : Prop :=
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

theorem corollary821GradientInputs_iff : Corollary821GradientInputs ↔
    ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ → ∀ σ : ℝ, 0 < σ → σ < d →
      Corollary821GradientInputsAt d Λ σ :=
  Iff.rfl

/-- **`Corollary821GradientInputs` in dimension `d = 2`**, proved from Proposition E.1 and the
oscillation `NashHolderOscillationPar` in `corollary821GradientInputsTwo_of_holder`. -/
def Corollary821GradientInputsTwo : Prop :=
  ∀ Λ : ℝ, 1 < Λ → ∀ σ : ℝ, 0 < σ → σ < 2 → Corollary821GradientInputsAt 2 Λ σ

/-- The four conditions "`R` large" of `vectorRms_grad_sub_ellipticTwoScale_le_uniform` hold for
`R ⩾ R₀`. -/
private theorem exists_large_c821r (B θ θ' δ₁ : ℝ) (hθ : 0 < θ) (hθ'0 : 0 < θ') (hθ'1 : θ' < 1)
    (hδ₁ : 0 < δ₁) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → 8 * Real.sqrt d ≤ R ∧ 4 * R ^ (1 - δ₁) ≤ R ∧
      2 * R ^ (1 - θ') ≤ R ∧ B ≤ (R ^ (1 - θ')) ^ θ := by
  have e2 := (tendsto_rpow_atTop hδ₁).eventually_ge_atTop 4
  have e3 := (tendsto_rpow_atTop hθ'0).eventually_ge_atTop 2
  have e4 := (tendsto_rpow_atTop (mul_pos (by linarith : 0 < 1 - θ') hθ)).eventually_ge_atTop B
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.1
    ((eventually_ge_atTop (8 * Real.sqrt d)).and (e2.and (e3.and e4)))
  refine ⟨max R₁ 1, le_max_right _ _, fun R hR => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hR₁ R ((le_max_left _ _).trans hR)
  have hR0 : 0 < R := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hR)
  have hsplit : ∀ e : ℝ, R ^ e * R ^ (1 - e) = R := fun e => by
    rw [← Real.rpow_add hR0, add_sub_cancel, Real.rpow_one]
  refine ⟨h1, ?_, ?_, ?_⟩
  · calc 4 * R ^ (1 - δ₁) ≤ R ^ δ₁ * R ^ (1 - δ₁) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hR0.le _)
      _ = R := hsplit δ₁
  · calc 2 * R ^ (1 - θ') ≤ R ^ θ' * R ^ (1 - θ') :=
          mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hR0.le _)
      _ = R := hsplit θ'
  · rw [← Real.rpow_mul hR0.le]
    exact h4

/-- `X ⩽ R^{1/p}` from `X^p ⩽ R`. -/
private theorem le_rpow_inv_of_rpow_le_c821r {X R p : ℝ} (hX : 0 ≤ X) (hp : 0 < p)
    (h : X ^ p ≤ R) : X ≤ R ^ p⁻¹ := by
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hX p) h (inv_nonneg.2 hp.le)
  rwa [Real.rpow_rpow_inv hX hp.ne'] at h1

/-- `X₁₁(z) ⩽ X(w)` at the lattice point `z` nearest to `w`, for `X = latticeSupScale Y`, `Y ⩾ 1`
and `X₁₁ ⩽ Y` at the lattice points. -/
private theorem le_latticeSupScale_latticeRound_c821r (hd : 1 ≤ d) {Y : LatticeIndex d → ℝ}
    (h : BddAbove (range fun z => 2 * d * Y z - euclideanNorm (latticeShift z)))
    (hY : ∀ z, 1 ≤ Y z) (w : Vec d) :
    Y (latticeRound w) ≤ latticeSupScale Y w := by
  have h1 := le_ciSup (bddAbove_supTerm_of_origin h w) (latticeRound w)
  have h2 := euclideanNorm_sub_latticeRound_le w
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsq : Real.sqrt d ≤ d := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hY1 := hY (latticeRound w)
  have h3 : (2 * d - 1) * 1 ≤ (2 * d - 1) * Y (latticeRound w) :=
    mul_le_mul_of_nonneg_left hY1 (by linarith)
  show Y (latticeRound w) ≤ ⨆ z : LatticeIndex d, (2 * d * Y z - euclideanNorm (w - latticeShift z))
  linarith

/-- BddAbove of the family of Remark 8.14 passes to a smaller family. -/
private theorem bddAbove_supTerm_mono_c821r {Y Y' : LatticeIndex d → ℝ} (hYY : ∀ z, Y z ≤ Y' z)
    (h : BddAbove (range fun z => 2 * d * Y' z - euclideanNorm (latticeShift z))) :
    BddAbove (range fun z => 2 * d * Y z - euclideanNorm (latticeShift z)) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M, ?_⟩
  rintro _ ⟨z, rfl⟩
  have h1 := hM ⟨z, rfl⟩
  have h2 : 2 * (d : ℝ) * Y z ≤ 2 * d * Y' z := mul_le_mul_of_nonneg_left (hYY z) (by positivity)
  simp only at h1 ⊢
  linarith

/-- **`Corollary821GradientInputs` from Theorem 8.20, the named lattice family and `d = 2`**
(the random layer of (8.75), p. 345; see the module docstring). `d > 2`: the
deterministic combination `vectorRms_grad_sub_ellipticTwoScale_le_uniform` above the scale
`Y_g = max(R₀, X^p, 4 Y₂₀^q)`, with the `C^{1,1}` scale (Theorem 3.8 `(iii)₁`) placed on the lattice
of `Theorem820ScaleInputs`, first-order Liouville, the equation of `G(·, y)` and (8.74) at every
point at distance `⩾ R/4` from `y`. The exponent `δ_g` and `C₀g` are chosen before the
Nash–Aronson constants `CA`. -/
theorem corollary821GradientInputs_of_scaleInputs (h820 : theorem_8_20_statement)
    (hS : Theorem820ScaleInputs) (h2 : Corollary821GradientInputsTwo) :
    Corollary821GradientInputs := by
  rw [corollary821GradientInputs_iff]
  intro d Λ hd hΛ σ hσ hσd
  rcases Nat.lt_or_ge 2 d with hd2 | hd2
  swap
  · obtain rfl : d = 2 := by omega
    exact h2 Λ hΛ σ hσ (by exact_mod_cast hσd)
  -- the constants before `CA`
  have hdR : (2 : ℝ) < d := by exact_mod_cast hd2
  have hd1 : 1 ≤ d := by omega
  have hΛ0 : 0 < Λ := by linarith
  set σ' : ℝ := (σ + d) / 2 with hσ'
  have hσ'0 : 0 < σ' := by rw [hσ']; linarith
  have hσ'd : σ' < d := by rw [hσ']; linarith
  have hσσ' : σ < σ' := by rw [hσ']; linarith
  have hs0 : 0 < (σ' + d) / 2 := by linarith
  have hs0d : (σ' + d) / 2 < d := by linarith
  obtain ⟨q, hq⟩ : ∃ q, q = σ' / σ := ⟨_, rfl⟩
  have hq1 : 1 < q := by rw [hq]; exact (one_lt_div hσ).2 hσσ'
  have hq0 : 0 < q := by linarith
  have hσq : σ' / q = σ := by rw [hq]; field_simp
  obtain ⟨δ₂₀, hδ₂₀, h1⟩ := h820 d Λ hd hΛ
  obtain ⟨C₀', θ₂₀, -, -, h820b⟩ := h1 σ' hσ'0 hσ'd
  obtain ⟨β, hβ, hβd, hS1⟩ := hS d Λ hd hΛ
  obtain ⟨C₀, K, hC₀, hS2⟩ := hS1 σ hσ hσd
  obtain ⟨C₁₁, CX, hC₁₁, -, h38⟩ := theorem_3_8_iii_one_at hd hΛ hs0 hs0d
  obtain ⟨β₂₀, hβ₂₀⟩ : ∃ b, b = δ₂₀ * ((d : ℝ) - σ') := ⟨_, rfl⟩
  have hβ₂₀0 : 0 < β₂₀ := by rw [hβ₂₀]; exact mul_pos hδ₂₀ (by linarith)
  have hq1' : 0 < 2 * (1 - 1 / q) := by
    have : 1 / q < 1 := (div_lt_one hq0).2 hq1
    linarith
  obtain ⟨δ74, hδ74⟩ : ∃ e, e = min (2 * β₂₀) (2 * (1 - 1 / q)) := ⟨_, rfl⟩
  have hδ740 : 0 < δ74 := by rw [hδ74]; exact lt_min (by linarith) hq1'
  set θ := β * ((d : ℝ) - σ) with hθdef
  have hθ0 : 0 < θ := mul_pos hβ (by linarith)
  have hθ1 : θ ≤ 1 := by
    have : β * ((d : ℝ) - σ) ≤ β * d := mul_le_mul_of_nonneg_left (by linarith) hβ.le
    linarith
  obtain ⟨θ', hθ'⟩ : ∃ t, t = min (δ74 / 2) (((d : ℝ) - σ) / (2 * d)) := ⟨_, rfl⟩
  have hθ'0 : 0 < θ' := by rw [hθ']; exact lt_min (by linarith) (by positivity)
  have hθ'δ : θ' < δ74 := by rw [hθ']; exact (min_le_left _ _).trans_lt (by linarith)
  have hθ'σ : θ' ≤ ((d : ℝ) - σ) / (2 * d) := by rw [hθ']; exact min_le_right _ _
  have hθ'1 : θ' < 1 := by
    have : ((d : ℝ) - σ) / (2 * d) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  obtain ⟨pw, hpw⟩ : ∃ t, t = (1 - θ')⁻¹ := ⟨_, rfl⟩
  have hpw0 : 0 < pw := by rw [hpw]; exact inv_pos.2 (by linarith)
  have hpw1 : 1 ≤ pw := by rw [hpw]; exact (one_le_inv₀ (by linarith)).2 (by linarith)
  have hpwinv : pw⁻¹ = 1 - θ' := by rw [hpw, inv_inv]
  have hpwσ : pw * σ ≤ σ' := by
    have hkey : σ ≤ σ' * (1 - θ') := by
      have h1 : σ' * (1 - ((d : ℝ) - σ) / (2 * d)) = (σ + d) ^ 2 / (4 * d) := by
        rw [hσ']; field_simp; ring
      have h2 : σ ≤ (σ + d) ^ 2 / (4 * d) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg ((d : ℝ) - σ)]
      have h3 : σ' * (1 - ((d : ℝ) - σ) / (2 * d)) ≤ σ' * (1 - θ') :=
        mul_le_mul_of_nonneg_left (by linarith) hσ'0.le
      linarith
    rw [hpw, inv_mul_eq_div, div_le_iff₀ (by linarith)]
    linarith
  set δ₁ := min δ74 θ / d with hδ₁
  have hδ₁0 : 0 < δ₁ := div_pos (lt_min hδ740 hθ0) (by positivity)
  have hδ₁d : δ₁ * d / 2 < min δ74 θ := by
    rw [hδ₁, div_mul_cancel₀ _ (by positivity : (d : ℝ) ≠ 0)]
    linarith [lt_min hδ740 hθ0]
  set δg := corollary821Exponent d θ θ' δ74 δ₁ with hδg
  have hδg0 : 0 < δg := corollary821Exponent_pos hθ0 hθ'0 hθ'δ hθ'1 hδ₁0 hδ₁d
  obtain ⟨K₀, hK₀, hU⟩ := vectorRms_grad_sub_ellipticTwoScale_le_uniform hd2
  set K' := max K 0 with hK'
  have hK'0 : 0 ≤ K' := le_max_right _ _
  obtain ⟨R₀, hR₀1, hR₀⟩ := exists_large_c821r (d := d) (2 * K₀ * d * K') θ θ' δ₁ hθ0 hθ'0 hθ'1
    hδ₁0
  set C₀Y := (2 : ℝ) ^ ((σ' + d) / 2)⁻¹ * max C₀ CX with hC₀Y
  have hC₀Y0 : 0 < C₀Y := by positivity
  obtain ⟨CXs, hCXs, hXsc⟩ := osBound_theorem820Scale (d := d) hd1 hσ hσ'0 hσ'd hC₀Y0 hpw1 hpwσ
  set C₀g := (2 : ℝ) ^ σ⁻¹ * max ((2 : ℝ) ^ σ⁻¹ * max (R₀ / Real.log 2 ^ σ⁻¹) CXs)
    (4 * C₀' ^ q) with hC₀g
  have hC₀g0 : 0 < C₀g := by
    have : 0 < (2 : ℝ) ^ σ⁻¹ * max (R₀ / Real.log 2 ^ σ⁻¹) CXs :=
      mul_pos (by positivity) (lt_max_of_lt_right hCXs)
    exact mul_pos (by positivity) (lt_max_of_lt_left this)
  refine ⟨δg, C₀g, hδg0, hC₀g0, fun CA => ?_⟩
  -- the constants after `CA`
  obtain ⟨C, hC, h820c⟩ := h820b CA
  obtain ⟨CG, CE, hS3⟩ := hS2 CA
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : ℝ, α₀ = (2 * Λ)⁻¹ := ⟨_, rfl⟩
  have hα₀0 : 0 < α₀ := by rw [hα₀]; positivity
  have hα₀Λ : α₀ < Λ⁻¹ := by rw [hα₀]; exact inv_strictAnti₀ hΛ0 (by linarith)
  obtain ⟨Kb, hKb, hbar⟩ :=
    exists_homogenizedHeatKernel_le_gaussianDecay (d := d) (Λ := Λ) (α := α₀) ⟨hα₀0, hα₀Λ⟩
  obtain ⟨KA, hKA⟩ : ∃ KA, KA = max (CA α₀) 0 := ⟨_, rfl⟩
  have hKA0 : 0 ≤ KA := by rw [hKA]; exact le_max_right _ _
  obtain ⟨C74, hC74⟩ : ∃ C74 : ℝ, C74 =
      C α₀ * (4 / α₀) ^ ((d : ℝ) / 2 + β₂₀ - 1) * Real.Gamma ((d : ℝ) / 2 + β₂₀ - 1) +
        (KA + Kb) * ((4 / α₀) ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2)) := ⟨_, rfl⟩
  have hC740 : 0 ≤ C74 := by
    have hG1 : 0 < Real.Gamma ((d : ℝ) / 2 + β₂₀ - 1) := Real.Gamma_pos_of_pos (by linarith)
    have hG2 : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have := (hC α₀).le
    rw [hC74]
    positivity
  obtain ⟨Cc, hCc, hcomb⟩ := hU Λ θ θ' δ74 δ₁ K' C74 C₁₁ hΛ hθ0 hθ1 hθ'0.le hδ740.le hK'0 hC740
    hC₁₁
  refine ⟨Cc + 1, by linarith, fun Pr hLaw S Pg DPg DyPg hcont hgreen hgrad hsemi hNA => ?_⟩
  have : IsProbabilityMeasure Pr := hLaw.1
  obtain ⟨Y, hYm, hYc, hYos, hY1, -, hb⟩ := h820c Pr hLaw S Pg DPg DyPg hcont hgreen hgrad hsemi hNA
  obtain ⟨Yl, hYl1, hYlos, hae⟩ := hS3 Pr hLaw S Pg DPg DyPg hcont hgreen hgrad hsemi hNA
  obtain ⟨X₁₁, -, hX₁₁os, -, hX₁₁⟩ := h38 Pr hLaw
  -- the lattice family `Y' = max(Y_l, X₁₁)` and its scale
  set Y' : CoefficientField d Λ → LatticeIndex d → ℝ :=
    fun a z => max (Yl a z) (X₁₁ a (latticeShift z)) with hY'
  have hY'1 : ∀ a z, 1 ≤ Y' a z := fun a z => (hYl1 a z).trans (le_max_left _ _)
  have hY'os : ∀ z, OsBound Pr (fun a => Y' a z) ((σ' + d) / 2) C₀Y := fun z =>
    osBound_max (hYlos z) (hX₁₁os (latticeShift z))
  obtain ⟨C814, -, h814⟩ := remark_8_14 d σ' C₀Y hd1 hσ'0 hσ'd hC₀Y0
  obtain ⟨hbdd, -⟩ := h814 Pr hLaw.1 Y' (fun a z => zero_le_one.trans (hY'1 a z)) hY'os
  set Yg : Vec d → CoefficientField d Λ → ℝ :=
    fun y a => max (max R₀ (theorem820Scale pw Y' y a)) (4 * Y y a ^ q) with hYg
  refine ⟨Yg, ?_, fun a => ?_, fun y => ?_, ?_⟩
  · exact (measurable_const.max (measurable_theorem820Scale (fun z => (hY'os z).1) pw)).max
      ((hYm.pow_const q).const_mul 4)
  · exact (continuous_const.max (continuous_theorem820Scale hpw0.le a)).max
      (continuous_const.mul ((hYc a).rpow_const fun _ => Or.inr hq0.le))
  · have hR := osBound_of_le_const (P := Pr) (measurable_const (a := R₀)) hσ
      (by linarith : (0 : ℝ) < R₀) (Eventually.of_forall fun _ => le_rfl)
    have hX := hXsc Pr hLaw.1 Y' hY'1 hY'os y
    have hYq := (hYos y).rpow (fun a => zero_le_one.trans (hY1 y a)) hq0
    rw [hσq] at hYq
    exact osBound_max (osBound_max hR hX) (hYq.const_mul four_pos)
  -- almost surely
  have hcont' : ∀ᵐ a ∂Pr, ∀ k : Fin d, Continuous ((S.corrector (unitVector k)).potential a) :=
    ae_all_iff.2 fun k => hcont (unitVector k)
  have hwg : ∀ᵐ a ∂Pr, ∀ k : Fin d, HasWeakGradient univ
      ((S.corrector (unitVector k)).potential a) ((S.corrector (unitVector k)).grad a) :=
    ae_all_iff.2 fun k => (S.corrector (unitVector k)).weak_gradient
  have hLv := firstOrderLiouville_printed d hd Λ hΛ Pr hLaw S
  have hsymm := homogenizedMatrix_transpose hLaw hΛ0.le
  have hbd : HomogenizedMatrixBounds (homogenizedMatrix Pr) Λ := fun ξ =>
    ⟨euclideanSq_le_dot_homogenizedMatrix hLaw hΛ0.le ξ,
      (homogenizedMatrix_dot_bounds hLaw hΛ0.le ξ).2⟩
  filter_upwards [hae, hbdd, hcont', hwg, hLv, hX₁₁, hb α₀ hα₀0 hα₀Λ] with a ha hba hca hwa hLa
    h11a hb0
  obtain ⟨⟨cd, hcd, hcorr⟩, -, -⟩ := ha
  intro DG hDG x y hYgy r hYgx hr2
  set R := euclideanNorm (x - y) with hRdef
  set X : Vec d → ℝ := fun w => latticeSupScale (Y' a) w with hX
  -- the scale
  have hX1 : ∀ w, 1 ≤ X w := fun w => one_le_latticeSupScale hd1 hba (hY'1 a) w
  have hYlY' : ∀ z, Yl a z ≤ Y' a z := fun z => le_max_left _ _
  have hbl := bddAbove_supTerm_mono_c821r hYlY' hba
  have hXl1 : ∀ w, 1 ≤ latticeSupScale (Yl a) w := fun w =>
    one_le_latticeSupScale hd1 hbl (hYl1 a) w
  have hXlX : ∀ w, latticeSupScale (Yl a) w ≤ X w := fun w => latticeSupScale_mono hYlY' hba w
  have hXc : ∀ w, CorrectorOscillationAbove cd.φ w (X w) θ K' ∧
      CorrectorL2Above cd.φ w (X w) θ K' ∧ FluxCorrectorL2Above cd.S w (X w) θ K' := fun w =>
    ⟨(hcorr w).1.mono' (hXl1 w) (hXlX w) le_rfl le_rfl,
      (hcorr w).2.1.mono' (hXl1 w) (hXlX w) le_rfl le_rfl,
      (hcorr w).2.2.mono' (hXl1 w) (hXlX w) le_rfl le_rfl⟩
  have hlat : ∀ w, ∃ z, euclideanNorm (w - z) ≤ Real.sqrt d ∧ X₁₁ a z ≤ X w := fun w =>
    ⟨latticeShift (latticeRound w), euclideanNorm_sub_latticeRound_le w,
      (le_max_right _ _).trans (le_latticeSupScale_latticeRound_c821r hd1 hba (hY'1 a) w)⟩
  -- first-order Liouville
  have hLiou : ∀ v ∈ solutionGrowthSpace a 1, ∃ (c : ℝ) (p : Vec d),
      ∀ᵐ w ∂(volume : Measure (Vec d)), v w = c + dot p w + ∑ i, p i * cd.φ (unitVector i) w := by
    intro v hv
    obtain ⟨w, rfl⟩ := exists_harmonicA1_of_mem_solutionGrowthSpace hv
    obtain ⟨c, p, hw1, -⟩ := hLa w
    refine ⟨c, p, hw1.mono fun z hz => ?_⟩
    rw [hz]
    simp only [correctedAffine, hcd]
    ring
  have hφm : ∀ k, Measurable (cd.φ (unitVector k)) := fun k => by
    rw [hcd k]
    exact (hca k).measurable
  -- the equation of `G(·, y)` and `DG ∈ L²` away from `y`
  obtain ⟨hT, hDGe, hdiv⟩ := greenGradient_equation_of_nashAronson hd2 hΛ (hgreen a)
    (fun t ht y' => hgrad a t ht y') (hNA a) (hDG y)
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hne : ∀ᵐ w ∂(volume : Measure (Vec d)), w ≠ y :=
    ae_iff.2 (by simp only [ne_eq, not_not, ofPred_eq_eq_singleton]; exact measure_singleton y)
  have hgL : ∀ (z : Vec d) (ρ : ℝ), ρ < euclideanNorm (z - y) → ∀ i,
      MemLp (fun w => DG w y i) 2 (volume.restrict (ball z ρ)) := fun z ρ hρ i =>
    (memLp_greenGradOf_ball (hgreen a) hT hρ i).ae_eq (ae_restrict_of_ae
      ((hDGe.and hne).mono fun w hw => by simp only [hw.1 hw.2]))
  -- the scale bounds above `Y_g`
  have hR₀R : R₀ ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hYgy)
  have hR1 : 1 ≤ R := hR₀1.trans hR₀R
  have hR0 : 0 < R := by linarith
  obtain ⟨hR8, hR4, hR2, habs⟩ := hR₀ R hR₀R
  have hXpow : ∀ w, X w ^ pw ≤ Yg w a := fun w =>
    (le_max_right _ _).trans (le_max_left _ _)
  have hXy : X y ≤ R ^ (1 - θ') := by
    rw [← hpwinv]
    exact le_rpow_inv_of_rpow_le_c821r (zero_le_one.trans (hX1 y)) hpw0 ((hXpow y).trans hYgy)
  have hXx : X x ≤ R ^ (1 - θ') := by
    rw [← hpwinv]
    exact le_rpow_inv_of_rpow_le_c821r (zero_le_one.trans (hX1 x)) hpw0
      ((hXpow x).trans (hYgx.trans (hr2.trans (by linarith))))
  have hXr : X x ≤ r := by
    have h1 : X x ^ (1 : ℝ) ≤ X x ^ pw := Real.rpow_le_rpow_of_exponent_le (hX1 x) hpw1
    rw [Real.rpow_one] at h1
    exact h1.trans ((hXpow x).trans hYgx)
  -- (8.74) at every point at distance `⩾ R/4` from `y`
  have hP := hgreen a
  have hNAa : ∀ w : Vec d, ∀ t : ℝ, 0 < t → |Pg a t w y| ≤ KA * gaussianDecay α₀ t (w - y) :=
    fun w t ht => (hNA a α₀ hα₀0 hα₀Λ t ht w y).trans
      (mul_le_mul_of_nonneg_right (by rw [hKA]; exact le_max_left _ _)
        (gaussianDecay_nonneg ht _))
  have hbar' : ∀ w : Vec d, ∀ t : ℝ, 0 < t →
      |homogenizedHeatKernel (homogenizedMatrix Pr) t (w - y)| ≤
        Kb * gaussianDecay α₀ t (w - y) := fun w t ht => by
    obtain ⟨h0, h1⟩ := hbar _ hsymm hbd t ht (w - y)
    rwa [abs_of_nonneg h0]
  have h870 : ∀ t : ℝ, 0 < t → Y y a ≤ Real.sqrt t → ∀ z : Vec d,
      |Pg a t z y - homogenizedHeatKernel (homogenizedMatrix Pr) t (z - y)| ≤
        C α₀ * t ^ (-β₂₀) * gaussianDecay α₀ t (z - y) := by
    intro t ht hYt z
    have h := (hb0 z y t ht).2.1 hYt
    have h0 := abs_nonneg (greenTwoScaleExpansion (homogenizedMatrix Pr)
      (fun e => (S.corrector e).potential a) t z y - Pg a t z y)
    rw [hβ₂₀, show -(δ₂₀ * ((d : ℝ) - σ')) = -δ₂₀ * ((d : ℝ) - σ') by ring]
    linarith
  have hYq : 4 * Y y a ^ q ≤ R := (le_max_right _ _).trans hYgy
  have h74 : ∀ w, R / 4 ≤ euclideanNorm (w - y) →
      |ellipticGreenOf (Pg a) w y - homogenizedEllipticGreen (homogenizedMatrix Pr) (w - y)| ≤
        C74 * euclideanNorm (w - y) ^ (-δ74) * euclideanNorm (w - y) ^ (2 - (d : ℝ)) := by
    intro w hw
    have hρR : Y y a ^ q ≤ euclideanNorm (w - y) := by linarith
    have hwy : 0 < euclideanNorm (w - y) := by linarith
    have hcontP : ContinuousOn (fun t => Pg a t w y) (Ioi 0) :=
      hP.continuousOn.comp (f := fun t : ℝ => (t, w, y)) (by fun_prop)
        (fun t ht => ⟨ht, mem_univ _⟩)
    obtain ⟨-, -, hG3⟩ := ellipticGreen_sub_homogenizedEllipticGreen_le_of_rpow_le hd2
      hcontP hα₀0 hwy hβ₂₀0 (hY1 y a) hq1 hρR hKA0 hKb (hC α₀).le (hNAa w) (hbar' w)
      (fun t ht hYt => h870 t ht hYt w)
    rw [← hC74, ← hδ74] at hG3
    exact hG3
  -- the combination for this realization
  obtain ⟨hm, hrms⟩ := hcomb a (homogenizedMatrix Pr) hsymm hbd cd X (X₁₁ a)
    (fun w => ellipticGreenOf (Pg a) w y) (fun w => DG w y) x y R r hX1 hXc hlat h11a hLiou hφm
    (hDG y) hdiv hgL h74 rfl hR1 hR8 hR4 hR2 habs hXx hXy hXr hr2
  -- the weak gradients of the correctors of `S`
  have hDk : ∀ᵐ w ∂(volume : Measure (Vec d)), ∀ k : Fin d,
      cd.Dφ (unitVector k) w = (S.corrector (unitVector k)).grad a w := by
    refine ae_all_iff.2 fun k => ?_
    have h1 := (cd.corrector_h1 (unitVector k) (euclideanNorm_unitVector k)).2
    rw [hcd k] at h1
    exact (HasWeakGradient.ae_eq isOpen_univ h1 (hwa k)).mono fun w hw => hw (mem_univ w)
  have hFF : (fun z => DG z y - ellipticGreenTwoScaleExpansionGrad (homogenizedMatrix Pr)
      cd.φ cd.Dφ z y) =ᵐ[volume.restrict (ball x r)] (fun z => DG z y -
        ellipticGreenTwoScaleExpansionGrad (homogenizedMatrix Pr)
          (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) z y) :=
    ae_restrict_of_ae (hDk.mono fun w hw => by
      simp only [ellipticGreenTwoScaleExpansionGrad, hcd, hw])
  refine ⟨hm.ae_eq hFF, ?_⟩
  have hEq : vectorRms volume (ball x r) (fun z => DG z y -
      ellipticGreenTwoScaleExpansionGrad (homogenizedMatrix Pr) cd.φ cd.Dφ z y) =
      vectorRms volume (ball x r) (fun z => DG z y -
        ellipticGreenTwoScaleExpansionGrad (homogenizedMatrix Pr)
          (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) z y) := by
    unfold vectorRms
    congr 1
    exact average_congr (hFF.mono fun w hw => congrArg euclideanSq hw)
  rw [← hEq]
  refine hrms.trans ?_
  have hP0 : 0 ≤ R ^ (1 - (d : ℝ)) := Real.rpow_nonneg hR0.le _
  have hRe : 0 ≤ R ^ (-δg) := Real.rpow_nonneg hR0.le _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hRe) hP0


/-- The case `d = 2` of `Corollary821GradientInputsAt` at fixed `Λ`, `σ` (see
`corollary821GradientInputsTwo_of_holder`). -/
private theorem corollary821GradientInputsAt_two_c821r (hd2 : d = 2) {Λ σ : ℝ} (hΛ : 1 < Λ)
    (hσ : 0 < σ) (hσd : σ < d) (h820 : theorem_8_20_statement) (hS : Theorem820ScaleInputs)
    (hE1 : propositionE1_statement d Λ)
    (hHp : ∃ γp Kp : ℝ, 0 < γp ∧ 0 ≤ Kp ∧ ∀ (a : CoefficientField d Λ)
      (P : ℝ → Vec d → Vec d → ℝ) (DxP DyP : ℝ → Vec d → Vec d → Vec d),
      IsParabolicGreenFunction a P DxP DyP → NashHolderOscillationPar P γp Kp) :
    Corollary821GradientInputsAt d Λ σ := by
  have hd : 2 ≤ d := hd2.ge
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  -- the constants before `CA`
  have hd1 : 1 ≤ d := by omega
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨CE, hCE0, hE8all⟩ := greenGradientEnergyBound_of_propositionE1 hE1
  obtain ⟨γp, Kp, hγp, hKp, hHpall⟩ := hHp
  set σ' : ℝ := (σ + d) / 2 with hσ'
  have hσ'0 : 0 < σ' := by rw [hσ']; linarith
  have hσ'd : σ' < d := by rw [hσ']; linarith
  have hσσ' : σ < σ' := by rw [hσ']; linarith
  have hs0 : 0 < (σ' + d) / 2 := by linarith
  have hs0d : (σ' + d) / 2 < d := by linarith
  obtain ⟨q, hq⟩ : ∃ q, q = σ' / σ := ⟨_, rfl⟩
  have hq1 : 1 < q := by rw [hq]; exact (one_lt_div hσ).2 hσσ'
  have hq0 : 0 < q := by linarith
  have hσq : σ' / q = σ := by rw [hq]; field_simp
  obtain ⟨δ₂₀, hδ₂₀, h1⟩ := h820 d Λ hd hΛ
  obtain ⟨C₀', θ₂₀, -, -, h820b⟩ := h1 σ' hσ'0 hσ'd
  obtain ⟨β, hβ, hβd, hS1⟩ := hS d Λ hd hΛ
  obtain ⟨C₀, K, hC₀, hS2⟩ := hS1 σ hσ hσd
  obtain ⟨C₁₁, CX, hC₁₁, -, h38⟩ := theorem_3_8_iii_one_at hd hΛ hs0 hs0d
  obtain ⟨β₂₀, hβ₂₀⟩ : ∃ b, b = δ₂₀ * ((d : ℝ) - σ') := ⟨_, rfl⟩
  have hβ₂₀0 : 0 < β₂₀ := by rw [hβ₂₀]; exact mul_pos hδ₂₀ (by linarith)
  have hq1' : 0 < 2 * (1 - 1 / q) := by
    have : 1 / q < 1 := (div_lt_one hq0).2 hq1
    linarith
  obtain ⟨δ74, hδ74⟩ : ∃ e, e = min (2 * β₂₀) (2 * (1 - 1 / q)) := ⟨_, rfl⟩
  have hδ740 : 0 < δ74 := by rw [hδ74]; exact lt_min (by linarith) hq1'
  set θ := β * ((d : ℝ) - σ) with hθdef
  have hθ0 : 0 < θ := mul_pos hβ (by linarith)
  have hθ1 : θ ≤ 1 := by
    have : β * ((d : ℝ) - σ) ≤ β * d := mul_le_mul_of_nonneg_left (by linarith) hβ.le
    linarith
  obtain ⟨θ', hθ'⟩ : ∃ t, t = min (δ74 / 2) (((d : ℝ) - σ) / (2 * d)) := ⟨_, rfl⟩
  have hθ'0 : 0 < θ' := by rw [hθ']; exact lt_min (by linarith) (by positivity)
  have hθ'δ : θ' < δ74 := by rw [hθ']; exact (min_le_left _ _).trans_lt (by linarith)
  have hθ'σ : θ' ≤ ((d : ℝ) - σ) / (2 * d) := by rw [hθ']; exact min_le_right _ _
  have hθ'1 : θ' < 1 := by
    have : ((d : ℝ) - σ) / (2 * d) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  obtain ⟨pw, hpw⟩ : ∃ t, t = (1 - θ')⁻¹ := ⟨_, rfl⟩
  have hpw0 : 0 < pw := by rw [hpw]; exact inv_pos.2 (by linarith)
  have hpw1 : 1 ≤ pw := by rw [hpw]; exact (one_le_inv₀ (by linarith)).2 (by linarith)
  have hpwinv : pw⁻¹ = 1 - θ' := by rw [hpw, inv_inv]
  have hpwσ : pw * σ ≤ σ' := by
    have hkey : σ ≤ σ' * (1 - θ') := by
      have h1 : σ' * (1 - ((d : ℝ) - σ) / (2 * d)) = (σ + d) ^ 2 / (4 * d) := by
        rw [hσ']; field_simp; ring
      have h2 : σ ≤ (σ + d) ^ 2 / (4 * d) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg ((d : ℝ) - σ)]
      have h3 : σ' * (1 - ((d : ℝ) - σ) / (2 * d)) ≤ σ' * (1 - θ') :=
        mul_le_mul_of_nonneg_left (by linarith) hσ'0.le
      linarith
    rw [hpw, inv_mul_eq_div, div_le_iff₀ (by linarith)]
    linarith
  set δ₁ := min δ74 θ / d with hδ₁
  have hδ₁0 : 0 < δ₁ := div_pos (lt_min hδ740 hθ0) (by positivity)
  have hδ₁d : δ₁ * d / 2 < min δ74 θ := by
    rw [hδ₁, div_mul_cancel₀ _ (by positivity : (d : ℝ) ≠ 0)]
    linarith [lt_min hδ740 hθ0]
  set δg := corollary821Exponent d θ θ' δ74 δ₁ with hδg
  have hδg0 : 0 < δg := corollary821Exponent_pos hθ0 hθ'0 hθ'δ hθ'1 hδ₁0 hδ₁d
  obtain ⟨K₀, hK₀, hU⟩ := vectorRms_grad_sub_ellipticTwoScale_le_uniform_of_two_le hd
  set K' := max K 0 with hK'
  have hK'0 : 0 ≤ K' := le_max_right _ _
  obtain ⟨R₀, hR₀1, hR₀⟩ := exists_large_c821r (d := d) (2 * K₀ * d * K') θ θ' δ₁ hθ0 hθ'0 hθ'1
    hδ₁0
  set C₀Y := (2 : ℝ) ^ ((σ' + d) / 2)⁻¹ * max C₀ CX with hC₀Y
  have hC₀Y0 : 0 < C₀Y := by positivity
  obtain ⟨CXs, hCXs, hXsc⟩ := osBound_theorem820Scale (d := d) hd1 hσ hσ'0 hσ'd hC₀Y0 hpw1 hpwσ
  set C₀g := (2 : ℝ) ^ σ⁻¹ * max ((2 : ℝ) ^ σ⁻¹ * max (R₀ / Real.log 2 ^ σ⁻¹) CXs)
    (4 * C₀' ^ q) with hC₀g
  have hC₀g0 : 0 < C₀g := by
    have : 0 < (2 : ℝ) ^ σ⁻¹ * max (R₀ / Real.log 2 ^ σ⁻¹) CXs :=
      mul_pos (by positivity) (lt_max_of_lt_right hCXs)
    exact mul_pos (by positivity) (lt_max_of_lt_left this)
  refine ⟨δg, C₀g, hδg0, hC₀g0, fun CA => ?_⟩
  -- the constants after `CA`
  obtain ⟨C, hC, h820c⟩ := h820b CA
  obtain ⟨CG, CE, hS3⟩ := hS2 CA
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : ℝ, α₀ = (2 * Λ)⁻¹ := ⟨_, rfl⟩
  have hα₀0 : 0 < α₀ := by rw [hα₀]; positivity
  have hα₀Λ : α₀ < Λ⁻¹ := by rw [hα₀]; exact inv_strictAnti₀ hΛ0 (by linarith)
  obtain ⟨Kb, hKb, hbar⟩ :=
    exists_homogenizedHeatKernel_le_gaussianDecay (d := d) (Λ := Λ) (α := α₀) ⟨hα₀0, hα₀Λ⟩
  obtain ⟨KA, hKA⟩ : ∃ KA, KA = max (CA α₀) 0 := ⟨_, rfl⟩
  have hKA0 : 0 ≤ KA := by rw [hKA]; exact le_max_right _ _
  obtain ⟨C74, hC74⟩ : ∃ C74 : ℝ, C74 =
      C α₀ * (4 / α₀) ^ ((d : ℝ) / 2 + β₂₀ - 1) * Real.Gamma ((d : ℝ) / 2 + β₂₀ - 1) +
        (KA + Kb) * ((4 / α₀) ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2)) := ⟨_, rfl⟩
  have hC740 : 0 ≤ C74 := by
    have hG1 : 0 < Real.Gamma ((d : ℝ) / 2 + β₂₀ - 1) := Real.Gamma_pos_of_pos (by linarith)
    have hG2 : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have := (hC α₀).le
    rw [hC74]
    positivity
  obtain ⟨Cc, hCc, hcomb⟩ := hU Λ θ θ' δ74 δ₁ K' C74 C₁₁ hΛ hθ0 hθ1 hθ'0.le hδ740.le hK'0 hC740
    hC₁₁
  refine ⟨Cc + 1, by linarith, fun Pr hLaw S Pg DPg DyPg hcont hgreen hgrad hsemi hNA => ?_⟩
  have : IsProbabilityMeasure Pr := hLaw.1
  obtain ⟨Y, hYm, hYc, hYos, hY1, -, hb⟩ := h820c Pr hLaw S Pg DPg DyPg hcont hgreen hgrad hsemi hNA
  obtain ⟨Yl, hYl1, hYlos, hae⟩ := hS3 Pr hLaw S Pg DPg DyPg hcont hgreen hgrad hsemi hNA
  obtain ⟨X₁₁, -, hX₁₁os, -, hX₁₁⟩ := h38 Pr hLaw
  -- the lattice family `Y' = max(Y_l, X₁₁)` and its scale
  set Y' : CoefficientField d Λ → LatticeIndex d → ℝ :=
    fun a z => max (Yl a z) (X₁₁ a (latticeShift z)) with hY'
  have hY'1 : ∀ a z, 1 ≤ Y' a z := fun a z => (hYl1 a z).trans (le_max_left _ _)
  have hY'os : ∀ z, OsBound Pr (fun a => Y' a z) ((σ' + d) / 2) C₀Y := fun z =>
    osBound_max (hYlos z) (hX₁₁os (latticeShift z))
  obtain ⟨C814, -, h814⟩ := remark_8_14 d σ' C₀Y hd1 hσ'0 hσ'd hC₀Y0
  obtain ⟨hbdd, -⟩ := h814 Pr hLaw.1 Y' (fun a z => zero_le_one.trans (hY'1 a z)) hY'os
  set Yg : Vec d → CoefficientField d Λ → ℝ :=
    fun y a => max (max R₀ (theorem820Scale pw Y' y a)) (4 * Y y a ^ q) with hYg
  refine ⟨Yg, ?_, fun a => ?_, fun y => ?_, ?_⟩
  · exact (measurable_const.max (measurable_theorem820Scale (fun z => (hY'os z).1) pw)).max
      ((hYm.pow_const q).const_mul 4)
  · exact (continuous_const.max (continuous_theorem820Scale hpw0.le a)).max
      (continuous_const.mul ((hYc a).rpow_const fun _ => Or.inr hq0.le))
  · have hR := osBound_of_le_const (P := Pr) (measurable_const (a := R₀)) hσ
      (by linarith : (0 : ℝ) < R₀) (Eventually.of_forall fun _ => le_rfl)
    have hX := hXsc Pr hLaw.1 Y' hY'1 hY'os y
    have hYq := (hYos y).rpow (fun a => zero_le_one.trans (hY1 y a)) hq0
    rw [hσq] at hYq
    exact osBound_max (osBound_max hR hX) (hYq.const_mul four_pos)
  -- almost surely
  have hcont' : ∀ᵐ a ∂Pr, ∀ k : Fin d, Continuous ((S.corrector (unitVector k)).potential a) :=
    ae_all_iff.2 fun k => hcont (unitVector k)
  have hwg : ∀ᵐ a ∂Pr, ∀ k : Fin d, HasWeakGradient univ
      ((S.corrector (unitVector k)).potential a) ((S.corrector (unitVector k)).grad a) :=
    ae_all_iff.2 fun k => (S.corrector (unitVector k)).weak_gradient
  have hLv := firstOrderLiouville_printed d hd Λ hΛ Pr hLaw S
  have hsymm := homogenizedMatrix_transpose hLaw hΛ0.le
  have hbd : HomogenizedMatrixBounds (homogenizedMatrix Pr) Λ := fun ξ =>
    ⟨euclideanSq_le_dot_homogenizedMatrix hLaw hΛ0.le ξ,
      (homogenizedMatrix_dot_bounds hLaw hΛ0.le ξ).2⟩
  filter_upwards [hae, hbdd, hcont', hwg, hLv, hX₁₁, hb α₀ hα₀0 hα₀Λ] with a ha hba hca hwa hLa
    h11a hb0
  obtain ⟨⟨cd, hcd, hcorr⟩, -, -⟩ := ha
  intro DG hDG x y hYgy r hYgx hr2
  set R := euclideanNorm (x - y) with hRdef
  set X : Vec d → ℝ := fun w => latticeSupScale (Y' a) w with hX
  -- the scale
  have hX1 : ∀ w, 1 ≤ X w := fun w => one_le_latticeSupScale hd1 hba (hY'1 a) w
  have hYlY' : ∀ z, Yl a z ≤ Y' a z := fun z => le_max_left _ _
  have hbl := bddAbove_supTerm_mono_c821r hYlY' hba
  have hXl1 : ∀ w, 1 ≤ latticeSupScale (Yl a) w := fun w =>
    one_le_latticeSupScale hd1 hbl (hYl1 a) w
  have hXlX : ∀ w, latticeSupScale (Yl a) w ≤ X w := fun w => latticeSupScale_mono hYlY' hba w
  have hXc : ∀ w, CorrectorOscillationAbove cd.φ w (X w) θ K' ∧
      CorrectorL2Above cd.φ w (X w) θ K' ∧ FluxCorrectorL2Above cd.S w (X w) θ K' := fun w =>
    ⟨(hcorr w).1.mono' (hXl1 w) (hXlX w) le_rfl le_rfl,
      (hcorr w).2.1.mono' (hXl1 w) (hXlX w) le_rfl le_rfl,
      (hcorr w).2.2.mono' (hXl1 w) (hXlX w) le_rfl le_rfl⟩
  have hlat : ∀ w, ∃ z, euclideanNorm (w - z) ≤ Real.sqrt d ∧ X₁₁ a z ≤ X w := fun w =>
    ⟨latticeShift (latticeRound w), euclideanNorm_sub_latticeRound_le w,
      (le_max_right _ _).trans (le_latticeSupScale_latticeRound_c821r hd1 hba (hY'1 a) w)⟩
  -- first-order Liouville
  have hLiou : ∀ v ∈ solutionGrowthSpace a 1, ∃ (c : ℝ) (p : Vec d),
      ∀ᵐ w ∂(volume : Measure (Vec d)), v w = c + dot p w + ∑ i, p i * cd.φ (unitVector i) w := by
    intro v hv
    obtain ⟨w, rfl⟩ := exists_harmonicA1_of_mem_solutionGrowthSpace hv
    obtain ⟨c, p, hw1, -⟩ := hLa w
    refine ⟨c, p, hw1.mono fun z hz => ?_⟩
    rw [hz]
    simp only [correctedAffine, hcd]
    ring
  have hφm : ∀ k, Measurable (cd.φ (unitVector k)) := fun k => by
    rw [hcd k]
    exact (hca k).measurable
  -- the equation of `G(·, y)` and `DG ∈ L²` away from `y`
  obtain ⟨hT, hDGe, hdiv⟩ := greenGradient_equation_of_holder_two hd2 hΛ (hgreen a)
    (fun t ht y' => hgrad a t ht y') (hNA a)
    (hE8all a (Pg a) (DPg a) (DyPg a) (hgreen a) α₀ hα₀0 hα₀Λ) (hCE0 α₀) hα₀0
    (hHpall a (Pg a) (DPg a) (DyPg a) (hgreen a)) hKp hγp (hDG y)
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hne : ∀ᵐ w ∂(volume : Measure (Vec d)), w ≠ y :=
    ae_iff.2 (by simp only [ne_eq, not_not, ofPred_eq_eq_singleton]; exact measure_singleton y)
  have hgL : ∀ (z : Vec d) (ρ : ℝ), ρ < euclideanNorm (z - y) → ∀ i,
      MemLp (fun w => DG w y i) 2 (volume.restrict (ball z ρ)) := fun z ρ hρ i =>
    (memLp_greenGradOf_ball (hgreen a) hT hρ i).ae_eq (ae_restrict_of_ae
      ((hDGe.and hne).mono fun w hw => by simp only [hw.1 hw.2]))
  -- the scale bounds above `Y_g`
  have hR₀R : R₀ ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hYgy)
  have hR1 : 1 ≤ R := hR₀1.trans hR₀R
  have hR0 : 0 < R := by linarith
  obtain ⟨hR8, hR4, hR2, habs⟩ := hR₀ R hR₀R
  have hXpow : ∀ w, X w ^ pw ≤ Yg w a := fun w =>
    (le_max_right _ _).trans (le_max_left _ _)
  have hXy : X y ≤ R ^ (1 - θ') := by
    rw [← hpwinv]
    exact le_rpow_inv_of_rpow_le_c821r (zero_le_one.trans (hX1 y)) hpw0 ((hXpow y).trans hYgy)
  have hXx : X x ≤ R ^ (1 - θ') := by
    rw [← hpwinv]
    exact le_rpow_inv_of_rpow_le_c821r (zero_le_one.trans (hX1 x)) hpw0
      ((hXpow x).trans (hYgx.trans (hr2.trans (by linarith))))
  have hXr : X x ≤ r := by
    have h1 : X x ^ (1 : ℝ) ≤ X x ^ pw := Real.rpow_le_rpow_of_exponent_le (hX1 x) hpw1
    rw [Real.rpow_one] at h1
    exact h1.trans ((hXpow x).trans hYgx)
  -- (8.74) at every point at distance `⩾ R/4` from `y`
  have hP := hgreen a
  have hNAa : ∀ w : Vec d, ∀ t : ℝ, 0 < t → |Pg a t w y| ≤ KA * gaussianDecay α₀ t (w - y) :=
    fun w t ht => (hNA a α₀ hα₀0 hα₀Λ t ht w y).trans
      (mul_le_mul_of_nonneg_right (by rw [hKA]; exact le_max_left _ _)
        (gaussianDecay_nonneg ht _))
  have hbar' : ∀ w : Vec d, ∀ t : ℝ, 0 < t →
      |homogenizedHeatKernel (homogenizedMatrix Pr) t (w - y)| ≤
        Kb * gaussianDecay α₀ t (w - y) := fun w t ht => by
    obtain ⟨h0, h1⟩ := hbar _ hsymm hbd t ht (w - y)
    rwa [abs_of_nonneg h0]
  have h870 : ∀ t : ℝ, 0 < t → Y y a ≤ Real.sqrt t → ∀ z : Vec d,
      |Pg a t z y - homogenizedHeatKernel (homogenizedMatrix Pr) t (z - y)| ≤
        C α₀ * t ^ (-β₂₀) * gaussianDecay α₀ t (z - y) := by
    intro t ht hYt z
    have h := (hb0 z y t ht).2.1 hYt
    have h0 := abs_nonneg (greenTwoScaleExpansion (homogenizedMatrix Pr)
      (fun e => (S.corrector e).potential a) t z y - Pg a t z y)
    rw [hβ₂₀, show -(δ₂₀ * ((d : ℝ) - σ')) = -δ₂₀ * ((d : ℝ) - σ') by ring]
    linarith
  have hYq : 4 * Y y a ^ q ≤ R := (le_max_right _ _).trans hYgy
  have h74 : ∀ w, R / 4 ≤ euclideanNorm (w - y) →
      |ellipticGreenOf (Pg a) w y - ellipticGreenConstantTwo (Pg a) (homogenizedMatrix Pr) y -
          homogenizedEllipticGreen (homogenizedMatrix Pr) (w - y)| ≤
        C74 * euclideanNorm (w - y) ^ (-δ74) * euclideanNorm (w - y) ^ (2 - (d : ℝ)) := by
    intro w hw
    have hρR : Y y a ^ q ≤ euclideanNorm (w - y) := by linarith
    have hwy : 0 < euclideanNorm (w - y) := by linarith
    obtain ⟨-, hG3⟩ := ellipticGreen_sub_const_sub_homogenizedEllipticGreen_le_two_of_rpow_le hd2
      hP hsymm hbd ⟨hα₀0, hα₀Λ⟩ hwy hβ₂₀0 (hY1 y a) hq1 hρR hKA0 hKb (hC α₀).le (hNAa w)
      (hbar' w) h870
    rw [← hC74, ← hδ74] at hG3
    exact hG3
  -- the combination for this realization
  obtain ⟨hm, hrms⟩ := hcomb a (homogenizedMatrix Pr) hsymm hbd cd X (X₁₁ a)
    (fun w => ellipticGreenOf (Pg a) w y - ellipticGreenConstantTwo (Pg a) (homogenizedMatrix Pr) y)
    (fun w => DG w y) x y R r hX1 hXc hlat h11a hLiou hφm
    (hasWeakGradient_sub_const_on (hDG y) _) hdiv hgL h74 rfl hR1 hR8 hR4 hR2 habs hXx hXy hXr hr2
  -- the weak gradients of the correctors of `S`
  have hDk : ∀ᵐ w ∂(volume : Measure (Vec d)), ∀ k : Fin d,
      cd.Dφ (unitVector k) w = (S.corrector (unitVector k)).grad a w := by
    refine ae_all_iff.2 fun k => ?_
    have h1 := (cd.corrector_h1 (unitVector k) (euclideanNorm_unitVector k)).2
    rw [hcd k] at h1
    exact (HasWeakGradient.ae_eq isOpen_univ h1 (hwa k)).mono fun w hw => hw (mem_univ w)
  have hFF : (fun z => DG z y - ellipticGreenTwoScaleExpansionGrad (homogenizedMatrix Pr)
      cd.φ cd.Dφ z y) =ᵐ[volume.restrict (ball x r)] (fun z => DG z y -
        ellipticGreenTwoScaleExpansionGrad (homogenizedMatrix Pr)
          (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) z y) :=
    ae_restrict_of_ae (hDk.mono fun w hw => by
      simp only [ellipticGreenTwoScaleExpansionGrad, hcd, hw])
  refine ⟨hm.ae_eq hFF, ?_⟩
  have hEq : vectorRms volume (ball x r) (fun z => DG z y -
      ellipticGreenTwoScaleExpansionGrad (homogenizedMatrix Pr) cd.φ cd.Dφ z y) =
      vectorRms volume (ball x r) (fun z => DG z y -
        ellipticGreenTwoScaleExpansionGrad (homogenizedMatrix Pr)
          (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) z y) := by
    unfold vectorRms
    congr 1
    exact average_congr (hFF.mono fun w hw => congrArg euclideanSq hw)
  rw [← hEq]
  refine hrms.trans ?_
  have hP0 : 0 ≤ R ^ (1 - (d : ℝ)) := Real.rpow_nonneg hR0.le _
  have hRe : 0 ≤ R ^ (-δg) := Real.rpow_nonneg hR0.le _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hRe) hP0


/-- Departure from the printed proof (erratum E3 of Section 8.6, erratum 8.21-small): **(8.75) in dimension
`d = 2`, `Corollary821GradientInputsTwo`, from Theorem 8.20, the named lattice family of
Theorem 8.20, Proposition E.1 and the oscillation of `P` on parabolic cylinders.** The random layer
of `corollary821GradientInputs_of_scaleInputs` for `d = 2` (p. 345), with three
replacements:
- the deterministic combination `vectorRms_grad_sub_ellipticTwoScale_le_uniform_of_two_le`;
- (8.74) up to the constant `c(y) = ellipticGreenConstantTwo` (erratum E3,
  `ellipticGreen_sub_const_sub_homogenizedEllipticGreen_le_two_of_rpow_le`), so the combination is
  applied to `u = G(·, y) - c(y)`, which has the same weak gradient `DG(·, y)`;
- the equation of `G(·, y)` off `y` from (E.8) and the oscillation on cylinders
  (`greenGradient_equation_of_holder_two`).

Named inputs: `hE1`, Proposition E.1 (for (E.8), `greenGradientEnergyBound_of_propositionE1`), and
`hHp`, `NashHolderOscillationPar` for every parabolic Green function with constants depending only
on `Λ` (`greenHolderGain_statement` with the symmetry (E.3),
`nashHolderOscillationPar_of_holderGain`). -/
theorem corollary821GradientInputsTwo_of_holder (h820 : theorem_8_20_statement)
    (hS : Theorem820ScaleInputs) (hE1 : ∀ Λ : ℝ, 1 < Λ → propositionE1_statement 2 Λ)
    (hHp : ∀ Λ : ℝ, 1 < Λ → ∃ γp Kp : ℝ, 0 < γp ∧ 0 ≤ Kp ∧ ∀ (a : CoefficientField 2 Λ)
      (P : ℝ → Vec 2 → Vec 2 → ℝ) (DxP DyP : ℝ → Vec 2 → Vec 2 → Vec 2),
      IsParabolicGreenFunction a P DxP DyP → NashHolderOscillationPar P γp Kp) :
    Corollary821GradientInputsTwo := fun Λ hΛ σ hσ hσd =>
  corollary821GradientInputsAt_two_c821r rfl hΛ hσ (by exact_mod_cast hσd) h820 hS (hE1 Λ hΛ)
    (hHp Λ hΛ)
/-- Departure from the printed proof (erratum 8.21-small): the scale and (8.74) as in
`corollary_8_21_of_gradientInputs`. **Corollary 8.21 from Theorem 8.20, the named lattice family of
Theorem 8.20 and the named case `d = 2` of (8.75).** -/
theorem corollary_8_21_of_scaleInputs (h820 : theorem_8_20_statement)
    (hS : Theorem820ScaleInputs) (h2 : Corollary821GradientInputsTwo) : corollary_8_21_statement :=
  corollary_8_21_of_gradientInputs h820 (corollary821GradientInputs_of_scaleInputs h820 hS h2)

/-- Departure from the printed proof (erratum 8.21-small, and erratum E3 of Section 8.6 for `d = 2`): **Corollary
8.21 from Theorem 8.20, the named lattice family of Theorem 8.20, Proposition E.1 in `d = 2` and
the oscillation `NashHolderOscillationPar` in `d = 2`**: `corollary_8_21_of_scaleInputs` with the
case `d = 2` from `corollary821GradientInputsTwo_of_holder`. -/
theorem corollary_8_21_of_scaleInputs_holder (h820 : theorem_8_20_statement)
    (hS : Theorem820ScaleInputs) (hE1 : ∀ Λ : ℝ, 1 < Λ → propositionE1_statement 2 Λ)
    (hHp : ∀ Λ : ℝ, 1 < Λ → ∃ γp Kp : ℝ, 0 < γp ∧ 0 ≤ Kp ∧ ∀ (a : CoefficientField 2 Λ)
      (P : ℝ → Vec 2 → Vec 2 → ℝ) (DxP DyP : ℝ → Vec 2 → Vec 2 → Vec 2),
      IsParabolicGreenFunction a P DxP DyP → NashHolderOscillationPar P γp Kp) :
    corollary_8_21_statement :=
  corollary_8_21_of_scaleInputs h820 hS (corollary821GradientInputsTwo_of_holder h820 hS hE1 hHp)

end QSH
