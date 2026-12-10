import QuantitativeStochasticHomogenization.Ch09.Sec01.Statements
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma918Bridges
import QuantitativeStochasticHomogenization.AppA.OsNotation
import QuantitativeStochasticHomogenization.Ch04.Sec01.UniformGaussianRate

/-!
# Lemma 9.9 from Theorem 8.20, Lemma 3.17 and Proposition 6.2 (pieces)

Armstrong–Kuusi–Mourrat, Lemma 9.9, (9.39)-(9.40), AKM.txt 22415-22427; printed proof AKM.txt
22430-22566. Printed step proved; inputs open.

This file holds the pieces of `lemma_9_9_of` that are done:
* `Lemma99Of.Statement`: the conclusion of `lemma_9_9_statement` for one `d` and `Λ`;
* `Lemma99Of.statement_one`: the case `Λ = 1`. Every coefficient field is the identity
  (`coefficientField_one_eq`) and `ā = Id` (`homogenizedMatrix_eq_one`), so the integrand of
  (9.40) vanishes and the scale `Y ≡ 1` works, with no Green input;
* `Lemma99Of.reachSup` and `Lemma99Of.le_reachSup_of_lipschitz`: the reach envelope (F1) of the
  scale of Theorem 8.20 and its deterministic property: the scale at every point `z′` is at most a
  constant times `max(reachSup(x), (|z′ − x| + √d)^{1/2})`.

The case `Λ > 1` follows the printed proof with the gap erratum L99-step2 (the reach envelope (F1)
in the scale of Lemma 9.9 and the cover (F2) in Step 2); see the report of card c68b.
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

namespace Lemma99Of

variable {d : ℕ}

/-- The conclusion of `lemma_9_9_statement` for one dimension `d` and ellipticity ratio `Λ`. -/
def Statement (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ σ ∈ Ioo (0 : ℝ) d, ∀ α ∈ Ioo (0 : ℝ) Λ⁻¹, ∃ C : ℝ,
    ∀ (P : Measure (CoefficientField d Λ)) (g : CoefficientField d Λ → Vec d → Vec d)
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsSemigroupDecayData P g G DxG DyG →
      ∃ Y : Vec d → CoefficientField d Λ → ℝ, (∀ x a, 0 ≤ Y x a) ∧
        (∀ x : Vec d, OsBound P (Y x) σ C) ∧
        ∀ᵐ a ∂P, ∀ (x y : Vec d) (t s : ℝ),
          max 1 (Y y a ^ 2) ≤ t → max 1 (Y x a ^ 2) ≤ s →
          |∫ z, dot ((a z - homogenizedMatrix P).mulVec (DxG a t z y))
              (gradient (homogenizedHeatKernel (homogenizedMatrix P) s) (x - z))| ≤
            C * t ^ (-(δ * (d - σ)) - 1 / 2) * s ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2) *
              Real.exp (-α * euclideanSq (x - y) / (4 * (t + s)))

theorem lemma_9_9_statement_of_forall (h : ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → Statement d Λ) :
    lemma_9_9_statement :=
  h

/-- **Lemma 9.9 for `Λ = 1`**: `a = Id = ā`, so the left side of (9.40) is `0`; `Y ≡ 1`. -/
theorem statement_one : Statement d 1 := by
  refine ⟨1, one_pos, fun σ hσ α _ => ⟨1 / Real.log 2 ^ σ⁻¹, fun P g G DxG DyG hD => ?_⟩⟩
  have : IsProbabilityMeasure P := hD.law.1
  have hl : 0 < Real.log 2 ^ σ⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  refine ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ =>
    osBound_of_le_const measurable_const hσ.1 one_pos (Eventually.of_forall fun _ => le_rfl), ?_⟩
  refine Eventually.of_forall fun a x y t s ht hs => ?_
  have ht1 : 0 < t := lt_of_lt_of_le one_pos ((le_max_left _ _).trans ht)
  have hs1 : 0 < s := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hs)
  have h0 : ∀ z, a z - homogenizedMatrix P = 0 := fun z => by
    rw [Lemma918Bridges.homogenizedMatrix_eq_one hD.law]
    exact sub_eq_zero.2 (Lemma918Bridges.coefficientField_one_eq a z)
  have hint : (∫ z, dot ((a z - homogenizedMatrix P).mulVec (DxG a t z y))
      (gradient (homogenizedHeatKernel (homogenizedMatrix P) s) (x - z))) = 0 := by
    simp only [h0, Matrix.zero_mulVec]
    simp [dot]
  rw [hint, abs_zero]
  have hC : 0 ≤ 1 / Real.log 2 ^ σ⁻¹ := by positivity
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg ht1.le _))
    (Real.rpow_nonneg hs1.le _)) (Real.rpow_nonneg (by linarith) _)) (Real.exp_pos _).le

/-! ## The reach envelope (F1) of erratum L99-step2 -/

/-- **The reach envelope** of a scale `Z` at `x` (fill (F1) of erratum L99-step2):
`sup {Z(k) : k ∈ ℤᵈ, |k − x| ≤ Z(k)²}`, the lattice points outside the reach contributing `1`. -/
def reachSup (Z : Vec d → ℝ) (x : Vec d) : ℝ :=
  ⨆ k : LatticeIndex d,
    if euclideanNorm (x - latticeShift k) ≤ Z (latticeShift k) ^ 2 then Z (latticeShift k) else 1

/-- In-cell doubling: if `Z ≥ 1` and `Z^{1/(1+θ)}` is 1-Lipschitz, then
`Z(z′) ≤ (1 + √d)^{1+θ} Z(k)` for the nearest lattice point `k` of `z′`. -/
theorem le_latticeRound_of_lipschitz {Z : Vec d → ℝ} {θ : ℝ} (hθ : 0 < θ) (hZ1 : ∀ x, 1 ≤ Z x)
    (hZL : ∀ x x', |Z x ^ (1 / (1 + θ)) - Z x' ^ (1 / (1 + θ))| ≤ euclideanNorm (x - x'))
    (z : Vec d) :
    Z z ≤ (1 + Real.sqrt d) ^ (1 + θ) * Z (latticeShift (latticeRound z)) := by
  set k := latticeShift (latticeRound z)
  set q := 1 / (1 + θ) with hq
  have hθ1 : 0 < 1 + θ := by linarith
  have hk1 : 1 ≤ Z k ^ q := Real.one_le_rpow (hZ1 k) (by positivity)
  have h1 : Z z ^ q ≤ (1 + Real.sqrt d) * Z k ^ q := by
    have hL := (abs_le.1 (hZL z k)).2
    have hn := euclideanNorm_sub_latticeRound_le z
    have hs := Real.sqrt_nonneg (d : ℝ)
    nlinarith
  have hpow : ∀ w : ℝ, 0 ≤ w → (w ^ q) ^ (1 + θ) = w := fun w hw => by
    rw [← Real.rpow_mul hw, hq, one_div, inv_mul_cancel₀ hθ1.ne', Real.rpow_one]
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith [hZ1 z]) q) h1 hθ1.le
  rw [hpow _ (by linarith [hZ1 z]), Real.mul_rpow (by positivity)
    (Real.rpow_nonneg (by linarith [hZ1 k]) q), hpow _ (by linarith [hZ1 k])] at h2
  exact h2

/-- **The property of the reach envelope** used by Step 2 (fill (F2) of erratum L99-step2): if
`Z ≥ 1`, `Z^{1/(1+θ)}` is 1-Lipschitz and the reach envelope at `x` is finite, then for every `z′`,
`Z(z′) ≤ (1 + √d)^{1+θ} max(reachSup Z x, (|z′ − x| + √d)^{1/2})`. -/
theorem le_reachSup_of_lipschitz {Z : Vec d → ℝ} {θ : ℝ} (hθ : 0 < θ) (hZ1 : ∀ x, 1 ≤ Z x)
    (hZL : ∀ x x', |Z x ^ (1 / (1 + θ)) - Z x' ^ (1 / (1 + θ))| ≤ euclideanNorm (x - x'))
    {x : Vec d} (hb : BddAbove (Set.range fun k : LatticeIndex d =>
      if euclideanNorm (x - latticeShift k) ≤ Z (latticeShift k) ^ 2 then Z (latticeShift k)
        else 1))
    (z : Vec d) :
    Z z ≤ (1 + Real.sqrt d) ^ (1 + θ) *
      max (reachSup Z x) (Real.sqrt (euclideanNorm (z - x) + Real.sqrt d)) := by
  have hc : 0 ≤ (1 + Real.sqrt d) ^ (1 + θ) := by positivity
  refine (le_latticeRound_of_lipschitz hθ hZ1 hZL z).trans (mul_le_mul_of_nonneg_left ?_ hc)
  set k := latticeRound z
  by_cases hk : euclideanNorm (x - latticeShift k) ≤ Z (latticeShift k) ^ 2
  · refine le_max_of_le_left ?_
    have := le_ciSup hb k
    simp only [hk, ↓reduceIte] at this
    exact this
  · refine le_max_of_le_right ?_
    rw [not_le] at hk
    have hZ0 : 0 ≤ Z (latticeShift k) := by linarith [hZ1 (latticeShift k)]
    rw [show Z (latticeShift k) = Real.sqrt (Z (latticeShift k) ^ 2) from
      (Real.sqrt_sq hZ0).symm]
    refine Real.sqrt_le_sqrt ?_
    have h := euclideanNorm_add_le (x - z) (z - latticeShift k)
    rw [sub_add_sub_cancel] at h
    have hn := euclideanNorm_sub_latticeRound_le z
    have hsym : euclideanNorm (x - z) = euclideanNorm (z - x) := by
      unfold euclideanNorm euclideanSq dot
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply]
      ring
    linarith

end Lemma99Of

end QSH
