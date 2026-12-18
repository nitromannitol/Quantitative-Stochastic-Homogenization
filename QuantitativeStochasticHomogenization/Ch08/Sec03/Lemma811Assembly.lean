import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricTaylorBridge
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricPolynomialInputs
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricPolynomialWeak
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitWeakAffineEstimate
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitPointwise

/-!
# Lemma 8.11 for every `k`

Armstrong–Kuusi–Mourrat, Section 8.3, Exercise 8.10 and Lemma 8.11 (pp. 318–319).

* `caloricPolyUnitEstimate`: the unit-cylinder estimate `caloricPolyUnitEstimate_statement d k`
  (the hint of Exercise 8.10, p. 318: "Take p to be the kth (parabolic) order Taylor
  polynomial to w at (0, 0) and use a blow-up argument to show that p is a-caloric. Apply (8.30)
  and Taylor's remainder theorem"). The representative of `w` is the commutator integral
  `v = caloricUnitCommutatorIntegral w`, equal to `w` almost everywhere on `Q_{1/2}`
  (`ae_eq_caloricUnitCommutatorIntegral_cylinder`). It is smooth on the cutoff neighborhood with
  the bounds (8.30) (`exists_norm_iteratedFDeriv_caloricUnitCommutatorIntegral_le` and the bridge,
  `CaloricTaylor.exists_timeDerivIter_slice_bound_caloricUnitCommutatorIntegral`), and it solves
  the heat equation there (`caloricUnitCommutatorIntegral_caloric`). Its parabolic Taylor
  polynomial (`CaloricTaylor.exists_caloricTaylorPolynomial`) is the polynomial `p`.
* `caloricPolyApproximation_unconditional`: (8.33) for every `k`, as printed, by
  `caloricPolyApproximation_of_unit`.
* `lemma_8_11_unconditional` and `lemma_8_11_zero_unconditional`: Lemma 8.11 for every `k`, by
  `lemma_8_11_of_833` and `lemma_8_11_zero'` (the latter a departure from the printed proof, erratum 8.11-α0).

Filled gap (p. 318): the hint applies the Taylor polynomial to `w` itself and uses
that `w` is caloric. For a weak solution the heat equation holds pointwise on the whole
cutoff neighborhood for the smooth representative `v`, by
`caloricUnitCommutatorIntegral_caloric` in `Ch08/Sec03/CaloricUnitPointwise.lean`.
-/

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The unit-cylinder estimate and Lemma 8.11 -/

section Assembly

/-- **(8.33) on the unit cylinder for the heat equation, every `k`**
(`caloricPolyUnitEstimate_statement`; Exercise 8.10, p. 318). The commutator integral
`v` of `w` equals `w` almost everywhere on `Q_{1/2}`, is smooth on the cutoff neighborhood with
the bounds (8.30) (`exists_norm_iteratedFDeriv_caloricUnitCommutatorIntegral_le` and the
bridge), and solves the heat equation there
(`caloricUnitCommutatorIntegral_caloric`). Its parabolic Taylor polynomial of order `k`
(`CaloricTaylor.exists_caloricTaylorPolynomial`) is
a caloric polynomial of parabolic degree at most `k` with remainder `(k + 2) M s^{k+1}`,
`M = C ∫_{Q_1} |w|`. -/
theorem caloricPolyUnitEstimate (d k : ℕ) : caloricPolyUnitEstimate_statement d k := by
  obtain ⟨C, hC, hT⟩ :=
    CaloricTaylor.exists_timeDerivIter_slice_bound_caloricUnitCommutatorIntegral d k
  refine ⟨((k : ℝ) + 2) * C, by positivity, fun w hw => ?_⟩
  have hi : IntegrableOn w.toFun (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) := by
    have h := integrableOn_parH1_ball_time_slab (a := (-1 : ℝ)) (b := 0) w
    have hsubI : Ioc (-1 : ℝ) 0 ⊆ Icc (-1 : ℝ) 0 := fun _ hs => ⟨hs.1.le, hs.2⟩
    rwa [inter_eq_left.mpr hsubI] at h
  obtain ⟨hv, hM⟩ := hT w.toFun hi
  obtain ⟨P, hdeg, hPcal, hrem⟩ := CaloricTaylor.exists_caloricTaylorPolynomial hv
    (fun z hz => caloricUnitCommutatorIntegral_caloric hi hz) hM
  refine ⟨evalSpaceTime P, ⟨⟨P, ?_, fun z => rfl⟩, fun z => ?_⟩, ?_⟩
  · have hf : (fun i : Option (Fin d) => i.elim
        (MvPolynomial.X none ^ 2 : MvPolynomial (Option (Fin d)) ℝ)
        fun j => MvPolynomial.X (some j)) = parabolicSubstitution d := by
      funext i
      cases i <;> rfl
    unfold parabolicDegree
    rw [← hf]
    exact hdeg
  · unfold caloricResidual
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    exact sub_eq_zero.mpr (hPcal z)
  · intro s hs hs₁
    have hsq : s ^ 2 ≤ (1 / 4 : ℝ) := by nlinarith
    have hsub : ball (0 : Vec d) s ×ˢ Ioc (-(s ^ 2)) 0 ⊆
        ball (0 : Vec d) (1 / 2) ×ˢ Ioc (-(1 / 4 : ℝ)) 0 := fun z hz =>
      ⟨ball_subset_ball_of_le hs₁ hz.1, ⟨by linarith [hz.2.1], hz.2.2⟩⟩
    have heq := (ae_eq_caloricUnitCommutatorIntegral_cylinder w hw).filter_mono
      (MeasureTheory.ae_mono (Measure.restrict_mono hsub le_rfl))
    filter_upwards [heq, ae_restrict_mem ((measurableSet_ball_zero (d := d) s).prod
      measurableSet_Ioc)] with z hz hzs
    rw [hz]
    calc _ ≤ ((k : ℝ) + 2) * (C * ∫ x in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, |w.toFun x|) *
          s ^ (k + 1) := hrem s hs hs₁ z hzs
      _ = _ := by ring

/-- **(8.33) for every `k`, as printed** (`caloricPolyApproximation_statement`, p. 318),
for a constant symmetric matrix with `1 ≤ A ≤ Λ`. -/
theorem caloricPolyApproximation_unconditional {Λ : ℝ} (hΛ : 1 ≤ Λ) (k : ℕ) :
    caloricPolyApproximation_statement d Λ k :=
  caloricPolyApproximation_of_unit hΛ (caloricPolyUnitEstimate d k)

/-- **Lemma 8.11 for every `k` and every `α > 0`** (p. 319), without hypotheses:
`lemma_8_11_of_833` with (8.33) from `caloricPolyApproximation_unconditional`. -/
theorem lemma_8_11_unconditional {Λ : ℝ} (hΛ : 1 ≤ Λ) (α : ℝ) (k : ℕ) :
    lemma_8_11_statement d Λ α k :=
  lemma_8_11_of_833 (caloricPolyApproximation_unconditional hΛ k) α

/-- **Lemma 8.11 for every `k` with `α = 0`** (`K ≥ 1`), without hypotheses.
Departure from the printed proof (erratum 8.11-α0): by `lemma_8_11_zero'`, the improvement step at the fixed
`θ = ¼` (DEVIATIONS row "Lemma 8.11 at `α = 0`"); the statement is the printed one. -/
theorem lemma_8_11_zero_unconditional {Λ : ℝ} (hΛ : 1 ≤ Λ) (k : ℕ) :
    lemma_8_11_zero_statement d Λ k :=
  lemma_8_11_zero' (caloricPolyApproximation_unconditional hΛ k)

end Assembly

end QSH
