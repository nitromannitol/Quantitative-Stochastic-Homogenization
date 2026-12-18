import QuantitativeStochasticHomogenization.Ch05.Sec05.Lemma536Endpoint

/-!
# The rescaled 5.36 estimate, including unit ellipticity
The dilation argument of Lemma 5.36 applies with the weak ellipticity
bound at the same exponent and keeps its exact corrected scaling.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace QSH
variable {d : ℕ} {Λ : ℝ}
open BaseExponent

theorem lemma_5_36_rescaled_of_one_le (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ η : ℝ, 0 < η → ∀ r : ℝ, 1 ≤ r →
      ∀ h : Vec d → ℝ, ContDiff ℝ 1 h → (∃ K : ℝ, DecaysAtInfinity h K) →
        0 < ∫ x, euclideanNorm (gradient h x) →
        AEOsBound P (fun a => r ^ (1 - (d : ℝ) / 2) *
            |lemma536Pairing S e (r ^ η) (fun y => h (r⁻¹ • y)) a|) s
          (C * (∫ x, euclideanNorm (gradient h x)) *
            r ^ ((d : ℝ) / 2 - η * ((d : ℝ) / 2 + lemma536Kappa d s))) :=
  lemma_5_36_rescaled_of_bound (lemma_5_36_of_one_le hd hΛ hs0 hs2)

end QSH
