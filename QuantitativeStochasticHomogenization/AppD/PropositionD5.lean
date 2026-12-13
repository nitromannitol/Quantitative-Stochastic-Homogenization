import QuantitativeStochasticHomogenization.AppD.LiftingObservationFractional
import QuantitativeStochasticHomogenization.AppD.PropositionD5Integer
import QuantitativeStochasticHomogenization.AppD.PropositionD5Fractional

/-!
# Appendix D, Proposition D.5

Proposition D.5 (AKM.txt 29997-30036) without hypothesis: `propositionD5_integer_of_lifting` and
`propositionD5_fractional_of_lifting` with the observation of the proof supplied by
`liftingObservation`.

Observation (AKM.txt 30018-30020): Filled gap, no printed proof (cited from Triebel [127]);
FILL ROUTE check lc-chk2 d5l: SOUND.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Proposition D.5 for `α ∈ ℕ`** (AKM.txt 29997-30036): for `q ∈ (1, ∞)` and `α, k ∈ ℕ` with
`α < k`, `‖u‖_{W^{α,q}(ℝ^d)} ⩽ C ‖u‖_{L^q(ℝ^d)}
  + C (∫_{ℝ^d} (∫_0^1 (t^{(k−α)/2} |∇^k Φ(t, ·) ∗ u|(x))² dt/t)^{q/2} dx)^{1/q}`
for every `u ∈ W^{α,q}(ℝ^d)` given with its weak derivatives. `propositionD5_integer_of_lifting`
with the observation from `liftingObservation` (first conjunct, `α ≥ 1`); for `α = 0` the
observation is `‖u‖_{L^q} ⩽ ‖u‖_{L^q}`. -/
theorem propositionD5_integer (α : ℕ) {k : ℕ} (hk : α < k) {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Vec d → ℝ) (G : List (Fin d) → Vec d → ℝ),
      IsSobolevFamilyLp q α u G →
      integerSobolevFamilyNorm α q G ≤ ENNReal.ofReal C * eLpNorm u (ENNReal.ofReal q) volume +
        ENNReal.ofReal C * (∫⁻ x, (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (k - α) / t) *
          ENNReal.ofReal (heatGradSq k t u x)) ^ (q / 2)) ^ (1 / q) := by
  refine propositionD5_integer_of_lifting α hk hq ?_
  rcases Nat.eq_zero_or_pos α with rfl | hα
  · refine ⟨1, zero_le_one, fun u G hS => ?_⟩
    simp only [integerSobolevFamilyNorm, zero_add, Finset.range_one, Finset.sum_singleton,
      Finset.univ_unique, List.ofFn_zero, hS.nil, ENNReal.ofReal_one, one_mul]
    exact le_self_add
  · exact (liftingObservation (d := d)).1 q hq k α hα hk

/-- **Proposition D.5 for `α = m + β ∉ ℕ`** (AKM.txt 29997-30036): for `q ∈ (1, ∞)`,
`β ∈ (0, 1)` and `k ∈ ℕ` with `α < k`, `‖u‖_{W^{α,q}(ℝ^d)} ≤ C ‖u‖_{L^q(ℝ^d)}
  + C (∫_0^1 (t^{(k-α)/2} ‖∇^k Φ(t, ·) ∗ u‖_{L^q(ℝ^d)})^q dt/t)^{1/q}` for every
`u ∈ W^{m,q}(ℝ^d)` given with its weak derivatives. `propositionD5_fractional_of_lifting` with
the observation from `liftingObservation` (second conjunct). -/
theorem propositionD5_fractional (m : ℕ) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {k : ℕ}
    (hk : m < k) {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Vec d → ℝ) (G : List (Fin d) → Vec d → ℝ),
      IsSobolevFamilyLp q m u G →
      fractionalSobolevFamilyNorm m β q G ≤
        ENNReal.ofReal C * eLpNorm u (ENNReal.ofReal q) volume + ENNReal.ofReal C *
          (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (q * (k - (m + β)) / 2) / t) *
            ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq k t u x)) ^ q) ^ (1 / q) :=
  propositionD5_fractional_of_lifting m hβ hβ1 hk hq
    ((liftingObservation (d := d)).2 q hq k m β hβ hβ1 hk)

end QSH
