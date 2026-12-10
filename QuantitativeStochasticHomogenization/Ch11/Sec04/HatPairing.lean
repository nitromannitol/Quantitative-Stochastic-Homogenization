import QuantitativeStochasticHomogenization.Ch01.Sec04.Lemma113
import QuantitativeStochasticHomogenization.Ch01.Sec04.Proposition110

/-!
# Pairing flux deviations with `H¹` test functions

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, proof of Theorem 11.10, Step 7.

For `v ∈ H¹(U)` the pairing `⨍_U f v` is bounded by `‖f‖_{Ĥ⁻¹(U)} ‖v‖_{H¹(U)}` for the normalized
norm `h1Norm`, with no positivity assumption on `‖v‖_{H¹(U)}`. Summing over components, the
pairing `⨍_U F · Φ` of a vector field with a field `Φ` whose components lie in `H¹(U)` is bounded
by `‖F‖_{Ĥ⁻¹(U)}` times a bound on the `H¹(U)` norms of the components of `Φ`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- A function of `H¹(U)` with vanishing normalized norm vanishes almost everywhere in `U`
when `0 < |U| < ∞`. -/
theorem H1.ae_eq_zero_of_h1Norm_eq_zero {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) {v : Vec d → ℝ} {g : Vec d → Vec d} (hv : H1 U v g)
    (h0 : h1Norm U v g = 0) : v =ᵐ[volume.restrict U] 0 := by
  have hpos : 0 < (volume U).toReal := ENNReal.toReal_pos hU0 hUt
  have hvec : 0 ≤ vectorRms volume U g := Real.sqrt_nonneg _
  have hsc : 0 ≤ scalarRms volume U v := scalarRms_nonneg U v
  have hfac : 0 < (volume U).toReal ^ ((-1 : ℝ) / d) := Real.rpow_pos_of_pos hpos _
  have hterm : 0 ≤ (volume U).toReal ^ ((-1 : ℝ) / d) * scalarRms volume U v :=
    mul_nonneg hfac.le hsc
  have h1 : (volume U).toReal ^ ((-1 : ℝ) / d) * scalarRms volume U v = 0 := by
    unfold h1Norm at h0
    linarith
  have h2 : scalarRms volume U v = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hfac.ne'
    · exact h
  have h3 : ⨍ x in U, (v x) ^ 2 ≤ 0 := Real.sqrt_eq_zero'.mp h2
  have hreal : 0 < volume.real U := ENNReal.toReal_pos hU0 hUt
  have hint : Integrable (fun x => (v x) ^ 2) (volume.restrict U) := hv.1.integrable_sq
  have h4 : ∫ x in U, (v x) ^ 2 = 0 := by
    rw [setAverage_eq, smul_eq_mul] at h3
    have h5 : ∫ x in U, (v x) ^ 2 ≤ 0 := by
      by_contra hne
      exact absurd h3 (not_le.mpr (mul_pos (inv_pos.mpr hreal) (not_le.mp hne)))
    exact le_antisymm h5 (integral_nonneg fun x => sq_nonneg _)
  have h6 : (fun x => (v x) ^ 2) =ᵐ[volume.restrict U] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hint).mp h4
  filter_upwards [h6] with x hx
  simpa using hx

/-- **Pairing with `Ĥ⁻¹(U)`**: `|⨍_U f v| ≤ ‖f‖_{Ĥ⁻¹(U)} ‖v‖_{H¹(U)}` for the normalized norm
`h1Norm`. -/
theorem ofReal_abs_setAverage_mul_le_h1Norm {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) {f v : Vec d → ℝ} {g : Vec d → Vec d} (hv : H1 U v g) :
    ENNReal.ofReal |⨍ x in U, f x * v x| ≤
      hatNegativeSobolevNorm U f * ENNReal.ofReal (h1Norm U v g) := by
  have hN : 0 ≤ h1Norm U v g := by
    have hpos : 0 < (volume U).toReal := ENNReal.toReal_pos hU0 hUt
    exact add_nonneg (mul_nonneg (Real.rpow_pos_of_pos hpos _).le (scalarRms_nonneg U v))
      (Real.sqrt_nonneg _)
  rcases hN.eq_or_lt with h0 | hpos
  · have hz := H1.ae_eq_zero_of_h1Norm_eq_zero hU0 hUt hv h0.symm
    have hfz : (fun x => f x * v x) =ᵐ[volume.restrict U] 0 := by
      filter_upwards [hz] with x hx
      simp [hx]
    have : ⨍ x in U, f x * v x = 0 := by
      rw [setAverage_eq, integral_congr_ae hfz]
      simp
    rw [this]
    simp
  · exact ofReal_abs_setAverage_mul_le hv hpos le_rfl

/-- **Pairing of a vector field with `Ĥ⁻¹(U)`**: `|⨍_U F · Φ| ≤ ‖F‖_{Ĥ⁻¹(U)} B` when every
component of `Φ` has `h1Norm` at most `B`. -/
theorem ofReal_abs_setAverage_dot_le {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) {F Φ : Vec d → Vec d} {DΦ : Fin d → Vec d → Vec d}
    (hΦ : ∀ i, H1 U (fun x => Φ x i) (DΦ i))
    (hint : ∀ i, IntegrableOn (fun x => F x i * Φ x i) U) {B : ℝ}
    (hB : ∀ i, h1Norm U (fun x => Φ x i) (DΦ i) ≤ B) :
    ENNReal.ofReal |⨍ x in U, dot (F x) (Φ x)| ≤
      vectorHatNegativeSobolevNorm U F * ENNReal.ofReal B := by
  have hsum : ⨍ x in U, dot (F x) (Φ x) = ∑ i, ⨍ x in U, F x i * Φ x i := by
    simp only [setAverage_eq, dot, smul_eq_mul]
    rw [integral_finsetSum _ fun i _ => hint i, Finset.mul_sum]
  have hab : |⨍ x in U, dot (F x) (Φ x)| ≤ ∑ i, |⨍ x in U, F x i * Φ x i| := by
    rw [hsum]
    exact Finset.abs_sum_le_sum_abs _ _
  calc ENNReal.ofReal |⨍ x in U, dot (F x) (Φ x)|
      ≤ ENNReal.ofReal (∑ i, |⨍ x in U, F x i * Φ x i|) := ENNReal.ofReal_le_ofReal hab
    _ = ∑ i, ENNReal.ofReal |⨍ x in U, F x i * Φ x i| :=
        ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _
    _ ≤ ∑ i, hatNegativeSobolevNorm U (fun x => F x i) * ENNReal.ofReal B := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (ofReal_abs_setAverage_mul_le_h1Norm hU0 hUt (hΦ i)).trans ?_
        exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hB i))
    _ = vectorHatNegativeSobolevNorm U F * ENNReal.ofReal B := by
        rw [vectorHatNegativeSobolevNorm, Finset.sum_mul]

end QSH
