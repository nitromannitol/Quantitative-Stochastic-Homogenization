import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxHessianBound
import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxShortHeatHessian
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxHessianTailInterpolation

/-!
# A superquadratic tail for the corrector flux Hessian

The energy bound and the sharp averaged flux bound estimate the same random
variable. Their geometric mean gives the stronger stochastic exponent in (6.11).
-/

open MeasureTheory

noncomputable section

namespace QSH

/-- The actual centered flux Hessian has a tail exponent greater than two and
decays at least as the inverse five-fourths power of positive times above one. -/
theorem exists_corrector_flux_strong_heatHessian_bound (d : ℕ) (hd : 2 ≤ d)
    (K : ℝ) (hK : 1 < K) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
        ∀ (e : Vec d), euclideanNorm e = 1 → ∀ (φ : Corrector P e)
          (i j k : Fin d) (x : Vec d) (T : ℝ), 1 ≤ T →
            OsBound P (fun a => |heatHessianConv T i j (fun y => representativeFlux φ a y k) x|)
              (2 + δ) (C * T ^ (-(5 / 4) : ℝ)) := by
  obtain ⟨ε, A, hε, hA, henergy⟩ := exists_corrector_flux_heatHessian_energy_bound d hd K hK
  let p := 2 + ε
  have hp : 2 < p := by dsimp [p]; linarith
  obtain ⟨q, hq₁, hq₂, hpq⟩ := exists_subquadratic_exponent_for_interpolation hp
  obtain ⟨B, hB, hsharp⟩ := exists_corrector_flux_heatHessian_bound d hd K q hK
    (zero_lt_one.trans_le hq₁) hq₂
  let s := (q / (1 / 2)) * (p / (1 / 2)) / (q / (1 / 2) + p / (1 / 2))
  have hs : 2 < s := hpq
  have hs0 : 0 < s := by linarith
  have hqp : q ≤ p := by linarith
  have hsp : s ≤ p := by
    dsimp [s]
    apply (div_le_iff₀ (show 0 < q / (1 / 2) + p / (1 / 2) by positivity)).2
    norm_num [div_eq_mul_inv]
    nlinarith only [mul_le_mul_of_nonneg_left hqp (show 0 ≤ p by linarith)]
  let D := B ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ)
  let E := (2 * Real.exp 1 - 1) ^ s⁻¹ * A * (2 : ℝ) ^ (1 / 4 : ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  have hbase : 0 < 2 * Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hE : 0 < E := by
    dsimp [E]
    positivity
  refine ⟨s - 2, D + E, by linarith, add_pos hD hE, ?_⟩
  intro P hP e he φ i j k x T hT
  let : IsProbabilityMeasure P := hP.1
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have henergyT := henergy P hP e he φ i j k x T hT
  rw [show 2 + (s - 2) = s by ring]
  by_cases hlarge : 2 ≤ T
  · have hsharpT := hsharp P hP e he φ i j k x T hlarge
    have h := hsharpT.geometric_mean henergyT (fun _ => abs_nonneg _)
    apply h.mono_scale
    have hscale :
        (B * T ^ (-(1 + (d : ℝ) / 4))) ^ (1 / 2 : ℝ) *
          (A * T⁻¹) ^ (1 / 2 : ℝ) = D * T ^ (-(1 + (d : ℝ) / 8)) := by
      rw [← Real.rpow_neg_one T,
        Real.mul_rpow hB.le (Real.rpow_nonneg hT0.le _),
        Real.mul_rpow hA.le (Real.rpow_nonneg hT0.le _),
        ← Real.rpow_mul hT0.le, ← Real.rpow_mul hT0.le]
      calc
        _ = D * (T ^ (-(1 + (d : ℝ) / 4) * (1 / 2)) * T ^ ((-1 : ℝ) * (1 / 2))) := by
          dsimp [D]
          ring
        _ = _ := by
          have hrate : -(1 + (d : ℝ) / 4) * (1 / 2) + (-1) * (1 / 2) =
              -(1 + (d : ℝ) / 8) := by ring
          rw [← Real.rpow_add hT0, hrate]
    rw [hscale]
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    calc
      _ ≤ D * T ^ (-(5 / 4) : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT (by linarith)) hD.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hE.le)
        (Real.rpow_nonneg hT0.le _)
  · have h := henergyT.mono_exponent hs0 hsp
    apply h.mono_scale
    rw [show T⁻¹ = T ^ (-(5 / 4) : ℝ) * T ^ (1 / 4 : ℝ) by
      rw [← Real.rpow_add hT0, show -(5 / 4 : ℝ) + 1 / 4 = -1 by norm_num,
        Real.rpow_neg_one]]
    have hpow : T ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hT0.le (le_of_not_ge hlarge) (by norm_num)
    calc
      _ ≤ (2 * Real.exp 1 - 1) ^ s⁻¹ * (A * (T ^ (-(5 / 4) : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hT0.le _)) hA.le)
          (Real.rpow_nonneg hbase.le _)
      _ = E * T ^ (-(5 / 4) : ℝ) := by dsimp [E]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD.le)
        (Real.rpow_nonneg hT0.le _)

end QSH
