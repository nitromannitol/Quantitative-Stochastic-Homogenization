import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532FractionalBall
import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Tight

/-!
# Uniform tails of fractional-order compactness sets

Apply the all-ball estimates at a real fractional order above d/2 and sum the
geometric tail bound. The allowed intermediate orders exclude integers and
half-integers, as in the corrected fractional estimate of Theorem 4.24.
-/

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace QSH
variable {d : ℕ} {Λ : ℝ}

/-- Tail estimate with a fractional intermediate order `α`. -/
theorem rescaledCorrector_outside_fractional (hd : 2 ≤ d) (hΛ : 1 < Λ) {α : ℝ}
    (hα : (d : ℝ) / 2 < α) (hαnat : ∀ k : ℕ, α ≠ k) (hαhalf : α - ⌊α⌋ ≠ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (P : Measure (CoefficientField d Λ)), LawHypotheses P → ∀ (S : HomogenizationData P)
      (e : Vec d) (r M : ℝ), 2 < r → 0 < M →
      ∀ u : CoefficientField d Λ → TestVecField d →ₗ[ℝ] ℝ,
        (∀ᵐ a ∂P, ∀ G : TestVecField d,
          u a G = correctorFluctuation S e r (G : Vec d → Vec d) a) →
        P {a | ¬ ∀ n : ℕ, negSobolevBallNorm α ((n : ℝ) + 1) (u a) ≤
            ENNReal.ofReal (M * 2 ^ n * ((n : ℝ) + 1) ^ α)} ≤
          ENNReal.ofReal (C * (1 + euclideanNorm e) / M) := by
  obtain ⟨C0, hC0, hB⟩ :=
    correctorFluctuation_negSobolevBall_frac (d := d) hd hΛ one_pos one_lt_two hα hαnat hαhalf
  obtain ⟨C1, hC1, hch⟩ := osBound_chebyshev.{0} 1 one_pos
  refine ⟨2 * C1 * C0, by positivity, fun P hP S e r M hr hM u hu => ?_⟩
  have := hP.1
  have hR : ∀ n : ℕ, (1 : ℝ) ≤ (n : ℝ) + 1 := fun n => by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  choose Z _ hZ hZa using fun n : ℕ => hB P hP S e r ((n : ℝ) + 1) hr (hR n) u hu
  have hen : 0 ≤ euclideanNorm e := Real.sqrt_nonneg _
  set t := 1 + euclideanNorm e with ht_def
  have ht : 0 < t := by linarith
  set c : ℕ → ℝ := fun n => M * 2 ^ n * ((n : ℝ) + 1) ^ α with hc_def
  have hc : ∀ n, 0 < c n := fun n => by positivity
  have hsub : {a | ¬ ∀ n : ℕ, negSobolevBallNorm α ((n : ℝ) + 1) (u a) ≤ ENNReal.ofReal (c n)}
      ≤ᵐ[P] ⋃ n, {a | c n ≤ Z n a} := by
    filter_upwards [ae_all_iff.2 hZa] with a ha
    change a ∈ {a | _} → a ∈ ⋃ n, {a | c n ≤ Z n a}
    intro hbad
    obtain ⟨n, hn⟩ := not_forall.1 hbad
    refine Set.mem_iUnion.2 ⟨n, ?_⟩
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hc n).le).1
      ((not_le.1 hn).trans_le (ha n))).le
  have hK : 0 ≤ C1 * C0 * t / M := by positivity
  have hn : ∀ n, P {a | c n ≤ Z n a} ≤ ENNReal.ofReal (C1 * C0 * t / M) * 2⁻¹ ^ n := by
    intro n
    refine (hch P (Z n) _ (hZ n) (c n) (hc n)).trans (le_of_eq ?_)
    have hn1 : (0 : ℝ) < ((n : ℝ) + 1) ^ α := by positivity
    have hreal : C1 * (C0 * t * ((n : ℝ) + 1) ^ α) / c n = C1 * C0 * t / M * (2⁻¹) ^ n := by
      rw [hc_def, inv_pow]
      field_simp
    rw [hreal, ENNReal.ofReal_mul hK, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  calc P {a | ¬ ∀ n : ℕ, negSobolevBallNorm α ((n : ℝ) + 1) (u a) ≤ ENNReal.ofReal (c n)}
      ≤ P (⋃ n, {a | c n ≤ Z n a}) := measure_mono_ae hsub
    _ ≤ ∑' n, P {a | c n ≤ Z n a} := measure_iUnion_le _
    _ ≤ ∑' n, ENNReal.ofReal (C1 * C0 * t / M) * 2⁻¹ ^ n := ENNReal.tsum_le_tsum hn
    _ = ENNReal.ofReal (C1 * C0 * t / M) * 2 := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    _ = ENNReal.ofReal (2 * C1 * C0 * t / M) := by
        rw [mul_comm, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring

end QSH
