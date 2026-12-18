import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Ball
import QuantitativeStochasticHomogenization.Ch05.Sec04.NegativeSobolevCorrectorFrac
import QuantitativeStochasticHomogenization.AppB.DefinitionB4Agreement

/-!
# Fractional-order bounds on balls for the rescaled corrector

The fractional bound of Theorem 4.24 is already in the norm of Definition B.4.
Apply it at radius rR, then use the B.4 dilation law to obtain the estimate
on B_R. This is the same passage to bounded sets used at integer order.
-/

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- The (5.136) estimate at fractional order, on every ball of radius at least one. -/
theorem correctorFluctuation_negSobolevBall_frac (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {s α : ℝ} (hs : 0 < s) (hs2 : s < 2) (hα : (d : ℝ) / 2 < α)
    (hαnat : ∀ k : ℕ, α ≠ k) (hαhalf : α - ⌊α⌋ ≠ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (CoefficientField d Λ)), LawHypotheses P →
      ∀ (S : HomogenizationData P) (e : Vec d) (r R : ℝ), 2 < r → 1 ≤ R →
      ∀ u : CoefficientField d Λ → TestVecField d →ₗ[ℝ] ℝ,
        (∀ᵐ a ∂P, ∀ G : TestVecField d,
          u a G = correctorFluctuation S e r (G : Vec d → Vec d) a) →
        ∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧
          OsBound P Z s (C * (1 + euclideanNorm e) * R ^ α) ∧
          ∀ᵐ a ∂P, negSobolevBallNorm α R (u a) ≤ ENNReal.ofReal (Z a) := by
  obtain ⟨C, hC, hP⟩ := negativeSobolevCorrectorFracAbove_holds d hd Λ s hΛ hs hs2
    α hαnat hαhalf hα
  refine ⟨C, hC, fun P hPl S e r R hr hR u hu => ?_⟩
  obtain ⟨S', hS'⟩ := hP P hPl
  let t := 1 + euclideanNorm e
  have ht : 0 < t := by dsimp [t]; linarith [zero_le_euclideanNorm e]
  have he' : euclideanNorm (t⁻¹ • e) < 1 := by
    rw [euclideanNorm_smul_abs, abs_of_pos (inv_pos.2 ht), inv_mul_lt_iff₀ ht]
    simp [t]
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by linarith
  have hρ : 2 < r * R := by nlinarith
  have hρ0 : 0 < r * R := by linarith
  obtain ⟨Z, hZm, hZ, hZa⟩ := hS' (t⁻¹ • e) he' (r * R)⁻¹ (inv_pos.2 hρ0)
    (by rw [one_div]; exact inv_strictAnti₀ two_pos hρ)
  let A := R ^ (α + (d : ℝ) / 2)
  let B := r ^ ((d : ℝ) / 2) * t
  have hA : 0 < A := Real.rpow_pos_of_pos hR0 _
  have hB : 0 < B := mul_pos (Real.rpow_pos_of_pos hr0 _) ht
  refine ⟨fun a => A * B * Z a, hZm.const_mul _, ?_, ?_⟩
  · have hscale : A * B * (C * (r * R)⁻¹ ^ ((d : ℝ) / 2)) = C * t * R ^ α := by
      dsimp only [A, B]
      rw [Real.inv_rpow hρ0.le, Real.mul_rpow hr0.le hR0.le, Real.rpow_add hR0]
      have hra := Real.rpow_pos_of_pos hr0 ((d : ℝ) / 2)
      have hRa := Real.rpow_pos_of_pos hR0 ((d : ℝ) / 2)
      field_simp
    rw [← hscale]
    exact hZ.const_mul (mul_pos hA hB)
  have hq : Measure.QuasiMeasurePreserving (fun x : Vec d => r • x) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hr0.ne'
  filter_upwards [hu, hZa, ae_corrector_grad_eq_smul hd hΛ hPl S S' e ht] with a hua haa hga
  let g := (S'.corrector (t⁻¹ • e)).grad a
  have hF (G : TestVecField d) : u a G = ∫ x, dot (G x) (B • g (r • x)) := by
    rw [hua, correctorFluctuation, show B = r ^ ((d : ℝ) / 2) * t from rfl, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hq.ae hga] with x hx
    rw [hx, mul_smul]
    simp only [dot_smul_right_vec, g]
  rw [negSobolevBallNorm_eq_fun _ _ _ _ hF, ball_zero_eq_originBall]
  refine iSup_le fun j => ?_
  have hα0 : 0 < α := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hchange := (negativeSobolevNormOnFun_scaling (d := d) α hα0 2 one_le_two R hR
    (fun x => (B • g (r • x)) j)).2
  rw [ENNReal.toReal_ofNat] at hchange
  have hg : (fun x => (B • g (r • R • x)) j) = fun x => B * g ((r * R)⁻¹⁻¹ • x) j := by
    funext x
    rw [inv_inv, smul_smul, Pi.smul_apply, smul_eq_mul]
  refine hchange.trans ?_
  rw [hg, negativeSobolevNormOnFun_const_mul _ _ _ _ hB.le, ← mul_assoc,
    ← ENNReal.ofReal_mul hA.le, ENNReal.ofReal_mul (mul_pos hA hB).le]
  gcongr
  rw [← ENNReal.ofReal_ofNat, negativeSobolevNormOnFun_ball α 2 one_lt_two]
  exact (Finset.single_le_sum (f := fun i : Fin d =>
    negativeSobolevNormBall α 2 (fun x => g ((r * R)⁻¹⁻¹ • x) i))
    (fun _ _ => zero_le) (Finset.mem_univ j)).trans (le_self_add.trans haa)

end QSH
