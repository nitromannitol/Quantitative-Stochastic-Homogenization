import QuantitativeStochasticHomogenization.Ch01.Sec05.SmoothCutoff
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleDeviationBound

/-!
# Cutoffs on physical half balls

A convex-domain cutoff on the half unit ball scales to every positive radius, preserving
its relative exceptional-set volume and scaling its coordinate derivatives inversely with radius.
-/

open MeasureTheory Set
open scoped Pointwise

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Dilation sends a centered Euclidean ball to the ball with the dilated radius. -/
theorem smul_origin_ball_half {r : ℝ} (hr : 0 < r) :
    r • ball (0 : Vec d) (1 / 2) = ball 0 (r / 2) := by
  rw [← Set.preimage_smul_inv₀ hr.ne']
  ext x
  simp only [Set.mem_preimage, ball, Set.mem_ofPred_eq, sub_zero,
    euclideanNorm_smul_of_zero_le _ (inv_nonneg.mpr hr.le)]
  rw [inv_mul_lt_iff₀ hr]
  ring_nf

/-- Dilation transports the exceptional set of a function on the half unit ball exactly. -/
theorem smul_halfBall_exceptional {r : ℝ} (hr : 0 < r) (η : Vec d → ℝ) :
    r • {x ∈ ball (0 : Vec d) (1 / 2) | η x ≠ 1} =
      {x ∈ ball (0 : Vec d) (r / 2) | η (r⁻¹ • x) ≠ 1} := by
  rw [← Set.preimage_smul_inv₀ hr.ne']
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [← smul_origin_ball_half hr, ← Set.preimage_smul_inv₀ hr.ne']
  rfl

/-- A dimension-dependent cutoff on each physical half ball. -/
theorem exists_halfBall_shell_cutoff :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ t : ℝ, 0 < t → t < 1 →
      ∃ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
        tsupport χ ⊆ ball 0 (r / 2) ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
        (∀ i x, |coordinateDerivative i χ x| ≤ C / (r * t)) ∧
        volume.real {x ∈ ball 0 (r / 2) | χ x ≠ 1} ≤
          (d : ℝ) * t * volume.real (ball (0 : Vec d) (r / 2)) := by
  have hU := isOpenBoundedConvexDomain_ball_of_pos (0 : Vec d)
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨C, hC, hcut⟩ := TwoScale.exists_cutoff_of_convex
    hU.1
    (TwoScale.isBounded_of_subset_ball (Set.Subset.rfl :
      ball (0 : Vec d) (1 / 2) ⊆ ball 0 (1 / 2)))
    hU.2.2
    (x₀ := (0 : Vec d)) (ρ := (1 / 2 : ℝ)) (by norm_num) (by intro y hy; exact hy)
  refine ⟨C, hC, fun r hr t ht ht1 => ?_⟩
  obtain ⟨η, hη, hηc, hηs, hηb, hηd, _, hηv⟩ := hcut t ht ht1
  let S : Vec d ≃ₜ Vec d := Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero hr.ne'))
  refine ⟨fun x => η (r⁻¹ • x), hη.comp (contDiff_id.const_smul _),
    hηc.comp_homeomorph S, ?_, (fun x => hηb (r⁻¹ • x)), ?_, ?_⟩
  · intro x hx
    have hx' : r⁻¹ • x ∈ tsupport η := (Set.ext_iff.mp (tsupport_comp_eq_preimage η S) x).mp hx
    have hs : r⁻¹ • x ∈ ball (0 : Vec d) (1 / 2) :=
      hηs _ hx' _ (by
        simpa [euclideanNorm, euclideanSq, dot] using
          (show (0 : ℝ) < (1 / 2) * t / 4 by positivity))
    rw [← smul_origin_ball_half hr, ← Set.preimage_smul_inv₀ hr.ne']
    exact hs
  · intro i x
    have heq : coordinateDerivative i (fun z => η (r⁻¹ • z)) x =
        r⁻¹ * coordinateDerivative i η (r⁻¹ • x) := by
      simpa only [one_mul] using TwoScale.coordinateDerivative_const_mul_comp_smul
        (hη.differentiable (by simp)) 1 r⁻¹ i x
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hr)]
    calc r⁻¹ * |coordinateDerivative i η (r⁻¹ • x)| ≤ r⁻¹ * (C / t) :=
      mul_le_mul_of_nonneg_left (hηd i _) (inv_nonneg.mpr hr.le)
      _ = C / (r * t) := by field_simp
  · rw [← smul_halfBall_exceptional hr, ← smul_origin_ball_half hr,
      TwoScale.measureReal_smul_eq hr, TwoScale.measureReal_smul_eq hr]
    calc r ^ d * volume.real {x ∈ ball (0 : Vec d) (1 / 2) | η x ≠ 1} ≤
        r ^ d * ((d : ℝ) * t * volume.real (ball (0 : Vec d) (1 / 2))) :=
      mul_le_mul_of_nonneg_left hηv (pow_nonneg hr.le _)
      _ = (d : ℝ) * t * (r ^ d * volume.real (ball (0 : Vec d) (1 / 2))) := by ring

end QSH
