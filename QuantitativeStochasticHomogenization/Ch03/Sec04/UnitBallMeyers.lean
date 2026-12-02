import QuantitativeStochasticHomogenization.Ch03.Sec04.BallMeanSquareScaling
import QuantitativeStochasticHomogenization.Ch04.Sec04.HarmonicPairSpace
import PDEFoundation.Measure.NormalizedLp
import QuantitativeStochasticHomogenization.AppC.InteriorMeyers

/-!
# Restricting normalized norms to the unit ball

The volume factor in the unit-ball estimate retains the exponent `d / p` when the
larger ball is measured in normalized `L^p`.
-/

open MeasureTheory Set
open scoped ENNReal Pointwise

noncomputable section

namespace QSH

/-- Restriction from `B_r` to `B_1` followed by the probability-space comparison
of `L²` and `L^p`. -/
theorem eLpMeanNormOn_unit_ball_two_le {d : ℕ} {r p : ℝ} (hr : 1 ≤ r) (hp : 2 ≤ p)
    (f : Vec d → ℝ) :
    PDE.eLpMeanNormOn (ball 0 1) 2 f ≤
      ENNReal.ofReal (r ^ ((d : ℝ) / p)) *
        PDE.eLpMeanNormOn (ball 0 r) (ENNReal.ofReal p) f := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hp0 : 0 < p := by linarith
  have h10 : volume (ball (0 : Vec d) 1) ≠ 0 :=
    (volume_ball_pos 0 zero_lt_one).ne'
  have h1t : volume (ball (0 : Vec d) 1) ≠ ⊤ := (volume_ball_lt_top 0 1).ne
  have hrt : volume (ball (0 : Vec d) r) ≠ ⊤ := (volume_ball_lt_top 0 r).ne
  have hsub : ball (0 : Vec d) 1 ⊆ ball 0 r := fun _ hx => lt_of_lt_of_le hx hr
  have hvol : volume (ball (0 : Vec d) r) =
      ENNReal.ofReal (r ^ d) * volume (ball (0 : Vec d) 1) := by
    have hs : r • ball (0 : Vec d) 1 = ball (0 : Vec d) r := by
      rw [← Set.preimage_smul_inv₀ hr0.ne']
      ext x
      simp only [Set.mem_preimage, ball, Set.mem_ofPred_eq, sub_zero,
        euclideanNorm_smul_of_zero_le _ (inv_nonneg.mpr hr0.le)]
      rw [inv_mul_lt_iff₀ hr0, mul_one]
    rw [← hs, Measure.addHaar_smul_of_nonneg volume hr0.le, Module.finrank_fin_fun]
  have hratio : volume (ball (0 : Vec d) r) / volume (ball (0 : Vec d) 1) = ENNReal.ofReal (r ^ d) := by
    rw [hvol, div_eq_mul_inv, mul_assoc, ENNReal.mul_inv_cancel h10 h1t, mul_one]
  have hrestrict : PDE.eLpMeanNormOn (ball (0 : Vec d) 1) (ENNReal.ofReal p) f ≤
      (volume (ball (0 : Vec d) r) / volume (ball (0 : Vec d) 1)) ^
        (1 / ENNReal.ofReal p).toReal *
          PDE.eLpMeanNormOn (ball 0 r) (ENNReal.ofReal p) f := by
    rw [PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn h1t.lt_top,
      PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn hrt.lt_top, ← mul_assoc,
      ← ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg]
    have hrvol : volume (ball (0 : Vec d) r) ≠ 0 :=
      fun h => h10 (measure_mono_null hsub h)
    have e : volume (ball (0 : Vec d) r) / volume (ball (0 : Vec d) 1) *
        (volume (ball (0 : Vec d) r))⁻¹ = (volume (ball (0 : Vec d) 1))⁻¹ := by
      rw [div_eq_mul_inv, mul_comm (volume (ball (0 : Vec d) r)), mul_assoc,
        ENNReal.mul_inv_cancel hrvol hrt, mul_one]
    rw [e]
    exact mul_le_mul_right (eLpNorm_mono_measure f (Measure.restrict_mono hsub le_rfl)) _
  have hfactor : (volume (ball (0 : Vec d) r) / volume (ball (0 : Vec d) 1)) ^
      (1 / ENNReal.ofReal p).toReal = ENNReal.ofReal (r ^ ((d : ℝ) / p)) := by
    rw [hratio, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofReal hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hr0.le _) (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    congr 1
    ring_nf
  have : IsProbabilityMeasure (PDE.normalizedVolumeOn (ball (0 : Vec d) 1)) :=
    PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top (pos_iff_ne_zero.mpr h10)
      h1t.lt_top
  have hmono : PDE.eLpMeanNormOn (ball (0 : Vec d) 1) 2 f ≤
      PDE.eLpMeanNormOn (ball 0 1) (ENNReal.ofReal p) f := by
    apply eLpNorm_le_eLpNorm_of_exponent_le
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp
  exact hmono.trans (by simpa only [hfactor] using hrestrict)

/-- The interior Meyers estimate improves the unit-ball volume exponent for an
`a`-harmonic Sobolev function. -/
theorem unit_ball_gradient_meyers {d : ℕ} (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (r : ℝ), 1 ≤ r →
      ∀ (a : CoefficientField d Λ) (u : Vec d → ℝ) (g : Vec d → Vec d),
      MemLp u 2 (volume.restrict (ball 0 (2 * r))) →
      (∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball 0 (2 * r)))) →
      HasWeakGradient (ball 0 (2 * r)) u g →
      HasWeakDivergence (ball 0 (2 * r)) (fun x => (a x).mulVec (g x)) (fun _ => 0) →
      vectorRms volume (ball 0 1) g ≤
        C * r ^ ((d : ℝ) / (2 + δ)) * vectorRms volume (ball 0 (2 * r)) g := by
  obtain ⟨δ, C, hδ, _, hC, hM⟩ := theorem_C_1_divergence hd hΛ
  refine ⟨δ, C + 1, hδ, by linarith, ?_⟩
  intro r hr a u g hu hg hw hdiv
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hsub : ball (0 : Vec d) 1 ⊆ ball 0 (2 * r) := fun x hx => by
    have hx' : euclideanNorm (x - (0 : Vec d)) < 1 := hx
    change euclideanNorm (x - (0 : Vec d)) < 2 * r
    linarith
  have hg1 : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball 0 1)) := fun i =>
    (hg i).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hzero : PDE.eLpMeanNormOn (ball (0 : Vec d) (2 * r))
      (ENNReal.ofReal (2 + δ)) (fun _ => euclideanNorm (0 : Vec d)) = 0 := by
    simp [PDE.eLpMeanNormOn, euclideanNorm, euclideanSq, dot]
  have hdiv' : HasWeakDivergence (ball 0 (2 * r))
      (fun x => (a x).mulVec (g x) + (0 : Vec d)) (fun _ => 0) := by
    simpa only [add_zero] using hdiv
  have hm := hM (3 + δ) (2 * r) (by linarith) (by positivity) a u g
    (fun _ => 0) hu hg hw (fun _ => MemLp.zero) hdiv'
  have hm' : PDE.eLpMeanNormOn (ball (0 : Vec d) r) (ENNReal.ofReal (2 + δ))
      (fun x => euclideanNorm (g x)) ≤
      ENNReal.ofReal C * PDE.eLpMeanNormOn (ball 0 (2 * r)) 2
        (fun x => euclideanNorm (g x)) := by
    simpa only [show (2 * r) / 2 = r by ring,
      min_eq_left (show 2 + δ ≤ 3 + δ by linarith), hzero, add_zero] using hm
  have hrestrict := eLpMeanNormOn_unit_ball_two_le hr (show 2 ≤ 2 + δ by linarith)
    (fun x => euclideanNorm (g x))
  have hmain := hrestrict.trans (mul_le_mul_right hm' _)
  rw [eLpMeanNormOn_two_euclideanNorm_eq (volume_ball_ne_zero' 0 one_pos) hg1,
    eLpMeanNormOn_two_euclideanNorm_eq (volume_ball_ne_zero' 0 (by positivity)) hg] at hmain
  have hC' : ENNReal.ofReal C ≤ ENNReal.ofReal (C + 1) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hmain' : ENNReal.ofReal (vectorRms volume (ball (0 : Vec d) 1) g) ≤
      ENNReal.ofReal (r ^ ((d : ℝ) / (2 + δ))) *
        (ENNReal.ofReal (C + 1) * ENNReal.ofReal (vectorRms volume (ball 0 (2 * r)) g)) :=
    hmain.trans (mul_le_mul_right (mul_le_mul_left hC' _) _)
  have hRg : 0 ≤ vectorRms volume (ball (0 : Vec d) (2 * r)) g := Real.sqrt_nonneg _
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ C + 1),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmain'
  nlinarith

end QSH
