import QuantitativeStochasticHomogenization.AppB.DirichletComparison
import QuantitativeStochasticHomogenization.AppB.DirichletNormalize
import QuantitativeStochasticHomogenization.AppB.DirichletDecay
import QuantitativeStochasticHomogenization.AppC.GlobalReverseHolder
import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421PrintedFrameSteps

/-!
# Verification of the local approximation hypotheses (7.6) and (7.7)

The comparison is harmonic in the domain, including when a comparison ball
meets the exterior. Its error has an L² bound with no contribution from the
gradient of the original solution.
-/

open MeasureTheory Set
open scoped ENNReal

namespace QSH.Dirichlet

variable {d : ℕ} {U N : Set (Vec d)} {g E F : Vec d → Vec d} {z : Vec d} {r : ℝ}

private theorem difference_bound (x y : Vec d) :
    |euclideanNorm x - euclideanNorm (x-y)| ≤ euclideanNorm y := by
  have h := euclideanNorm_add_le_add (x-y) y
  rw [sub_add_cancel] at h
  have h' := euclideanNorm_sub_le_sub_add x y 0
  rw [sub_zero, euclideanNorm_sub_comm 0, sub_zero] at h'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem approximation_error (hr : 0 < r) (hg : MemLp g 2 volume)
    (hE : MemLp E 2 volume) (hF : MemLp F 2 volume)
    (hEF : vectorRms volume (ball z (2*r)) E ≤ vectorRms volume (ball z (2*r)) F) :
    PDE.eLpMeanNormOn (ball z r) 2
      ((fun x => euclideanNorm (g x)) - fun x => euclideanNorm (g x - E x)) ≤
    ENNReal.ofReal ((2 : ℝ)^d) *
      PDE.eLpMeanNormOn (ball z (2*r)) 2 (fun x => euclideanNorm (F x)) := by
  have hs : ball z r ⊆ ball z (2*r) := fun _ hx => lt_trans hx (show r < 2*r by linarith)
  have h0 := volume_ball_ne_zero' z (show 0 < 2*r by positivity)
  have h := eLpMeanNormOn_le_of_volume_le hs (volume_ball_ne_zero' _ hr)
    (volume_ball_ne_top' _ _) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    (volume_ball_mul z two_pos hr).le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (fun x => euclideanNorm (E x))
  refine le_trans ?_ (h.trans ?_)
  · have hm := ((memLp_two_euclideanNorm (hg.restrict (ball z r))).sub
      (memLp_two_euclideanNorm ((hg.sub hE).restrict _))).aestronglyMeasurable
    unfold PDE.eLpMeanNormOn PDE.normalizedVolumeOn PDE.volumeOn
    refine eLpNorm_mono_real (hm.smul_measure _) fun x => ?_
    rw [Real.norm_eq_abs]
    exact difference_bound _ _
  rw [eLpMeanNormOn_two_euclideanNorm_eq_vectorRms h0 (hE.restrict _),
    eLpMeanNormOn_two_euclideanNorm_eq_vectorRms h0 (hF.restrict _)]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hEF) _

private theorem approximation_size {q A C : ℝ} (hC : 0 < C) (hCA : C ≤ A)
    (hr : 0 < r) (hg : MemLp g 2 volume) (hE : MemLp E 2 volume) (hF : MemLp F 2 volume)
    (hEF : vectorRms volume (ball z (2*r)) E ≤ vectorRms volume (ball z (2*r)) F)
    (hm : PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal q) (fun x => euclideanNorm (g x - E x))
      ≤ ENNReal.ofReal (C * vectorRms volume (ball z (2*r)) (fun x => g x - E x))) :
    PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal q) (fun x => euclideanNorm (g x - E x)) ≤
      ENNReal.ofReal A * PDE.eLpMeanNormOn (ball z (2*r)) 2 (fun x => euclideanNorm (F x)) +
      ENNReal.ofReal A * PDE.eLpMeanNormOn (ball z (2*r)) 2 (fun x => euclideanNorm (g x)) := by
  have h0 := volume_ball_ne_zero' z (show 0 < 2*r by positivity)
  have h := (vectorRms_sub_le_421 h0 (volume_ball_ne_top' _ _) (hg.restrict _)
    (hE.restrict _)).trans (add_le_add_right hEF _)
  have hA := hC.le.trans hCA
  rw [eLpMeanNormOn_two_euclideanNorm_eq_vectorRms h0 (hg.restrict _),
    eLpMeanNormOn_two_euclideanNorm_eq_vectorRms h0 (hF.restrict _), add_comm, ← mul_add,
    ← ENNReal.ofReal_add (show 0 ≤ vectorRms volume (ball z (2*r)) g from Real.sqrt_nonneg _)
      (show 0 ≤ vectorRms volume (ball z (2*r)) F from Real.sqrt_nonneg _), ← ENNReal.ofReal_mul hA]
  exact hm.trans (ENNReal.ofReal_le_ofReal (mul_le_mul hCA h (Real.sqrt_nonneg _) hA))

theorem approximations (d : ℕ) [NeZero d] {L q : ℝ} (hL : 1 ≤ L) (hq : 2 < q) (hq3 : q < 3) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (U N : Set (Vec d)), IsLipschitzDomain U → Bornology.IsBounded U →
      ∀ e : Vec d, euclideanNorm e = 1 → Inward U N L e →
      ∀ (u : Vec d → ℝ) (g F : Vec d → Vec d), MemLp F 2 volume → H01 U u g →
      (∀ w G, H01 U w G → (∫ x in U, dot (g x) (G x)) = ∫ x in U, dot (F x) (G x)) →
      ∀ (z : Vec d) (r : ℝ), 0 < r → ball z (3*r) ⊆ N →
      ∃ f : Vec d → ℝ, MemLp f (ENNReal.ofReal q) (volume.restrict (ball z r)) ∧
        PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal q) f ≤
          ENNReal.ofReal A * PDE.eLpMeanNormOn (ball z (2*r)) 2 (fun x => euclideanNorm (F x)) +
          ENNReal.ofReal A * PDE.eLpMeanNormOn (ball z (2*r)) 2
            (fun x => euclideanNorm (U.indicator g x)) ∧
        PDE.eLpMeanNormOn (ball z r) 2 ((fun x => euclideanNorm (U.indicator g x)) - f) ≤
          ENNReal.ofReal A * PDE.eLpMeanNormOn (ball z (2*r)) 2 (fun x => euclideanNorm (F x)) := by
  obtain ⟨K,hK,h⟩ := energy_tail d hL
  let C := ((2 : ℝ)^d * stripSumConstant q * (K+1) ^ (q-2)) ^ (1/q)
  have hC : 0 < C := by
    have := stripSumConstant_pos hq3
    unfold C
    positivity
  refine ⟨max C (2^d), le_max_of_le_right (one_le_pow₀ (by norm_num)), ?_⟩
  intro U N hU hb e he hn u g F hF hu heq z r hr hN
  have hg : MemLp (U.indicator g) 2 volume := by
    simpa using (zero_extend_univ hU.1 hb hu).2.1
  obtain ⟨v,E,hE,hEF,hv,h0,harm⟩ :=
    comparison hU.1 hb (isOpen_ball z (2*r)) hF hu heq
  obtain ⟨hf,hm⟩ := normalized_layers hK hq hq3 hr (hg.sub hE)
    (h U N hU hb e he hn z r hr hN v _ hv h0 harm)
  refine ⟨fun x => euclideanNorm (U.indicator g x - E x), hf,
    approximation_size hC (le_max_left _ _) hr hg hE hF hEF hm, ?_⟩
  exact (approximation_error hr hg hE hF hEF).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)

end QSH.Dirichlet
