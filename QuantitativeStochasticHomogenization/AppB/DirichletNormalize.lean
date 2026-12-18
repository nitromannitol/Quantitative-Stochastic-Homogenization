import QuantitativeStochasticHomogenization.AppB.DirichletStripSum
import QuantitativeStochasticHomogenization.AppC.GehringBallEstimates
import QuantitativeStochasticHomogenization.Ch01.Sec04.Lemma116
import QuantitativeStochasticHomogenization.Ch07.Sec01.Lemma76Setup

/-!
# Normalizing the boundary strip sum

Convert the energy bound into an estimate for the normalized Lq norm.
Choose a positive threshold also when the comparison has zero energy.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace QSH.Dirichlet

variable {d : ℕ} {g : Vec d → Vec d} {z : Vec d} {r q : ℝ}

theorem squared_mass {E : Set (Vec d)} (hg : MemLp g 2 (volume.restrict E)) :
    (∫⁻ x in E, ENNReal.ofReal (euclideanNorm (g x) ^ 2)) =
    ENNReal.ofReal (∫ x in E, euclideanSq (g x)) := by
  simp only [sq_euclideanNorm]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_euclideanSq_of_memLp hg)
    (Eventually.of_forall fun _ => euclideanSq_nonneg _)).symm

theorem mass_eq (hr : 0 < r) :
    ENNReal.ofReal (∫ x in ball z r, euclideanSq (g x)) =
      volume (ball z r) * ENNReal.ofReal ((vectorRms volume (ball z r) g)^2) := by
  have hp := volume_real_ball_pos z hr
  have hi : 0 ≤ ∫ x in ball z r, euclideanSq (g x) :=
    integral_nonneg fun _ => euclideanSq_nonneg _
  have he : (∫ x in ball z r, euclideanSq (g x)) =
      volume.real (ball z r) * (vectorRms volume (ball z r) g)^2 := by
    unfold vectorRms
    rw [setAverage_eq, smul_eq_mul, Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hp.le) hi),
      ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
  rw [he, ENNReal.ofReal_mul hp.le, measureReal_def,
    ENNReal.ofReal_toReal (volume_ball_ne_top' _ _)]

/-- The threshold selected when the energy vanishes has no effect on
the final expression because its coefficient is the total energy. -/
private theorem threshold {M K : ℝ} (hM : 0 ≤ M) (hK : 0 < K) (hq : 2 < q) :
    ∃ H : ℝ, 0 < H ∧ K*M < H ∧
      H ^ (q-2) * M^2 = (K+1) ^ (q-2) * M ^ q := by
  rcases hM.eq_or_lt with h|h
  · subst M
    exact ⟨1, one_pos, by simp, by simp [Real.zero_rpow (show q ≠ 0 by linarith)]⟩
  refine ⟨(K+1)*M, by positivity, by linarith, ?_⟩
  rw [Real.mul_rpow (by positivity) h.le, mul_assoc, ← Real.rpow_two,
    ← Real.rpow_add h, sub_add_cancel]

private theorem normalized_mass {A M : ℝ} (hA : 0 ≤ A)
    (hr : 0 < r) :
    (volume (ball z r))⁻¹ * (ENNReal.ofReal A *
      (volume (ball z (2*r)) * ENNReal.ofReal (M^2))) =
      ENNReal.ofReal ((2 : ℝ)^d * A * M^2) := by
  rw [volume_ball_mul z two_pos hr, ENNReal.ofReal_mul (mul_nonneg (by positivity) hA),
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2^d)]
  have hv := ENNReal.inv_mul_cancel (volume_ball_ne_zero' z hr) (volume_ball_ne_top' z r)
  calc
    _ = (volume (ball z r))⁻¹ * volume (ball z r) *
        (ENNReal.ofReal ((2 : ℝ)^d) * ENNReal.ofReal A * ENNReal.ofReal (M^2)) := by ac_rfl
    _ = _ := by rw [hv, one_mul]

private theorem mean_of_integral_bound {C M : ℝ} (hC : 0 < C) (hM : 0 ≤ M)
    (hq : 0 < q) (hr : 0 < r) (hg : MemLp g 2 (volume.restrict (ball z r)))
    (hb : (volume (ball z r))⁻¹ * (∫⁻ x in ball z r,
      ENNReal.ofReal (euclideanNorm (g x) ^ q)) ≤ ENNReal.ofReal (C * M ^ q)) :
    MemLp (fun x => euclideanNorm (g x)) (ENNReal.ofReal q) (volume.restrict (ball z r)) ∧
    PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal q) (fun x => euclideanNorm (g x)) ≤
      ENNReal.ofReal (C ^ (1/q) * M) := by
  suffices h : PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal q)
      (fun x => euclideanNorm (g x)) ≤ ENNReal.ofReal (C ^ (1/q) * M) from
    ⟨memLp_of_eLpMeanNormOn_ne_top (volume_ball_ne_zero' z hr) (volume_ball_ne_top' _ _)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h), h⟩
  rw [← ENNReal.rpow_le_rpow_iff hq, eLpMeanNormOn_rpow_eq hq
    (memLp_two_euclideanNorm hg).aestronglyMeasurable]
  have e (x : Vec d) : ‖euclideanNorm (g x)‖ₑ ^ q =
      ENNReal.ofReal (euclideanNorm (g x) ^ q) := by
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (zero_le_euclideanNorm _),
      ENNReal.ofReal_rpow_of_nonneg (zero_le_euclideanNorm _) hq.le]
  simp_rw [e]
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le,
    Real.mul_rpow (by positivity) hM, ← Real.rpow_mul hC.le, one_div,
    inv_mul_cancel₀ hq.ne', Real.rpow_one]
  exact hb

theorem normalized_layers {K : ℝ} (hK : 0 < K) (hq : 2 < q) (hq3 : q < 3)
    (hr : 0 < r) (hg : MemLp g 2 volume)
    (htail : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∃ E : Set (Vec d), MeasurableSet E ∧
      (∫ x in E, euclideanSq (g x)) ≤ θ * ∫ x in ball z (2*r), euclideanSq (g x) ∧
      ∀ᵐ x ∂volume.restrict (ball z r), x ∉ E →
        euclideanNorm (g x) ≤ K * θ⁻¹ * vectorRms volume (ball z (2*r)) g) :
    MemLp (fun x => euclideanNorm (g x)) (ENNReal.ofReal q) (volume.restrict (ball z r)) ∧
    PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal q) (fun x => euclideanNorm (g x)) ≤
      ENNReal.ofReal (((2 : ℝ)^d * stripSumConstant q * (K+1) ^ (q-2)) ^ (1/q) *
        vectorRms volume (ball z (2*r)) g) := by
  let M := vectorRms volume (ball z (2*r)) g
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hs := stripSumConstant_pos hq3
  have hq0 : 0 < q := by linarith
  obtain ⟨H,hH,hHM,hpow⟩ := threshold hM hK hq
  let θ := fun n : ℕ => ((2 : ℝ)⁻¹)^n
  have hθ (n : ℕ) : 0 < θ n := by unfold θ; positivity
  choose E hE hEn hG using fun n => htail (θ n) (hθ n)
    (pow_le_one₀ (by norm_num) (by norm_num) : ((2 : ℝ)⁻¹)^n ≤ 1)
  have hsub : ball z r ⊆ ball z (2*r) := fun _ hx => lt_trans hx (show r < 2*r by linarith)
  have hnonneg : ∀ᵐ x ∂volume, 0 ≤ euclideanSq (g x) :=
    Eventually.of_forall fun _ => euclideanSq_nonneg _
  have hB : (∫⁻ x in ball z r, ENNReal.ofReal (euclideanNorm (g x) ^ 2)) ≤
      ENNReal.ofReal (∫ x in ball z (2*r), euclideanSq (g x)) := by
    rw [squared_mass (hg.restrict _)]
    exact ENNReal.ofReal_le_ofReal (setIntegral_mono_set
      (integrable_euclideanSq_of_memLp hg).integrableOn (ae_restrict_of_ae hnonneg)
      (Eventually.of_forall hsub))
  have hstrip (n : ℕ) : (∫⁻ x in E n, ENNReal.ofReal (euclideanNorm (g x) ^ 2)
      ∂volume.restrict (ball z r)) ≤ ENNReal.ofReal (θ n) *
        ENNReal.ofReal (∫ x in ball z (2*r), euclideanSq (g x)) := by
    refine (lintegral_mono' (Measure.restrict_mono (Set.Subset.refl _) Measure.restrict_le_self)
      (le_refl _)).trans ?_
    rw [squared_mass (hg.restrict _), ← ENNReal.ofReal_mul (hθ n).le]
    exact ENNReal.ofReal_le_ofReal (hEn n)
  have hgrad (n : ℕ) : ∀ᵐ x ∂volume.restrict (ball z r), x ∉ E n →
      euclideanNorm (g x) < H * 2 ^ n := by
    filter_upwards [hG n] with x hx
    intro hn
    refine (hx hn).trans_lt ?_
    change K * (((2 : ℝ)⁻¹)^n)⁻¹ * M < H * 2 ^ n
    rw [inv_pow, inv_inv, mul_right_comm]
    exact mul_lt_mul_of_pos_right hHM (by positivity)
  have h := strip_sum hq hq3 hH (memLp_two_euclideanNorm (hg.restrict (ball z r))).aemeasurable
    (Eventually.of_forall fun _ => zero_le_euclideanNorm _) hB E hE hstrip hgrad
  apply mean_of_integral_bound (by positivity) hM hq0 hr (hg.restrict _)
  refine (mul_le_mul_right h _).trans ?_
  rw [mass_eq (show 0 < 2*r by positivity), normalized_mass (by positivity) hr]
  change ENNReal.ofReal ((2 : ℝ)^d * (stripSumConstant q * H ^ (q-2)) * M^2) ≤ _
  rw [mul_assoc, mul_assoc, hpow]
  exact le_of_eq (by congr 1; ring)

end QSH.Dirichlet
