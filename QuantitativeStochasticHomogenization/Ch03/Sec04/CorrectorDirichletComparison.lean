import QuantitativeStochasticHomogenization.Ch04.Sec04.SlopeFromObservation
import QuantitativeStochasticHomogenization.Ch03.Sec03.QuarterExcessStepReduction
import QuantitativeStochasticHomogenization.Ch04.Sec04.BallCaccioppoli
import QuantitativeStochasticHomogenization.Ch03.Sec03.ScalarRmsCalculus
import QuantitativeStochasticHomogenization.Ch03.Sec04.BallMeanSquareScaling
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorLinearCombination

/-!
# Comparison of a harmonic function and a corrected plane

The normalized form of the Caccioppoli comparison on concentric balls of radii `r` and `r/2`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Normalization and triangle inequality for a Caccioppoli comparison. -/
theorem corrector_comparison_of_caccioppoli {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (w ℓ φ : Vec d → ℝ) (G : Vec d → Vec d)
    (hwℓ : MemLp (fun x => w x - ℓ x) 2 (volume.restrict (ball 0 r)))
    (hφ : MemLp φ 2 (volume.restrict (ball 0 r)))
    (hG : Integrable (fun x => euclideanSq (G x)) (volume.restrict (ball 0 (r / 2))))
    (hc : (∫ x in ball 0 (r / 2), euclideanSq (G x)) ≤
      (4 * K * 64 ^ 2 / r ^ 2) *
        ∫ x in ball 0 r, (w x - (ℓ x + φ x) + (⨍ y in ball 0 r, φ y)) ^ 2) :
    vectorRms volume (ball 0 (r / 2)) G ≤
      (Real.sqrt (2 ^ d * (4 * K * 64 ^ 2)) / r) *
        (scalarRms volume (ball 0 r) (fun x => w x - ℓ x) +
          Real.sqrt (ballOscillation φ r)) := by
  let m := ⨍ y in ball 0 r, φ y
  let f := fun x => w x - ℓ x
  let g := fun x => φ x - m
  let v := fun x => f x - g x
  have hg : MemLp g 2 (volume.restrict (ball 0 r)) := hφ.sub (memLp_const m)
  have hv : MemLp v 2 (volume.restrict (ball 0 r)) := hwℓ.sub hg
  have ht : scalarRms volume (ball 0 r) v ≤
      scalarRms volume (ball 0 r) f + scalarRms volume (ball 0 r) g :=
    scalarRms_sub_le hwℓ hg
  have hv_eq : (fun x => w x - (ℓ x + φ x) + m) = v := by
    funext x
    dsimp [v, f, g]
    ring
  change (∫ x in ball 0 (r / 2), euclideanSq (G x)) ≤
    (4 * K * 64 ^ 2 / r ^ 2) *
      ∫ x in ball 0 r, (w x - (ℓ x + φ x) + m) ^ 2 at hc
  simp_rw [fun x => congrFun hv_eq x] at hc
  have hV : 0 < volume.real (ball (0 : Vec d) r) := ball_volume_pos_finite d r hr
  have hV2 : 0 < volume.real (ball (0 : Vec d) (r / 2)) :=
    ball_volume_pos_finite d (r / 2) (by positivity)
  have hvol : volume.real (ball (0 : Vec d) r) =
      2 ^ d * volume.real (ball (0 : Vec d) (r / 2)) := by
    have h := volume_real_euclideanBall (d := d) r hr
    have h₂ := volume_real_euclideanBall (d := d) (r / 2) (by positivity)
    rw [h, h₂, div_pow]
    field_simp
  have hI : 0 ≤ ∫ x in ball 0 (r / 2), euclideanSq (G x) := by
    simpa only [integral_zero] using
      integral_mono_ae (integrable_zero _ _ _) hG
        (Filter.Eventually.of_forall fun x => euclideanSq_nonneg (G x))
  have hJ : 0 ≤ ∫ x in ball 0 r, v x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hA : 0 ≤ (2 : ℝ) ^ d * (4 * K * 64 ^ 2) := by positivity
  have hnorm : (⨍ x in ball 0 (r / 2), euclideanSq (G x)) ≤
      ((2 : ℝ) ^ d * (4 * K * 64 ^ 2) / r ^ 2) *
        (⨍ x in ball 0 r, v x ^ 2) := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hvol]
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    have hp : 0 < (2 : ℝ) ^ d := by positivity
    have hh := mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hV2.le)
    field_simp at hh ⊢
    nlinarith [hI]
  have hroot : vectorRms volume (ball 0 (r / 2)) G ≤
      (Real.sqrt (2 ^ d * (4 * K * 64 ^ 2)) / r) * scalarRms volume (ball 0 r) v := by
    unfold vectorRms scalarRms
    calc
      _ ≤ Real.sqrt (((2 : ℝ) ^ d * (4 * K * 64 ^ 2) / r ^ 2) *
          (⨍ x in ball 0 r, v x ^ 2)) := Real.sqrt_le_sqrt hnorm
      _ = _ := by rw [Real.sqrt_mul (div_nonneg hA (sq_nonneg r)), Real.sqrt_div hA,
        Real.sqrt_sq hr.le]
  have heq : scalarRms volume (ball 0 r) g = Real.sqrt (ballOscillation φ r) := rfl
  rw [← heq]
  exact hroot.trans (mul_le_mul_of_nonneg_left ht (div_nonneg (Real.sqrt_nonneg _) hr.le))


/-- Comparison on a half ball when the difference from the corrected plane is harmonic. -/
theorem corrector_comparison {r K : ℝ} (hr : 0 < r) (hK : 1 ≤ K)
    (a : CoefficientField d K) (w ℓ φ : Vec d → ℝ) (G : Vec d → Vec d)
    (hwℓ : MemLp (fun x => w x - ℓ x) 2 (volume.restrict (ball 0 r)))
    (hφ : MemLp φ 2 (volume.restrict (ball 0 r)))
    (hG : ∀ i, MemLp (fun x => G x i) 2 (volume.restrict (ball 0 r)))
    (hgrad : HasWeakGradient (ball 0 r) (fun x => w x - (ℓ x + φ x)) G)
    (hdiv : HasWeakDivergence (ball 0 r) (fun x => (a x).mulVec (G x)) (fun _ => 0)) :
    vectorRms volume (ball 0 (r / 2)) G ≤
      (Real.sqrt (2 ^ d * (4 * K * 64 ^ 2)) / r) *
        (scalarRms volume (ball 0 r) (fun x => w x - ℓ x) +
          Real.sqrt (ballOscillation φ r)) := by
  have hV : MemLp (fun x => w x - (ℓ x + φ x)) 2 (volume.restrict (ball 0 r)) := by
    convert hwℓ.sub hφ using 1
    ext x
    simp only [Pi.sub_apply]
    ring
  have hsub : ball (0 : Vec d) (r / 2) ⊆ ball 0 r := by
    intro x hx
    change euclideanNorm (x - 0) < r / 2 at hx
    change euclideanNorm (x - 0) < r
    linarith
  have hGint : Integrable (fun x => euclideanSq (G x))
      (volume.restrict (ball 0 (r / 2))) := by
    have hi := integrable_finsetSum (μ := volume.restrict (ball (0 : Vec d) (r / 2)))
      Finset.univ (fun i _ => ((hG i).mono_measure (Measure.restrict_mono hsub le_rfl)).integrable_sq)
    convert hi using 1
    ext x
    simp [euclideanSq, dot, pow_two]
  have hc := caccioppoli_ball hK a (z := 0) (r := r / 2) (R := r)
    (by positivity) (by linarith) hV hG hgrad hdiv (-(⨍ y in ball 0 r, φ y))
  have heq : 4 * K * (32 / (r - r / 2)) ^ 2 = 4 * K * 64 ^ 2 / r ^ 2 := by
    field_simp; ring
  rw [heq] at hc
  apply corrector_comparison_of_caccioppoli hr (by linarith) w ℓ φ G hwℓ hφ hGint
  simpa only [sub_neg_eq_add] using hc

/-- The deterministic comparison with a corrected plane from its weak data. -/
theorem Corrector.dirichlet_comparison_of_weak_data {K : ℝ} (hK : 1 ≤ K)
    {P : Measure (CoefficientField d K)} {e : Vec d} (φ : Corrector P e) :
    (a : CoefficientField d K)
    (hφgrad : HasWeakGradient Set.univ (φ.potential a) (φ.grad a))
    (hφloc : ∀ r : ℝ, 0 < r →
      MemLp (φ.potential a) 2 (volume.restrict (ball 0 r)) ∧
        MemLp (φ.grad a) 2 (volume.restrict (ball 0 r)))
    (hφdiv : HasWeakDivergence Set.univ
      (fun x => (a x).mulVec (e + φ.grad a x)) (fun _ => 0)) :
    ∀ (r : ℝ), 0 < r → ∀ (w : Vec d → ℝ) (g : Vec d → Vec d),
      MemLp w 2 (volume.restrict (ball 0 r)) →
      MemLp g 2 (volume.restrict (ball 0 r)) →
      HasWeakGradient (ball 0 r) w g →
      HasWeakDivergence (ball 0 r) (fun x => (a x).mulVec (g x)) (fun _ => 0) →
      vectorRms volume (ball 0 (r / 2)) (fun x => g x - (e + φ.grad a x)) ≤
        (Real.sqrt (2 ^ d * (4 * K * 64 ^ 2)) / r) *
          (scalarRms volume (ball 0 r) (fun x => w x - dot e x) +
            Real.sqrt (ballOscillation (φ.potential a) r)) := by
  intro r hr w g hw hg hwgrad hwdiv
  have hloc := hφloc r hr
  have hlin := hasWeakGradient_mono (Set.subset_univ (ball (0 : Vec d) r))
    (hasWeakGradient_dot e)
  have hφgrad' := hasWeakGradient_mono (Set.subset_univ (ball (0 : Vec d) r)) hφgrad
  have hgrad := hasWeakGradient_sub hwgrad (hasWeakGradient_add hlin hφgrad')
  have hdiv' := hasWeakDivergence_sub hwdiv
    (hasWeakDivergence_mono_set (Set.subset_univ (ball (0 : Vec d) r)) hφdiv)
  have hdiv : HasWeakDivergence (ball 0 r)
      (fun x => (a x).mulVec (g x - (e + φ.grad a x))) (fun _ => 0) := by
    simpa only [Matrix.mulVec_sub, sub_self] using hdiv'
  have hgm : ∀ i, MemLp (fun x => (g x - (e + φ.grad a x)) i) 2
      (volume.restrict (ball 0 r)) := by
    intro i
    exact (hg.eval i).sub ((memLp_const (e i)).add (hloc.2.eval i))
  exact corrector_comparison hr hK a w (fun x => dot e x) (φ.potential a)
    (fun x => g x - (e + φ.grad a x)) (hw.sub (memLp_dot_ball e r)) hloc.1 hgm hgrad hdiv


/-- Comparison of an arbitrary local harmonic function with an actual first-order corrector. -/
theorem Corrector.ae_dirichlet_comparison {K : ℝ} (hK : 1 ≤ K)
    {P : Measure (CoefficientField d K)} {e : Vec d} (φ : Corrector P e) :
    ∀ᵐ a ∂P, ∀ (r : ℝ), 0 < r → ∀ (w : Vec d → ℝ) (g : Vec d → Vec d),
      MemLp w 2 (volume.restrict (ball 0 r)) →
      MemLp g 2 (volume.restrict (ball 0 r)) →
      HasWeakGradient (ball 0 r) w g →
      HasWeakDivergence (ball 0 r) (fun x => (a x).mulVec (g x)) (fun _ => 0) →
      vectorRms volume (ball 0 (r / 2)) (fun x => g x - (e + φ.grad a x)) ≤
        (Real.sqrt (2 ^ d * (4 * K * 64 ^ 2)) / r) *
          (scalarRms volume (ball 0 r) (fun x => w x - dot e x) +
            Real.sqrt (ballOscillation (φ.potential a) r)) := by
  filter_upwards [φ.weak_gradient, φ.locally_square_integrable, φ.harmonic] with a hφgrad hφloc hφdiv
  exact φ.dirichlet_comparison_of_weak_data hK a hφgrad hφloc hφdiv

end QSH
