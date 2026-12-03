import QuantitativeStochasticHomogenization.Ch03.Sec04.AffineDirichletScale
import QuantitativeStochasticHomogenization.Ch03.Sec04.AffineDirichletBoundaryScaling
import QuantitativeStochasticHomogenization.Ch03.Sec04.HatNegativeNormScaling
import QuantitativeStochasticHomogenization.Ch03.Sec04.NegativeTwoNormScaling

/-!
# Affine Dirichlet comparison on physical balls

The four terms of the affine Dirichlet comparison scale with the square of the
length under the dilation from the half unit ball to a physical ball.
-/

open MeasureTheory Filter Set
open scoped ENNReal Pointwise

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Transport the four terms of the half-ball comparison to the ball of radius `r`. -/
theorem affine_dirichlet_four_terms_transport (hd : 0 < d) {r : ℝ} (hr : 0 < r)
    (φ : Vec d → ℝ) (F G : Vec d → Vec d) (H : Vec d → ℝ) (K : ℝ≥0∞)
    (hbound : MemLp φ 2 (volume.restrict (ball 0 (1 / 2))) ∧
      ENNReal.ofReal (scalarRms volume (ball 0 (1 / 2)) φ) ^ 2 +
      vectorHatNegativeSobolevNorm (ball 0 (1 / 2)) F ^ 2 +
      vectorHatNegativeSobolevNorm (ball 0 (1 / 2)) G ^ 2 +
      negativeSobolevTwoNorm 1 (ball 0 (1 / 2)) H ≤ K) :
    ENNReal.ofReal (scalarRms volume (ball 0 r)
        (fun x => (2 * r) * φ ((2 * r)⁻¹ • x))) ^ 2 +
      vectorHatNegativeSobolevNorm (ball 0 r) (fun x => F ((2 * r)⁻¹ • x)) ^ 2 +
      vectorHatNegativeSobolevNorm (ball 0 r) (fun x => G ((2 * r)⁻¹ • x)) ^ 2 +
      negativeSobolevTwoNorm 1 (ball 0 r) (fun x => H ((2 * r)⁻¹ • x)) ≤
      ENNReal.ofReal ((2 * r) ^ 2) * K := by
  let R : ℝ := 2 * r
  have hR : 0 < R := by dsimp [R]; positivity
  have hball : R • ball (0 : Vec d) (1 / 2) = ball 0 r := by
    rw [smul_ball_zero hR]
    congr 1
    dsimp [R]
    ring
  have hm : MeasurableSet (ball (0 : Vec d) (1 / 2)) := measurableSet_ball_zero _
  have ht : volume (ball (0 : Vec d) (1 / 2)) ≠ ⊤ :=
    volume_ball_ne_top_of_pos 0 (by norm_num)
  have hφ := congrArg ENNReal.ofReal
    (TwoScale.scalarRms_rescaled hR (ball (0 : Vec d) (1 / 2)) φ)
  rw [hball, ENNReal.ofReal_mul hR.le] at hφ
  have hF := vectorHatNegativeSobolevNorm_comp_inv_smul_le hd hm ht hR F
  have hG := vectorHatNegativeSobolevNorm_comp_inv_smul_le hd hm ht hR G
  have hH := negativeSobolevTwoNorm_comp_inv_smul_le hd hR (ball (0 : Vec d) (1 / 2)) H
  rw [hball] at hF hG hH
  have hsq : ENNReal.ofReal (R ^ 2) = ENNReal.ofReal R ^ 2 := by
    rw [ENNReal.ofReal_pow hR.le]
  change ENNReal.ofReal (scalarRms volume (ball 0 r)
        (fun x => R * φ (R⁻¹ • x))) ^ 2 +
      vectorHatNegativeSobolevNorm (ball 0 r) (fun x => F (R⁻¹ • x)) ^ 2 +
      vectorHatNegativeSobolevNorm (ball 0 r) (fun x => G (R⁻¹ • x)) ^ 2 +
      negativeSobolevTwoNorm 1 (ball 0 r) (fun x => H (R⁻¹ • x)) ≤
      ENNReal.ofReal (R ^ 2) * K
  calc
    _ ≤ (ENNReal.ofReal R * ENNReal.ofReal (scalarRms volume (ball 0 (1 / 2)) φ)) ^ 2 +
        (ENNReal.ofReal R * vectorHatNegativeSobolevNorm (ball 0 (1 / 2)) F) ^ 2 +
        (ENNReal.ofReal R * vectorHatNegativeSobolevNorm (ball 0 (1 / 2)) G) ^ 2 +
        ENNReal.ofReal (R ^ 2) * negativeSobolevTwoNorm 1 (ball 0 (1 / 2)) H := by
          exact add_le_add (add_le_add (add_le_add (le_of_eq (congrArg (fun x : ℝ≥0∞ => x ^ 2) hφ))
            (pow_le_pow_left₀ zero_le hF 2)) (pow_le_pow_left₀ zero_le hG 2)) hH
    _ = ENNReal.ofReal (R ^ 2) *
        (ENNReal.ofReal (scalarRms volume (ball 0 (1 / 2)) φ) ^ 2 +
          vectorHatNegativeSobolevNorm (ball 0 (1 / 2)) F ^ 2 +
          vectorHatNegativeSobolevNorm (ball 0 (1 / 2)) G ^ 2 +
          negativeSobolevTwoNorm 1 (ball 0 (1 / 2)) H) := by
          rw [hsq]
          ring
    _ ≤ _ := mul_le_mul_right hbound.2 _

/-- Pull back zero-boundary affine data and a divergence-free flux from a physical ball. -/
theorem affine_dirichlet_pullback {Λ r : ℝ} (hr : 0 < r)
    (a : CoefficientField d Λ) (e : Vec d) (u : Vec d → ℝ) (g : Vec d → Vec d)
    (hu : H01 (ball 0 r) (fun x => u x - dot e x) (fun x => g x - e))
    (hdiv : HasWeakDivergence (ball 0 r) (fun x => (a x).mulVec (g x)) (fun _ => 0)) :
    H01 (ball 0 (1 / 2)) (fun y => (2 * r)⁻¹ * u ((2 * r) • y) - dot e y)
        (fun y => g ((2 * r) • y) - e) ∧
      HasWeakDivergence (ball 0 (1 / 2))
        (fun y => (a ((2 * r) • y)).mulVec (g ((2 * r) • y))) (fun _ => 0) := by
  let R : ℝ := 2 * r
  have hR : 0 < R := by dsimp [R]; positivity
  have hball : R • ball (0 : Vec d) (1 / 2) = ball 0 r := by
    rw [smul_ball_zero hR]
    congr 1
    dsimp [R]
    ring
  have hm : MeasurableSet (ball (0 : Vec d) (1 / 2)) := measurableSet_ball_zero _
  have ht : volume (ball (0 : Vec d) (1 / 2)) ≠ ⊤ :=
    volume_ball_ne_top_of_pos 0 (by norm_num)
  have hu₀ : H01 (R • ball (0 : Vec d) (1 / 2))
      (fun x => u x - dot e x) (fun x => g x - e) := by
    rw [hball]
    exact hu
  have hu' := H01.comp_smul_inv hm ht hR hu₀
  have hv : (fun y => R⁻¹ * (u (R • y) - dot e (R • y))) =
      (fun y => R⁻¹ * u (R • y) - dot e y) := by
    funext y
    rw [TwoScale.dot_eq_dotProduct, dotProduct_smul, smul_eq_mul, ← TwoScale.dot_eq_dotProduct]
    field_simp
  rw [hv] at hu'
  constructor
  · exact hu'
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) r)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_ne_top_of_pos 0 hr)
  have hg : MemLp g 2 (volume.restrict (ball 0 r)) := by
    have h := hu.2.1.add (memLp_const e)
    change MemLp (fun x => (g x - e) + e) 2 (volume.restrict (ball 0 r)) at h
    simpa only [sub_add_cancel] using h
  have hmap : ∀ y ∈ ball (0 : Vec d) (1 / 2), R • y + 0 ∈ ball 0 r := by
    intro y hy
    simpa only [add_zero, hball] using (Set.smul_mem_smul_set hy : R • y ∈ R • ball 0 (1 / 2))
  have hloc : ∀ i, LocallyIntegrableOn (fun y => ((a (R • y + 0)).mulVec (g (R • y + 0))) i)
      (ball 0 (1 / 2)) volume := by
    intro i
    have hflux := memLp_coefficient_mulVec_apply a hg i
    have hpull := MemLp.comp_smul_add_restrict (measurableSet_ball_zero r) hm hR.ne' 0 hmap hflux
    have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) (1 / 2))) :=
      isFiniteMeasure_restrict.mpr ht
    exact IntegrableOn.locallyIntegrableOn (hpull.integrable one_le_two)
  have h := TwoScale.hasWeakDivergence_comp_smul_add hR 0 hmap hdiv hloc
  simpa only [add_zero] using h

/-- The fixed-domain comparison transfers to the physical affine solution. -/
theorem affine_dirichlet_physical_transport (hd : 0 < d) {Λ r : ℝ} (hr : 0 < r)
    (a : CoefficientField d Λ) (A : Mat d) (e : Vec d) (u : Vec d → ℝ)
    (g : Vec d → Vec d) (K : ℝ≥0∞)
    (hbound : MemLp (fun y => (2 * r)⁻¹ * u ((2 * r) • y) - dot e y) 2
        (volume.restrict (ball 0 (1 / 2))) ∧
      ENNReal.ofReal (scalarRms volume (ball 0 (1 / 2))
        (fun y => (2 * r)⁻¹ * u ((2 * r) • y) - dot e y)) ^ 2 +
      vectorHatNegativeSobolevNorm (ball 0 (1 / 2)) (fun y => g ((2 * r) • y) - e) ^ 2 +
      vectorHatNegativeSobolevNorm (ball 0 (1 / 2))
        (fun y => (a ((2 * r) • y)).mulVec (g ((2 * r) • y)) - A.mulVec e) ^ 2 +
      negativeSobolevTwoNorm 1 (ball 0 (1 / 2)) (fun y =>
        (1 / 2 : ℝ) * dot (g ((2 * r) • y)) ((a ((2 * r) • y)).mulVec (g ((2 * r) • y))) -
          (1 / 2 : ℝ) * dot e (A.mulVec e)) ≤ K) :
    ENNReal.ofReal (scalarRms volume (ball 0 r) (fun x => u x - dot e x)) ^ 2 +
      vectorHatNegativeSobolevNorm (ball 0 r) (fun x => g x - e) ^ 2 +
      vectorHatNegativeSobolevNorm (ball 0 r) (fun x => (a x).mulVec (g x) - A.mulVec e) ^ 2 +
      negativeSobolevTwoNorm 1 (ball 0 r) (fun x =>
        (1 / 2 : ℝ) * dot (g x) ((a x).mulVec (g x)) -
          (1 / 2 : ℝ) * dot e (A.mulVec e)) ≤ ENNReal.ofReal ((2 * r) ^ 2) * K := by
  let R : ℝ := 2 * r
  have hR : 0 < R := by dsimp [R]; positivity
  have h := affine_dirichlet_four_terms_transport hd hr
    (fun y => R⁻¹ * u (R • y) - dot e y) (fun y => g (R • y) - e)
    (fun y => (a (R • y)).mulVec (g (R • y)) - A.mulVec e)
    (fun y => (1 / 2 : ℝ) * dot (g (R • y)) ((a (R • y)).mulVec (g (R • y))) -
      (1 / 2 : ℝ) * dot e (A.mulVec e)) K hbound
  have hv : (fun x => R * (R⁻¹ * u (R • (R⁻¹ • x)) - dot e (R⁻¹ • x))) =
      (fun x => u x - dot e x) := by
    funext x
    simp only [smul_inv_smul₀ hR.ne', TwoScale.dot_eq_dotProduct, dotProduct_smul, smul_eq_mul]
    field_simp
  rw [hv] at h
  dsimp only [R] at hR h
  simpa only [smul_inv_smul₀ hR.ne'] using h

/-- A common random scale gives the physical affine Dirichlet comparison on all larger balls. -/
theorem affine_dirichlet_physical_scale (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ α : ℝ, 0 < α ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C Cs : ℝ, 0 < C ∧ 0 < Cs ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ R₀ : CoefficientField d Λ → ℝ, OsBound P R₀ s Cs ∧ (∀ a, 1 ≤ R₀ a) ∧ ∀ᵐ a ∂P,
        ∀ r : ℝ, R₀ a ≤ r → ∀ (e : Vec d), euclideanNorm e = 1 →
        ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
        H01 (ball 0 r) (fun x => u x - dot e x) (fun x => g x - e) →
        HasWeakDivergence (ball 0 r) (fun x => (a x).mulVec (g x)) (fun _ => 0) →
        ENNReal.ofReal (scalarRms volume (ball 0 r) (fun x => u x - dot e x)) ^ 2 +
          vectorHatNegativeSobolevNorm (ball 0 r) (fun x => g x - e) ^ 2 +
          vectorHatNegativeSobolevNorm (ball 0 r)
            (fun x => (a x).mulVec (g x) - (homogenizedMatrix P).mulVec e) ^ 2 +
          negativeSobolevTwoNorm 1 (ball 0 r) (fun x =>
            (1 / 2 : ℝ) * dot (g x) ((a x).mulVec (g x)) -
              (1 / 2 : ℝ) * dot e ((homogenizedMatrix P).mulVec e)) ≤
          ENNReal.ofReal ((2 * r) ^ 2) *
            ENNReal.ofReal (C * (2 * r) ^ (-(α * ((d : ℝ) - s)))) := by
  obtain ⟨α, hα, hscale⟩ := affine_dirichlet_scale hd hΛ
  refine ⟨α, hα, fun s hs hsd => ?_⟩
  obtain ⟨C, Cs, hC, hCs, hscale⟩ := hscale s hs hsd
  refine ⟨C, Cs, hC, hCs, fun P hP => ?_⟩
  obtain ⟨R₀, hOs, hR₀, hae⟩ := hscale P hP
  refine ⟨R₀, hOs, hR₀, ?_⟩
  filter_upwards [hae] with a ha
  intro r hr e he u g hu hdiv
  have hr0 : 0 < r := lt_of_lt_of_le (by linarith [hR₀ a]) hr
  have hrR : R₀ a ≤ 2 * r := by linarith [hR₀ a]
  obtain ⟨hu', hdiv'⟩ := affine_dirichlet_pullback hr0 a e u g hu hdiv
  have hbound := ha (2 * r) hrR e he (fun y => (2 * r)⁻¹ * u ((2 * r) • y))
    (fun y => g ((2 * r) • y)) hu' hdiv'
  simp only [ENNReal.ofReal_one] at hbound
  exact affine_dirichlet_physical_transport (by omega) hr0 a (homogenizedMatrix P) e u g _ ⟨hu'.1, hbound⟩

end QSH
