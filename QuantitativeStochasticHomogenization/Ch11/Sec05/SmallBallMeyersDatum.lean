import QuantitativeStochasticHomogenization.Ch03.Sec01.HalfBallMeyers

/-!
# The interior Meyers estimate on small balls with a bounded datum

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix C, Theorem C.1 (in the divergence-form version) and Lemma C.2, used at the scale of the
balls `B_{R/16}(c)` as in the proof of Proposition 11.14.

* `interiorMeyersDatum_center`: Theorem C.1 for a datum `H ∈ L^p` on a ball `B_r(z)`, from the
  centred statement for the translated coefficient field.
* `meyers_smallBall_datum`: if `-∇·(a ∇u + H) = 0` in `B_R` with `|H| ≤ B` almost everywhere, then
  on every ball `B_{R/16}(c)` with `|c| < 5R/8` the normalized `L^{2+δ}` norm of `∇u` is at most
  `C (R⁻¹ ‖u - (u)_{B_R}‖_{L̲²(B_R)} + B)`.
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Theorem C.1 with a datum in divergence form at every center**: Theorem C.1 for `B_r(z)`,
from the centred statement for the translated coefficient field and datum. -/
theorem interiorMeyersDatum_center (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 ≤ C ∧ ∀ (p : ℝ), 2 < p → ∀ (z : Vec d) (r : ℝ), 0 < r →
      ∀ (a : CoefficientField d Λ) (u : Vec d → ℝ) (g H : Vec d → Vec d),
      MemLp u 2 (volume.restrict (ball z r)) →
      (∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball z r))) →
      HasWeakGradient (ball z r) u g →
      (∀ i, MemLp (fun x => H x i) (ENNReal.ofReal p) (volume.restrict (ball z r))) →
      HasWeakDivergence (ball z r) (fun x => (a x).mulVec (g x) + H x) (fun _ => 0) →
      PDE.eLpMeanNormOn (ball z (r / 2)) (ENNReal.ofReal (min (2 + δ) p))
          (fun x => euclideanNorm (g x)) ≤
        ENNReal.ofReal C * (PDE.eLpMeanNormOn (ball z r) 2 (fun x => euclideanNorm (g x)) +
          PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal (min (2 + δ) p))
            (fun x => euclideanNorm (H x))) := by
  obtain ⟨δ, C, hδ, hδ1, hC, h1⟩ := theorem_C_1_divergence hd hΛ
  refine ⟨δ, C, hδ, hδ1, hC, fun p hp z r hr a u g H hu hg hug hH hdiv => ?_⟩
  have hpre : (fun x : Vec d => x + z) ⁻¹' ball z r = ball (0 : Vec d) r :=
    preimage_add_right_ball z r
  have hT : MeasurePreserving (fun x : Vec d => x + z) (volume.restrict (ball 0 r))
      (volume.restrict (ball z r)) := by
    rw [← hpre]
    exact (measurePreserving_add_right volume z).restrict_preimage (measurableSet_ball' z r)
  have hu' : MemLp (fun x => u (x + z)) 2 (volume.restrict (ball 0 r)) :=
    hu.comp_measurePreserving hT
  have hg' : ∀ i, MemLp (fun x => g (x + z) i) 2 (volume.restrict (ball 0 r)) := fun i =>
    (hg i).comp_measurePreserving hT
  have hH' : ∀ i, MemLp (fun x => H (x + z) i) (ENNReal.ofReal p) (volume.restrict (ball 0 r)) :=
    fun i => (hH i).comp_measurePreserving hT
  have hp2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact ENNReal.ofReal_le_ofReal hp.le
  have hmap : ∀ x ∈ ball (0 : Vec d) r, (1 : ℝ) • x + z ∈ ball z r := fun x hx => by
    rw [one_smul]
    have h : x ∈ (fun x : Vec d => x + z) ⁻¹' ball z r := by rw [hpre]; exact hx
    exact h
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) r)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 r)
  have hug' : HasWeakGradient (ball 0 r) (fun x => u (x + z)) (fun x => g (x + z)) := by
    have h := hasWeakGradientOn_comp_smul_add one_pos z hmap hug
    simp only [inv_one, one_mul, one_smul] at h
    exact hasWeakGradient_of_hasWeakGradientOn' h
      (IntegrableOn.locallyIntegrableOn (hu'.integrable one_le_two))
      fun i => IntegrableOn.locallyIntegrableOn ((hg' i).integrable one_le_two)
  have hfl : ∀ i, MemLp (fun x => ((translate z a) x).mulVec (g (x + z)) i) 2
      (volume.restrict (ball 0 r)) := fun i =>
    memLp_coefficient_mulVec_apply (translate z a) (memLp_pi_iff.2 hg') i
  have hdiv' : HasWeakDivergence (ball 0 r)
      (fun x => ((translate z a) x).mulVec (g (x + z)) + H (x + z)) (fun _ => 0) := by
    have h := TwoScale.hasWeakDivergence_comp_smul_add one_pos z hmap hdiv (fun i => by
      simp only [one_smul]
      have e : (fun x => ((a (x + z)).mulVec (g (x + z)) + H (x + z)) i) =
          fun x => ((translate z a) x).mulVec (g (x + z)) i + H (x + z) i := by
        funext x
        show (a (x + z)).mulVec (g (x + z)) i + H (x + z) i =
          (a (z + x)).mulVec (g (x + z)) i + H (x + z) i
        rw [add_comm z x]
      rw [e]
      exact IntegrableOn.locallyIntegrableOn (((hfl i).integrable one_le_two).add
        ((hH' i).integrable (one_le_two.trans hp2))))
    convert h using 2 with x
    simp only [one_smul]
    show ((translate z a) x).mulVec (g (x + z)) + H (x + z) =
      (a (x + z)).mulVec (g (x + z)) + H (x + z)
    show (a (z + x)).mulVec (g (x + z)) + H (x + z) = (a (x + z)).mulVec (g (x + z)) + H (x + z)
    rw [add_comm z x]
  have key := h1 p r hp hr (translate z a) (fun x => u (x + z)) (fun x => g (x + z))
    (fun x => H (x + z)) hu' hg' hug' hH' hdiv'
  have hH2 : ∀ i, MemLp (fun x => H x i) 2 (volume.restrict (ball z r)) :=
    fun i => (hH i).mono_exponent hp2
  have hl : PDE.eLpMeanNormOn (ball (0 : Vec d) (r / 2)) (ENNReal.ofReal (min (2 + δ) p))
      (fun x => euclideanNorm (g (x + z))) =
        PDE.eLpMeanNormOn (ball z (r / 2)) (ENNReal.ofReal (min (2 + δ) p))
          (fun x => euclideanNorm (g x)) := by
    rw [← preimage_add_right_ball z (r / 2)]
    exact eLpMeanNormOn_comp_add z (measurableSet_ball' z (r / 2)) _
      (aestronglyMeasurable_euclideanNorm_normalizedVolumeOn
        (fun x hx => by
          show euclideanNorm (x - z) < r
          have : euclideanNorm (x - z) < r / 2 := hx
          linarith) hg)
  have hr' : PDE.eLpMeanNormOn (ball (0 : Vec d) r) 2 (fun x => euclideanNorm (g (x + z))) =
      PDE.eLpMeanNormOn (ball z r) 2 (fun x => euclideanNorm (g x)) := by
    rw [← preimage_add_right_ball z r]
    exact eLpMeanNormOn_comp_add z (measurableSet_ball' z r) _
      (aestronglyMeasurable_euclideanNorm_normalizedVolumeOn le_rfl hg)
  have hHr : PDE.eLpMeanNormOn (ball (0 : Vec d) r) (ENNReal.ofReal (min (2 + δ) p))
      (fun x => euclideanNorm (H (x + z))) =
        PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal (min (2 + δ) p))
          (fun x => euclideanNorm (H x)) := by
    rw [← preimage_add_right_ball z r]
    exact eLpMeanNormOn_comp_add z (measurableSet_ball' z r) _
      (aestronglyMeasurable_euclideanNorm_normalizedVolumeOn le_rfl hH2)
  rw [← hl, ← hr', ← hHr]
  exact key

/-- The coordinates of a vector field bounded almost everywhere lie in every `L^q` of a set of
finite volume. -/
theorem memLp_coord_of_ae_bound {S : Set (Vec d)} (hS : volume S ≠ ⊤) {H : Vec d → Vec d}
    {B : ℝ} (hH : AEStronglyMeasurable H volume) (hB : ∀ᵐ x ∂volume, euclideanNorm (H x) ≤ B)
    (q : ℝ≥0∞) (i : Fin d) : MemLp (fun x => H x i) q (volume.restrict S) := by
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS
  refine MemLp.of_bound ?_ B ?_
  · exact ((continuous_apply i).comp_aestronglyMeasurable hH).mono_measure
      Measure.restrict_le_self
  · filter_upwards [ae_restrict_of_ae hB] with x hx
    exact (Real.norm_eq_abs _ ▸ abs_apply_le_euclideanNorm'' (H x) i).trans hx

/-- A vector field bounded by `B` almost everywhere has normalized `L^q` norm at most `B` on every
set of positive finite volume. -/
theorem eLpMeanNormOn_euclideanNorm_le_of_ae_bound {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) {H : Vec d → Vec d} {B : ℝ} (hH : AEStronglyMeasurable H volume)
    (hB : ∀ᵐ x ∂volume, euclideanNorm (H x) ≤ B) (q : ℝ≥0∞) :
    PDE.eLpMeanNormOn U q (fun x => euclideanNorm (H x)) ≤ ENNReal.ofReal B := by
  have hm : AEStronglyMeasurable (fun x => euclideanNorm (H x)) (volume.restrict U) :=
    (memLp_euclideanNorm_of_coord
      (fun i => memLp_coord_of_ae_bound hUt hH hB q i)).aestronglyMeasurable
  have hae : ∀ᵐ x ∂((volume U)⁻¹ • volume.restrict U), ‖euclideanNorm (H x)‖ ≤ B := by
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_of_ae hB] with x hx
    rwa [Real.norm_eq_abs, abs_of_nonneg (euclideanNorm_nonneg _)]
  have h1 : ((volume U)⁻¹ • volume.restrict U) Set.univ = 1 := by
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hU0 hUt]
  have := eLpNorm_le_of_ae_bound (p := q) (hm.smul_measure _) hae
  rw [h1, ENNReal.one_rpow, one_mul] at this
  exact this

/-- **The bound on each small ball with a bounded datum**: if `-∇·(a ∇u + H) = 0` in `B_R` with
`|H| ≤ B` almost everywhere, then on every ball `B_{R/16}(c)` with `|c| < 5R/8` the normalized
`L^{2+δ}` norm of `∇u` is at most `C (R⁻¹ ‖u - (u)_{B_R}‖_{L̲²(B_R)} + B)`. -/
theorem meyers_smallBall_datum (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ (a : CoefficientField d Λ)
      (u : Vec d → ℝ) (g H : Vec d → Vec d) (B : ℝ), 0 ≤ B →
      MemLp u 2 (volume.restrict (ball 0 R)) →
      (∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball 0 R))) →
      HasWeakGradient (ball 0 R) u g →
      AEStronglyMeasurable H volume → (∀ᵐ x ∂volume, euclideanNorm (H x) ≤ B) →
      HasWeakDivergence (ball 0 R) (fun x => (a x).mulVec (g x) + H x) (fun _ => 0) →
      ∀ c : Vec d, euclideanNorm c < 5 * R / 8 →
      PDE.eLpMeanNormOn (ball c (R / 16)) (ENNReal.ofReal (2 + δ))
          (fun x => euclideanNorm (g x)) ≤
        ENNReal.ofReal (C * (R⁻¹ * scalarRms volume (ball 0 R)
          (fun x => u x - ⨍ y in ball 0 R, u y) + B)) := by
  obtain ⟨δ, C₁, hδ, hδ1, hC₁, hM⟩ := interiorMeyersDatum_center hd hΛ
  obtain ⟨C₂, hC₂, hCac⟩ := interiorCaccioppoli (d := d) hΛ
  refine ⟨δ, C₁ * (C₂ * (4 * Real.sqrt (4 ^ d)) + C₂ + 1), hδ, by positivity,
    fun R hR a u g H B hB hu hg hug hHm hHB hdiv c hc => ?_⟩
  have hsub : ball c (R / 4) ⊆ ball (0 : Vec d) R := fun x hx => by
    have hx' : euclideanNorm (x - c) < R / 4 := hx
    show euclideanNorm (x - 0) < R
    rw [sub_zero]
    calc euclideanNorm x = euclideanNorm ((x - c) + c) := by rw [sub_add_cancel]
      _ ≤ euclideanNorm (x - c) + euclideanNorm c := euclideanNorm_add_le' _ _
      _ < R := by linarith
  have hsub8 : ball c (R / 8) ⊆ ball c (R / 4) := fun x hx => by
    have hx' : euclideanNorm (x - c) < R / 8 := hx
    show euclideanNorm (x - c) < R / 4
    linarith
  have hμ : ∀ {S : Set (Vec d)}, S ⊆ ball (0 : Vec d) R →
      volume.restrict S ≤ volume.restrict (ball 0 R) := fun hS => Measure.restrict_mono hS le_rfl
  have hu4 := hu.mono_measure (hμ hsub)
  have hg4 : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball c (R / 4))) := fun i =>
    (hg i).mono_measure (hμ hsub)
  have hug4 := HasWeakGradient.mono hsub hug
  have hdiv4 := TwoScale.hasWeakDivergence_mono hsub hdiv
  have hdiv8 := TwoScale.hasWeakDivergence_mono hsub8 hdiv4
  have hH4 : ∀ i, MemLp (fun x => H x i) 2 (volume.restrict (ball c (R / 4))) := fun i =>
    memLp_coord_of_ae_bound (volume_ball_ne_top' c (R / 4)) hHm hHB 2 i
  have hH8 : ∀ i, MemLp (fun x => H x i) (ENNReal.ofReal 3) (volume.restrict (ball c (R / 8))) :=
    fun i => memLp_coord_of_ae_bound (volume_ball_ne_top' c (R / 8)) hHm hHB _ i
  -- the Meyers estimate on `B_{R/8}(c)`
  have h1 := hM 3 (by norm_num) c (R / 8) (by positivity) a u g H
    (hu4.mono_measure (Measure.restrict_mono hsub8 le_rfl))
    (fun i => (hg4 i).mono_measure (Measure.restrict_mono hsub8 le_rfl))
    (HasWeakGradient.mono hsub8 hug4) hH8 hdiv8
  rw [show min (2 + δ) 3 = 2 + δ by rw [min_eq_left]; linarith,
    show R / 8 / 2 = R / 16 by ring, eLpMeanNormOn_two_euclideanNorm_eq
    (volume_ball_ne_zero' c (by positivity))
    (fun i => (hg4 i).mono_measure (Measure.restrict_mono hsub8 le_rfl))] at h1
  have hHbd := eLpMeanNormOn_euclideanNorm_le_of_ae_bound
    (volume_ball_ne_zero' c (by positivity : 0 < R / 8)) (volume_ball_ne_top' c (R / 8)) hHm hHB
    (ENNReal.ofReal (2 + δ))
  -- the Caccioppoli inequality on `B_{R/4}(c)`
  have h2 := hCac c (R / 4) (by positivity) a u g (fun _ => 0) H hu4 hg4 hug4
    (memLp_const 0) hH4 (by simpa using hdiv4)
  rw [show R / 4 / 2 = R / 8 by ring] at h2
  have hneg := (negativeSobolevOneNorm_two_zero_le
    (volume_ball_ne_zero' c (by positivity)) hH4).trans
    (eLpMeanNormOn_euclideanNorm_le_of_ae_bound
      (volume_ball_ne_zero' c (by positivity : 0 < R / 4)) (volume_ball_ne_top' c (R / 4)) hHm
      hHB 2)
  -- the oscillation on `B_{R/4}(c)` and on `B_R`
  have hR0 : volume (ball (0 : Vec d) R) ≠ ⊤ := volume_ball_ne_top' 0 R
  have h3 := scalarRms_sub_setAverage_le_sub_const (volume_ball_ne_top' c (R / 4)) hu4
    (⨍ y in ball 0 R, u y)
  have hvol : volume.real (ball (0 : Vec d) R) ≤ 4 ^ d * volume.real (ball c (R / 4)) := by
    rw [measureReal_def, measureReal_def, volume_ball_eq_zero_center c (R / 4),
      show R = 4 * (R / 4) by ring, volume_ball_mul 0 (by norm_num : (0 : ℝ) < 4) (by positivity),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      show 4 * (R / 4) / 4 = R / 4 by ring]
  have hint : IntegrableOn (fun x => (u x - ⨍ y in ball 0 R, u y) ^ 2) (ball 0 R) := by
    have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
      isFiniteMeasure_restrict.mpr hR0
    exact ((hu.sub (memLp_const _)).integrable_sq)
  have h4 := scalarRms_le_sqrt_mul_of_subset hsub (volume_ball_ne_zero' c (by positivity)) hR0 hvol
    (by positivity) hint
  -- combination
  set X : ℝ := R⁻¹ * scalarRms volume (ball 0 R) (fun x => u x - ⨍ y in ball 0 R, u y) with hX
  have hX0 : 0 ≤ X := by
    rw [hX]; exact mul_nonneg (inv_nonneg.2 hR.le) (by unfold scalarRms; positivity)
  have hY : (R / 4)⁻¹ * scalarRms volume (ball c (R / 4))
      (fun x => u x - ⨍ y in ball c (R / 4), u y) ≤ 4 * Real.sqrt (4 ^ d) * X := by
    have h5 := mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity : (0 : ℝ) ≤ (R / 4)⁻¹)
    refine h5.trans (le_of_eq ?_)
    rw [hX]
    field_simp
  have hfin : ENNReal.ofReal (vectorRms volume (ball c (R / 8)) g) ≤
      ENNReal.ofReal (C₂ * (4 * Real.sqrt (4 ^ d) * X)) + ENNReal.ofReal C₂ * ENNReal.ofReal B := by
    calc ENNReal.ofReal (vectorRms volume (ball c (R / 8)) g)
        ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal (4 * Real.sqrt (4 ^ d) * X) +
            ENNReal.ofReal B) := h2.trans (mul_le_mul' le_rfl
          (add_le_add (ENNReal.ofReal_le_ofReal hY) hneg))
      _ = _ := by rw [mul_add, ← ENNReal.ofReal_mul hC₂.le]
  have hsq : 0 ≤ Real.sqrt (4 ^ d) := Real.sqrt_nonneg _
  have hsum : ENNReal.ofReal (C₂ * (4 * Real.sqrt (4 ^ d) * X)) +
      ENNReal.ofReal C₂ * ENNReal.ofReal B + ENNReal.ofReal B =
        ENNReal.ofReal (C₂ * (4 * Real.sqrt (4 ^ d) * X) + C₂ * B + B) := by
    have hA : 0 ≤ C₂ * (4 * Real.sqrt (4 ^ d) * X) := by positivity
    rw [ENNReal.ofReal_add (add_nonneg hA (mul_nonneg hC₂.le hB)) hB,
      ENNReal.ofReal_add hA (mul_nonneg hC₂.le hB), ENNReal.ofReal_mul hC₂.le (q := B)]
  have hCX : 0 ≤ C₁ * (C₂ * (4 * Real.sqrt (4 ^ d)) * B + C₂ * X + X) := by positivity
  calc PDE.eLpMeanNormOn (ball c (R / 16)) (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (g x))
      ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal (vectorRms volume (ball c (R / 8)) g) +
          ENNReal.ofReal B) := h1.trans (mul_le_mul' le_rfl (add_le_add_right hHbd _))
    _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal (C₂ * (4 * Real.sqrt (4 ^ d) * X)) +
          ENNReal.ofReal C₂ * ENNReal.ofReal B + ENNReal.ofReal B) :=
        mul_le_mul' le_rfl (add_le_add_left hfin _)
    _ = ENNReal.ofReal (C₁ * (C₂ * (4 * Real.sqrt (4 ^ d) * X) + C₂ * B + B)) := by
        rw [hsum, ENNReal.ofReal_mul hC₁]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)

end QSH

end
