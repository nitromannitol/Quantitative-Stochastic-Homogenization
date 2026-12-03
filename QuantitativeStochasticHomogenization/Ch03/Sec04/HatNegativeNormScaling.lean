import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleDeviationBound
import QuantitativeStochasticHomogenization.Ch04.Sec04.AffineHighContrastTransport

/-!
# Scaling of the hatted negative Sobolev norm

Scaling an `H¹` test by `v(c·)/c` preserves the normalized test norm and
produces the factor `c` in the negative norm.
-/

open MeasureTheory Set
open scoped ENNReal Pointwise

noncomputable section

namespace QSH

open TwoScale

variable {d : ℕ}

private theorem h1_comp_smul {W : Set (Vec d)} (hWm : MeasurableSet W) (hWt : volume W ≠ ⊤)
    {c : ℝ} (hc : 0 < c) {v : Vec d → ℝ} {g : Vec d → Vec d} (hv : H1 (c • W) v g) :
    H1 W (fun y => c⁻¹ * v (c • y)) (fun y => g (c • y)) := by
  have hSm : MeasurableSet (c • W) := hWm.const_smul_of_ne_zero hc.ne'
  have hmap : ∀ y ∈ W, c • y + 0 ∈ c • W := fun y hy => by
    simpa only [add_zero] using Set.smul_mem_smul_set hy
  have hv₂ : MemLp (fun y => v (c • y)) 2 (volume.restrict W) := by
    simpa only [add_zero] using MemLp.comp_smul_add_restrict hSm hWm hc.ne' 0 hmap hv.1
  have hg₂ : MemLp (fun y => g (c • y)) 2 (volume.restrict W) := by
    simpa only [add_zero] using MemLp.comp_smul_add_restrict hSm hWm hc.ne' 0 hmap hv.2.1
  have hweak := hasWeakGradientOn_comp_smul_add hc 0 hmap hv.2.2
  simp only [add_zero] at hweak
  have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.mpr hWt
  exact ⟨hv₂.const_mul _, hg₂, hasWeakGradient_of_hasWeakGradientOn' hweak
    (IntegrableOn.locallyIntegrableOn ((hv₂.const_mul _).integrable one_le_two))
    (fun i => IntegrableOn.locallyIntegrableOn ((hg₂.eval i).integrable one_le_two))⟩

private theorem h1Norm_comp_smul (hd : 0 < d) (W : Set (Vec d)) {c : ℝ} (hc : 0 < c)
    (v : Vec d → ℝ) (g : Vec d → Vec d) :
    h1Norm W (fun y => c⁻¹ * v (c • y)) (fun y => g (c • y)) = h1Norm (c • W) v g := by
  have hvol : (volume (c • W)).toReal ^ ((-1 : ℝ) / d) =
      c⁻¹ * (volume W).toReal ^ ((-1 : ℝ) / d) := by
    change (volume.real (c • W)) ^ ((-1 : ℝ) / d) =
      c⁻¹ * (volume.real W) ^ ((-1 : ℝ) / d)
    rw [measureReal_smul_eq hc, Real.mul_rpow (by positivity) measureReal_nonneg,
      ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [show (d : ℝ) * (-1 / d) = -1 by field_simp, Real.rpow_neg_one]
  have hg : vectorRms volume W (fun y => g (c • y)) = vectorRms volume (c • W) g := by
    unfold vectorRms
    rw [setAverage_smul_eq hc]
  rw [h1Norm, h1Norm, scalarRms_const_mul, scalarRms_comp_smul hc, abs_of_pos (inv_pos.mpr hc),
    hg, hvol]
  ring

/-- The normalized hatted negative norm gains one length factor under dilation. -/
theorem hatNegativeSobolevNorm_comp_inv_smul_le (hd : 0 < d) {W : Set (Vec d)}
    (hWm : MeasurableSet W) (hWt : volume W ≠ ⊤) {c : ℝ} (hc : 0 < c)
    (f : Vec d → ℝ) :
    hatNegativeSobolevNorm (c • W) (fun x => f (c⁻¹ • x)) ≤
      ENNReal.ofReal c * hatNegativeSobolevNorm W f := by
  refine iSup_le fun ⟨⟨v, g⟩, hv, hvNorm⟩ => ?_
  let χ : Vec d → ℝ := fun y => c⁻¹ * v (c • y)
  have hχ := h1_comp_smul hWm hWt hc hv
  have hχNorm : h1Norm W χ (fun y => g (c • y)) ≤ 1 :=
    (h1Norm_comp_smul hd W hc v g).trans_le hvNorm
  change ENNReal.ofReal |⨍ x in c • W, f (c⁻¹ • x) * v x| ≤ _
  rw [setAverage_smul_eq hc]
  simp only [inv_smul_smul₀ hc.ne']
  have hpair : (fun y => f y * v (c • y)) = fun y => c * (f y * χ y) := by
    funext y
    dsimp [χ]
    field_simp [hc.ne']
  rw [hpair, setAverage_const_mul', abs_mul, abs_of_pos hc, ENNReal.ofReal_mul hc.le]
  have hbound : ENNReal.ofReal |⨍ y in W, f y * χ y| ≤ hatNegativeSobolevNorm W f :=
    le_iSup (fun w : {w : (Vec d → ℝ) × (Vec d → Vec d) //
      H1 W w.1 w.2 ∧ h1Norm W w.1 w.2 ≤ 1} =>
      ENNReal.ofReal |⨍ y in W, f y * w.1.1 y|) ⟨(χ, fun y => g (c • y)), hχ, hχNorm⟩
  exact mul_le_mul_right hbound _

/-- The same scaling holds for the sum of component hatted negative norms. -/
theorem vectorHatNegativeSobolevNorm_comp_inv_smul_le (hd : 0 < d) {W : Set (Vec d)}
    (hWm : MeasurableSet W) (hWt : volume W ≠ ⊤) {c : ℝ} (hc : 0 < c)
    (F : Vec d → Vec d) :
    vectorHatNegativeSobolevNorm (c • W) (fun x => F (c⁻¹ • x)) ≤
      ENNReal.ofReal c * vectorHatNegativeSobolevNorm W F := by
  unfold vectorHatNegativeSobolevNorm
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    hatNegativeSobolevNorm_comp_inv_smul_le hd hWm hWt hc (fun x => F x i)

end QSH
