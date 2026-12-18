import QuantitativeStochasticHomogenization.AppB.DirichletDualPairing
import QuantitativeStochasticHomogenization.AppB.DirichletDivergence
import QuantitativeStochasticHomogenization.AppC.CorollaryC9

/-!
# Distributional data as a functional of the test gradient

In the representation of Remark B.6 the pairing uses the normalized
volume and the sign of divergence. Absorb both factors into the vector
field so that the Dirichlet problem uses the ordinary positive pairing.
-/

open MeasureTheory Set
open scoped ENNReal

namespace QSH.Dirichlet

variable {d : ℕ} {U : Set (Vec d)}

private theorem field_norm_of_mean {p : ℝ≥0∞} (h0 : 0 < volume U) (ht : volume U < ⊤)
    {H : Vec d → Vec d} (hH : MemLp H p (volume.restrict U))
    {B : ℝ} (hB : 0 ≤ B)
    (h : PDE.eLpMeanNormOn U p (fun x => euclideanNorm (H x)) ≤ ENNReal.ofReal B) :
    ‖fieldLp hH‖ ≤ (volume U ^ (1/p).toReal).toReal * B := by
  rw [fieldLp_norm]
  change (PDE.eLpNormOn U p (fun x => euclideanNorm (H x))).toReal ≤ _
  rw [PDE.eLpNormOn_eq_volume_rpow_mul_eLpMeanNormOn h0 ht, ENNReal.toReal_mul]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hB h) ENNReal.toReal_nonneg

theorem exists_pairing_field (hd : 0 < d) (hU : IsOpen U) (h0 : volume U ≠ 0)
    (hb : Bornology.IsBounded U) {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate (ENNReal.ofReal p) q] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f : PDE.WeakTestFunction U →ₗ[ℝ] ℝ,
      IsWnegαp U (ENNReal.ofReal p) 1 f →
      ∃ F : PDE.HilbertVectorLp U (ENNReal.ofReal p),
        ‖F‖ ≤ B * (negativeSobolevNormOn 1 (ENNReal.ofReal p) U f).toReal ∧
        ∀ φ : PDE.WeakTestFunction U, pairing F (PDE.w10pGradientCLM q hU
          (PDE.smoothCompactlySupportedW1pGraphToW10pGraph (p := q) hU φ)) = f φ := by
  obtain ⟨R,hR,hs⟩ := exists_ball_zero_subset_of_isBounded hb
  obtain ⟨C,hC,h⟩ := exists_divergence hd hp hU h0 0 hR hs
  let a := -(volume.real U)⁻¹
  let b := (volume U ^ (1 / ENNReal.ofReal p).toReal).toReal
  refine ⟨‖a‖ * (b*C),by unfold b; positivity,fun f hf => ?_⟩
  obtain ⟨H,hH,he,hN⟩ := h f hf
  have hH' : MemLp H (ENNReal.ofReal p) (volume.restrict U) := memLp_pi_iff.mpr hH
  refine ⟨a • fieldLp hH',?_,fun φ => ?_⟩
  · rw [norm_smul, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (field_norm_of_mean h0.bot_lt hb.measure_lt_top hH'
      (mul_nonneg hC ENNReal.toReal_nonneg) hN) (norm_nonneg _)
  rw [map_smul, smul_apply, smul_eq_mul, pairing_test hU hH', he]
  exact neg_mul _ _

end QSH.Dirichlet
