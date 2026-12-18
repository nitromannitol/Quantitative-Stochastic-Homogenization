import QuantitativeStochasticHomogenization.AppB.DefinitionB4
import QuantitativeStochasticHomogenization.AppB.DivergenceRepresentation

/-!
# Reduction of distributional data in Proposition B.16 to a vector field

Apply the functional form of Remark B.6 after comparing the unnormalized
norm (B.1) with the normalized order-one test norm. The constant is
independent of the datum. No choice of representative of a distribution
by a locally integrable scalar function is required.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section
namespace QSH.Dirichlet

variable {d : ℕ} {U : Set (Vec d)}

/-- Conversion factor for the two test norms. -/
def testComparisonFactor (U : Set (Vec d)) (q : ℝ≥0∞) :=
  (volume U).toReal ^ (1 / q).toReal *
    max 1 (((volume U).toReal ^ (-(1 : ℝ) / d))⁻¹)

private theorem testComparisonFactor_pos (h0 : volume U ≠ 0) (ht : volume U ≠ ⊤) (q : ℝ≥0∞) :
    0 < testComparisonFactor U q :=
  mul_pos (Real.rpow_pos_of_pos (ENNReal.toReal_pos h0 ht) _) (lt_max_of_lt_left one_pos)

private theorem test_bound (h0 : volume U ≠ 0) (ht : volume U ≠ ⊤)
    (q : ℝ≥0∞) (φ : PDE.WeakTestFunction U) :
    w1pNorm U q φ.toFun (gradient φ.toFun) ≤
      ENNReal.ofReal (testComparisonFactor U q * sobolevOneTestNorm q U φ.toFun) := by
  let W := (volume U).toReal ^ (1 / q).toReal
  let c := (volume U).toReal ^ (-(1 : ℝ) / d)
  have hv := ENNReal.toReal_pos h0 ht
  have hc : 0 < c := Real.rpow_pos_of_pos hv _
  have hw : 0 < W := Real.rpow_pos_of_pos hv _
  have eqn (f : Vec d → ℝ) (h : MemLp f q volume) :
      eLpNorm f q (volume.restrict U) =
        ENNReal.ofReal (W * (PDE.eLpMeanNormOn U q f).toReal) := by
    have he : volume.restrict U = volume U • PDE.normalizedVolumeOn U := by
      rw [PDE.normalizedVolumeOn, smul_smul, ENNReal.mul_inv_cancel h0 ht, one_smul]
    have hn : MemLp f q (PDE.normalizedVolumeOn U) :=
      (h.restrict U).smul_measure (ENNReal.inv_ne_top.mpr h0)
    rw [he, eLpNorm_smul_measure_of_ne_zero h0, smul_eq_mul, ENNReal.ofReal_mul hw.le,
      PDE.eLpMeanNormOn, ENNReal.ofReal_toReal hn.eLpNorm_ne_top]
    unfold W
    rw [← ENNReal.ofReal_rpow_of_pos hv, ENNReal.ofReal_toReal ht]
  let a := (PDE.eLpMeanNormOn U q φ.toFun).toReal
  let b := ∑ i, (PDE.eLpMeanNormOn U q (coordinateDerivative i φ.toFun)).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  calc
    _ = ENNReal.ofReal (W * (a + b)) := by
      rw [w1pNorm, mul_add, ENNReal.ofReal_add (by positivity) (by positivity),
        eqn _ (φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport)]
      unfold b
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
        (fun i _ => mul_nonneg hw.le ENNReal.toReal_nonneg)]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => eqn _
        ((continuous_coordinateDerivative_weakTestFunction φ i).memLp_of_hasCompactSupport
          (hasCompactSupport_coordinateDerivative_weakTestFunction φ i)))
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      change W * (a + b) ≤ W * max 1 c⁻¹ * (c * a + b)
      rw [mul_assoc W (max _ _), mul_add (max _ _)]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hw.le
      · exact (inv_mul_cancel_left₀ hc.ne' a).symm.le.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hc.le ha))
      · exact le_mul_of_one_le_left hb (le_max_left _ _)

private theorem test_smul (q : ℝ≥0∞) (φ : PDE.WeakTestFunction U) (c : ℝ) :
    w1pNorm U q (c • φ).toFun (gradient (c • φ).toFun) =
      ENNReal.ofReal |c| * w1pNorm U q φ.toFun (gradient φ.toFun) := by
  have he (i : Fin d) : (fun x => gradient (c • φ).toFun x i) =
      c • (fun x => gradient φ.toFun x i) :=
    funext (coordinateDerivative_weakTestFunction_smul c φ i)
  simp only [w1pNorm, he]
  simp only [show (c • φ).toFun = c • φ.toFun from rfl, eLpNorm_const_smul,
    Real.enorm_eq_ofReal_abs, mul_add, Finset.mul_sum]

/-- The normalized divergence representation holds for all data of finite
(B.4) norm, with a uniform bound chosen before the distribution. -/
theorem exists_divergence (hd : 0 < d) {p : ℝ} (hp : 1 < p)
    (hU : IsOpen U) (h0 : volume U ≠ 0) (z : Vec d) {R : ℝ} (hR : 0 < R)
    (hUB : U ⊆ ball z R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : PDE.WeakTestFunction U →ₗ[ℝ] ℝ,
      IsWnegαp U (ENNReal.ofReal p) 1 f →
      ∃ H : Vec d → Vec d,
        (∀ i, MemLp (fun x => H x i) (ENNReal.ofReal p) (volume.restrict U)) ∧
        (∀ φ : PDE.WeakTestFunction U,
          f φ = -((volume.real U)⁻¹ * ∫ x in U, dot (H x) (gradient φ.toFun x))) ∧
        PDE.eLpMeanNormOn U (ENNReal.ofReal p) (fun x => euclideanNorm (H x)) ≤
          ENNReal.ofReal (C * (negativeSobolevNormOn 1 (ENNReal.ofReal p) U f).toReal) := by
  have ht : volume U ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono hUB)
    rw [ball_eq_euclideanBall z hR]
    exact PDE.volume_euclideanBall_ne_top z hR.le
  let q := ENNReal.ofReal (p / (p - 1))
  have hq : (ENNReal.ofReal p).HolderConjugate q :=
    (Real.HolderConjugate.conjExponent hp).ennrealOfReal
  have hpq : (ENNReal.ofReal p).conjExponent = q := ENNReal.HolderConjugate.conjExponent_eq
  have hc := testComparisonFactor_pos h0 ht q
  refine ⟨boundedDivergenceRepresentationConstant d U R * testComparisonFactor U q,
    mul_nonneg (boundedDivergenceRepresentationConstant_nonneg d U hR.le) hc.le, fun f hf => ?_⟩
  let N := (negativeSobolevNormOn 1 (ENNReal.ofReal p) U f).toReal
  have hn : 0 ≤ N := ENNReal.toReal_nonneg
  simp only [mul_assoc (boundedDivergenceRepresentationConstant d U R)]
  apply exists_divergence_representation_of_functional hd hp hU h0 z hR hUB f (mul_nonneg hc.le hn)
  intro φ
  let B := testComparisonFactor U q * sobolevOneTestNorm q U φ.toFun
  have hb : 0 ≤ B := mul_nonneg hc.le (add_nonneg (mul_nonneg (by positivity)
    ENNReal.toReal_nonneg) (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))
  have htest (r : ℝ) (hr : B < r) : |f φ| ≤ N * r := by
    have hr0 := hb.trans_lt hr
    have hunit : sobolevTestNormOn 1 (ENNReal.ofReal p).conjExponent U (r⁻¹ • φ).toFun ≤ 1 := by
      simp only [hpq, sobolevTestNormOn, Nat.floor_one, Nat.cast_one, ite_true,
        wkpNorm_one]
      change w1pNorm U q (r⁻¹ • φ).toFun (gradient (r⁻¹ • φ).toFun) ≤ 1
      rw [test_smul, abs_of_pos (inv_pos.mpr hr0)]
      refine (mul_le_mul_of_nonneg_left (test_bound h0 ht q φ) zero_le).trans ?_
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr0.le), ENNReal.ofReal_le_one,
        inv_mul_le_iff₀ hr0, mul_one]
      exact hr.le
    have hx : ENNReal.ofReal |f (r⁻¹ • φ)| ≤ negativeSobolevNormOn 1 (ENNReal.ofReal p) U f :=
      le_iSup_of_le ⟨r⁻¹ • φ, hunit⟩ le_rfl
    have h := ENNReal.toReal_mono hf.ne hx
    rw [ENNReal.toReal_ofReal (abs_nonneg _), map_smul, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hr0), inv_mul_le_iff₀ hr0, mul_comm] at h
    exact h
  have hlim : Tendsto (fun r : ℝ => N * r) (𝓝[>] B) (𝓝 (N * B)) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  rw [mul_comm (testComparisonFactor U q) N, mul_assoc]
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun r hr => htest r hr)

end QSH.Dirichlet
