import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma108Local
import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma108Dilation
import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma1010Subadditivity
import QuantitativeStochasticHomogenization.Ch10.Sec03.Translation
import QuantitativeStochasticHomogenization.Ch08.Sec05.CentredCaccioppoli
import QuantitativeStochasticHomogenization.AppC.NegativeSobolevMono
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleDeviationBound

/-!
# Physical interior cubes in Lemma 10.8

Transport the reference estimate to an interior cube by translation and
dilation. Only zero-boundary tests are extended from the cube to the domain.
-/
open MeasureTheory Set
open scoped ENNReal Pointwise
open _root_.Homogenization (translateSet mem_translateSet_iff_sub_mem
  setIntegral_comp_subRight_translateSet volume_translateSet_eq)

noncomputable section
namespace QSH.CaccioppoliResponse

variable {d : ℕ} {t Λ : ℝ} {U : Set (Vec d)}

private def cell (z : Vec d) (t : ℝ) (n : ℕ) := translateSet z (t • triadicCube d n)

private theorem cell_ball (z : Vec d) (ht : 0 < t) (n : ℕ) :
    cell z t n = Metric.ball z (t * (3 : ℝ) ^ n / 2) := by
  ext x
  rw [cell, mem_translateSet_iff_sub_mem, Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne',
    triadicCube_eq_cube, Metric.mem_ball, dist_pi_lt_iff (by positivity)]
  simp only [cube, Set.mem_ofPred_eq, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply,
    sub_zero, smul_eq_mul, Real.dist_eq, abs_mul, abs_of_pos (inv_pos.2 ht)]
  refine forall_congr' fun i => ?_
  rw [inv_mul_lt_iff₀ ht, mul_div_assoc]

private theorem pullBound [NeZero d] (hU : IsOpen U) (hut : volume U ≠ ⊤)
    (z : Vec d) (ht : 0 < t) (hs : cell z t 1 ⊆ U)
    {S : Vec d → Vec d} {N : ℝ} (hn : vectorHatNegativeSobolevNorm U S ≤ ENNReal.ofReal N) :
    DualBound (triadicCube d 1) (fun y => S (z + t • y))
      (t⁻¹ * (volume.real U / volume.real (cell z t 1) * N)) := by
  let Q := t • triadicCube d 1

  have hQ0 : volume Q ≠ 0 := by
    unfold Q
    rw [Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_pos (pow_pos ht d)]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos ht d)).ne' (volume_triadicCube_ne_zero d 1)
  have hZ0 : volume (cell z t 1) ≠ 0 := by rw [cell, volume_translateSet_eq]; exact hQ0
  have hU0 : volume U ≠ 0 := fun h => hZ0 (measure_mono_null hs h)
  have hZ : MeasurableSet (cell z t 1) := by rw [cell_ball z ht]; exact Metric.isOpen_ball.measurableSet
  have hpre : (z + ·) ⁻¹' cell z t 1 = Q := by
    ext x
    simp [cell, mem_translateSet_iff_sub_mem, Q, add_comm z x]
  intro i
  have h₁ := TwoScale.negativeSobolevOneNorm_comp_inv_smul_le (NeZero.pos d) hQ0
    (inv_pos.2 ht) (fun x => S (z + x) i)
  unfold Q at h₁
  rw [inv_smul_smul₀ ht.ne', inv_inv] at h₁
  have h₂ := negativeSobolevOneNorm_comp_add_le z 2 (cell z t 1) (fun x => S x i) 0
  rw [hpre] at h₂
  have h₃ := negativeSobolevOneNorm_le_of_subset hs hZ hU.measurableSet hZ0 hut 2 (fun x => S x i) 0
  have h₄ := negativeSobolevOneNorm_two_zero_le_hatNegativeSobolevNorm hU0 hut (fun x => S x i)
  have h₅ : hatNegativeSobolevNorm U (fun x => S x i) ≤ ENNReal.ofReal N :=
    (Finset.single_le_sum (f := fun j => hatNegativeSobolevNorm U (fun x => S x j))
      (fun _ _ => bot_le) (Finset.mem_univ i)).trans hn
  rw [ENNReal.ofReal_mul (inv_pos.2 ht).le,
    ENNReal.ofReal_mul (div_nonneg measureReal_nonneg measureReal_nonneg)]
  exact h₁.trans (mul_le_mul' le_rfl (h₂.trans
    (h₃.trans (mul_le_mul' le_rfl (h₄.trans h₅)))))

private theorem pullField (hU : IsOpen U) (hut : volume U ≠ ⊤)
    (z : Vec d) (ht : 0 < t) (hs : cell z t 1 ⊆ U)
    {a : GeneralCoefficientField d Λ} {S₁ S₂ : Vec d → Vec d} (hS : a.IsResponseField U S₁ S₂) :
    (rescaledGeneralCoefficientField (a.translate z) (inv_ne_zero ht.ne')).IsResponseField
      (triadicCube d 1) (fun y => S₁ (z + t • y)) (fun y => S₂ (z + t • y)) := by
  let Q := t • triadicCube d 1
  have hQ : volume Q ≠ ⊤ := by
    rw [← volume_translateSet_eq z Q]
    exact ne_top_of_le_ne_top hut (measure_mono hs)
  have ho : IsOpen (cell z t 1) := by rw [cell_ball z ht]; exact Metric.isOpen_ball
  have hS' := GeneralCoefficientField.IsResponseField.restrict a hU ho hs hS
  have hp : {y : Vec d | t • y ∈ Q} = triadicCube d 1 := by
    ext y
    unfold Q
    rw [mem_ofPred_eq, Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne', inv_smul_smul₀ ht.ne']
  refine pullResponse ht hp hQ (volume_triadicCube_ne_top d 1)
    (S₁ := fun x => S₁ (z + x)) (S₂ := fun x => S₂ (z + x)) ?_
  rw [a.isResponseField_translate_iff]
  simpa only [add_sub_cancel, cell, Q] using hS'

private theorem pullIntegral (z : Vec d) (ht : 0 < t) (f : Vec d → ℝ) :
    ∫ x in cell z t 0, f x = t ^ d * ∫ y in triadicCube d 0, f (z + t • y) := by
  have h := Measure.setIntegral_comp_smul_of_pos volume (fun x => f (z + x))
    (triadicCube d 0) ht
  rw [Module.finrank_fin_fun, smul_eq_mul] at h
  have he := setIntegral_comp_subRight_translateSet z (t • triadicCube d 0) (fun x => f (z + x))
  simp only [add_sub_cancel] at he
  rw [cell, he, h, ← mul_assoc, mul_inv_cancel₀ (pow_pos ht d).ne', one_mul]

/-- An unnormalized interior bound with the ambient dual norms bounded by N. -/
def EnergyBound (Λ : ℝ) (U W : Set (Vec d)) (K : ℝ) : Prop :=
  ∀ (a : GeneralCoefficientField d Λ) (S₁ S₂ : Vec d → Vec d), a.IsResponseField U S₁ S₂ →
    ∀ N : ℝ, 0 ≤ N → vectorHatNegativeSobolevNorm U S₁ ≤ ENNReal.ofReal N →
      vectorHatNegativeSobolevNorm U S₂ ≤ ENNReal.ofReal N →
      ∫ x in W, (euclideanSq (S₁ x) + euclideanSq (S₂ x)) ≤ K * N ^ 2

/-- Each point has an open neighborhood on which Lemma 10.8 holds with an
energy constant chosen before the coefficient and the response field. -/
theorem exists_local_energy [NeZero d] (Λ : ℝ) (hU : IsOpen U) (hut : volume U ≠ ⊤)
    (z : Vec d) (hz : z ∈ U) :
    ∃ W, IsOpen W ∧ z ∈ W ∧ W ⊆ U ∧ ∃ K : ℝ, 0 ≤ K ∧ EnergyBound Λ U W K := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU z hz
  set t := r / 2 with htdef
  have ht : 0 < t := half_pos hr
  have hs : cell z t 1 ⊆ U := by
    rw [cell_ball z ht]
    exact (Metric.ball_subset_ball (by linarith : t * (3 : ℝ) ^ 1 / 2 ≤ r)).trans hsub
  have hs' : cell z t 0 ⊆ cell z t 1 := by
    rw [cell_ball z ht, cell_ball z ht]
    exact Metric.ball_subset_ball (by simp only [pow_zero, pow_one]; linarith)
  obtain ⟨K, hK, hb⟩ := exists_reference_bound (d := d) Λ
  let L := t⁻¹ * (volume.real U / volume.real (cell z t 1))
  refine ⟨cell z t 0, by rw [cell_ball z ht]; exact Metric.isOpen_ball,
    by rw [cell_ball z ht]; exact Metric.mem_ball_self (by positivity),
    hs'.trans hs, t ^ d * (K * L ^ 2), by positivity, ?_⟩
  intro a S₁ S₂ hS N hN h₁ h₂
  have hL : 0 ≤ L := by unfold L; positivity
  have b₁ := pullBound hU hut z ht hs h₁
  have b₂ := pullBound hU hut z ht hs h₂
  rw [← mul_assoc] at b₁ b₂
  have h := hb _ _ _ (pullField hU hut z ht hs hS) (L * N) (mul_nonneg hL hN) b₁ b₂
  rw [pullIntegral z ht (fun x => euclideanSq (S₁ x) + euclideanSq (S₂ x))]
  exact (mul_le_mul_of_nonneg_left h (pow_pos ht d).le).trans_eq (by ring)

end QSH.CaccioppoliResponse
