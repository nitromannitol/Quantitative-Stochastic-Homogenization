import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma108
import QuantitativeStochasticHomogenization.Ch08.Sec02.NecasCube
import QuantitativeStochasticHomogenization.Ch08.Sec02.Lemma86
import QuantitativeStochasticHomogenization.Ch08.Sec02.StochasticInput
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331MeyersDomainScaling
import QuantitativeStochasticHomogenization.Ch11.Sec05.Rescaling

/-!
# Local form of Lemma 10.8

Use the printed periodic decomposition in an interior cube. Bound (10.33) by
the Nečas inequality on the unit cube after dilation. In (10.34) insert a
cutoff equal to one on the support of the outer cutoff. Both estimates then
use only the dual norm of zero-boundary tests on the interior cube.
-/

open MeasureTheory Filter Set
open scoped ENNReal Pointwise
noncomputable section
namespace QSH
namespace CaccioppoliResponse

variable {d : ℕ} {Λ : ℝ}

private theorem necas_three [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Vec d → ℝ) (G : Vec d → Vec d), H1 (triadicCube d 1) u G →
      ENNReal.ofReal (scalarRms volume (triadicCube d 1)
        (fun x => u x - ⨍ y in triadicCube d 1, u y)) ≤
      ENNReal.ofReal C * vectorNegativeSobolevOneNorm 2 (triadicCube d 1) G := by
  obtain ⟨C, hC, hn⟩ := necas_triadicCube_zero (d := d)
  refine ⟨C, hC, fun u G hu => ?_⟩
  have h3 : (0 : ℝ) < 3 := by norm_num
  have him : (3 : ℝ) • triadicCube d 0 = triadicCube d 1 := by
    simpa only [inv_inv, triadicCube_eq_cube, pow_one] using
      (inv_smul_triadicCube_zero_eq_cube (d := d) (inv_pos.2 h3))
  have hpre : {y : Vec d | (3 : ℝ) • y ∈ triadicCube d 1} = triadicCube d 0 := by
    ext x
    rw [mem_ofPred_eq, ← him, Set.mem_smul_set_iff_inv_smul_mem₀ h3.ne', inv_smul_smul₀ h3.ne']
  have hv := (H1.comp_smul_left h3 hu).const_mul 3
  rw [hpre] at hv
  simp only [← mul_assoc, mul_inv_cancel₀ h3.ne', one_mul] at hv
  have hvn := hn _ _ hv
  have havg (f : Vec d → ℝ) : ⨍ y in triadicCube d 0, f ((3 : ℝ) • y) =
      ⨍ x in triadicCube d 1, f x := by
    rw [Lemma331MeyersDomain.setAverage_comp_smul h3, him]
  rw [havg u] at hvn
  unfold scalarRms at hvn ⊢
  rw [← havg (fun x => (u x - ⨍ y in triadicCube d 1, u y) ^ 2)]
  refine hvn.trans (mul_le_mul' le_rfl ?_)
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Lemma331MeyersDomain.negativeSobolevOneNorm_preimage_smul_le
    (NeZero.pos d) h3 2 (triadicCube d 1) (fun x => G x i) 0
  rw [hpre] at h
  exact h

/-- A componentwise bound on the dual norm of zero-boundary tests. -/
def DualBound (U : Set (Vec d)) (S : Vec d → Vec d) (H : ℝ) : Prop :=
  ∀ i, negativeSobolevOneNorm 2 U (fun x => S x i) 0 ≤ ENNReal.ofReal H

private theorem DualBound.of_ae {U : Set (Vec d)} {S G : Vec d → Vec d} {H : ℝ}
    (h : DualBound U S H) (he : S =ᵐ[volume.restrict U] G) : DualBound U G H := by
  intro i
  have e : ∀ᵐ x ∂(volume.restrict U), S x i = G x i :=
    he.mono fun x hx => congrFun hx i
  rw [← negativeSobolevOneNorm_congr_ae_zero e]
  exact h i

private theorem DualBound.sum {U : Set (Vec d)} {S : Vec d → Vec d} {H : ℝ}
    (h : DualBound U S H) :
    vectorNegativeSobolevOneNorm 2 U S ≤ ENNReal.ofReal (d * H) := by
  calc
    _ ≤ ∑ _i : Fin d, ENNReal.ofReal H := Finset.sum_le_sum fun i _ => h i
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

private theorem exists_outer_comparison [NeZero d] :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (S : Vec d → Vec d), MemLp S 2 (volume.restrict (triadicCube d 1)) →
      ∀ H : ℝ, 0 ≤ H → DualBound (triadicCube d 1) S H →
      periodicNegNorm ((3 : ℝ) ^ 1) (fun x => lemma108EtaOuter d 1 x • S x) ≤
        (2 + Real.sqrt d * lemma108EtaOuterGradConst d) * (A * H) := by
  let χ := cubeCutoff d 1 (4 / 5) (9 / 10)
  let M := cubeCutoffGradConst d (4 / 5) (9 / 10) / (3 : ℝ) ^ 1
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ := cubeCutoff_smooth (by norm_num) (by norm_num)
  have hχc : HasCompactSupport χ := cubeCutoff_hasCompactSupport (by norm_num) (by norm_num)
  have hχU : tsupport χ ⊆ triadicCube d 1 := by
    rw [triadicCube_eq_cube, ← one_mul ((3 : ℝ) ^ 1)]
    exact tsupport_cubeCutoff_subset_cube (by norm_num) (by norm_num) (by norm_num)
  have hχ1 : ∀ x, |χ x| ≤ 1 := fun x => by
    rw [← Real.norm_eq_abs]; exact abs_cubeCutoff_le_one x
  have hM : ∀ j x, |coordinateDerivative j χ x| ≤ M :=
    abs_coordinateDerivative_cubeCutoff_le (by norm_num) (by norm_num)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  let A := (d : ℝ) * (1 + d * (1 + 3 * M))
  refine ⟨A, by unfold A; positivity, fun S hS H hH hD => ?_⟩
  let F : Vec d → Vec d := fun x => χ x • S x
  have hF : MemLp F 2 (volume.restrict (triadicCube d 1)) :=
    memLp_smul_vec hχ.continuous (fun x => abs_cubeCutoff_le_one x) hS
  have he : (fun x => lemma108EtaOuter d 1 x • S x) =
      (fun x => lemma108EtaOuter d 1 x • F x) := by
    funext x
    by_cases hx : x ∈ tsupport (lemma108EtaOuter d 1)
    · have h1 : χ x = 1 := cubeCutoff_eq_one_of_forall_abs_le (by norm_num) (by norm_num)
        (abs_le_of_mem_tsupport_cubeCutoff (by norm_num : (0 : ℝ) < 7 / 10)
          (by norm_num : (7 : ℝ) / 10 < 4 / 5) hx)
      simp [F, h1]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hb : vectorHatNegativeSobolevNorm (triadicCube d 1) F ≤ ENNReal.ofReal (A * H) := by
    calc
      _ ≤ ∑ _i : Fin d, ENNReal.ofReal (H * (1 + d * (1 + 3 * M))) :=
        Finset.sum_le_sum fun i _ =>
          hatNegativeSobolevNorm_cutoff_mul_three hχ hχc hχU hχ1 hM0 hM (hS.eval i) hH (hD i)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        unfold A
        congr 1
        ring
  rw [triadicCube_eq_cube] at hF hb
  rw [he]
  refine (lemma108_periodic_of_hat (NeZero.pos d) 1 hF ENNReal.toReal_nonneg
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb)).symm).trans ?_
  have hK := lemma108EtaOuterGradConst_nonneg d
  have hA : 0 ≤ A := by unfold A; positivity
  exact mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hA hH))) (by positivity)

/-- Uniform control on the inner cube by a common upper bound for the
ordinary negative Sobolev norms of both fields on the outer cube. -/
theorem exists_reference_bound [NeZero d] (Λ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : GeneralCoefficientField d Λ) (S₁ S₂ : Vec d → Vec d),
      a.IsResponseField (triadicCube d 1) S₁ S₂ → ∀ H : ℝ, 0 ≤ H →
      DualBound (triadicCube d 1) S₁ H → DualBound (triadicCube d 1) S₂ H →
      ∫ x in triadicCube d 0, (euclideanSq (S₁ x) + euclideanSq (S₂ x)) ≤ K * H ^ 2 := by
  obtain ⟨C, hC, hosc⟩ := necas_three (d := d)
  obtain ⟨A, hA, hper⟩ := exists_outer_comparison (d := d)
  let K := lemma108KE d Λ C * (volume.real (triadicCube d 1) / (3 : ℝ) ^ 2 * (d + A) ^ 2)
  have hk := lemma108KE_nonneg d Λ C
  refine ⟨K, by unfold K; positivity, fun a S₁ S₂ hS H hH h₁ h₂ => ?_⟩
  have ho : ∀ (u : Vec d → ℝ) (G : Vec d → Vec d), H1 (triadicCube d 1) u G →
      S₁ =ᵐ[volume.restrict (triadicCube d 1)] G →
      scalarRms volume (triadicCube d 1)
        (fun x => u x - ⨍ y in triadicCube d 1, u y) ≤ C * (d * H) := by
    intro u G hu he
    have h := (hosc u G hu).trans (mul_le_mul' le_rfl (h₁.of_ae he).sum)
    rw [← ENNReal.ofReal_mul hC] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  have hp := hper S₂ hS.2.1.1 H hH h₂
  have hη := (lemma108Eta_smooth (d := d) 1).continuous
  have hi := (integrable_euclideanSq_of_memLp
    (memLp_smul_vec hη (lemma108Eta_norm_le_one 1) hS.1.1)).add
    (integrable_euclideanSq_of_memLp
      (memLp_smul_vec hη (lemma108Eta_norm_le_one 1) hS.2.1.1))
  have hs : triadicCube d 0 ⊆ triadicCube d 1 := by
    rw [triadicCube_eq_cube, triadicCube_eq_cube]
    exact cube_zero_mono (by norm_num)
  have e : ∫ x in triadicCube d 0, (euclideanSq (S₁ x) + euclideanSq (S₂ x)) =
      ∫ x in triadicCube d 0, (euclideanSq (lemma108Eta d 1 x • S₁ x) +
        euclideanSq (lemma108Eta d 1 x • S₂ x)) := by
    refine setIntegral_congr_fun (isOpen_triadicCube 0).measurableSet fun x hx => ?_
    have h1 : lemma108Eta d 1 x = 1 := lemma108Eta_eq_one_on_triadicCube 0 hx
    simp only [h1, one_smul]
  rw [e]
  refine (setIntegral_mono_set hi (Eventually.of_forall fun x =>
    add_nonneg (euclideanSq_nonneg _) (euclideanSq_nonneg _)) hs.eventuallyLE).trans ?_
  unfold K
  rw [triadicCube_eq_cube] at hS ho ⊢
  refine (lemma108_energy_of_local_bounds a 1 (C₁₃ := C) (mul_nonneg (Nat.cast_nonneg d) hH)
    (mul_nonneg hA hH) hS ho hp).trans_eq ?_
  ring

end CaccioppoliResponse
end QSH
