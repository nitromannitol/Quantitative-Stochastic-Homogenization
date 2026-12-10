import QuantitativeStochasticHomogenization.Ch08.Sec04.Statements
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricPolynomialInputs
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricAffineImprovement
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricGrowthFlatness
import QuantitativeStochasticHomogenization.Ch08.Sec03.Lemma811
import QuantitativeStochasticHomogenization.Ch08.Sec03.Remark88

/-!
# Tools for the parabolic (3.48): the spaces `A(Q_R)` and `A_k(Q_∞)`

Armstrong–Kuusi–Mourrat, Section 8.4, Theorem 8.12, whose proof is that of Theorem 3.8 with balls
replaced by parabolic cylinders (AKM.txt 19812-19815). This file collects the facts which the
transposed proof of (3.48) (`Implication348.lean`) uses, the parabolic copies of those of
`Ch03/Sec03/Implication348.lean`:

* `A(Q_R)` is a vector space and decreases in `R` (`IsCaloricCylinder.mono`, `.add`, `.const_mul`,
  `.sub`): restrictions and multiples are the library's `PDE.Parabolic.NashLower.restrictParH1`
  (with `isParabolicSolution_restrict`) and `PDE.Parabolic.NashLower.smulParH1`; sums are
  `parH1Add`;
* `A_k(Q_∞)` is closed under finite sums (`sum_mem_caloricGrowthSpace`; it contains `0` by
  `zero_mem_caloricGrowthSpace`);
* normalized norms of multiples and finite sums on a general measure space.

The parabolic (3.27) is in `ParabolicPolyGrowth.lean`.
-/

open MeasureTheory Filter Set Topology
open PDE.Parabolic.NashLower (restrictParH1 smulParH1)

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Normalized norms on a general measure space -/

section ScalarRms

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {U : Set X}

theorem scalarRms_const_mul_gen (U : Set X) (f : X → ℝ) (c : ℝ) :
    scalarRms μ U (fun x => c * f x) = |c| * scalarRms μ U f := by
  show Real.sqrt (⨍ x in U, (c * f x) ^ 2 ∂μ) = |c| * Real.sqrt (⨍ x in U, f x ^ 2 ∂μ)
  have h : (fun x => (c * f x) ^ 2) = fun x => c ^ 2 * f x ^ 2 := by
    funext x
    ring
  rw [h, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, integral_const_mul,
    show (μ.real U)⁻¹ * (c ^ 2 * ∫ x in U, f x ^ 2 ∂μ) =
      c ^ 2 * ((μ.real U)⁻¹ * ∫ x in U, f x ^ 2 ∂μ) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem scalarRms_finset_sum_le_gen {ι : Type*} (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i, MemLp (f i) 2 (μ.restrict U)) (c : ι → ℝ) :
    scalarRms μ U (fun x => ∑ i ∈ s, c i * f i x) ≤ ∑ i ∈ s, |c i| * scalarRms μ U (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : scalarRms μ U (fun _ => (0 : ℝ)) = 0 := by unfold scalarRms; simp
    simpa using h.le
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have h1 : MemLp (fun x => c i * f i x) 2 (μ.restrict U) := (hf i).const_mul (c i)
    have h2 : MemLp (fun x => ∑ j ∈ s, c j * f j x) 2 (μ.restrict U) :=
      memLp_finsetSum s fun j _ => (hf j).const_mul (c j)
    refine (scalarRms_add_le_of_memLp h1 h2).trans (add_le_add ?_ ih)
    rw [scalarRms_const_mul_gen]

theorem scalarRms_le_add_of_sub_gen {f g : X → ℝ} (hf : MemLp f 2 (μ.restrict U))
    (hg : MemLp g 2 (μ.restrict U)) :
    scalarRms μ U g ≤ scalarRms μ U f + scalarRms μ U (fun x => f x - g x) := by
  have h := scalarRms_sub_le_of_memLp (f := f) (g := fun x => f x - g x) hf (hf.sub hg)
  have e : (fun x => f x - (f x - g x)) = g := by funext x; ring
  rwa [e] at h

end ScalarRms

/-! ## Operations on `H¹_par` -/

section ParH1

variable {U : Set (Vec d)} {I : Set ℝ}

private theorem ae_slice_locallyIntegrable (hU : MeasurableSet U) {g : Vec d × ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (U ×ˢ I))) :
    ∀ᵐ t ∂(volume.restrict I), LocallyIntegrable (PDE.parSlice g t) (volume.restrict U) := by
  filter_upwards [PDE.Parabolic.Energy.ae_slice_memLp hU hg] with t ht
  exact ((memLp_indicator_iff_restrict hU).1 ht).locallyIntegrable (by norm_num)

private theorem integrableOn_slice_mul (hU : MeasurableSet U) (w : PDE.ParH1Function U I) {t : ℝ}
    (ht : t ∈ I) {ψ : Vec d → ℝ} (hψ : PDE.IsL2c U ψ) :
    IntegrableOn (fun x => w.toFun (x, t) * ψ x) U := by
  obtain ⟨hψL2, K, hK, hKU, hψ0⟩ := hψ
  have hψK : MemLp ψ 2 (volume.restrict K) :=
    hψL2.mono_measure (Measure.restrict_mono hKU le_rfl)
  have hwK : IntegrableOn (fun x : Vec d => w.toFun (x, t) * ψ x) K :=
    PDE.integrableOn_mul_of_memL2On (w.sliceL2loc t ht K hK hKU) hψK
  exact hwK.of_forall_sdiff_eq_zero hU (fun x hx => by simp [hψ0 x hx.2])

/-- The sum of two elements of `H¹_par(I × U)`. -/
def parH1Add (hU : MeasurableSet U) (u v : PDE.ParH1Function U I) : PDE.ParH1Function U I where
  toFun z := u.toFun z + v.toFun z
  grad z := u.grad z + v.grad z
  memL2 := u.memL2.add v.memL2
  gradMemL2 i := (u.gradMemL2 i).add (v.gradMemL2 i)
  sliceWeakGradient := by
    filter_upwards [u.sliceWeakGradient, v.sliceWeakGradient,
      ae_slice_locallyIntegrable hU u.memL2, ae_slice_locallyIntegrable hU v.memL2,
      ae_all_iff.2 fun i => ae_slice_locallyIntegrable hU (u.gradMemL2 i),
      ae_all_iff.2 fun i => ae_slice_locallyIntegrable hU (v.gradMemL2 i)]
      with t h1 h2 h3 h4 h5 h6
    exact h1.add h2 h3 h4 h5 h6
  sliceL2loc t ht K hK hKU := (u.sliceL2loc t ht K hK hKU).add (v.sliceL2loc t ht K hK hKU)
  weakCont ψ hψ := by
    refine ((u.weakCont ψ hψ).add (v.weakCont ψ hψ)).congr fun t ht => ?_
    show ∫ x in U, (u.toFun (x, t) + v.toFun (x, t)) * ψ x =
      (∫ x in U, u.toFun (x, t) * ψ x) + ∫ x in U, v.toFun (x, t) * ψ x
    rw [← integral_add (integrableOn_slice_mul hU u ht hψ) (integrableOn_slice_mul hU v ht hψ)]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)

end ParH1

/-! ## Weak solutions under these operations -/

section Solutions

variable {Λ : ℝ} {a : CoefficientField d Λ} {U : Set (Vec d)} {I : Set ℝ}

private theorem dot_mulVec_add_zero (M : Mat d) (g h w : Vec d) :
    dot (M.mulVec (g + h) + 0) w = dot (M.mulVec g + 0) w + dot (M.mulVec h + 0) w := by
  simp only [Matrix.mulVec_add, dot, Pi.add_apply, Pi.zero_apply, add_zero, add_mul,
    Finset.sum_add_distrib]

private theorem dot_mulVec_smul_zero (M : Mat d) (c : ℝ) (g w : Vec d) :
    dot (M.mulVec (c • g) + 0) w = c * dot (M.mulVec g + 0) w := by
  simp only [Matrix.mulVec_smul, dot, Pi.add_apply, Pi.zero_apply, add_zero, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem isParabolicSolution_parH1Add (hU : MeasurableSet U) {u v : PDE.ParH1Function U I}
    (hu : IsParabolicSolution a U I u (fun _ => 0))
    (hv : IsParabolicSolution a U I v (fun _ => 0)) :
    IsParabolicSolution a U I (parH1Add hU u v) (fun _ => 0) := by
  intro φ
  obtain ⟨hu1, hu2⟩ := hu φ
  obtain ⟨hv1, hv2⟩ := hv φ
  have hpt : (fun z => -((parH1Add hU u v).toFun z * PDE.parTimeDeriv φ.toFun z) +
      dot ((a z.1).mulVec ((parH1Add hU u v).grad z) + 0)
        (PDE.parSpaceGrad φ.toFun z)) =
      fun z => (-(u.toFun z * PDE.parTimeDeriv φ.toFun z) +
        dot ((a z.1).mulVec (u.grad z) + 0) (PDE.parSpaceGrad φ.toFun z)) +
        (-(v.toFun z * PDE.parTimeDeriv φ.toFun z) +
        dot ((a z.1).mulVec (v.grad z) + 0)
          (PDE.parSpaceGrad φ.toFun z)) := by
    funext z
    show -((u.toFun z + v.toFun z) * _) + dot ((a z.1).mulVec (u.grad z + v.grad z) + 0) _ = _
    rw [dot_mulVec_add_zero]
    ring
  refine ⟨?_, ?_⟩
  · show IntegrableOn (fun z => -((parH1Add hU u v).toFun z * PDE.parTimeDeriv φ.toFun z) +
      dot ((a z.1).mulVec ((parH1Add hU u v).grad z) + 0)
        (PDE.parSpaceGrad φ.toFun z)) (U ×ˢ I)
    rw [hpt]
    exact Integrable.add hu1 hv1
  · show ∫ z in U ×ˢ I, (fun z => -((parH1Add hU u v).toFun z * PDE.parTimeDeriv φ.toFun z) +
      dot ((a z.1).mulVec ((parH1Add hU u v).grad z) + 0)
        (PDE.parSpaceGrad φ.toFun z)) z = 0
    rw [hpt, integral_add hu1 hv1, hu2, hv2, add_zero]

theorem isParabolicSolution_smulParH1 (c : ℝ) {u : PDE.ParH1Function U I}
    (hu : IsParabolicSolution a U I u (fun _ => 0)) :
    IsParabolicSolution a U I (smulParH1 c u) (fun _ => 0) := by
  intro φ
  obtain ⟨hu1, hu2⟩ := hu φ
  have hpt : (fun z => -((smulParH1 c u).toFun z * PDE.parTimeDeriv φ.toFun z) +
      dot ((a z.1).mulVec ((smulParH1 c u).grad z) + 0)
        (PDE.parSpaceGrad φ.toFun z)) =
      fun z => c * (-(u.toFun z * PDE.parTimeDeriv φ.toFun z) +
        dot ((a z.1).mulVec (u.grad z) + 0)
          (PDE.parSpaceGrad φ.toFun z)) := by
    funext z
    show -(c * u.toFun z * _) + dot ((a z.1).mulVec (c • u.grad z) + 0) _ = _
    rw [dot_mulVec_smul_zero]
    ring
  refine ⟨?_, ?_⟩
  · show IntegrableOn (fun z => -((smulParH1 c u).toFun z * PDE.parTimeDeriv φ.toFun z) +
      dot ((a z.1).mulVec ((smulParH1 c u).grad z) + 0)
        (PDE.parSpaceGrad φ.toFun z)) (U ×ˢ I)
    rw [hpt]
    exact hu1.const_mul c
  · show ∫ z in U ×ˢ I, (fun z => -((smulParH1 c u).toFun z * PDE.parTimeDeriv φ.toFun z) +
      dot ((a z.1).mulVec ((smulParH1 c u).grad z) + 0)
        (PDE.parSpaceGrad φ.toFun z)) z = 0
    rw [hpt, integral_const_mul, hu2, mul_zero]

end Solutions

/-! ## The space `A(Q_R)` -/

section CaloricCylinder

variable {Λ : ℝ} {a : CoefficientField d Λ}

private theorem measurableSet_ball_zero_i348 (R : ℝ) : MeasurableSet (ball (0 : Vec d) R) :=
  measurableSet_ball' 0 R

theorem IsCaloricCylinder.memLp {R : ℝ} {u : Vec d × ℝ → ℝ} (hu : IsCaloricCylinder a R u) :
    MemLp u 2 (volume.restrict (parabolicCylinder d R)) := by
  obtain ⟨w, -, hw⟩ := hu
  exact w.memL2.ae_eq hw

theorem IsCaloricCylinder.mono {r R : ℝ} {u : Vec d × ℝ → ℝ} (hu : IsCaloricCylinder a R u)
    (hr : 0 ≤ r) (hrR : r ≤ R) : IsCaloricCylinder a r u := by
  obtain ⟨w, hws, hw⟩ := hu
  have hI : Ioc (-r ^ 2) 0 ⊆ Ioc (-R ^ 2) 0 :=
    Ioc_subset_Ioc_left (neg_le_neg (pow_le_pow_left₀ hr hrR 2))
  refine ⟨restrictParH1 (ball_zero_subset_ball_zero hrR) hI w,
    isParabolicSolution_restrict a _ _ hws, ?_⟩
  exact ae_restrict_of_ae_restrict_of_subset (parabolicCylinder_subset hr hrR) hw

theorem IsCaloricCylinder.add {R : ℝ} {u v : Vec d × ℝ → ℝ} (hu : IsCaloricCylinder a R u)
    (hv : IsCaloricCylinder a R v) : IsCaloricCylinder a R (fun z => u z + v z) := by
  obtain ⟨w₁, hs₁, he₁⟩ := hu
  obtain ⟨w₂, hs₂, he₂⟩ := hv
  refine ⟨parH1Add (measurableSet_ball_zero_i348 R) w₁ w₂,
    isParabolicSolution_parH1Add _ hs₁ hs₂, ?_⟩
  filter_upwards [he₁, he₂] with z h1 h2
  show w₁.toFun z + w₂.toFun z = u z + v z
  rw [h1, h2]

theorem IsCaloricCylinder.const_mul {R : ℝ} {u : Vec d × ℝ → ℝ} (hu : IsCaloricCylinder a R u)
    (c : ℝ) : IsCaloricCylinder a R (fun z => c * u z) := by
  obtain ⟨w, hs, he⟩ := hu
  refine ⟨smulParH1 c w, isParabolicSolution_smulParH1 c hs, ?_⟩
  filter_upwards [he] with z h
  show c * w.toFun z = c * u z
  rw [h]

theorem IsCaloricCylinder.sub {R : ℝ} {u v : Vec d × ℝ → ℝ} (hu : IsCaloricCylinder a R u)
    (hv : IsCaloricCylinder a R v) : IsCaloricCylinder a R (fun z => u z - v z) := by
  have h := hu.add (hv.const_mul (-1))
  convert h using 2 with z
  ring

/-! ## The space `A_k(Q_∞)` -/

theorem add_mem_caloricGrowthSpace {k : ℕ} {φ ψ : Vec d × ℝ → ℝ}
    (hφ : φ ∈ caloricGrowthSpace a k) (hψ : ψ ∈ caloricGrowthSpace a k) :
    (fun z => φ z + ψ z) ∈ caloricGrowthSpace a k := by
  refine ⟨fun R hR => (hφ.1 R hR).add (hψ.1 R hR), ?_⟩
  have hup := hφ.2.add hψ.2
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with r hr
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact scalarRms_add_le_of_memLp (hφ.1 r hr).memLp (hψ.1 r hr).memLp

theorem sum_mem_caloricGrowthSpace {k : ℕ} (s : Finset ℕ) {Φ : ℕ → Vec d × ℝ → ℝ}
    (hΦ : ∀ m ∈ s, Φ m ∈ caloricGrowthSpace a k) :
    (fun z => ∑ m ∈ s, Φ m z) ∈ caloricGrowthSpace a k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_caloricGrowthSpace a k
  | insert m s hm ih =>
    have h := add_mem_caloricGrowthSpace (hΦ m (Finset.mem_insert_self m s))
      (ih fun m' hm' => hΦ m' (Finset.mem_insert_of_mem hm'))
    simpa only [Finset.sum_insert hm] using h

end CaloricCylinder

end QSH
