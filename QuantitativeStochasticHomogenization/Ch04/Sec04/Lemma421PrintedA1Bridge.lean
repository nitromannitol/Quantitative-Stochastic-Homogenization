import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma420Steps
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakCongruence

/-!
# Elements of `A_1` from the solution space of Theorem 3.8

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Lemma 4.21, Steps 4 and 6. Theorem 3.8 (iii)₁ gives the functions `u_j` of Step 4 as elements of
`solutionGrowthSpace a 1` (solutions on every ball with growth `o(|x|²)`); the conclusion (4.91) is
about `A₁` = `HarmonicA1 a`. These are the same objects: an element of `solutionGrowthSpace a 1`
has a weak gradient on `ℝ^d` (`exists_hasWeakGradient_univ_of_mem_solutionGrowthSpace`), which
agrees on each ball with the weak gradient there, and the equation and the growth condition hold on
`ℝ^d` (`HarmonicA1.ofMem`).
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

private theorem euclideanNorm_le_card_mul_norm_a1 (v : Vec d) : euclideanNorm v ≤ d * ‖v‖ := by
  have h0 : 0 ≤ ∑ i, |v i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have h1 : euclideanNorm v ≤ ∑ i, |v i| := by
    unfold euclideanNorm euclideanSq dot
    rw [← Real.sqrt_sq h0]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i, v i * v i = ∑ i, |v i| ^ 2 := Finset.sum_congr rfl fun i _ => by rw [sq_abs, sq]
      _ ≤ (∑ i, |v i|) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _
  refine h1.trans ?_
  calc ∑ i, |v i| ≤ ∑ _i : Fin d, ‖v‖ :=
        Finset.sum_le_sum fun i _ => by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v i
    _ = d * ‖v‖ := by simp

/-- The data of an element of `solutionGrowthSpace a 1` on `ℝ^d`: a weak gradient on `ℝ^d` which
agrees on each ball with every weak gradient there, and which is the gradient of a solution on
`ℝ^d`. -/
theorem exists_grad_of_mem_solutionGrowthSpace {a : CoefficientField d Λ} {k : ℕ}
    {u : Vec d → ℝ} (hu : u ∈ solutionGrowthSpace a k) :
    ∃ G : Vec d → Vec d, HasWeakGradient univ u G ∧
      (∀ R : ℝ, 0 < R → ∀ g : Vec d → Vec d, HasWeakGradient (ball 0 R) u g →
        G =ᵐ[volume.restrict (ball 0 R)] g) ∧
      (∀ R : ℝ, 0 < R → ∀ i, MemLp (fun x => G x i) 2 (volume.restrict (ball 0 R))) ∧
      HasWeakDivergence univ (fun x => (a x).mulVec (G x)) (fun _ => 0) := by
  obtain ⟨G, hG⟩ := exists_hasWeakGradient_univ_of_mem_solutionGrowthSpace hu
  have hae : ∀ R : ℝ, 0 < R → ∀ g : Vec d → Vec d, HasWeakGradient (ball 0 R) u g →
      G =ᵐ[volume.restrict (ball 0 R)] g := fun R _ g hg =>
    hasWeakGradient_ae_eq_of_isOpen (isOpen_ball 0 R) (hasWeakGradient_mono (subset_univ _) hG) hg
  have hL : ∀ R : ℝ, 0 < R → ∀ i, MemLp (fun x => G x i) 2 (volume.restrict (ball 0 R)) := by
    intro R hR i
    obtain ⟨-, g, hgL, hgw, -⟩ := hu.1 R hR
    refine (hgL i).ae_eq ?_
    filter_upwards [hae R hR g hgw] with x hx
    rw [hx]
  refine ⟨G, hG, hae, hL, ?_⟩
  -- the equation on each ball, transported to `G`
  have hdivR : ∀ R : ℝ, 0 < R →
      HasWeakDivergence (ball 0 R) (fun x => (a x).mulVec (G x)) (fun _ => 0) := by
    intro R hR
    obtain ⟨-, g, -, hgw, hdiv⟩ := hu.1 R hR
    have hF : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) R)),
        (a x).mulVec (g x) = (a x).mulVec (G x) := by
      filter_upwards [hae R hR g hgw] with x hx
      rw [hx]
    refine ⟨fun i => locallyIntegrableOn_congr_ae (isOpen_ball 0 R) (hdiv.1 i) ?_, hdiv.2.1,
      fun ψ hψ => ?_⟩
    · filter_upwards [hF] with x hx
      rw [hx]
    · rw [← hdiv.2.2 ψ hψ]
      refine integral_congr_ae ?_
      filter_upwards [hF] with x hx
      rw [hx]
  refine ⟨fun i => ?_, locallyIntegrableOn_const 0, fun ψ hψ => ?_⟩
  · rw [locallyIntegrableOn_univ]
    intro x
    have hR : 0 < euclideanNorm x + 1 := by
      have := euclideanNorm_nonneg' x
      linarith
    obtain ⟨hloc, -, -⟩ := hdivR _ hR
    have hx : x ∈ ball (0 : Vec d) (euclideanNorm x + 1) := by
      rw [mem_ball_zero_iff']
      linarith
    have h := hloc i x hx
    rwa [(isOpen_ball 0 _).nhdsWithin_eq hx] at h
  · obtain ⟨R, hR, hK⟩ := exists_ball_of_isCompact hψ.2.1.isCompact
    have htest : IsSpatialTest (ball 0 R) ψ := ⟨hψ.1, hψ.2.1, hK⟩
    have h1 := (hdivR R hR).2.2 ψ htest
    simp only [zero_mul, integral_zero, neg_zero] at h1 ⊢
    rw [Measure.restrict_univ, ← h1]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hx' : x ∉ tsupport ψ := fun h => hx (hK h)
    unfold dot gradient
    exact Finset.sum_eq_zero fun k _ => by
      rw [coordinateDerivative_eq_zero_of_notMem_tsupport hx' k, mul_zero]

/-- **An element of `solutionGrowthSpace a 1` as an element of `A₁`**, with its weak gradient on
`ℝ^d` (`exists_grad_of_mem_solutionGrowthSpace`). -/
def HarmonicA1.ofMem {a : CoefficientField d Λ} {u : Vec d → ℝ}
    (hu : u ∈ solutionGrowthSpace a 1) : HarmonicA1 a where
  potential := u
  grad := (exists_grad_of_mem_solutionGrowthSpace hu).choose
  weak_gradient := (exists_grad_of_mem_solutionGrowthSpace hu).choose_spec.1
  local_energy := fun R hR => by
    have hL := (exists_grad_of_mem_solutionGrowthSpace hu).choose_spec.2.2.1 R hR
    have hG : MemLp (exists_grad_of_mem_solutionGrowthSpace hu).choose 2
        (volume.restrict (ball 0 R)) := memLp_pi_iff.mpr hL
    refine ⟨(hu.1 R hR).1, ?_⟩
    refine (hG.norm.const_mul (d : ℝ)).of_le
      (continuous_euclideanNorm_vec.comp_aestronglyMeasurable hG.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (euclideanNorm_nonneg' _),
      abs_of_nonneg (by positivity)]
    exact euclideanNorm_le_card_mul_norm_a1 _
  harmonic := (exists_grad_of_mem_solutionGrowthSpace hu).choose_spec.2.2.2
  growth := by
    refine hu.2.congr' (Eventually.of_forall fun R => ?_)
    simp only [scalarRms, sq_abs, zpow_neg, zpow_ofNat]

@[simp] theorem HarmonicA1.ofMem_potential {a : CoefficientField d Λ} {u : Vec d → ℝ}
    (hu : u ∈ solutionGrowthSpace a 1) : (HarmonicA1.ofMem hu).potential = u := rfl

/-- The gradient of `HarmonicA1.ofMem` agrees on each ball with every weak gradient there. -/
theorem HarmonicA1.ofMem_grad_ae {a : CoefficientField d Λ} {u : Vec d → ℝ}
    (hu : u ∈ solutionGrowthSpace a 1) {R : ℝ} (hR : 0 < R) {g : Vec d → Vec d}
    (hg : HasWeakGradient (ball 0 R) u g) :
    (HarmonicA1.ofMem hu).grad =ᵐ[volume.restrict (ball 0 R)] g :=
  (exists_grad_of_mem_solutionGrowthSpace hu).choose_spec.2.1 R hR g hg

end QSH
