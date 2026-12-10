import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma316Printed
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma316Measurable
import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma420Steps
import QuantitativeStochasticHomogenization.Ch04.Sec04.CompactTestFluxBound
import QuantitativeStochasticHomogenization.AppB.ExtensionH2C11
import QuantitativeStochasticHomogenization.AppC.InteriorMeyers
import QuantitativeStochasticHomogenization.Ch04.Sec01.EuclideanLipschitz
import QuantitativeStochasticHomogenization.Ch03.Sec02.Lemma34
import QuantitativeStochasticHomogenization.Ch03.Sec03.ScalarRmsCalculus
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38DimensionInduction
import QuantitativeStochasticHomogenization.Ch03.Sec03.QuarterExcessStepReduction
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38Round

/-!
# Lemma 3.16: the bridge between the two forms of `A₁`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Lemma 3.16 (AKM 6925-6969). The printed proof works in the space `A₁` of (3.38). The two parts of
its formalization use two forms of it:
* part A (`Lemma316Printed.lean`): the set `solutionGrowthSpace a 1`, whose elements carry a weak
  gradient and the equation on every ball `B_R` separately;
* part B (`Lemma316Measurable.lean`): the structure `HarmonicA1 a`, with one weak gradient on `ℝ^d`.

`HarmonicA1.potential_mem_solutionGrowthSpace` (Lemma415Energy) passes from the second to the
first. Here is the converse, `exists_harmonicA1_of_mem_solutionGrowthSpace`: the weak gradients on
the balls are glued into one (`exists_hasWeakGradient_univ_of_mem_solutionGrowthSpace`), which
agrees with each of them almost everywhere on its ball (uniqueness of weak gradients), and the
equation on every ball gives the equation on `ℝ^d`, since a test has compact support
(`hasWeakDivergence_univ_of_ball`).

Also the two points of the printed S3 (AKM 6944-6951) that part A leaves:
* the linearity of `ξ ↦ ξ + ∇φ_ξ` ("isomorphism", 6945-6946): `IsSlopeCorrected.add_smul`, a
  combination of correctors is a corrector for the combination of slopes (with the uniqueness
  `IsSlopeCorrected.ae_eq_add_const`, the gradients are then linear almost everywhere);
* the statement's sublinearity with the mean subtracted, `r⁻¹ ‖φ_ξ − (φ_ξ)_{B_r}‖_{L̲²(B_r)} → 0`:
  `IsSlopeCorrected.tendsto_sub_average`, from the version without the mean (the mean minimizes).
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- A weak divergence that vanishes on every ball `B_R(0)` vanishes on `ℝ^d`: a test has compact
support, which lies in some ball. -/
theorem hasWeakDivergence_univ_of_ball {F : Vec d → Vec d}
    (h : ∀ R : ℝ, 0 < R → HasWeakDivergence (ball 0 R) F fun _ => 0) :
    HasWeakDivergence Set.univ F fun _ => 0 := by
  refine ⟨fun i => ?_, integrableOn_zero.locallyIntegrableOn, fun φ hφ => ?_⟩
  · refine (locallyIntegrable_iff.mpr fun K hK => ?_).locallyIntegrableOn _
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    have hsub : K ⊆ ball 0 (((d : ℝ) + 1) * max R 0 + 1) := fun x hx => by
      have h1 : ‖x‖ ≤ max R 0 := by
        have := hR hx
        rw [Metric.mem_closedBall, dist_zero_right] at this
        exact this.trans (le_max_left _ _)
      have h2 := euclideanNorm_le_dimension_mul_norm x
      show euclideanNorm (x - 0) < ((d : ℝ) + 1) * max R 0 + 1
      rw [sub_zero]
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)
      linarith
    exact ((h _ (by positivity)).1 i).integrableOn_compact_subset hsub hK
  · obtain ⟨R, hR⟩ := hφ.2.1.isCompact.isBounded.subset_closedBall 0
    set R' : ℝ := ((d : ℝ) + 1) * max R 0 + 1 with hR'
    have hsub : tsupport φ ⊆ ball 0 R' := fun x hx => by
      have h1 : ‖x‖ ≤ max R 0 := by
        have := hR hx
        rw [Metric.mem_closedBall, dist_zero_right] at this
        exact this.trans (le_max_left _ _)
      have h2 := euclideanNorm_le_dimension_mul_norm x
      show euclideanNorm (x - 0) < R'
      rw [sub_zero, hR']
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)
      linarith
    have h1 := (h R' (by positivity)).2.2 φ ⟨hφ.1, hφ.2.1, hsub⟩
    have e : ∀ W : Set (Vec d), tsupport φ ⊆ W →
        ∫ x in W, dot (F x) (gradient φ x) = ∫ x, dot (F x) (gradient φ x) := fun W hW => by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have hx' : x ∉ tsupport φ := fun h => hx (hW h)
      unfold dot gradient
      exact Finset.sum_eq_zero fun k _ => by
        rw [coordinateDerivative_eq_zero_of_notMem_tsupport hx' k, mul_zero]
    rw [e _ (subset_univ _), ← e _ hsub, h1]
    simp

/-- **The bridge**: every element of the space `A₁` of (3.38) in the form `solutionGrowthSpace a 1`
is the potential of an element of `A₁` in the form `HarmonicA1 a`. -/
theorem exists_harmonicA1_of_mem_solutionGrowthSpace {a : CoefficientField d Λ}
    {u : Vec d → ℝ} (hu : u ∈ solutionGrowthSpace a 1) :
    ∃ w : HarmonicA1 a, w.potential = u := by
  obtain ⟨G, hG⟩ := exists_hasWeakGradient_univ_of_mem_solutionGrowthSpace hu
  have hloc : ∀ R : ℝ, 0 < R →
      (∀ i, MemLp (fun x => G x i) 2 (volume.restrict (ball 0 R))) ∧
        HasWeakDivergence (ball 0 R) (fun x => (a x).mulVec (G x)) fun _ => 0 := by
    intro R hR
    obtain ⟨-, g, hg2, hgw, hdiv⟩ := hu.1 R hR
    have hae : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ ball 0 R → G x = g x :=
      HasWeakGradient.ae_eq (isOpen_ball 0 R) (hasWeakGradient_mono (subset_univ _) hG) hgw
    have hae' : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) R)), g x = G x :=
      (ae_restrict_iff' (measurableSet_ball' 0 R)).2 (hae.mono fun x hx hxR => (hx hxR).symm)
    refine ⟨fun i => (hg2 i).ae_eq (hae'.mono fun x hx => by simp only [hx]), ?_⟩
    refine ⟨fun i => locallyIntegrableOn_congr_ae (isOpen_ball 0 R) (hdiv.1 i) ?_, hdiv.2.1,
      fun ψ hψ => ?_⟩
    · filter_upwards [hae'] with x hx
      rw [hx]
    · rw [← hdiv.2.2 ψ hψ]
      refine integral_congr_ae ?_
      filter_upwards [hae'] with x hx
      rw [hx]
  refine ⟨⟨u, G, hG, fun R hR => ⟨(hu.1 R hR).1, memLp_euclideanNorm_of_coord (hloc R hR).1⟩,
    hasWeakDivergence_univ_of_ball fun R hR => (hloc R hR).2, ?_⟩, rfl⟩
  refine hu.2.congr fun r => ?_
  have e : (fun x => |u x| ^ 2) = fun x => u x ^ 2 := funext fun x => sq_abs _
  rw [e, zpow_neg, zpow_ofNat]
  rfl

/-! ## The leftovers of S3 -/

theorem dot_add_smul (ξ η x : Vec d) (c : ℝ) : dot (ξ + c • η) x = dot ξ x + c * dot η x := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc]

/-- **Linearity of the correctors** (AKM 6945-6946): if `u` corrects the slope `ξ` and `v` the
slope `η`, then `u + c v` corrects the slope `ξ + c η`. -/
theorem IsSlopeCorrected.add_smul {a : CoefficientField d Λ} {ξ η : Vec d} {u v : Vec d → ℝ}
    (hu : IsSlopeCorrected a ξ u) (hv : IsSlopeCorrected a η v) (c : ℝ) :
    IsSlopeCorrected a (ξ + c • η) (fun x => u x + c * v x) := by
  refine ⟨add_mem_solutionGrowthSpace hu.1 (smul_mem_solutionGrowthSpace c hv.1), ?_⟩
  have hup := hu.2.add (hv.2.const_mul |c|)
  rw [mul_zero, add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with r hr
    exact mul_nonneg (inv_nonneg.mpr hr) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with r hr
    have e : (fun x => u x + c * v x - dot (ξ + c • η) x) =
        fun x => (u x - dot ξ x) + c * (v x - dot η x) := funext fun x => by
      rw [dot_add_smul]
      ring
    have hu2 := (memLp_ball_of_mem_solutionGrowthSpace hu.1 0 r).sub (memLp_dot_ball ξ r)
    have hv2 := ((memLp_ball_of_mem_solutionGrowthSpace hv.1 0 r).sub
      (memLp_dot_ball η r)).const_mul c
    rw [e]
    calc r⁻¹ * scalarRms volume (ball 0 r) (fun x => (u x - dot ξ x) + c * (v x - dot η x))
        ≤ r⁻¹ * (scalarRms volume (ball 0 r) (fun x => u x - dot ξ x) +
            scalarRms volume (ball 0 r) (fun x => c * (v x - dot η x))) :=
          mul_le_mul_of_nonneg_left (scalarRms_add_le hu2 hv2) (inv_nonneg.mpr hr.le)
      _ = _ := by
          rw [scalarRms_const_mul]
          ring

/-- **The sublinearity with the mean subtracted**: `r⁻¹ ‖φ_ξ − (φ_ξ)_{B_r}‖_{L̲²(B_r)} → 0`, from
`r⁻¹ ‖φ_ξ‖_{L̲²(B_r)} → 0`, since the mean minimizes `m ↦ ‖φ_ξ − m‖_{L̲²(B_r)}`. -/
theorem IsSlopeCorrected.tendsto_sub_average {a : CoefficientField d Λ} {ξ : Vec d}
    {u : Vec d → ℝ} (hu : IsSlopeCorrected a ξ u) :
    Tendsto (fun r : ℝ => r⁻¹ * scalarRms volume (ball 0 r)
      (fun x => (u x - dot ξ x) - ⨍ y in ball 0 r, (u y - dot ξ y))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu.2 ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with r hr
    exact mul_nonneg (inv_nonneg.mpr hr) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with r hr
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hr.le)
    have hm : MemLp (fun x => u x - dot ξ x) 2 (volume.restrict (ball 0 r)) :=
      (memLp_ball_of_mem_solutionGrowthSpace hu.1 0 r).sub (memLp_dot_ball ξ r)
    have h := scalarRms_sub_setAverage_le_sub_const (volume_ball_ne_top' 0 r) hm 0
    simpa only [sub_zero] using h

end QSH
