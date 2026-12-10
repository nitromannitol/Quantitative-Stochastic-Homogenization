import QuantitativeStochasticHomogenization.Ch03.Sec03.Implication348

/-!
# Lemma 3.9: the spaces `A[p]` and `A_k[p]`

Armstrong–Kuusi–Mourrat, Section 3.3, p. 95 (AKM.txt 6703-6727): for a polynomial `p`, the
solutions of `-∇·(a∇u) = -∇·(ā∇p)` in `U` form `A[p](U)`, and `A_k[p]` is the affine space of
the global ones with `limsup_{r→∞} r^{-(k+1)} ‖u‖_{L̲²(B_r)} = 0`. In the equation the second
coefficient is `ā` (the extraction drops the overbar; with `a` itself `A[p] = p + A`). Here it is
a matrix `A` (in Lemma 3.9, `A = ā`).

This file holds the definitions and the linear algebra used by the proof of Lemma 3.9, which is
"almost identical to that of (3.46)" (AKM.txt 6742-6744): the difference of two elements of
`A[p](B_R)` is in `A(B_R)`, and an element of `A(B_R)` added to an element of `A[p](B_R)` stays
in `A[p](B_R)`; the same holds for `A_k[p]` and `A_k`.
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- `u ∈ A[p](B_R)`: `u ∈ H¹(B_R)` solves `-∇·(a∇u) = -∇·(A∇p)` weakly in `B_R`
(AKM.txt 6710-6714, with `A = ā`). -/
def IsSourceSolutionBall (a : CoefficientField d Λ) (A : Mat d) (p : Vec d → ℝ) (R : ℝ)
    (u : Vec d → ℝ) : Prop :=
  MemLp u 2 (volume.restrict (ball 0 R)) ∧ ∃ g : Vec d → Vec d,
    (∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball 0 R))) ∧ HasWeakGradient (ball 0 R) u g ∧
    HasWeakDivergence (ball 0 R) (fun x => (a x).mulVec (g x) - A.mulVec (gradient p x))
      (fun _ => 0)

/-- `A_k[p]` (AKM.txt 6716-6722): the `u` in `A[p](B_R)` for every `R > 0` with
`r^{-(k+1)} ‖u‖_{L̲²(B_r)} → 0`. -/
def solutionGrowthSpaceSource (a : CoefficientField d Λ) (A : Mat d) (k : ℕ) (p : Vec d → ℝ) :
    Set (Vec d → ℝ) :=
  {u | (∀ R : ℝ, 0 < R → IsSourceSolutionBall a A p R u) ∧
    Tendsto (fun r : ℝ => (r ^ (k + 1))⁻¹ * scalarRms volume (ball 0 r) u) atTop (𝓝 0)}

/-- The difference of two elements of `A[p](B_R)` is in `A(B_R)`. -/
theorem IsSourceSolutionBall.sub {a : CoefficientField d Λ} {A : Mat d} {p : Vec d → ℝ} {R : ℝ}
    {u v : Vec d → ℝ} (hu : IsSourceSolutionBall a A p R u) (hv : IsSourceSolutionBall a A p R v) :
    IsSolutionBall a R (fun x => u x - v x) := by
  obtain ⟨hu1, gu, hgu, hu2, hu3⟩ := hu
  obtain ⟨hv1, gv, hgv, hv2, hv3⟩ := hv
  refine ⟨hu1.sub hv1, fun x => gu x - gv x, fun i => (hgu i).sub (hgv i),
    hasWeakGradient_sub hu2 hv2, ?_⟩
  have h := hasWeakDivergence_add hu3 (hasWeakDivergence_const_smul hv3 (-1))
  convert h using 1
  · funext x
    rw [Matrix.mulVec_sub]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · funext x; simp

/-- An element of `A(B_R)` added to an element of `A[p](B_R)` is in `A[p](B_R)`. -/
theorem IsSourceSolutionBall.add_solution {a : CoefficientField d Λ} {A : Mat d} {p : Vec d → ℝ}
    {R : ℝ} {u w : Vec d → ℝ} (hu : IsSourceSolutionBall a A p R u) (hw : IsSolutionBall a R w) :
    IsSourceSolutionBall a A p R (fun x => u x + w x) := by
  obtain ⟨hu1, gu, hgu, hu2, hu3⟩ := hu
  obtain ⟨hw1, gw, hgw, hw2, hw3⟩ := hw
  refine ⟨hu1.add hw1, fun x => gu x + gw x, fun i => (hgu i).add (hgw i),
    hasWeakGradient_add hu2 hw2, ?_⟩
  have h := hasWeakDivergence_add hu3 hw3
  convert h using 1
  · funext x
    rw [Matrix.mulVec_add]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  · funext x; simp

/-- The difference of two elements of `A_k[p]` is in `A_k`. -/
theorem sub_mem_solutionGrowthSpace_of_source {a : CoefficientField d Λ} {A : Mat d} {k : ℕ}
    {p u v : Vec d → ℝ} (hu : u ∈ solutionGrowthSpaceSource a A k p)
    (hv : v ∈ solutionGrowthSpaceSource a A k p) :
    (fun x => u x - v x) ∈ solutionGrowthSpace a k := by
  refine ⟨fun R hR => (hu.1 R hR).sub (hv.1 R hR), ?_⟩
  have hup := hu.2.add hv.2
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr
    exact mul_nonneg (by positivity) (scalarRms_nonneg _ _)
  · filter_upwards [eventually_gt_atTop 0] with r hr
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact scalarRms_sub_le (hu.1 r hr).1 (hv.1 r hr).1

/-- An element of `A_k` added to an element of `A_k[p]` is in `A_k[p]`. -/
theorem add_mem_solutionGrowthSpaceSource {a : CoefficientField d Λ} {A : Mat d} {k : ℕ}
    {p u φ : Vec d → ℝ} (hu : u ∈ solutionGrowthSpaceSource a A k p)
    (hφ : φ ∈ solutionGrowthSpace a k) :
    (fun x => u x + φ x) ∈ solutionGrowthSpaceSource a A k p := by
  refine ⟨fun R hR =>
    (hu.1 R hR).add_solution (isSolutionBall_of_mem_solutionGrowthSpace hφ hR), ?_⟩
  have hup := hu.2.add hφ.2
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr
    exact mul_nonneg (by positivity) (scalarRms_nonneg _ _)
  · filter_upwards [eventually_gt_atTop 0] with r hr
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact scalarRms_add_le (hu.1 r hr).1 (hφ.1 r hr).1

end QSH
