import QuantitativeStochasticHomogenization.AppB.DifferenceQuotientH1
import QuantitativeStochasticHomogenization.Ch03.Sec03.KernelSmoothing

/-!
# Weak limits of gradients

For the compactness step of the proof of Lemma 3.9 (AKM.txt 6127-6131): if `f_n → F` in `L²(U)`
and the weak gradients `∇f_n` are bounded in `L²(U)`, then `F` has a weak gradient `G ∈ L²(U)` and
`∇f_n ⇀ G` weakly in `L²(U)` (`exists_weakGradient_of_tendsto`). The weak limit is built by the
Riesz representation from the limits of the pairings on the dense set of test functions
(`exists_tendsto_inner_of_dense`), in place of the weak compactness of bounded sets.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **A weak limit from convergence on a dense set**: in a Hilbert space, a bounded sequence `x n`
for which `⟪x n, z⟫` converges for every `z` of a dense set has a weak limit `y`:
`⟪x n, w⟫ → ⟪y, w⟫` for every `w`. -/
theorem exists_tendsto_inner_of_dense {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {S : Set E} (hS : Dense S) {x : ℕ → E} {M : ℝ} (hx : ∀ n, ‖x n‖ ≤ M)
    (h : ∀ z ∈ S, ∃ l, Tendsto (fun n => ⟪x n, z⟫_ℝ) atTop (𝓝 l)) :
    ∃ y : E, ∀ w, Tendsto (fun n => ⟪x n, w⟫_ℝ) atTop (𝓝 ⟪y, w⟫_ℝ) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hx 0)
  have hcauchy : ∀ w, CauchySeq fun n => ⟪x n, w⟫_ℝ := by
    intro w
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨z, hzS, hwz⟩ := hS.exists_dist_lt w (show 0 < ε / (4 * (M + 1)) by positivity)
    obtain ⟨l, hl⟩ := h z hzS
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hl.cauchySeq (ε / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have hδ : ‖w - z‖ < ε / (4 * (M + 1)) := by rwa [← dist_eq_norm]
    have e : ⟪x n, w⟫_ℝ - ⟪x N, w⟫_ℝ =
        ⟪x n, w - z⟫_ℝ + (⟪x n, z⟫_ℝ - ⟪x N, z⟫_ℝ) - ⟪x N, w - z⟫_ℝ := by
      simp only [inner_sub_right]; ring
    have h1 : |⟪x n, w - z⟫_ℝ| ≤ M * ‖w - z‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hx n) (norm_nonneg _))
    have h2 : |⟪x N, w - z⟫_ℝ| ≤ M * ‖w - z‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hx N) (norm_nonneg _))
    have h3 : |⟪x n, z⟫_ℝ - ⟪x N, z⟫_ℝ| < ε / 2 := by
      have := hN n hn
      rwa [Real.dist_eq] at this
    have h4 : M * ‖w - z‖ ≤ ε / 4 := by
      have h5 : M * ‖w - z‖ ≤ (M + 1) * (ε / (4 * (M + 1))) :=
        mul_le_mul (by linarith) hδ.le (norm_nonneg _) (by linarith)
      have h6 : (M + 1) * (ε / (4 * (M + 1))) = ε / 4 := by field_simp
      linarith
    rw [Real.dist_eq, e]
    calc |⟪x n, w - z⟫_ℝ + (⟪x n, z⟫_ℝ - ⟪x N, z⟫_ℝ) - ⟪x N, w - z⟫_ℝ|
        ≤ |⟪x n, w - z⟫_ℝ| + |⟪x n, z⟫_ℝ - ⟪x N, z⟫_ℝ| + |⟪x N, w - z⟫_ℝ| :=
          (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
      _ < ε := by linarith
  have hlim : ∀ w, Tendsto (fun n => ⟪x n, w⟫_ℝ) atTop
      (𝓝 (limUnder atTop fun n => ⟪x n, w⟫_ℝ)) := fun w =>
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcauchy w))
  let ℓ : E →ₗ[ℝ] ℝ :=
    { toFun := fun w => limUnder atTop fun n => ⟪x n, w⟫_ℝ
      map_add' := fun w w' => by
        refine tendsto_nhds_unique (hlim (w + w')) ?_
        simp only [inner_add_right]
        exact (hlim w).add (hlim w')
      map_smul' := fun c w => by
        refine tendsto_nhds_unique (hlim (c • w)) ?_
        simp only [inner_smul_right, RingHom.id_apply, smul_eq_mul]
        exact (hlim w).const_mul c }
  have hbd : ∀ w, ‖ℓ w‖ ≤ M * ‖w‖ := by
    intro w
    rw [Real.norm_eq_abs]
    refine le_of_tendsto (hlim w).abs (Eventually.of_forall fun n => ?_)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hx n) (norm_nonneg _))
  let ℓc : StrongDual ℝ E := ℓ.mkContinuous M hbd
  refine ⟨(InnerProductSpace.toDual ℝ E).symm ℓc, fun w => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact hlim w

private theorem memLp_two_of_isSpatialTest' {U : Set (Vec d)} {φ : Vec d → ℝ}
    (hφ : IsSpatialTest U φ) (V : Set (Vec d)) : MemLp φ 2 (volume.restrict V) :=
  (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1).restrict V

private theorem memLp_two_coordinateDerivative' {U : Set (Vec d)} {φ : Vec d → ℝ}
    (hφ : IsSpatialTest U φ) (k : Fin d) (V : Set (Vec d)) :
    MemLp (coordinateDerivative k φ) 2 (volume.restrict V) :=
  (((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hφ.2.1.fderiv_apply (𝕜 := ℝ) (unitVector k))).restrict V

/-- **Weak compactness in `H¹`, given strong `L²` convergence** (the limit step of Step 2 of the
proof of (3.46)): if `f n → F` in `L²(U)` on an open `U` and the weak gradients `g n` of `f n` are
bounded in `L²(U)`, then `F` has a weak gradient `G ∈ L²(U)` and `g n ⇀ G` weakly in `L²(U)`. -/
theorem exists_weakGradient_of_tendsto {U : Set (Vec d)} (hU : IsOpen U) {f : ℕ → Vec d → ℝ}
    {g : ℕ → Vec d → Vec d} {F : Vec d → ℝ} {M : ℝ}
    (hf : ∀ n, MemLp (f n) 2 (volume.restrict U)) (hF : MemLp F 2 (volume.restrict U))
    (hg : ∀ n, HasWeakGradient U (f n) (g n))
    (hgi : ∀ n i, MemLp (fun x => g n x i) 2 (volume.restrict U))
    (hgM : ∀ n i, eLpNorm (fun x => g n x i) 2 (volume.restrict U) ≤ ENNReal.ofReal M)
    (hlim : Tendsto (fun n => eLpNorm (fun x => f n x - F x) 2 (volume.restrict U)) atTop
      (𝓝 0)) :
    ∃ G : Vec d → Vec d, (∀ i, MemLp (fun x => G x i) 2 (volume.restrict U)) ∧
      HasWeakGradient U F G ∧
      ∀ i (H : Vec d → ℝ), MemLp H 2 (volume.restrict U) →
        Tendsto (fun n => ∫ x in U, g n x i * H x) atTop (𝓝 (∫ x in U, G x i * H x)) := by
  set μ := volume.restrict U
  -- strong convergence in `L²(U)`
  have hstrong : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hF.toLp F)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have he : ∀ n, ‖(hf n).toLp (f n) - hF.toLp F‖ =
        (eLpNorm (fun x => f n x - F x) 2 μ).toReal := fun n => by
      rw [← MemLp.toLp_sub, Lp.norm_toLp]
      rfl
    simp_rw [he]
    rw [← ENNReal.toReal_zero]
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  have hcomp : ∀ i, ∃ Gi : Lp ℝ 2 μ, (∀ φ, IsSpatialTest U φ →
      ∫ x in U, F x * coordinateDerivative i φ x = -∫ x in U, Gi x * φ x) ∧
      ∀ (H : Vec d → ℝ) (hH : MemLp H 2 μ),
        Tendsto (fun n => ∫ x in U, g n x i * H x) atTop (𝓝 (∫ x in U, Gi x * H x)) := by
    intro i
    have hxM : ∀ n, ‖(hgi n i).toLp (fun x => g n x i)‖ ≤ max M 0 := fun n => by
      rw [Lp.norm_toLp]
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((hgM n i).trans (ENNReal.ofReal_le_ofReal (le_max_left M 0)))
      rwa [ENNReal.toReal_ofReal (le_max_right _ _)] at this
    -- the pairing with a test function
    have htest : ∀ φ : spatialTestSubmodule U, ∀ n,
        ⟪(hgi n i).toLp (fun x => g n x i), spatialTestToL2 U φ⟫_ℝ =
          -⟪(hf n).toLp (f n), (memLp_two_coordinateDerivative' φ.2 i U).toLp
            (coordinateDerivative i φ)⟫_ℝ := by
      intro φ n
      rw [inner_spatialTestToL2, ← integral_mul_eq_inner_toLp (hf n)
        (memLp_two_coordinateDerivative' φ.2 i U), (hg n i).2.2 φ φ.2, neg_neg]
      refine integral_congr_ae ?_
      filter_upwards [(hgi n i).coeFn_toLp] with x hx
      rw [hx]
    obtain ⟨G, hG⟩ := exists_tendsto_inner_of_dense (denseRange_spatialTestToL2 hU) hxM
      (by
        rintro _ ⟨φ, rfl⟩
        refine ⟨-⟪hF.toLp F, (memLp_two_coordinateDerivative' φ.2 i U).toLp
          (coordinateDerivative i φ)⟫_ℝ, ?_⟩
        simp_rw [htest φ]
        exact (hstrong.inner tendsto_const_nhds).neg)
    refine ⟨G, fun φ hφ => ?_, fun H hH => ?_⟩
    · have h1 := hG (spatialTestToL2 U ⟨φ, hφ⟩)
      simp_rw [htest ⟨φ, hφ⟩] at h1
      have h2 := tendsto_nhds_unique h1 (hstrong.inner tendsto_const_nhds).neg
      rw [inner_spatialTestToL2] at h2
      have h2' : ∫ x in U, G x * φ x = -⟪hF.toLp F, (memLp_two_coordinateDerivative' hφ i U).toLp
          (coordinateDerivative i φ)⟫_ℝ := h2
      rw [integral_mul_eq_inner_toLp hF (memLp_two_coordinateDerivative' hφ i U), h2', neg_neg]
    · have h1 := hG (hH.toLp H)
      have e1 : ∀ n, ∫ x in U, g n x i * H x =
          ⟪(hgi n i).toLp (fun x => g n x i), hH.toLp H⟫_ℝ := fun n =>
        integral_mul_eq_inner_toLp (hgi n i) hH
      have e2 : ∫ x in U, G x * H x = ⟪G, hH.toLp H⟫_ℝ := by
        rw [integral_mul_eq_inner_toLp (Lp.memLp G) hH, Lp.toLp_coeFn]
      simp_rw [e1, e2]
      exact h1
  choose G hGw hGc using hcomp
  refine ⟨fun x i => G i x, fun i => Lp.memLp (G i), fun i => ?_, fun i H hH => hGc i H hH⟩
  refine ⟨?_, ?_, fun φ hφ => hGw i φ hφ⟩
  · exact locallyIntegrableOn_of_locallyIntegrable_restrict (hF.locallyIntegrable one_le_two)
  · exact locallyIntegrableOn_of_locallyIntegrable_restrict
      ((Lp.memLp (G i)).locallyIntegrable one_le_two)

end QSH

