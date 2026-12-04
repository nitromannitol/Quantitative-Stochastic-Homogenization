import QuantitativeStochasticHomogenization.Ch01.Sec04.HatNegativeSobolev

/-!
# The `Ĥ⁻¹(U)` norm is a supremum over a countable family

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.4, Lemma 11.11: the random `Ĥ⁻¹` norms of random vector fields are
random variables. The book uses this tacitly.

The normalized `Ĥ⁻¹(U)` norm of `f ∈ L²(U)` is a supremum of `|⨍_U f v|` over the unit ball of
`H¹(U)`. The first components of the unit ball form a subset of the separable space `L²(U)`, so
they have a countable dense subset `{w j}`. For fixed `f ∈ L²(U)` the pairing `v ↦ ⨍_U f v` is
continuous on `L²(U)`, whence the supremum over the unit ball equals the supremum over `{w j}`,
and one family serves every `f`.

* `exists_seq_hatNegativeSobolevNorm_eq`: the countable family, for the scalar norm;
* `exists_seq_vectorHatNegativeSobolevNorm_eq`: the same family for the vector norm;
* `measurable_vectorHatNegativeSobolevNorm`: if the pairings of a random vector field with
  `H¹(U)` tests are measurable in the random parameter, so is its `Ĥ⁻¹(U)` norm. The hypothesis
  is required for `H¹(U)` tests only, which is what the countable family consists of.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The `Ĥ⁻¹(U)` norm is a supremum over a countable family.** There is a sequence `w` of first
components of the unit ball of `H¹(U)` such that, for every `f ∈ L²(U)`, the normalized `Ĥ⁻¹(U)`
norm of `f` is the supremum of `|⨍_U f wⱼ|` over `j`. -/
theorem exists_seq_hatNegativeSobolevNorm_eq (U : Set (Vec d)) :
    ∃ w : ℕ → Vec d → ℝ, (∀ j, ∃ W, H1 U (w j) W ∧ h1Norm U (w j) W ≤ 1) ∧
      ∀ f : Vec d → ℝ, MemLp f 2 (volume.restrict U) →
        hatNegativeSobolevNorm U f = ⨆ j, ENNReal.ofReal |⨍ x in U, f x * w j x ∂volume| := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  set S : Set (Lp ℝ 2 (volume.restrict U)) :=
    {F | ∃ (v : Vec d → ℝ) (g : Vec d → Vec d),
      ∃ h : H1 U v g ∧ h1Norm U v g ≤ 1, F = h.1.1.toLp v}
  obtain ⟨T, hTc, hTS, hST⟩ := TopologicalSpace.exists_countable_dense_subset S
  have h0 : (MemLp.zero (p := 2) (μ := volume.restrict U)).toLp (fun _ : Vec d => (0 : ℝ)) ∈ S := by
    have h1 : H1 U (fun _ : Vec d => (0 : ℝ)) (fun _ => 0) := by
      refine ⟨MemLp.zero, MemLp.zero, fun i => ⟨?_, ?_, fun φ _ => by simp⟩⟩
      · exact (locallyIntegrableOn_const (0 : ℝ))
      · exact (locallyIntegrableOn_const (0 : ℝ))
    have h2 : h1Norm U (fun _ : Vec d => (0 : ℝ)) (fun _ => 0) ≤ 1 := by
      simp [h1Norm, scalarRms, vectorRms, euclideanSq, dot]
    exact ⟨_, _, ⟨h1, h2⟩, rfl⟩
  have hTne : T.Nonempty := by
    by_contra hT
    rw [Set.not_nonempty_iff_eq_empty] at hT
    have := hST h0
    rw [hT, closure_empty] at this
    exact this
  obtain ⟨f, hf⟩ := hTc.exists_eq_range hTne
  have hfS : ∀ j, f j ∈ S := fun j => hTS (hf ▸ Set.mem_range_self j)
  choose w W hW hwf using hfS
  refine ⟨w, fun j => ⟨W j, (hW j).1, (hW j).2⟩, fun F hF => ?_⟩
  set A : Lp ℝ 2 (volume.restrict U) → ℝ :=
    fun φ => (volume.real U)⁻¹ * inner ℝ (hF.toLp F) φ with hA
  have hAc : Continuous A := by fun_prop
  have hAeq : ∀ (v : Vec d → ℝ) (hv : MemLp v 2 (volume.restrict U)),
      A (hv.toLp v) = ⨍ x in U, F x * v x ∂volume := by
    intro v hv
    rw [setAverage_eq, hA]
    simp only [smul_eq_mul]
    congr 1
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp, hv.coeFn_toLp] with x h1 h2
    rw [h1, h2]
    simp [mul_comm]
  apply le_antisymm
  · refine iSup_le fun v => ?_
    have hmem : (v.2.1.1.toLp v.1.1) ∈ S := ⟨_, _, v.2, rfl⟩
    have hcl : IsClosed {φ : Lp ℝ 2 (volume.restrict U) |
        ENNReal.ofReal |A φ| ≤ ⨆ j, ENNReal.ofReal |A (f j)|} :=
      isClosed_le (ENNReal.continuous_ofReal.comp (hAc.abs)) continuous_const
    have hsub : T ⊆ {φ : Lp ℝ 2 (volume.restrict U) |
        ENNReal.ofReal |A φ| ≤ ⨆ j, ENNReal.ofReal |A (f j)|} := by
      intro φ hφ
      rw [hf] at hφ
      obtain ⟨j, rfl⟩ := hφ
      exact le_iSup (fun j => ENNReal.ofReal |A (f j)|) j
    have := closure_minimal hsub hcl (hST hmem)
    have h3 : ENNReal.ofReal |A (v.2.1.1.toLp v.1.1)| ≤ ⨆ j, ENNReal.ofReal |A (f j)| := this
    rw [hAeq] at h3
    refine h3.trans (iSup_le fun j => ?_)
    have : A (f j) = ⨍ x in U, F x * w j x ∂volume := by
      rw [hwf j]; exact hAeq _ _
    rw [this]
    exact le_iSup (fun j => ENNReal.ofReal |⨍ x in U, F x * w j x ∂volume|) j
  · refine iSup_le fun j => ?_
    exact le_iSup (fun v : {v : (Vec d → ℝ) × (Vec d → Vec d) //
      H1 U v.1 v.2 ∧ h1Norm U v.1 v.2 ≤ 1} =>
        ENNReal.ofReal |⨍ x in U, F x * v.1.1 x ∂volume|) ⟨(w j, W j), hW j⟩

/-- **The vector `Ĥ⁻¹(U)` norm is a sum of suprema over one countable family.** The same sequence
`w` as in `exists_seq_hatNegativeSobolevNorm_eq` serves every vector field `F ∈ L²(U)`. -/
theorem exists_seq_vectorHatNegativeSobolevNorm_eq (U : Set (Vec d)) :
    ∃ w : ℕ → Vec d → ℝ, (∀ j, ∃ W, H1 U (w j) W ∧ h1Norm U (w j) W ≤ 1) ∧
      ∀ F : Vec d → Vec d, MemLp F 2 (volume.restrict U) →
        vectorHatNegativeSobolevNorm U F =
          ∑ i : Fin d, ⨆ j, ENNReal.ofReal |⨍ x in U, F x i * w j x ∂volume| := by
  obtain ⟨w, hw, hnorm⟩ := exists_seq_hatNegativeSobolevNorm_eq U
  exact ⟨w, hw, fun F hF => Finset.sum_congr rfl fun i _ => hnorm _ (hF.eval i)⟩

/-- **Measurability of random `Ĥ⁻¹(U)` norms.** Let `F ω` be a random vector field in `L²(U)`.
If `ω ↦ ∫_U (F ω)ᵢ ψ` is measurable for every `H¹(U)` function `ψ` and every component `i`,
then `ω ↦ ‖F ω‖_{Ĥ⁻¹(U)}` is measurable. Only `H¹(U)` tests are required, because the
countable family of `exists_seq_vectorHatNegativeSobolevNorm_eq` consists of such functions. -/
theorem measurable_vectorHatNegativeSobolevNorm {Ω : Type*} [MeasurableSpace Ω] (U : Set (Vec d))
    {F : Ω → Vec d → Vec d} (hF : ∀ ω, MemLp (F ω) 2 (volume.restrict U))
    (hmeas : ∀ ψ : Vec d → ℝ, (∃ W, H1 U ψ W) →
      ∀ i : Fin d, Measurable fun ω => ∫ x in U, F ω x i * ψ x) :
    Measurable fun ω => vectorHatNegativeSobolevNorm U (F ω) := by
  obtain ⟨w, hw, hnorm⟩ := exists_seq_vectorHatNegativeSobolevNorm_eq U
  have : (fun ω => vectorHatNegativeSobolevNorm U (F ω)) = fun ω =>
      ∑ i : Fin d, ⨆ j, ENNReal.ofReal |⨍ x in U, F ω x i * w j x ∂volume| :=
    funext fun ω => hnorm _ (hF ω)
  rw [this]
  refine Finset.measurable_sum _ fun i _ => Measurable.iSup fun j => ?_
  obtain ⟨W, hW, -⟩ := hw j
  have h := hmeas (w j) ⟨W, hW⟩ i
  simp_rw [setAverage_eq, smul_eq_mul]
  exact ENNReal.measurable_ofReal.comp (measurable_const.mul h).abs

end QSH
