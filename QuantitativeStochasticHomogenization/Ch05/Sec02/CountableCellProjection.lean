import QuantitativeStochasticHomogenization.Ch05.Sec02.CellProjectionVariance
import Mathlib.Analysis.InnerProductSpace.Subspace

/-!
# Countable cell projections

Cell averages over pairwise disjoint finite-measure sets have square-summable weighted
coefficients, and their projections converge in L².
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace QSH.WhiteNoise

variable {ι : Type*} {d : ℕ}
variable (s : ι → Set (Fin d → ℝ)) (hs : ∀ i, MeasurableSet (s i))
  (hfin : ∀ i, volume (s i) ≠ ∞) (hpos : ∀ i, volume (s i) ≠ 0)
  (hdisj : Pairwise (fun i j => Disjoint (s i) (s j)))

private def normalizedCell (i : ι) : Lp ℝ 2 (volume : Measure (Fin d → ℝ)) :=
  (Real.sqrt (volume.real (s i)))⁻¹ • indicatorConstLp 2 (hs i) (hfin i) (1 : ℝ)

include hfin hpos in
private lemma measure_pos (i : ι) : 0 < volume.real (s i) :=
  ENNReal.toReal_pos (hpos i) (hfin i)

include hpos hdisj in
private lemma normalizedCell_orthonormal : Orthonormal ℝ (normalizedCell s hs hfin) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hij : i = j
  · subst j
    have hp := measure_pos s hfin hpos i
    have hsq := Real.sq_sqrt hp.le
    have hn : Real.sqrt (volume.real (s i)) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    simp only [normalizedCell, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, Set.inter_self, ite_true]
    field_simp
    nlinarith
  · simp only [normalizedCell, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one,
      Set.disjoint_iff_inter_eq_empty.mp (hdisj hij), measureReal_empty, mul_zero, hij, ↓reduceIte]

include hpos in
private lemma inner_normalizedCell_sq (f : Lp ℝ 2 (volume : Measure (Fin d → ℝ))) (i : ι) :
    ‖⟪normalizedCell s hs hfin i, f⟫_ℝ‖ ^ 2 =
      volume.real (s i) * (⨍ x in s i, f x ∂volume) ^ 2 := by
  have hp := measure_pos s hfin hpos i
  have hsq := Real.sq_sqrt hp.le
  have hn : Real.sqrt (volume.real (s i)) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have havg := measure_smul_setAverage (μ := volume) (f : (Fin d → ℝ) → ℝ) (hfin i)
  simp only [smul_eq_mul] at havg
  rw [normalizedCell, inner_smul_left, RCLike.conj_to_real,
    L2.inner_indicatorConstLp_one, ← havg, Real.norm_eq_abs, sq_abs]
  field_simp
  nlinarith

include hs hfin hpos hdisj in
/-- The weighted squared averages of disjoint cells are summable. -/
theorem summable_measure_mul_setAverage_sq
    (f : Lp ℝ 2 (volume : Measure (Fin d → ℝ))) :
    Summable (fun i => volume.real (s i) * (⨍ x in s i, f x ∂volume) ^ 2) := by
  have h := (normalizedCell_orthonormal s hs hfin hpos hdisj).inner_products_summable f
  simpa only [inner_normalizedCell_sq s hs hfin hpos f] using h

private lemma smul_indicatorCell (i : ι) (a b : ℝ) :
    a • indicatorConstLp 2 (hs i) (hfin i) b =
      indicatorConstLp 2 (hs i) (hfin i) (a * b) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul a (indicatorConstLp 2 (hs i) (hfin i) b),
    indicatorConstLp_coeFn (p := 2) (hs := hs i) (hμs := hfin i) (c := b),
    indicatorConstLp_coeFn (p := 2) (hs := hs i) (hμs := hfin i) (c := a * b)]
    with x h₁ h₂ h₃
  rw [h₁, Pi.smul_apply, h₂, h₃]
  by_cases hx : x ∈ s i <;> simp [hx]

include hpos in
private lemma inner_normalizedCell (f : Lp ℝ 2 (volume : Measure (Fin d → ℝ))) (i : ι) :
    ⟪normalizedCell s hs hfin i, f⟫_ℝ =
      Real.sqrt (volume.real (s i)) * (⨍ x in s i, f x ∂volume) := by
  have hp := measure_pos s hfin hpos i
  have hsq := Real.sq_sqrt hp.le
  have hn : Real.sqrt (volume.real (s i)) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have havg := measure_smul_setAverage (μ := volume) (f : (Fin d → ℝ) → ℝ) (hfin i)
  simp only [smul_eq_mul] at havg
  rw [normalizedCell, inner_smul_left, RCLike.conj_to_real,
    L2.inner_indicatorConstLp_one, ← havg]
  field_simp
  rw [hsq]

include hpos in
private lemma projection_eq_inner_smul (f : Lp ℝ 2 (volume : Measure (Fin d → ℝ))) (i : ι) :
    ⟪normalizedCell s hs hfin i, f⟫_ℝ • normalizedCell s hs hfin i =
      indicatorConstLp 2 (hs i) (hfin i) (⨍ x in s i, f x ∂volume) := by
  have hp := measure_pos s hfin hpos i
  have hn : Real.sqrt (volume.real (s i)) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  rw [inner_normalizedCell s hs hfin hpos, normalizedCell, smul_smul,
    smul_indicatorCell s hs hfin]
  congr 1
  field_simp

include hpos hdisj in
/-- The cell projections form a summable family in L². -/
theorem summable_cellProjection
    (f : Lp ℝ 2 (volume : Measure (Fin d → ℝ))) :
    Summable (fun i => indicatorConstLp 2 (hs i) (hfin i)
      (⨍ x in s i, f x ∂volume)) := by
  have hv := normalizedCell_orthonormal s hs hfin hpos hdisj
  have hf := hv.inner_products_summable f
  have h := hv.orthogonalFamily.summable_iff_norm_sq_summable
    (fun i => ⟪normalizedCell s hs hfin i, f⟫_ℝ)
  simpa only [LinearIsometry.toSpanSingleton_apply, projection_eq_inner_smul s hs hfin hpos f]
    using h.mpr hf

include hs hfin hpos hdisj in
/-- The total weighted squared average satisfies Bessel's inequality. -/
theorem summable_measure_mul_setAverage_sq_le
    (f : Lp ℝ 2 (volume : Measure (Fin d → ℝ))) :
    Summable (fun i => volume.real (s i) * (⨍ x in s i, f x ∂volume) ^ 2) ∧
      (∑' i, volume.real (s i) * (⨍ x in s i, f x ∂volume) ^ 2) ≤ ‖f‖ ^ 2 := by
  refine ⟨summable_measure_mul_setAverage_sq s hs hfin hpos hdisj f, ?_⟩
  have h := (normalizedCell_orthonormal s hs hfin hpos hdisj).tsum_inner_products_le f
  simpa only [inner_normalizedCell_sq s hs hfin hpos f] using h

include hpos hdisj in
/-- The finite cell projections converge in L² and the limit has the expected squared norm. -/
theorem hasSum_cellProjection_norm_sq
    (f : Lp ℝ 2 (volume : Measure (Fin d → ℝ))) :
    ∃ g : Lp ℝ 2 (volume : Measure (Fin d → ℝ)),
      HasSum (fun i => indicatorConstLp 2 (hs i) (hfin i)
        (⨍ x in s i, f x ∂volume)) g ∧
      Summable (fun i => volume.real (s i) * (⨍ x in s i, f x ∂volume) ^ 2) ∧
      ‖g‖ ^ 2 = ∑' i, volume.real (s i) * (⨍ x in s i, f x ∂volume) ^ 2 := by
  have hv := summable_cellProjection s hs hfin hpos hdisj f
  have ha := summable_measure_mul_setAverage_sq s hs hfin hpos hdisj f
  refine ⟨_, hv.hasSum, ha, ?_⟩
  apply tendsto_nhds_unique (hv.hasSum.norm.pow 2)
  change Filter.Tendsto (fun I : Finset ι => ‖cellProjection I s hs hfin f‖ ^ 2) _ _
  have heq : (fun I : Finset ι => ‖cellProjection I s hs hfin f‖ ^ 2) =
      (fun I : Finset ι => ∑ i ∈ I, volume.real (s i) *
        (⨍ x in s i, f x ∂volume) ^ 2) := by
    funext I
    exact norm_cellProjection_sq I s hs hfin (fun i _ j _ hij => hdisj hij) f
  rw [heq]
  exact ha.hasSum

include hpos hdisj in
/-- White noise evaluated at the L² limit has the Gaussian law with cell-average variance. -/
theorem exists_hasSum_cellProjection_gaussian {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (v : ℝ≥0)
    (W : Lp ℝ 2 (volume : Measure (Fin d → ℝ)) → Ω → ℝ)
    (hW : IsScalarWhiteNoise d P v W)
    (f : Lp ℝ 2 (volume : Measure (Fin d → ℝ))) :
    ∃ g : Lp ℝ 2 (volume : Measure (Fin d → ℝ)),
      (∀ i, IntegrableOn f (s i) volume) ∧
      HasSum (fun i => indicatorConstLp 2 (hs i) (hfin i)
        (⨍ x in s i, f x ∂volume)) g ∧
      Summable (fun i => volume.real (s i) * (⨍ x in s i, f x ∂volume) ^ 2) ∧
      P.map (W g) = gaussianReal 0 (v * Real.toNNReal
        (∑' i, volume.real (s i) * (⨍ x in s i, f x ∂volume) ^ 2)) := by
  obtain ⟨g, hg, hsum, hnorm⟩ := hasSum_cellProjection_norm_sq s hs hfin hpos hdisj f
  refine ⟨g, fun i => integrableOn_Lp_of_measure_ne_top f (by norm_num) (hfin i),
    hg, hsum, ?_⟩
  rw [hW.2.2]
  congr 2
  apply NNReal.eq
  simp only [NNReal.coe_pow, coe_nnnorm]
  rw [← hnorm]
  exact (Real.coe_toNNReal _ (sq_nonneg _)).symm

end QSH.WhiteNoise
