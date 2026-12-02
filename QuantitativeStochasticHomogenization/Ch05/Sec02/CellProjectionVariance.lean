import QuantitativeStochasticHomogenization.Ch05.Sec02.WhiteNoiseL2
import Mathlib.MeasureTheory.Integral.Average

/-!
# Variance of a finite cell projection

The evaluation of scalar white noise on a finite piecewise constant projection is Gaussian,
with variance given by the sum of the cell measures times the squared cell averages.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace QSH.WhiteNoise

variable {ι : Type*} {d : ℕ}

/-- The finite piecewise constant projection determined by cell averages. -/
def cellProjection (I : Finset ι) (s : ι → Set (Fin d → ℝ))
    (hs : ∀ i, MeasurableSet (s i)) (hfin : ∀ i, volume (s i) ≠ ∞)
    (f : Lp ℝ 2 (volume : Measure (Fin d → ℝ))) :
    Lp ℝ 2 (volume : Measure (Fin d → ℝ)) :=
  ∑ i ∈ I, indicatorConstLp 2 (hs i) (hfin i) (⨍ x in s i, f x ∂volume)

/-- The squared norm of the finite cell projection is the sum of its cell contributions. -/
theorem norm_cellProjection_sq (I : Finset ι) (s : ι → Set (Fin d → ℝ))
    (hs : ∀ i, MeasurableSet (s i)) (hfin : ∀ i, volume (s i) ≠ ∞)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (s i) (s j))
    (f : Lp ℝ 2 (volume : Measure (Fin d → ℝ))) :
    ‖cellProjection I s hs hfin f‖ ^ 2 =
      ∑ i ∈ I, volume.real (s i) * (⨍ x in s i, f x ∂volume) ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq]
  simp only [cellProjection, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · rw [L2.inner_indicatorConstLp_indicatorConstLp (hs i) (hs i) (hfin i) (hfin i)]
    simp only [Set.inter_self, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs,
      smul_eq_mul]
  · intro j hj hji
    rw [L2.inner_indicatorConstLp_indicatorConstLp (hs j) (hs i) (hfin j) (hfin i), Set.disjoint_iff_inter_eq_empty.mp
      (hdisj j hj i hi hji)]
    simp
  · exact fun h => (h hi).elim

/-- White noise evaluated at the finite projection has the cell-variance Gaussian law. -/
theorem map_cellProjection {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (v : ℝ≥0)
    (W : Lp ℝ 2 (volume : Measure (Fin d → ℝ)) → Ω → ℝ)
    (hW : IsScalarWhiteNoise d P v W)
    (I : Finset ι) (s : ι → Set (Fin d → ℝ))
    (hs : ∀ i, MeasurableSet (s i)) (hfin : ∀ i, volume (s i) ≠ ∞)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (s i) (s j))
    (f : Lp ℝ 2 (volume : Measure (Fin d → ℝ))) :
    (∀ i, IntegrableOn f (s i) volume) ∧
    P.map (W (cellProjection I s hs hfin f)) =
      gaussianReal 0 (v * Real.toNNReal
        (∑ i ∈ I, volume.real (s i) * (⨍ x in s i, f x ∂volume) ^ 2)) := by
  refine ⟨fun i => integrableOn_Lp_of_measure_ne_top f (by norm_num) (hfin i), ?_⟩
  rw [hW.2.2]
  congr 2
  apply NNReal.eq
  simp only [NNReal.coe_pow, coe_nnnorm]
  rw [← norm_cellProjection_sq I s hs hfin hdisj f]
  exact (Real.coe_toNNReal _ (sq_nonneg _)).symm

end QSH.WhiteNoise
