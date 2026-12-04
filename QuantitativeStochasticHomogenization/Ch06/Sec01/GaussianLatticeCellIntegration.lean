import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianLatticeCellMajorant

/-!
# Gaussian integration from lattice-cell bounds

Summable weighted bounds on the integrals over unit lattice cells imply global
integrability against a Gaussian and bound the resulting integral.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Cellwise integral bounds give a globally integrable Gaussian-weighted function. -/
theorem integrable_heatKernel_mul_and_integral_le_tsum
    (y : Vec d) {r : ℝ} (hr : 1 ≤ r) {f : Vec d → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (B : LatticeIndex d → ℝ) (hB0 : ∀ z, 0 ≤ B z)
    (hfi : ∀ z, IntegrableOn f (latticeCell 1 z))
    (hB : ∀ z, ∫ x in latticeCell 1 z, f x ≤ B z)
    (hs : Summable fun z => gaussianLatticeCellWeight y r z * B z) :
    Integrable (fun x => heatKernel y r x * f x) ∧
      (∫ x, heatKernel y r x * f x) ≤
        ∑' z, gaussianLatticeCellWeight y r z * B z := by
  let g : Vec d → ℝ := fun x => heatKernel y r x * f x
  have hg0 : ∀ x, 0 ≤ g x := fun x => mul_nonneg (heatKernel_nonneg _ _ _) (hf0 x)
  have hgm : Measurable g := (measurable_heatKernel_fixed y r).mul hf
  have hterm (z : LatticeIndex d) : 0 ≤ gaussianLatticeCellWeight y r z * B z :=
    mul_nonneg (gaussianLatticeCellWeight_nonneg _ _ _) (hB0 z)
  have hcell (z : LatticeIndex d) :
      (∫⁻ x in latticeCell 1 z, ENNReal.ofReal (g x)) ≤
        ENNReal.ofReal (gaussianLatticeCellWeight y r z * B z) := by
    calc
      _ ≤ ∫⁻ x in latticeCell 1 z,
          ENNReal.ofReal (gaussianLatticeCellWeight y r z * f x) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (measurableSet_latticeCell 1 z)] with x hx
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (heatKernel_le_gaussianLatticeCellWeight y hr hx) (hf0 x))
      _ = ENNReal.ofReal (gaussianLatticeCellWeight y r z *
          ∫ x in latticeCell 1 z, f x) := by
        rw [← ofReal_integral_eq_lintegral_ofReal ((hfi z).const_mul _)
          (Eventually.of_forall fun x => mul_nonneg
            (gaussianLatticeCellWeight_nonneg _ _ _) (hf0 x)), integral_const_mul]
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hB z) (gaussianLatticeCellWeight_nonneg _ _ _))
  have hbound : (∫⁻ x, ENNReal.ofReal (g x)) ≤
      ENNReal.ofReal (∑' z, gaussianLatticeCellWeight y r z * B z) := by
    rw [← setLIntegral_univ, ← iUnion_latticeCell_one,
      lintegral_iUnion (fun z => measurableSet_latticeCell 1 z)
        pairwise_disjoint_latticeCell_one, ENNReal.ofReal_tsum_of_nonneg hterm hs]
    exact ENNReal.tsum_le_tsum hcell
  have hgi : Integrable g := ⟨hgm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg0)).2
      (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hgi, ?_⟩
  have hsum0 : 0 ≤ ∑' z, gaussianLatticeCellWeight y r z * B z := tsum_nonneg hterm
  apply (ENNReal.ofReal_le_ofReal_iff hsum0).mp
  rw [ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hg0)]
  exact hbound

end QSH
