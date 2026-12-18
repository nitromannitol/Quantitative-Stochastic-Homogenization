import QuantitativeStochasticHomogenization.AppB.TraceKernelLipschitz

/-!
# Besov norm comparison with Definition B.7

The pinned trace theory uses Euclidean Hausdorff measure and an
unnormalized Gagliardo seminorm. Definition B.7 uses the supremum
Hausdorff measure and the factor 1−α. The two boundary norms are
equivalent at α=1−1/p for finite p>1.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace QSH
open PDE.TraceLane
variable {n : ℕ}

/-- The printed B.7 norm controls the native Besov norm used by the
Lipschitz trace lifting theorem. -/
theorem exists_nativeBesovNorm_le_qsh (U : Set (Vec (n+1))) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ g : Vec (n+1) → ℝ,
      QSH.IsBesov (1-1/p) (ENNReal.ofReal p) (frontier U) g →
      PDE.IsBesov U (1-1/p) p g ∧
        PDE.besovNorm U (1-1/p) p g ≤ C * QSH.besovNorm (1-1/p) (ENNReal.ofReal p) (frontier U) g := by
  let σ := (μH[(n : ℝ)] : Measure (Vec (n+1))).restrict (frontier U)
  let ν := PDE.boundarySurfaceMeasure U
  obtain ⟨A,_,hA,_,hcomp⟩ := traceSurfaceMeasure_comparable n
  have hνσ : ν ≤ (A : ℝ≥0∞) • σ := (hcomp U).1
  have hp0 : 0 < p := by linarith
  let C₁ := (A : ℝ≥0∞)^(1/p)
  let C₂ := ((A : ℝ≥0∞)*A*ENNReal.ofReal p)^(1/p)
  have hC₁ : C₁ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top
  have hC₂ : C₂ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) ENNReal.ofReal_ne_top)
  refine ⟨C₁.toNNReal+C₂.toNNReal,fun g hg => ?_⟩
  have hσ : MemLp g (ENNReal.ofReal p) σ := by
    simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using hg.1
  have hν := (hσ.smul_measure (show (A : ℝ≥0∞) ≠ ⊤ from ENNReal.coe_ne_top)).mono_measure hνσ
  have hnativeLp : eLpNorm g (ENNReal.ofReal p) ν ≤ C₁*eLpNorm g (ENNReal.ofReal p) σ :=
    surfaceLp_le_of_domination hp0 hA hνσ (ae_eq_refl _)
  have hgag : PDE.gagliardoSeminorm U (1-1/p) p g ≤ C₂ *
      QSH.besovSeminorm (1-1/p) (ENNReal.ofReal p) (frontier U) g :=
    surfaceGagliardo_le_of_domination hp0 hνσ (ae_eq_refl _)
  have hn : ((n+1 : ℕ) : ℝ)-1 = n := by push_cast; ring
  have hB : PDE.besovNorm U (1-1/p) p g ≤ (C₁+C₂)*
      QSH.besovNorm (1-1/p) (ENNReal.ofReal p) (frontier U) g := by
    unfold PDE.besovNorm QSH.besovNorm
    rw [hn]
    change eLpNorm g (ENNReal.ofReal p) ν + PDE.gagliardoSeminorm U (1-1/p) p g ≤
      (C₁+C₂)*(eLpNorm g (ENNReal.ofReal p) σ + QSH.besovSeminorm (1-1/p) (ENNReal.ofReal p) (frontier U) g)
    refine (add_le_add hnativeLp hgag).trans ?_
    rw [add_mul,mul_add,mul_add]
    calc _ ≤ _ + (C₁*QSH.besovSeminorm (1-1/p) (ENNReal.ofReal p) (frontier U) g +
        C₂*eLpNorm g (ENNReal.ofReal p) σ) := le_self_add
      _ = _ := by ring
  have hqfin : QSH.besovNorm (1-1/p) (ENNReal.ofReal p) (frontier U) g < ⊤ :=
    ENNReal.add_lt_top.2 ⟨hg.1.eLpNorm_lt_top,hg.2⟩
  refine ⟨⟨hν.aemeasurable, hB.trans_lt (ENNReal.mul_lt_top (ENNReal.add_lt_top.2
    ⟨lt_top_iff_ne_top.2 hC₁,lt_top_iff_ne_top.2 hC₂⟩) hqfin)⟩,?_⟩
  rw [ENNReal.coe_add,ENNReal.coe_toNNReal hC₁,ENNReal.coe_toNNReal hC₂]
  exact hB

end QSH
