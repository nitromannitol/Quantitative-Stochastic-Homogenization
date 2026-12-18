import QuantitativeStochasticHomogenization.AppB.TraceSurfaceComparison
import QuantitativeStochasticHomogenization.AppB.BesovBoundary
import QuantitativeStochasticHomogenization.AppB.TheoremB8
import PDEFoundation.Sobolev.Trace.Extension.FlatPointwise

/-!
# Comparison of the surface norms used by the trace theory

The Euclidean and supremum Hausdorff surface measures are comparable.
The Lp and two-point seminorms transform by the corresponding constants,
with the printed normalization factor accounted for at order 1−1/p.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace QSH
open PDE.TraceLane
variable {n : ℕ}

/-- The two-point seminorm transforms under a measure domination, with the
square of the domination factor. -/
theorem lintegral_lintegral_le_smul_surface {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hμ : μ ≤ A • ν) {F : X × X → ℝ≥0∞} :
    ∫⁻ x, ∫⁻ y, F (x,y) ∂μ ∂μ ≤ A*A*∫⁻ x, ∫⁻ y, F (x,y) ∂ν ∂ν := by
  calc ∫⁻ x, ∫⁻ y, F (x,y) ∂μ ∂μ ≤ ∫⁻ x, ∫⁻ y, F (x,y) ∂(A • ν) ∂(A • ν) :=
      lintegral_mono' hμ fun x => lintegral_mono' hμ le_rfl
    _ = _ := by
      simp_rw [lintegral_smul_measure, smul_eq_mul]
      rw [lintegral_const_mul' _ _ hA]
      ring

theorem surfaceLp_le_of_domination {U : Set (Vec (n+1))} {p : ℝ} (hp : 0 < p)
    {A : ℝ≥0} (hA : 0 < A)
    (hσ : PDE.boundarySurfaceMeasure U ≤ (A : ℝ≥0∞) •
      (μH[(n : ℝ)] : Measure (Vec (n+1))).restrict (frontier U))
    {φ ψ : Vec (n+1) → ℝ} (he : ψ =ᵐ[PDE.boundarySurfaceMeasure U] φ) :
    eLpNorm φ (ENNReal.ofReal p) (PDE.boundarySurfaceMeasure U) ≤
      (A : ℝ≥0∞)^(1/p) * eLpNorm ψ (ENNReal.ofReal p)
        ((μH[(n : ℝ)] : Measure (Vec (n+1))).restrict (frontier U)) := by
  rw [eLpNorm_congr_ae he.symm]
  refine (eLpNorm_mono_measure _ hσ).trans_eq ?_
  rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.coe_ne_zero.2 hA.ne'), smul_eq_mul,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofReal hp.le]

theorem surfaceGagliardo_le_of_domination {U : Set (Vec (n+1))} {p : ℝ} (hp : 0 < p)
    {A : ℝ≥0} (hσ : PDE.boundarySurfaceMeasure U ≤ (A : ℝ≥0∞) •
      (μH[(n : ℝ)] : Measure (Vec (n+1))).restrict (frontier U))
    {φ ψ : Vec (n+1) → ℝ}
    (he : ψ =ᵐ[PDE.boundarySurfaceMeasure U] φ) :
    PDE.gagliardoSeminorm U (1-1/p) p φ ≤
      ((A : ℝ≥0∞)*A*ENNReal.ofReal p)^(1/p) *
        besovSeminorm (1-1/p) (ENNReal.ofReal p) (frontier U) ψ := by
  let σ := (μH[(n : ℝ)] : Measure (Vec (n+1))).restrict (frontier U)
  let ν := PDE.boundarySurfaceMeasure U
  let F : Vec (n+1) × Vec (n+1) → ℝ≥0∞ := fun z => flatKerF p ((n : ℝ)+p-1) ψ z.1 z.2
  let J := ∫⁻ x, ∫⁻ y, F (x,y) ∂σ ∂σ
  have hn : ((n+1 : ℕ) : ℝ)-1 = n := by push_cast; ring
  have hpow : (n : ℝ)+(1-1/p)*p = (n : ℝ)+p-1 := by field_simp; ring
  have hJ : besovSeminorm (1-1/p) (ENNReal.ofReal p) (frontier U) ψ =
      (ENNReal.ofReal (1/p)*J)^(1/p) := by
    unfold besovSeminorm
    rw [ENNReal.toReal_ofReal hp.le, hn, show 1-(1-1/p)=1/p by ring, hpow]
    simp only [J, F, σ, flatKerF, euclideanNorm_eq_vecEuclideanNorm]
  unfold PDE.gagliardoSeminorm
  rw [hn,hpow,hJ]
  have hEq : (∫⁻ x, ∫⁻ y, ENNReal.ofReal (|φ x - φ y|^p /
        PDE.vecEuclideanNorm (x-y)^((n : ℝ)+p-1)) ∂ν ∂ν) =
      ∫⁻ x, ∫⁻ y, F (x,y) ∂ν ∂ν := by
    exact lintegral_congr_ae (he.mono fun x hx => lintegral_congr_ae
      (he.mono fun y hy => by simp [F,flatKerF,hx,hy]))
  rw [hEq]
  calc (∫⁻ x, ∫⁻ y, F (x,y) ∂ν ∂ν)^(1/p) ≤ ((A : ℝ≥0∞)*A*J)^(1/p) :=
      ENNReal.rpow_le_rpow (lintegral_lintegral_le_smul_surface (F := F) ENNReal.coe_ne_top hσ)
        (by positivity)
    _ = _ := by
      have h1 : ENNReal.ofReal p * ENNReal.ofReal (1/p) = 1 := by
        rw [← ENNReal.ofReal_mul hp.le, mul_one_div, div_self hp.ne', ENNReal.ofReal_one]
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      congr 1
      rw [show (A : ℝ≥0∞)*A*ENNReal.ofReal p*(ENNReal.ofReal (1/p)*J) =
        (A : ℝ≥0∞)*A*(ENNReal.ofReal p*ENNReal.ofReal (1/p))*J by ring, h1, mul_one]

end QSH
