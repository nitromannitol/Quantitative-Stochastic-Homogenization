import QuantitativeStochasticHomogenization.Ch08.Sec03.ConstantCaloricWeakForm
import EllipticRegularity.Parabolic.Chain.Calculus

/-!
# Localization of constant-coefficient caloric functions

The distributional equation for a weak caloric function multiplied by a smooth cutoff.
-/

open MeasureTheory Set
open scoped BigOperators

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The constant-coefficient adjoint parabolic operator on smooth tests. -/
def caloricOp (A : PDE.Mat d) (f : Vec d × ℝ → ℝ) (z : Vec d × ℝ) : ℝ :=
  PDE.parTimeDeriv f z + ∑ i : Fin d, ∑ j : Fin d, A i j *
    PDE.parSpaceGrad (fun w => PDE.parSpaceGrad f w i) z j

private theorem grad_smooth {f : Vec d × ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (fun z => PDE.parSpaceGrad f z i) :=
  (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

private theorem op_continuous (A : PDE.Mat d) {f : Vec d × ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : Continuous (caloricOp A f) := by
  apply Continuous.add
  · exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  · exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul (((grad_smooth hf i).continuous_fderiv (by simp)).clm_apply continuous_const)

private theorem grad_mul_grad (f g : Vec d × ℝ → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (i j : Fin d) (z : Vec d × ℝ) :
    PDE.parSpaceGrad (fun w => PDE.parSpaceGrad (fun v => f v * g v) w i) z j =
      g z * PDE.parSpaceGrad (fun w => PDE.parSpaceGrad f w i) z j +
      f z * PDE.parSpaceGrad (fun w => PDE.parSpaceGrad g w i) z j +
      PDE.parSpaceGrad f z i * PDE.parSpaceGrad g z j +
      PDE.parSpaceGrad f z j * PDE.parSpaceGrad g z i := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
  have hfi : ContDiff ℝ 1 (fun w => PDE.parSpaceGrad f w i) := (grad_smooth hf i).of_le (by simp)
  have hgi : ContDiff ℝ 1 (fun w => PDE.parSpaceGrad g w i) := (grad_smooth hg i).of_le (by simp)
  have he : (fun w => PDE.parSpaceGrad (fun v => f v * g v) w i) =
      (fun w => g w * PDE.parSpaceGrad f w i) + (fun w => f w * PDE.parSpaceGrad g w i) := by
    funext w
    rw [PDE.Parabolic.Chain.parSpaceGrad_mul hf1 hg1]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [he]
  have ha := ((hg1.mul hfi).differentiable (by norm_num) z).hasFDerivAt
  have hb := ((hf1.mul hgi).differentiable (by norm_num) z).hasFDerivAt
  change fderiv ℝ ((fun w => g w * PDE.parSpaceGrad f w i) +
    (fun w => f w * PDE.parSpaceGrad g w i)) z (PDE.basisVec j, 0) = _
  rw [(ha.add hb).fderiv]
  simp only [add_apply]
  change PDE.parSpaceGrad (fun w => g w * PDE.parSpaceGrad f w i) z j +
    PDE.parSpaceGrad (fun w => f w * PDE.parSpaceGrad g w i) z j = _
  rw [PDE.Parabolic.Chain.parSpaceGrad_mul hg1 hfi,
    PDE.Parabolic.Chain.parSpaceGrad_mul hf1 hgi]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem op_mul (A : PDE.Mat d) (f g : Vec d × ℝ → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (z : Vec d × ℝ) :
    caloricOp A (fun w => f w * g w) z =
      f z * caloricOp A g z + (g z * caloricOp A f z +
      ∑ i : Fin d, ∑ j : Fin d, A i j *
        (PDE.parSpaceGrad f z i * PDE.parSpaceGrad g z j +
         PDE.parSpaceGrad f z j * PDE.parSpaceGrad g z i)) := by
  have hs : (∑ i : Fin d, ∑ j : Fin d, A i j *
      (g z * PDE.parSpaceGrad (fun w => PDE.parSpaceGrad f w i) z j +
       f z * PDE.parSpaceGrad (fun w => PDE.parSpaceGrad g w i) z j +
       PDE.parSpaceGrad f z i * PDE.parSpaceGrad g z j +
       PDE.parSpaceGrad f z j * PDE.parSpaceGrad g z i)) =
      f z * (∑ i : Fin d, ∑ j : Fin d, A i j *
        PDE.parSpaceGrad (fun w => PDE.parSpaceGrad g w i) z j) +
      (g z * (∑ i : Fin d, ∑ j : Fin d, A i j *
        PDE.parSpaceGrad (fun w => PDE.parSpaceGrad f w i) z j) +
       ∑ i : Fin d, ∑ j : Fin d, A i j *
        (PDE.parSpaceGrad f z i * PDE.parSpaceGrad g z j +
         PDE.parSpaceGrad f z j * PDE.parSpaceGrad g z i)) := by
    calc
      _ = ∑ i : Fin d, ∑ j : Fin d,
          (f z * (A i j * PDE.parSpaceGrad (fun w => PDE.parSpaceGrad g w i) z j) +
           (g z * (A i j * PDE.parSpaceGrad (fun w => PDE.parSpaceGrad f w i) z j) +
            A i j * (PDE.parSpaceGrad f z i * PDE.parSpaceGrad g z j +
              PDE.parSpaceGrad f z j * PDE.parSpaceGrad g z i))) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [caloricOp, PDE.Parabolic.Chain.parTimeDeriv_mul (hf.of_le (by simp))
    (hg.of_le (by simp)), grad_mul_grad f g hf hg, hs]
  ring

/-- A compactly supported cutoff localizes the constant-coefficient weak equation.
Both integrands are integrable, even when the smooth test is not compactly supported. -/
theorem integral_constant_caloric_cutoff_of_product_support {U : Set (Vec d)} {I : Set ℝ}
    (A : PDE.Mat d) (u : PDE.ParH1Function U I)
    (hu : PDE.IsParabolicWeakSolution (fun _ => A) U I u)
    (χ ψ : Vec d × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hχc : HasCompactSupport χ)
    (hχs : tsupport (fun z => χ z * ψ z) ⊆ U ×ˢ interior I) :
    IntegrableOn (fun z => (χ z * u.toFun z) * caloricOp A ψ z) (U ×ˢ I) ∧
    IntegrableOn (fun z => u.toFun z * (ψ z * caloricOp A χ z +
      ∑ i : Fin d, ∑ j : Fin d, A i j *
        (PDE.parSpaceGrad χ z i * PDE.parSpaceGrad ψ z j +
         PDE.parSpaceGrad χ z j * PDE.parSpaceGrad ψ z i))) (U ×ˢ I) ∧
    (∫ z in U ×ˢ I, (χ z * u.toFun z) * caloricOp A ψ z) =
      -(∫ z in U ×ˢ I, u.toFun z * (ψ z * caloricOp A χ z +
        ∑ i : Fin d, ∑ j : Fin d, A i j *
          (PDE.parSpaceGrad χ z i * PDE.parSpaceGrad ψ z j +
           PDE.parSpaceGrad χ z j * PDE.parSpaceGrad ψ z i))) := by
  have hprod := integral_constant_caloric_adjoint A u hu (fun z => χ z * ψ z)
    (hχ.mul hψ) hχc.mul_right hχs
  have hleft : IntegrableOn (fun z => (χ z * u.toFun z) * caloricOp A ψ z) (U ×ˢ I) := by
    have hc : Continuous (fun z => χ z * caloricOp A ψ z) := hχ.continuous.mul (op_continuous A hψ)
    have hcomp : HasCompactSupport (fun z => χ z * caloricOp A ψ z) := hχc.mul_right
    have hi := u.memL2.integrable_mul ((hc.memLp_of_hasCompactSupport (p := 2) hcomp).restrict _)
    have he : (fun z => (χ z * u.toFun z) * caloricOp A ψ z) =
        (fun z => u.toFun z * (χ z * caloricOp A ψ z)) := by
      funext z
      ring
    rw [he]
    exact hi
  have hright : IntegrableOn (fun z => u.toFun z * (ψ z * caloricOp A χ z +
      ∑ i : Fin d, ∑ j : Fin d, A i j *
        (PDE.parSpaceGrad χ z i * PDE.parSpaceGrad ψ z j +
         PDE.parSpaceGrad χ z j * PDE.parSpaceGrad ψ z i))) (U ×ˢ I) := by
    have hi : IntegrableOn (fun z => u.toFun z * caloricOp A (fun w => χ w * ψ w) z) (U ×ˢ I) := hprod.1
    have he : (fun z => u.toFun z * (ψ z * caloricOp A χ z +
        ∑ i : Fin d, ∑ j : Fin d, A i j *
          (PDE.parSpaceGrad χ z i * PDE.parSpaceGrad ψ z j +
           PDE.parSpaceGrad χ z j * PDE.parSpaceGrad ψ z i))) =
        (fun z => u.toFun z * caloricOp A (fun w => χ w * ψ w) z -
          (χ z * u.toFun z) * caloricOp A ψ z) := by
      funext z
      rw [op_mul A χ ψ hχ hψ]
      ring
    rw [he]
    exact hi.sub hleft
  refine ⟨hleft, hright, ?_⟩
  have he : (fun z => u.toFun z * caloricOp A (fun w => χ w * ψ w) z) =
      (fun z => (χ z * u.toFun z) * caloricOp A ψ z +
        u.toFun z * (ψ z * caloricOp A χ z +
          ∑ i : Fin d, ∑ j : Fin d, A i j *
            (PDE.parSpaceGrad χ z i * PDE.parSpaceGrad ψ z j +
             PDE.parSpaceGrad χ z j * PDE.parSpaceGrad ψ z i))) := by
    funext z
    rw [op_mul A χ ψ hχ hψ]
    ring
  have hzero : (∫ z in U ×ˢ I, u.toFun z * caloricOp A (fun w => χ w * ψ w) z) = 0 := hprod.2
  rw [he, integral_add hleft hright] at hzero
  linarith

/-- A compactly supported cutoff localizes the constant-coefficient weak equation. -/
theorem integral_constant_caloric_cutoff {U : Set (Vec d)} {I : Set ℝ}
    (A : PDE.Mat d) (u : PDE.ParH1Function U I)
    (hu : PDE.IsParabolicWeakSolution (fun _ => A) U I u)
    (χ ψ : Vec d × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ U ×ˢ interior I) :
    IntegrableOn (fun z => (χ z * u.toFun z) * caloricOp A ψ z) (U ×ˢ I) ∧
    IntegrableOn (fun z => u.toFun z * (ψ z * caloricOp A χ z +
      ∑ i : Fin d, ∑ j : Fin d, A i j *
        (PDE.parSpaceGrad χ z i * PDE.parSpaceGrad ψ z j +
         PDE.parSpaceGrad χ z j * PDE.parSpaceGrad ψ z i))) (U ×ˢ I) ∧
    (∫ z in U ×ˢ I, (χ z * u.toFun z) * caloricOp A ψ z) =
      -(∫ z in U ×ˢ I, u.toFun z * (ψ z * caloricOp A χ z +
        ∑ i : Fin d, ∑ j : Fin d, A i j *
          (PDE.parSpaceGrad χ z i * PDE.parSpaceGrad ψ z j +
           PDE.parSpaceGrad χ z j * PDE.parSpaceGrad ψ z i))) := by
  exact integral_constant_caloric_cutoff_of_product_support A u hu χ ψ hχ hψ hχc
    (tsupport_mul_subset_left.trans hχs)

end QSH
