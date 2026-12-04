import QuantitativeStochasticHomogenization.Ch08.Sec03.ParabolicTopTangent
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Monad
import PDEFoundation.Sobolev.ClassicalLaplacian

/-!
# Affine caloric polynomials

An affine spatial function is a parabolic polynomial of degree at most one and is
caloric for every constant coefficient matrix.
-/

open Set MeasureTheory

noncomputable section

namespace QSH

/-- The spatial polynomial representing an affine function. -/
def affineSpatialPolynomial {d : ℕ} (c : ℝ) (L : Vec d →L[ℝ] ℝ) :
    MvPolynomial (Fin d) ℝ :=
  MvPolynomial.C c + ∑ i, MvPolynomial.C (L (PDE.basisVec i)) * MvPolynomial.X i

/-- The corresponding space-time polynomial, with `none` denoting time. -/
def affineCaloricPolynomial {d : ℕ} (c : ℝ) (L : Vec d →L[ℝ] ℝ) :
    MvPolynomial (Option (Fin d)) ℝ :=
  MvPolynomial.rename some (affineSpatialPolynomial c L)

theorem affineSpatialPolynomial_totalDegree_le {d : ℕ} (c : ℝ) (L : Vec d →L[ℝ] ℝ) :
    (affineSpatialPolynomial c L).totalDegree ≤ 1 := by
  unfold affineSpatialPolynomial
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · simp
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro i hi
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

theorem affineSpatialPolynomial_eval {d : ℕ} (c : ℝ) (L : Vec d →L[ℝ] ℝ)
    (x : Vec d) : MvPolynomial.eval x (affineSpatialPolynomial c L) = c + L x := by
  have hx : (∑ i : Fin d, x i * L (PDE.basisVec i)) = L x := by
    calc
      _ = L (∑ i : Fin d, x i • PDE.basisVec i) := by
        simp only [map_sum, map_smul, smul_eq_mul]
      _ = L x := by rw [PDE.sum_smul_basisVec]
  simp only [affineSpatialPolynomial, map_add, MvPolynomial.eval_C, map_sum, map_mul,
    MvPolynomial.eval_X]
  rw [← hx]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact mul_comm _ _

theorem affineCaloricPolynomial_eval {d : ℕ} (c : ℝ) (L : Vec d →L[ℝ] ℝ)
    (x : Vec d) (t : ℝ) :
    MvPolynomial.eval ((fun i => i.elim t x)) (affineCaloricPolynomial c L) = c + L x := by
  rw [affineCaloricPolynomial, MvPolynomial.eval_rename]
  exact affineSpatialPolynomial_eval c L x

/-- Substitution of `t²` for time leaves the polynomial unchanged, so its total degree
is its parabolic degree. -/
theorem affineCaloricPolynomial_parabolic_degree_le {d : ℕ} (c : ℝ)
    (L : Vec d →L[ℝ] ℝ) :
    (MvPolynomial.bind₁ ((fun i => i.elim (MvPolynomial.X none ^ 2)
      (fun i => MvPolynomial.X (some i)))) (affineCaloricPolynomial c L)).totalDegree ≤ 1 := by
  rw [affineCaloricPolynomial, MvPolynomial.bind₁_rename]
  change (MvPolynomial.bind₁ (fun i : Fin d => MvPolynomial.X (some i))
    (affineSpatialPolynomial c L)).totalDegree ≤ 1
  change (MvPolynomial.aeval (MvPolynomial.X ∘ some)
    (affineSpatialPolynomial c L)).totalDegree ≤ 1
  rw [← MvPolynomial.rename_eq_aeval]
  exact (MvPolynomial.totalDegree_rename_le _ _).trans (affineSpatialPolynomial_totalDegree_le c L)

theorem affineCaloricPolynomial_time_deriv {d : ℕ} (c : ℝ) (L : Vec d →L[ℝ] ℝ)
    (z : Vec d × ℝ) :
    PDE.parTimeDeriv (fun z => MvPolynomial.eval ((fun i => i.elim z.2 z.1))
      (affineCaloricPolynomial c L)) z = 0 := by
  simp_rw [affineCaloricPolynomial_eval]
  unfold PDE.parTimeDeriv
  rw [fderiv_const_add]
  change fderiv ℝ (fun z : Vec d × ℝ => L z.1) z (0, 1) = 0
  rw [show (fun z : Vec d × ℝ => L z.1) = L.comp (ContinuousLinearMap.fst ℝ (Vec d) ℝ) from rfl]
  simp

theorem affineCaloricPolynomial_second_deriv {d : ℕ} (c : ℝ)
    (L : Vec d →L[ℝ] ℝ) (t : ℝ) (x : Vec d) (i j : Fin d) :
    PDE.euclideanCoordSecondDeriv i j (fun y => MvPolynomial.eval ((fun i => i.elim t y))
      (affineCaloricPolynomial c L)) x = 0 := by
  simp_rw [affineCaloricPolynomial_eval]
  unfold PDE.euclideanCoordSecondDeriv PDE.euclideanCoordDeriv
  simp only [fderiv_const_add, L.fderiv]
  simp

theorem affineCaloricPolynomial_caloric {d : ℕ} (c : ℝ) (L : Vec d →L[ℝ] ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (z : Vec d × ℝ) :
    PDE.parTimeDeriv (fun z => MvPolynomial.eval ((fun i => i.elim z.2 z.1))
      (affineCaloricPolynomial c L)) z -
      ∑ i, ∑ j, A i j * PDE.euclideanCoordSecondDeriv i j
        (fun y => MvPolynomial.eval ((fun i => i.elim z.2 y)) (affineCaloricPolynomial c L)) z.1 = 0 := by
  simp [affineCaloricPolynomial_time_deriv, affineCaloricPolynomial_second_deriv]

theorem exists_top_time_affine_polynomial_ae {d : ℕ} {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M)
    (w : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc (-(r ^ 2)) 0))
    {v : Vec d × ℝ → ℝ}
    (hv : ∀ z ∈ ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0,
      ContDiffAt ℝ (⊤ : ℕ∞) v z)
    (hxx : ∀ z ∈ ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0,
      ‖iteratedFDeriv ℝ 2 (fun x => v (x, z.2)) z.1‖ ≤ M)
    (ht : ∀ z ∈ ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0,
      |PDE.parTimeDeriv v z| ≤ M)
    (heq : v =ᵐ[volume.restrict (ball (0 : Vec d) r ×ˢ Ioo (-(r ^ 2)) 0)] w.toFun) :
    ∃ (c : ℝ) (L : Vec d →L[ℝ] ℝ), ∀ s : ℝ, 0 < s → s ≤ r →
      (∀ᵐ z ∂(volume.restrict (parabolicCylinder d s)),
        |w.toFun z - MvPolynomial.eval ((fun i => i.elim z.2 z.1))
          (affineCaloricPolynomial c L)| ≤ (3 / 2 : ℝ) * M * s ^ 2) ∧
      eLpNorm (fun z => w.toFun z - MvPolynomial.eval ((fun i => i.elim z.2 z.1))
        (affineCaloricPolynomial c L)) ⊤ (volume.restrict (parabolicCylinder d s)) ≤
          ENNReal.ofReal ((3 / 2 : ℝ) * M * s ^ 2) := by
  obtain ⟨c, L, h⟩ := exists_top_time_affine_ae hr hM w hv hxx ht heq
  refine ⟨c, L, ?_⟩
  simpa only [affineCaloricPolynomial_eval] using h

end QSH
