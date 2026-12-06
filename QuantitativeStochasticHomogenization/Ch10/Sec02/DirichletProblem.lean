import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma107
import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma109
import QuantitativeStochasticHomogenization.Ch02.Sec01.DualEnergy
import Homogenization.PDE.DirichletRHS
import Homogenization.Sobolev.PotentialSolenoidalL2Realization

/-!
# The Dirichlet problem for a nonsymmetric field of `Ω` with affine boundary data

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 10, Section 10.1 and the proof of Lemma 10.17: for a field `a` of the set `Ω` of (10.2)
(not necessarily symmetric) on a bounded open convex domain `D` and `e ∈ ℝ^d`, there is
`u ∈ H¹(D)` with `u - e·x ∈ H¹₀(D)` and `-∇·(a∇u) = 0` in `D`, that is `∫_D ∇φ·a∇u = 0` for
every `φ ∈ H¹₀(D)`.

The existence of the corrector `v ∈ H¹₀(D)` with `-∇·(a∇v) = ∇·(a e)` is the Lax–Milgram
theorem on the Hilbert space of gradients of `H¹₀(D)`, already available in the coarse-graining
library (`exists_isZeroTraceDirichletRhsWeakSolution_of_potentialZeroTraceClosureRealization`)
for the coefficient fields satisfying the ellipticity condition of the library, which does not
require symmetry. This file transfers a field of `Ω` to it (through `toCGCoeffOn` and the
pointwise representative), applies it with the forcing `-a e` and puts `u = e·x + v`.
The result is in the form consumed by `proposition_10_3_attained`.
-/

open MeasureTheory

namespace QSH

variable {d : ℕ} {Λ : ℝ}

private theorem vecDot_matVecMul_pointwise (A : Mat d) (e r Φ : Vec d) :
    dot Φ (A.mulVec (e + r)) =
      _root_.Homogenization.vecDot (_root_.Homogenization.matVecMul A r) Φ -
        _root_.Homogenization.vecDot (-(A.mulVec e)) Φ := by
  have h1 : ∀ x y : Vec d, _root_.Homogenization.vecDot x y = x ⬝ᵥ y := fun _ _ => rfl
  have h2 : _root_.Homogenization.matVecMul A r = A.mulVec r := rfl
  have h3 : dot Φ (A.mulVec (e + r)) = Φ ⬝ᵥ A.mulVec (e + r) := rfl
  rw [h3, h1, h1, h2, Matrix.mulVec_add, dotProduct_add, neg_dotProduct,
    dotProduct_comm Φ (A.mulVec r), dotProduct_comm Φ (A.mulVec e)]
  ring

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ)

/-- The Dirichlet problem with affine data for a nonsymmetric field of `Ω`, in positive dimension. -/
theorem exists_affineDirichlet_solution_of_neZero [NeZero d]
    (D : _root_.Homogenization.Book.Ch02.Domain d) (e : Vec d) :
    ∃ (u : Vec d → ℝ) (G : Vec d → Vec d),
      H01 (D : Set (Vec d)) (fun x => u x - dot e x) (fun x => G x - e) ∧
        H1 (D : Set (Vec d)) u G ∧
        IsNegDivergenceOn (D : Set (Vec d)) (fun x => (a x).mulVec (G x)) (fun _ _ => 0) := by
  classical
  let U : Set (Vec d) := (D : Set (Vec d))
  have hU : _root_.Homogenization.IsOpenBoundedConvexDomain U := D.isDomain
  have : IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn U) :=
    hU.isFiniteMeasure_restrict_volume
  have hUt : volume U ≠ ⊤ := hU.volume_lt_top.ne
  have hbdd : Bornology.IsBounded U := hU.isBoundedDomain.isBounded
  let a' := a.toCGCoeffOn D
  let b := _root_.Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffOn D a'
  have hEll := _root_.Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffOn_isEllipticFieldOn D a'
  have hab : ∀ᵐ x ∂(volume.restrict U), b.toCoeffField x = a'.toCoeffField x :=
    _root_.Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffOn_ae_eq D a'
  have hRealize :=
    _root_.Homogenization.PotentialSolenoidalL2Data.hasPotentialZeroTraceClosureRealization_of_isOpenBoundedConvexDomain
      hU
  -- the forcing `g = -a e`
  have hae : MemLp (fun x => (a x).mulVec e) 2 (volume.restrict U) :=
    a.memLp_mulVec (memLp_const e)
  have hg : _root_.Homogenization.MemVectorL2 U (fun x => -((a x).mulVec e)) := hae.neg
  obtain ⟨v, hv⟩ :=
    _root_.Homogenization.exists_isZeroTraceDirichletRhsWeakSolution_of_potentialZeroTraceClosureRealization
      (a := b.toCoeffField) (U := U) (g := fun x => -((a x).mulVec e)) (lam := b.lam)
      (Lam := b.Lam) hg hRealize D.nonempty hEll
  have hw : H01 U v.toH1Function.toFun v.toH1Function.grad := H01.ofCGH10Function hUt v
  have hgr : _root_.Homogenization.MemVectorL2 U v.toH1Function.grad :=
    v.toH1Function.grad_memVectorL2
  refine ⟨fun x => dot e x + v.toH1Function.toFun x, fun x => e + v.toH1Function.grad x,
    ?_, ?_, ?_⟩
  · have e1 : (fun x => dot e x + v.toH1Function.toFun x - dot e x) = v.toH1Function.toFun := by
      funext x
      ring
    have e2 : (fun x => e + v.toH1Function.grad x - e) = v.toH1Function.grad := by
      funext x
      simp
    rw [e1, e2]
    exact hw
  · exact (H1.linear hbdd e).add hw.h1
  · intro φ Φ hφ
    have hΦ : _root_.Homogenization.MemVectorL2 U Φ := hφ.2.1
    have hvφ := hv hφ.toCGH10Function
    rw [H01.toCGH10Function_grad] at hvφ
    have hI1 : IntegrableOn
        (fun x => _root_.Homogenization.vecDot
          (_root_.Homogenization.matVecMul (b.toCoeffField x) (v.toH1Function.grad x)) (Φ x)) U :=
      _root_.Homogenization.integrableOn_vecDot_of_memVectorL2
        (_root_.Homogenization.memVectorL2_matVecMul_of_isEllipticFieldOn hEll hgr) hΦ
    have hI2 : IntegrableOn
        (fun x => _root_.Homogenization.vecDot (-((a x).mulVec e)) (Φ x)) U :=
      _root_.Homogenization.integrableOn_vecDot_of_memVectorL2 hg hΦ
    have hcongr : ∫ x in U, dot (Φ x) ((a x).mulVec (e + v.toH1Function.grad x)) =
        ∫ x in U, (_root_.Homogenization.vecDot
          (_root_.Homogenization.matVecMul (b.toCoeffField x) (v.toH1Function.grad x)) (Φ x) -
            _root_.Homogenization.vecDot (-((a x).mulVec e)) (Φ x)) := by
      refine integral_congr_ae ?_
      filter_upwards [hab] with x hx
      have hx' : b.toCoeffField x = a x := hx
      rw [hx']
      exact vecDot_matVecMul_pointwise (a x) e _ _
    change ∫ x in U, dot (Φ x) ((a x).mulVec (e + v.toH1Function.grad x)) = 0
    rw [hcongr, integral_sub hI1 hI2, hvφ, sub_self]

/-- **The Dirichlet problem with affine data for a nonsymmetric field of `Ω`** on a bounded open
convex domain `D`: for `e ∈ ℝ^d` there are `u ∈ H¹(D)` with gradient `G` such that
`u - e·x ∈ H¹₀(D)` (with gradient `G - e`) and `-∇·(a∇u) = 0` in `D`, in the form
`IsNegDivergenceOn D (a∇u) 0` consumed by `proposition_10_3_attained`. -/
theorem exists_affineDirichlet_solution (D : _root_.Homogenization.Book.Ch02.Domain d)
    (e : Vec d) :
    ∃ (u : Vec d → ℝ) (G : Vec d → Vec d),
      H01 (D : Set (Vec d)) (fun x => u x - dot e x) (fun x => G x - e) ∧
        H1 (D : Set (Vec d)) u G ∧
        IsNegDivergenceOn (D : Set (Vec d)) (fun x => (a x).mulVec (G x)) (fun _ _ => 0) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨fun _ => 0, fun _ => 0, ?_, H1_zero _, ?_⟩
    · have e1 : (fun x : Vec 0 => (0 : ℝ) - dot e x) = fun _ => 0 := by
        funext x
        simp [dot]
      have e2 : (fun _ : Vec 0 => (0 : Vec 0) - e) = fun _ => 0 := by
        funext x
        exact Subsingleton.elim _ _
      rw [e1, e2]
      exact H01_zero _
    · intro φ Φ _
      simp [dot]
  · have : NeZero d := ⟨hd.ne'⟩
    exact a.exists_affineDirichlet_solution_of_neZero D e

end GeneralCoefficientField

end QSH
