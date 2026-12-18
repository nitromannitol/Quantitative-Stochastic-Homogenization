import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma105Neumann
import QuantitativeStochasticHomogenization.Ch10.Sec02.BoundedZeroTrace
import Homogenization.Sobolev.PotentialSolenoidalExact
import Homogenization.Sobolev.Foundations.H10Graph

/-!
# Exercise 10.6: the maximizer of the Dirichlet part of (10.16)

Armstrong–Kuusi–Mourrat, Chapter 10, Section 10.2, Exercise 10.6 (the second equality of (10.17),
"similar" to the first one, p. 399). For a symmetric field, (10.16) splits into the
Neumann part `sup_{∇u ∈ L²_pot(U)} ⨍_U (q·∇u - ½ ∇u·a∇u)`, which is `μ*(U, q)` by (2.1), and the
Dirichlet part `sup_{g ∈ L²_sol(U)} ⨍_U (p·g - ½ g·a⁻¹g)`. The two ingredients of the mirror of
the printed proof of the first equality are proved here.

* **The maximizer** `g` of the Dirichlet part (`exists_dirichletPart_maximizer_of_isBounded`). Since
  `p·g - ½ g·a⁻¹g = ½ ap·p - ½ (g - ap)·a⁻¹(g - ap)` for symmetric `a`, it is the Hilbert-space
  minimizer of the block energy of `(0, g - ap)` (`affineMinimizerMap` for the coercive form
  `∫_D T·A S` of the block coefficient `A`) on the closed space `{0} × L²_sol(D)`, started at
  `(0, -ap)`. Its first variation is `∫_D representativePairing (a x) 0 (T x) 0 (g x - a(x)p) = 0`
  for every `T ∈ L²_sol(D)`, that is, `∫_U T·(a⁻¹g - p) = 0` for symmetric `a`.
* **`L²_sol(U)^⊥ = ∇(H¹₀(U))`** (`isL2Pot0On_of_forall_isL2SolOn`): `L²_sol(U)` is the orthogonal
  complement of the space of `H¹₀(U)` gradients, which is closed on every bounded set
  (`isClosed_hilbertPotentialZeroTrace_of_isBounded`), so its orthogonal complement is that space
  (`isL2Pot0On_of_forall_isL2SolOn_of_isBounded`, `BoundedZeroTrace.lean`).
-/

open MeasureTheory

namespace QSH

variable {d : ℕ} {Λ : ℝ}

section Bridges

open _root_.Homogenization

variable {U : Set (Vec d)}

/-- The space of `H¹₀(U)` gradients is closed in `L²(U)` on a bounded open convex domain. -/
theorem isClosed_hilbertPotentialZeroTrace [NeZero d] (hU : IsOpenBoundedConvexDomain U) :
    IsClosed ((PotentialSolenoidalExact.potentialZeroTrace U : Submodule ℝ (HilbertVectorL2 U)) :
      Set (HilbertVectorL2 U)) :=
  isClosed_hilbertPotentialZeroTrace_of_isBounded hU.isBoundedDomain.isBounded

/-- **`L²_sol(U)^⊥ = ∇(H¹₀(U))`** (the closure of `L²_pot,0`, as used in the mirror of AKM
p. 399): on a bounded open convex domain, a field of `L²(U)` orthogonal to every field of
`L²_sol(U)` is in `L²_pot,0(U)`. -/
theorem isL2Pot0On_of_forall_isL2SolOn [NeZero d]
    (hU : IsOpenBoundedConvexDomain U) {f : Vec d → Vec d}
    (hf : MemLp f 2 (volume.restrict U))
    (horth : ∀ g : Vec d → Vec d, IsL2SolOn U g → ∫ x in U, dot (g x) (f x) = 0) :
    IsL2Pot0On U f :=
  isL2Pot0On_of_forall_isL2SolOn_of_isBounded hU.isBoundedDomain.isBounded hf horth


namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ) (D : _root_.Homogenization.Book.Ch02.Domain d)

/-- **The maximizer `g` of the Dirichlet part of (10.16)** on a bounded open set, the mirror of
`exists_neumannPart_minimizer_of_isBounded`: a field `g ∈ L²_sol(U)` with the first variation
`∫_U representativePairing (a x) 0 (T x) 0 (g x - a(x)p) = 0` for every `T ∈ L²_sol(U)`. The field
`(0, g - ap)` is the Hilbert-space minimizer of the block energy on `(0, -ap) + {0} × L²_sol(U)`, for
the measurable elliptic representative of `a` on `U` (`exists_cgEllipticRepresentativeOn`). -/
theorem exists_dirichletPart_maximizer_of_isBounded [NeZero d] (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hne : U.Nonempty) (p : Vec d) :
    ∃ g : Vec d → Vec d, IsL2SolOn U g ∧
      ∀ T : Vec d → Vec d, IsL2SolOn U T →
        ∫ x in U, representativePairing (a x) 0 (T x) 0 (g x - (a x).mulVec p) = 0 := by
  classical
  have : IsFiniteMeasure (volumeMeasureOn U) := isFiniteMeasure_volumeMeasureOn_of_isBounded hUb
  have hvol : 0 < (volume U).toReal := toReal_volume_pos_of_isOpen hUo hUb hne
  obtain ⟨b, hEll, hab⟩ := a.exists_cgEllipticRepresentativeOn hUo.measurableSet
  let M := (MuCoeffOperatorData.ofIsEllipticFieldOn hEll).toMuOperatorRealizationOfIsEllipticFieldOn
    hEll hvol
  let B := energyBilinOfOperator M.operator
  -- the closed space `{0} × L²_sol(U)`, closed on every set
  let K₀ : Submodule ℝ (HilbertBlockL2 U) :=
    LinearMap.ker (hilbertBlockL2PotentialCLM (U := U)).toLinearMap ⊓
      (PotentialSolenoidalExact.solenoidal U).comap (hilbertBlockL2FluxCLM (U := U)).toLinearMap
  have hK₀ : IsClosed (K₀ : Set (HilbertBlockL2 U)) :=
    (ContinuousLinearMap.isClosed_ker _).inter
      ((Submodule.isClosed_orthogonal _).preimage (ContinuousLinearMap.continuous _))
  let K : ClosedSubmodule ℝ (HilbertBlockL2 U) := ⟨K₀, hK₀⟩
  have hz : MemVectorL2 U (fun _ => (0 : Vec d)) := MemLp.zero
  have hap : MemVectorL2 U (fun x => (a x).mulVec p) := a.memLp_mulVec (memLp_const p)
  let x₀ := toHilbertBlockL2OfComponents hz hap.neg
  let S := affineMinimizerMap K B M.operatorCoercive x₀
  have hk : S - x₀ ∈ K := sub_affineMinimizerMap_apply_mem K B _ x₀
  obtain ⟨hk1, hk2⟩ := hk
  set s := hilbertBlockL2FluxCLM (U := U) (S - x₀) with hsdef
  set g : Vec d → Vec d := ⇑(hilbertVectorL2ToVectorL2 (U := U) s) with hgdef
  have hg : IsL2SolOn U g := isL2SolOn_of_mem_solenoidal hk2
  -- `S - x₀ = (0, g)`
  have hk_eq : S - x₀ = toHilbertBlockL2OfComponents hz hg.1 := by
    refine hilbertBlockL2_ext ?_ ?_
    · rw [hilbertBlockL2PotentialCLM_toHilbertBlockL2OfComponents,
        toHilbertVectorL2OfVecField_zero]
      exact hk1
    · rw [hilbertBlockL2FluxCLM_toHilbertBlockL2OfComponents]
      exact (toHilbertVectorL2OfVecField_hilbertVectorL2ToVectorL2 s).symm
  have hS1 : MemVectorL2 U (fun x => (0 : Vec d) + 0) := hz.add hz
  have hS2 : MemVectorL2 U (fun x => -(a x).mulVec p + g x) := hap.neg.add hg.1
  have hSeq : S = toHilbertBlockL2OfComponents hS1 hS2 := by
    have h1 : toHilbertBlockL2OfComponents hS1 hS2 = x₀ + (S - x₀) := by
      rw [hk_eq]
      exact toHilbertBlockL2OfComponents_add' hz hap.neg hz hg.1
    rw [h1]
    abel
  refine ⟨g, hg, fun T hT => ?_⟩
  have hw : toHilbertBlockL2OfComponents hz hT.1 ∈ K := by
    refine ⟨?_, ?_⟩
    · show hilbertBlockL2PotentialCLM (U := U) _ = 0
      rw [hilbertBlockL2PotentialCLM_toHilbertBlockL2OfComponents,
        toHilbertVectorL2OfVecField_zero]
    · show hilbertBlockL2FluxCLM (U := U) _ ∈ PotentialSolenoidalExact.solenoidal U
      rw [hilbertBlockL2FluxCLM_toHilbertBlockL2OfComponents]
      exact toHilbertVectorL2OfVecField_mem_solenoidal hT
  have h0 : B S (toHilbertBlockL2OfComponents hz hT.1) = 0 :=
    affineMinimizerMap_firstVariation K B M.operatorCoercive x₀ ⟨_, hw⟩
  rw [hSeq, ← toHilbertBlockL2OfBlockField_blockField' hS1 hS2,
    ← toHilbertBlockL2OfBlockField_blockField' hz hT.1,
    M.energyBilin_eq_volumeAverage_swap_of_memBlockL2] at h0
  have h1 : ∫ x in U, blockVecDot (blockField (fun _ => (0 : Vec d)) T x)
      (blockMatVecMul (blockCoeffField b x)
        (blockField (fun x => (0 : Vec d) + 0) (fun x => -(a x).mulVec p + g x) x)) = 0 := by
    unfold volumeAverage at h0
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h (inv_ne_zero hvol.ne')
    · exact h
  rw [← h1]
  refine integral_congr_ae ?_
  filter_upwards [hab] with x hx
  have hcoef : blockCoeffField b x = blockMatrixOfCoeff (a x) := by
    change blockMatrixOfCoeff (b x) = _
    rw [hx]
  rw [hcoef]
  have e := blockVecDot_blockMatrixOfCoeff a x 0 (T x) 0 (-(a x).mulVec p + g x)
  simp only [blockField, add_zero] at e ⊢
  rw [e, neg_add_eq_sub]

/-- **The maximizer `g` of the Dirichlet part of (10.16)**, the mirror of
`exists_neumannPart_minimizer`: a field `g ∈ L²_sol(D)` with the first variation
`∫_D representativePairing (a x) 0 (T x) 0 (g x - a(x)p) = 0` for every `T ∈ L²_sol(D)`. The field
`(0, g - ap)` is the Hilbert-space minimizer of the block energy on `(0, -ap) + {0} × L²_sol(D)`;
for symmetric `a` its block energy is `⨍_D ½ (g - ap)·a⁻¹(g - ap) = ⨍_D (½ g·a⁻¹g - p·g) + ½ ap·p`,
so `g` maximizes `⨍_D (p·g - ½ g·a⁻¹g)` over `L²_sol(D)`. -/
theorem exists_dirichletPart_maximizer [NeZero d] (p : Vec d) :
    ∃ g : Vec d → Vec d, IsL2SolOn D g ∧
      ∀ T : Vec d → Vec d, IsL2SolOn D T →
        ∫ x in (D : Set (Vec d)), representativePairing (a x) 0 (T x) 0 (g x - (a x).mulVec p) =
          0 :=
  a.exists_dirichletPart_maximizer_of_isBounded D.isDomain.1 D.isBoundedDomain.isBounded
    D.nonempty p

end GeneralCoefficientField

end Bridges

end QSH
