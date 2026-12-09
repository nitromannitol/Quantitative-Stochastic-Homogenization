import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma105Neumann
import Homogenization.Sobolev.PotentialSolenoidalExact
import Homogenization.Sobolev.Foundations.H10Graph

/-!
# Exercise 10.6: the maximizer of the Dirichlet part of (10.16)

Armstrong–Kuusi–Mourrat, Chapter 10, Section 10.2, Exercise 10.6 (the second equality of (10.17),
"similar" to the first one, AKM 24645-24647). For a symmetric field, (10.16) splits into the
Neumann part `sup_{∇u ∈ L²_pot(U)} ⨍_U (q·∇u - ½ ∇u·a∇u)`, which is `μ*(U, q)` by (2.1), and the
Dirichlet part `sup_{g ∈ L²_sol(U)} ⨍_U (p·g - ½ g·a⁻¹g)`. The two ingredients of the mirror of
the printed proof of the first equality are proved here.

* **The maximizer** `g` of the Dirichlet part (`exists_dirichletPart_maximizer`). Since
  `p·g - ½ g·a⁻¹g = ½ ap·p - ½ (g - ap)·a⁻¹(g - ap)` for symmetric `a`, it is the Hilbert-space
  minimizer of the block energy of `(0, g - ap)` (`affineMinimizerMap` for the coercive form
  `∫_D T·A S` of the block coefficient `A`) on the closed space `{0} × L²_sol(D)`, started at
  `(0, -ap)`. Its first variation is `∫_D representativePairing (a x) 0 (T x) 0 (g x - a(x)p) = 0`
  for every `T ∈ L²_sol(D)`, that is, `∫_U T·(a⁻¹g - p) = 0` for symmetric `a`.
* **`L²_sol(U)^⊥ = ∇(H¹₀(U))`** (`isL2Pot0On_of_forall_isL2SolOn`): `L²_sol(U)` is the orthogonal
  complement of the space of `H¹₀(U)` gradients, which is closed on a bounded open convex domain
  (`isClosed_range_gradientCLM`), so its orthogonal complement is that space.
-/

open MeasureTheory

namespace QSH

variable {d : ℕ} {Λ : ℝ}

section Bridges

open _root_.Homogenization

variable {U : Set (Vec d)}

/-- The potential component of a block field built from components. -/
theorem hilbertBlockL2PotentialCLM_toHilbertBlockL2OfComponents {f g : Vec d → Vec d}
    (hf : MemVectorL2 U f) (hg : MemVectorL2 U g) :
    hilbertBlockL2PotentialCLM (U := U) (toHilbertBlockL2OfComponents hf hg) =
      toHilbertVectorL2OfVecField hf := by
  apply Lp.ext
  filter_upwards [coeFn_hilbertBlockL2PotentialCLM (U := U) (toHilbertBlockL2OfComponents hf hg),
    coeFn_toHilbertBlockL2OfComponents hf hg, coeFn_toHilbertVectorL2OfVecField hf]
    with x h1 h2 h3
  rw [h1, h2, h3]
  simp [hilbertBlockField, hilbertifyBlockField, hilbertifyVecField, blockField]

/-- The flux component of a block field built from components. -/
theorem hilbertBlockL2FluxCLM_toHilbertBlockL2OfComponents {f g : Vec d → Vec d}
    (hf : MemVectorL2 U f) (hg : MemVectorL2 U g) :
    hilbertBlockL2FluxCLM (U := U) (toHilbertBlockL2OfComponents hf hg) =
      toHilbertVectorL2OfVecField hg := by
  apply Lp.ext
  filter_upwards [coeFn_hilbertBlockL2FluxCLM (U := U) (toHilbertBlockL2OfComponents hf hg),
    coeFn_toHilbertBlockL2OfComponents hf hg, coeFn_toHilbertVectorL2OfVecField hg]
    with x h1 h2 h3
  rw [h1, h2, h3]
  simp [hilbertBlockField, hilbertifyBlockField, hilbertifyVecField, blockField]

/-- A block field is determined by its two components. -/
theorem hilbertBlockL2_ext {F G : HilbertBlockL2 U}
    (h1 : hilbertBlockL2PotentialCLM (U := U) F = hilbertBlockL2PotentialCLM (U := U) G)
    (h2 : hilbertBlockL2FluxCLM (U := U) F = hilbertBlockL2FluxCLM (U := U) G) : F = G := by
  apply Lp.ext
  filter_upwards [coeFn_hilbertBlockL2PotentialCLM (U := U) F,
    coeFn_hilbertBlockL2PotentialCLM (U := U) G, coeFn_hilbertBlockL2FluxCLM (U := U) F,
    coeFn_hilbertBlockL2FluxCLM (U := U) G,
    (Lp.ext_iff.1 h1 : _ =ᵐ[volumeMeasureOn U] _), (Lp.ext_iff.1 h2 : _ =ᵐ[volumeMeasureOn U] _)]
    with x hF1 hG1 hF2 hG2 e1 e2
  exact HilbertBlockVec.ext (by rw [← hF1, ← hG1, e1]) (by rw [← hF2, ← hG2, e2])

/-- The zero field. -/
theorem toHilbertVectorL2OfVecField_zero (hz : MemVectorL2 U (fun _ => (0 : Vec d))) :
    toHilbertVectorL2OfVecField hz = 0 := by
  apply Lp.ext
  filter_upwards [coeFn_toHilbertVectorL2OfVecField hz, Lp.coeFn_zero (HilbertVec d) 2
    (volumeMeasureOn U)] with x h1 h2
  rw [h1, h2]
  ext i
  simp [hilbertifyVecField]

/-- A field of `L²(U)` is the field of its representative. -/
theorem toHilbertVectorL2OfVecField_hilbertVectorL2ToVectorL2 (s : HilbertVectorL2 U) :
    toHilbertVectorL2OfVecField (Lp.memLp (hilbertVectorL2ToVectorL2 (U := U) s)) = s := by
  rw [← vectorL2ToHilbertVectorL2_toVectorL2 (Lp.memLp (hilbertVectorL2ToVectorL2 (U := U) s))]
  rw [show toVectorL2 (Lp.memLp (hilbertVectorL2ToVectorL2 (U := U) s)) =
    hilbertVectorL2ToVectorL2 (U := U) s from Lp.toLp_coeFn _ _]
  exact vectorL2ToHilbertVectorL2_hilbertVectorL2ToVectorL2 s

/-- A field of `L²_sol(U)` is in the space `L²_sol(U)` of the Hilbert-space construction. -/
theorem toHilbertVectorL2OfVecField_mem_solenoidal {g : Vec d → Vec d} (hg : IsL2SolOn U g) :
    toHilbertVectorL2OfVecField hg.1 ∈ PotentialSolenoidalExact.solenoidal U := by
  rw [PotentialSolenoidalExact.mem_solenoidal_iff]
  intro u
  rw [H1Function.gradToHilbertVectorL2, inner_toHilbertVectorL2OfVecField_eq_integral]
  exact hg.2 u

/-- The representative of an element of the space `L²_sol(U)` of the Hilbert-space construction
is in `L²_sol(U)`. -/
theorem isL2SolOn_of_mem_solenoidal {s : HilbertVectorL2 U}
    (hs : s ∈ PotentialSolenoidalExact.solenoidal U) :
    IsL2SolOn U (hilbertVectorL2ToVectorL2 (U := U) s) := by
  refine ⟨Lp.memLp _, fun u => ?_⟩
  have h := (PotentialSolenoidalExact.mem_solenoidal_iff s).1 hs u
  rw [← toHilbertVectorL2OfVecField_hilbertVectorL2ToVectorL2 s, H1Function.gradToHilbertVectorL2,
    inner_toHilbertVectorL2OfVecField_eq_integral] at h
  exact h

/-- The space of `H¹₀(U)` gradients is closed in `L²(U)` on a bounded open convex domain. -/
theorem isClosed_hilbertPotentialZeroTrace [NeZero d] (hU : IsOpenBoundedConvexDomain U) :
    IsClosed ((PotentialSolenoidalExact.potentialZeroTrace U : Submodule ℝ (HilbertVectorL2 U)) :
      Set (HilbertVectorL2 U)) := by
  have e : ((PotentialSolenoidalExact.potentialZeroTrace U : Submodule ℝ (HilbertVectorL2 U)) :
      Set (HilbertVectorL2 U)) = Set.range (H10GraphClosed.gradientCLM (d := d) (U := U)) := by
    ext F
    constructor
    · rintro ⟨u, rfl⟩
      have hmem : (u.toH1Function.toScalarL2, u.toH1Function.gradToHilbertVectorL2) ∈
          (h10GraphClosedSubmodule U).toSubmodule := by
        show _ ∈ closure (_ : Set _)
        exact subset_closure (h10_pair_mem_h10GraphSubmodule u)
      exact ⟨⟨_, hmem⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨u, -, hu⟩ := exists_h10Function_of_mem_h10GraphClosedSubmodule hU z.2
      exact ⟨u, hu⟩
  rw [e]
  exact H10GraphClosed.isClosed_range_gradientCLM hU

/-- **`L²_sol(U)^⊥ = ∇(H¹₀(U))`** (the closure of `L²_pot,0`, as used in the mirror of AKM
24625-24629): on a bounded open convex domain, a field of `L²(U)` orthogonal to every field of
`L²_sol(U)` is in `L²_pot,0(U)`. -/
theorem isL2Pot0On_of_forall_isL2SolOn [NeZero d]
    (hU : IsOpenBoundedConvexDomain U) {f : Vec d → Vec d}
    (hf : MemLp f 2 (volume.restrict U))
    (horth : ∀ g : Vec d → Vec d, IsL2SolOn U g → ∫ x in U, dot (g x) (f x) = 0) :
    IsL2Pot0On U f := by
  have hF : toHilbertVectorL2OfVecField (U := U) hf ∈
      (PotentialSolenoidalExact.solenoidal U)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro s hs
    have hg := isL2SolOn_of_mem_solenoidal hs
    rw [← toHilbertVectorL2OfVecField_hilbertVectorL2ToVectorL2 s,
      inner_toHilbertVectorL2OfVecField_eq_integral]
    exact horth _ hg
  rw [PotentialSolenoidalExact.solenoidal, Submodule.orthogonal_orthogonal_eq_closure,
    IsClosed.submodule_topologicalClosure_eq (isClosed_hilbertPotentialZeroTrace hU)] at hF
  obtain ⟨u, hu⟩ := hF
  refine ⟨hf, u, ?_⟩
  filter_upwards [coeFn_toHilbertVectorL2OfVecField (U := U) hf,
    u.toH1Function.coeFn_gradToHilbertVectorL2] with x h1 h2
  rw [← hu, h2] at h1
  have e := congrArg HilbertVec.toVec h1
  simpa [hilbertifyVecField] using e.symm


namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ) (D : _root_.Homogenization.Book.Ch02.Domain d)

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
          0 := by
  classical
  let U : Set (Vec d) := (D : Set (Vec d))
  have hU : IsOpenBoundedConvexDomain U := D.isDomain
  have : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  have hvol : 0 < (volume U).toReal := Internal.Ch02.BookCh02.domain_volume_pos D
  let a' := a.toCGCoeffOn D
  let b := Internal.Ch02.BookCh02.pointwiseCoeffOn D a'
  have hEll := Internal.Ch02.BookCh02.pointwiseCoeffOn_isEllipticFieldOn D a'
  have hab := Internal.Ch02.BookCh02.pointwiseCoeffOn_ae_eq D a'
  let M := (MuCoeffOperatorData.ofIsEllipticFieldOn hEll).toMuOperatorRealizationOfIsEllipticFieldOn
    hEll hvol
  let B := energyBilinOfOperator M.operator
  -- the closed space `{0} × L²_sol(D)`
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
      (blockMatVecMul (blockCoeffField b.toCoeffField x)
        (blockField (fun x => (0 : Vec d) + 0) (fun x => -(a x).mulVec p + g x) x)) = 0 := by
    unfold volumeAverage at h0
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h (inv_ne_zero hvol.ne')
    · exact h
  rw [← h1]
  refine integral_congr_ae ?_
  have hab' : ∀ᵐ x ∂(volume.restrict U), b.toCoeffField x = a'.toCoeffField x := hab
  filter_upwards [hab'] with x hx
  have hcoef : blockCoeffField b.toCoeffField x = Book.Ch02.blockMatrixField a' x := by
    change blockMatrixOfCoeff (b.toCoeffField x) = blockMatrixOfCoeff (a'.toCoeffField x)
    rw [hx]
  rw [hcoef]
  have e := blockVecDot_blockMatrixField (D := D) a x 0 (T x) 0 (-(a x).mulVec p + g x)
  simp only [blockField, add_zero] at e ⊢
  rw [e, neg_add_eq_sub]

end GeneralCoefficientField

end Bridges

end QSH
