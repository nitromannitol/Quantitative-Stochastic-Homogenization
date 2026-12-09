import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma1010
import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma109

/-!
# Lemma 10.5: the minimizer of the Neumann part of (10.18)

Armstrong–Kuusi–Mourrat, Chapter 10, Section 10.2, proof of Lemma 10.5: "We denote by `h(·, U, q)`
the solenoidal field achieving the infimum in the last term above", the infimum of
`⨍_U ½ h·a⁻¹h` over `h ∈ q + L²_sol,0(U)` in (10.18).

The field is obtained from the Hilbert-space minimization of the coarse-graining library
(`affineMinimizerMap`), for the coercive form `∫_D T·A S` of the block coefficient `A` on the closed
space `L²_pot,0(D) × L²_sol,0(D)`, started at `(0, q)`. Its second component `h = q + T₂` lies in
`q + L²_sol,0(D)` and has the first variation of the library (`affineMinimizerMap_firstVariation`):
`∫_D representativePairing (a x) T₁' T₂' (T₁ x) (h x) = 0` for all
`(T₁', T₂') ∈ L²_pot,0(D) × L²_sol,0(D)`. For the symmetric fields of Lemma 10.5 the block form
splits (`representativePairing (a x) 0 T' S₁ S₂ = T'·a⁻¹S₂`), so this is the first variation
printed in the proof: `∫_U g·a⁻¹h = 0` for every `g ∈ L²_sol,0(U)`.

* `exists_neumannPart_minimizer`.
-/

open MeasureTheory

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- A block field built from components, in the two forms of the library. -/
theorem toHilbertBlockL2OfBlockField_blockField' {U : Set (Vec d)} {f g : Vec d → Vec d}
    (hf : _root_.Homogenization.MemVectorL2 U f) (hg : _root_.Homogenization.MemVectorL2 U g) :
    _root_.Homogenization.toHilbertBlockL2OfBlockField
        (_root_.Homogenization.memBlockL2_blockField hf hg) =
      _root_.Homogenization.toHilbertBlockL2OfComponents hf hg := by
  apply MeasureTheory.Lp.ext
  filter_upwards [_root_.Homogenization.coeFn_toHilbertBlockL2OfBlockField
      (_root_.Homogenization.memBlockL2_blockField hf hg),
    _root_.Homogenization.coeFn_toHilbertBlockL2OfComponents hf hg] with x h1 h2
  rw [h1, h2]
  rfl

/-- Additivity of the block field built from components. -/
theorem toHilbertBlockL2OfComponents_add' {U : Set (Vec d)} {f g f' g' : Vec d → Vec d}
    (hf : _root_.Homogenization.MemVectorL2 U f) (hg : _root_.Homogenization.MemVectorL2 U g)
    (hf' : _root_.Homogenization.MemVectorL2 U f') (hg' : _root_.Homogenization.MemVectorL2 U g') :
    _root_.Homogenization.toHilbertBlockL2OfComponents (hf.add hf') (hg.add hg') =
      _root_.Homogenization.toHilbertBlockL2OfComponents hf hg +
        _root_.Homogenization.toHilbertBlockL2OfComponents hf' hg' := by
  apply MeasureTheory.Lp.ext
  filter_upwards [_root_.Homogenization.coeFn_toHilbertBlockL2OfComponents (hf.add hf') (hg.add hg'),
    _root_.Homogenization.coeFn_toHilbertBlockL2OfComponents hf hg,
    _root_.Homogenization.coeFn_toHilbertBlockL2OfComponents hf' hg',
    MeasureTheory.Lp.coeFn_add (_root_.Homogenization.toHilbertBlockL2OfComponents hf hg)
      (_root_.Homogenization.toHilbertBlockL2OfComponents hf' hg')] with x h1 h2 h3 h4
  rw [h4, Pi.add_apply, h1, h2, h3]
  apply _root_.Homogenization.HilbertBlockVec.ext
  · ext i
    simp [_root_.Homogenization.hilbertBlockField, _root_.Homogenization.hilbertifyBlockField,
      _root_.Homogenization.blockField]
  · ext i
    simp [_root_.Homogenization.hilbertBlockField, _root_.Homogenization.hilbertifyBlockField,
      _root_.Homogenization.blockField]

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ) (D : _root_.Homogenization.Book.Ch02.Domain d)

private theorem exists_isResponseField_add_aux [NeZero d] (V g : Vec d → Vec d)
    (hV : IsL2PotOn D V) (hg : IsL2SolOn D g) :
    ∃ T₁ T₂ : Vec d → Vec d, IsL2Pot0On D T₁ ∧ IsL2Sol0On D T₂ ∧
      a.IsResponseField D (fun x => V x + T₁ x) (fun x => g x + T₂ x) := by
  classical
  let U : Set (Vec d) := (D : Set (Vec d))
  have hU : _root_.Homogenization.IsOpenBoundedConvexDomain U := D.isDomain
  have : IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn U) :=
    hU.isFiniteMeasure_restrict_volume
  have hvol : 0 < (volume U).toReal :=
    _root_.Homogenization.Internal.Ch02.BookCh02.domain_volume_pos D
  let a' := a.toCGCoeffOn D
  let b := _root_.Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffOn D a'
  have hEll := _root_.Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffOn_isEllipticFieldOn D a'
  have hab := _root_.Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffOn_ae_eq D a'
  let M := (_root_.Homogenization.MuCoeffOperatorData.ofIsEllipticFieldOn
    hEll).toMuOperatorRealizationOfIsEllipticFieldOn hEll hvol
  let R := _root_.Homogenization.potentialSolenoidalL2RecoveryData_ofSubmoduleClosures_of_potentialZeroTraceClosureRealization
    (_root_.Homogenization.PotentialSolenoidalL2Data.hasPotentialZeroTraceClosureRealization_of_isOpenBoundedConvexDomain hU)
  let Rc := R.toMuCorrectionSpaceRecoveryData
  let K := Rc.correctionSpace
  let B := _root_.Homogenization.energyBilinOfOperator M.operator
  let x₀ := _root_.Homogenization.toHilbertBlockL2OfComponents hV.1 hg.1
  let S := _root_.Homogenization.affineMinimizerMap K B M.operatorCoercive x₀
  have hk : S - x₀ ∈ K := _root_.Homogenization.sub_affineMinimizerMap_apply_mem K B _ x₀
  let Z := Rc.repr ⟨S - x₀, hk⟩
  have hZ : Z.toHilbertBlockL2 = S - x₀ := Rc.repr_eq _
  have hS1 : _root_.Homogenization.MemVectorL2 U (fun x => V x + Z.potential x) :=
    hV.1.add Z.potential_memL2
  have hS2 : _root_.Homogenization.MemVectorL2 U (fun x => g x + Z.flux x) :=
    hg.1.add Z.flux_memL2
  have hSeq : S = _root_.Homogenization.toHilbertBlockL2OfComponents hS1 hS2 := by
    have h1 : _root_.Homogenization.toHilbertBlockL2OfComponents hS1 hS2 = x₀ + Z.toHilbertBlockL2 :=
      toHilbertBlockL2OfComponents_add' hV.1 hg.1 Z.potential_memL2 Z.flux_memL2
    rw [h1, hZ]
    abel
  have hP0 : IsL2Pot0On D Z.potential := by
    rcases Z.isPotentialZeroTrace with ⟨φ, hφ⟩
    exact ⟨Z.potential_memL2, φ, by rw [hφ]⟩
  have hS0 : IsL2Sol0On D Z.flux := ⟨Z.flux_memL2, Z.isSolenoidalZeroNormalTrace⟩
  refine ⟨Z.potential, Z.flux, hP0, hS0, ?_, ?_, ?_⟩
  · refine _root_.Homogenization.Internal.Ch02.BookCh02.potentialFieldOn_of_isPotentialOn
      (_root_.Homogenization.isPotentialOn_add
        (_root_.Homogenization.Internal.Ch02.BookCh02.isPotentialOn_of_potentialFieldOn hV)
        (_root_.Homogenization.IsPotentialZeroTraceOn.isPotentialOn Z.isPotentialZeroTrace))
  · exact _root_.Homogenization.Internal.Ch02.BookCh02.solenoidalFieldOn_of_isSolenoidalOn hS2
      (_root_.Homogenization.isSolenoidalOn_add_of_memVectorL2 hg.1 Z.flux_memL2 hg.2
        (_root_.Homogenization.IsSolenoidalZeroNormalTraceOn.isSolenoidalOn
          Z.isSolenoidalZeroNormalTrace))
  · intro T₁ T₂ hT₁ hT₂
    have hw : _root_.Homogenization.toHilbertBlockL2OfComponents hT₁.1 hT₂.1 ∈ K :=
      Rc.mem_correctionSpace hT₁.1 hT₂.1
        (_root_.Homogenization.Internal.Ch02.BookCh02.isPotentialZeroTraceOn_of_potentialZeroTraceFieldOn hT₁)
        hT₂.2
    have h0 : B S (_root_.Homogenization.toHilbertBlockL2OfComponents hT₁.1 hT₂.1) = 0 :=
      _root_.Homogenization.affineMinimizerMap_firstVariation K B M.operatorCoercive x₀ ⟨_, hw⟩
    rw [hSeq, ← toHilbertBlockL2OfBlockField_blockField' hS1 hS2,
      ← toHilbertBlockL2OfBlockField_blockField' hT₁.1 hT₂.1,
      M.energyBilin_eq_volumeAverage_swap_of_memBlockL2] at h0
    have h1 : ∫ x in U, _root_.Homogenization.blockVecDot (_root_.Homogenization.blockField T₁ T₂ x)
        (_root_.Homogenization.blockMatVecMul (_root_.Homogenization.blockCoeffField b.toCoeffField x)
          (_root_.Homogenization.blockField (fun x => V x + Z.potential x)
            (fun x => g x + Z.flux x) x)) = 0 := by
      unfold _root_.Homogenization.volumeAverage at h0
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h (inv_ne_zero hvol.ne')
      · exact h
    rw [← h1]
    refine integral_congr_ae ?_
    have hab' : ∀ᵐ x ∂(volume.restrict U), b.toCoeffField x = a'.toCoeffField x := hab
    filter_upwards [hab'] with x hx
    have hcoef : _root_.Homogenization.blockCoeffField b.toCoeffField x =
        _root_.Homogenization.Book.Ch02.blockMatrixField a' x := by
      change _root_.Homogenization.blockMatrixOfCoeff (b.toCoeffField x) =
        _root_.Homogenization.blockMatrixOfCoeff (a'.toCoeffField x)
      rw [hx]
    rw [hcoef]
    exact (blockVecDot_blockMatrixField a x _ _ _ _).symm

/-- **The minimizer `h(·, U, q)` of the Neumann part of (10.18)**, AKM 24618-24622: the field
`h = q + T₂` with `T₂ ∈ L²_sol,0(D)`, the second component of the Hilbert-space minimizer of the
block energy on `(0, q) + L²_pot,0(D) × L²_sol,0(D)`, with the first variation
`∫_D representativePairing (a x) 0 (T x) (T₁ x) (q + T₂ x) = 0` for every `T ∈ L²_sol,0(D)`. -/
theorem exists_neumannPart_minimizer [NeZero d] (q : Vec d) :
    ∃ T₁ T₂ : Vec d → Vec d, IsL2Pot0On D T₁ ∧ IsL2Sol0On D T₂ ∧
      ∀ T : Vec d → Vec d, IsL2Sol0On D T →
        ∫ x in (D : Set (Vec d)), representativePairing (a x) 0 (T x) (T₁ x) (q + T₂ x) = 0 := by
  have hU : volume (D : Set (Vec d)) ≠ ⊤ := D.isBoundedDomain.isBounded.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (D : Set (Vec d))) := isFiniteMeasure_restrict.mpr hU
  have hV : IsL2PotOn D (fun _ => (0 : Vec d)) :=
    ⟨(H1_zero _).2.1, (H1_zero _).toH1Function', Filter.EventuallyEq.rfl⟩
  have hg : IsL2SolOn D (fun _ => q) :=
    ⟨memLp_const q, fun φ => setIntegral_dot_eq_zero_of_H01 hU (H01.ofCGH10Function hU φ) q⟩
  obtain ⟨T₁, T₂, h1, h2, -, -, hfv⟩ := a.exists_isResponseField_add_aux D _ _ hV hg
  refine ⟨T₁, T₂, h1, h2, fun T hT => ?_⟩
  have h0 : IsL2Pot0On D (fun _ => (0 : Vec d)) :=
    ⟨MemLp.zero, (H01_zero _).toCGH10Function, Filter.EventuallyEq.rfl⟩
  simpa using hfv _ T h0 hT

end GeneralCoefficientField

end QSH
