import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma1010
import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma109

/-!
# Lemma 10.5: the minimizer of the Neumann part of (10.18)

Armstrong–Kuusi–Mourrat, Chapter 10, Section 10.2, proof of Lemma 10.5: "We denote by `h(·, U, q)`
the solenoidal field achieving the infimum in the last term above", the infimum of
`⨍_U ½ h·a⁻¹h` over `h ∈ q + L²_sol,0(U)` in (10.18).

The field is obtained from the Hilbert-space minimization of the coarse-graining library
(`affineMinimizerMap`), for the coercive form `∫_U T·A S` of the block coefficient `A` on the closed
space `L²_pot,0(U) × L²_sol,0(U)`, started at `(0, q)`, on a bounded open set `U`: the decomposition
`exists_isResponseField_add_of_neZero_of_isBounded` of `Lemma107.lean`. Its second component
`h = q + T₂` lies in `q + L²_sol,0(U)` and has the first variation
`∫_U representativePairing (a x) T₁' T₂' (T₁ x) (h x) = 0` for all
`(T₁', T₂') ∈ L²_pot,0(U) × L²_sol,0(U)`. For the symmetric fields of Lemma 10.5 the block form
splits (`representativePairing (a x) 0 T' S₁ S₂ = T'·a⁻¹S₂`), so this is the first variation
printed in the proof: `∫_U g·a⁻¹h = 0` for every `g ∈ L²_sol,0(U)`.

* `exists_neumannPart_minimizer_of_isBounded`, on a bounded open set, and
  `exists_neumannPart_minimizer`, on a domain `D` of the coarse-graining library.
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

/-- **The minimizer `h(·, U, q)` of the Neumann part of (10.18)** on a bounded open set,
p. 398: the field `h = q + T₂` with `T₂ ∈ L²_sol,0(U)`, the second component of the
Hilbert-space minimizer of the block energy on `(0, q) + L²_pot,0(U) × L²_sol,0(U)`
(`exists_isResponseField_add_of_neZero_of_isBounded`), with the first variation
`∫_U representativePairing (a x) 0 (T x) (T₁ x) (q + T₂ x) = 0` for every `T ∈ L²_sol,0(U)`. -/
theorem exists_neumannPart_minimizer_of_isBounded [NeZero d] {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hne : U.Nonempty) (q : Vec d) :
    ∃ T₁ T₂ : Vec d → Vec d, IsL2Pot0On U T₁ ∧ IsL2Sol0On U T₂ ∧
      ∀ T : Vec d → Vec d, IsL2Sol0On U T →
        ∫ x in U, representativePairing (a x) 0 (T x) (T₁ x) (q + T₂ x) = 0 := by
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  have hV : IsL2PotOn U (fun _ => (0 : Vec d)) :=
    ⟨(H1_zero _).2.1, (H1_zero _).toH1Function', Filter.EventuallyEq.rfl⟩
  have hg : IsL2SolOn U (fun _ => q) :=
    ⟨memLp_const q, fun φ => setIntegral_dot_eq_zero_of_H01 hU (H01.ofCGH10Function hU φ) q⟩
  obtain ⟨T₁, T₂, h1, h2, -, -, hfv⟩ :=
    a.exists_isResponseField_add_of_neZero_of_isBounded hUo hUb hne _ _ hV hg
  refine ⟨T₁, T₂, h1, h2, fun T hT => ?_⟩
  have h0 : IsL2Pot0On U (fun _ => (0 : Vec d)) :=
    ⟨MemLp.zero, (H01_zero _).toCGH10Function, Filter.EventuallyEq.rfl⟩
  simpa using hfv _ T h0 hT

/-- **The minimizer `h(·, U, q)` of the Neumann part of (10.18)**, p. 398: the field
`h = q + T₂` with `T₂ ∈ L²_sol,0(D)`, the second component of the Hilbert-space minimizer of the
block energy on `(0, q) + L²_pot,0(D) × L²_sol,0(D)`, with the first variation
`∫_D representativePairing (a x) 0 (T x) (T₁ x) (q + T₂ x) = 0` for every `T ∈ L²_sol,0(D)`. -/
theorem exists_neumannPart_minimizer [NeZero d] (q : Vec d) :
    ∃ T₁ T₂ : Vec d → Vec d, IsL2Pot0On D T₁ ∧ IsL2Sol0On D T₂ ∧
      ∀ T : Vec d → Vec d, IsL2Sol0On D T →
        ∫ x in (D : Set (Vec d)), representativePairing (a x) 0 (T x) (T₁ x) (q + T₂ x) = 0 :=
  a.exists_neumannPart_minimizer_of_isBounded D.isDomain.1 D.isBoundedDomain.isBounded D.nonempty q

end GeneralCoefficientField

end QSH
