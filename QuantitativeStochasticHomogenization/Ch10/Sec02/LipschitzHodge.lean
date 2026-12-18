import QuantitativeStochasticHomogenization.Ch10.Sec02.HodgeSet
import QuantitativeStochasticHomogenization.Ch10.Sec02.BoundedZeroTrace
import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma105
import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma107
import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma109
import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma1010Subadditivity
import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma1010Averages
import QuantitativeStochasticHomogenization.Ch10.Sec03.Lemma1012
import QuantitativeStochasticHomogenization.Ch10.Sec03.Lemma1013
import QuantitativeStochasticHomogenization.Ch02.Sec01.DualMaximizer
import QuantitativeStochasticHomogenization.Ch03.Sec03.KernelSmoothing
import QuantitativeStochasticHomogenization.AppB.LipschitzSobolevPoincare
import QuantitativeStochasticHomogenization.AppB.LipschitzPoincareL2

/-!
# Section 10.2 on bounded Lipschitz domains: the Hodge setting (G3)

Armstrong–Kuusi–Mourrat, Chapter 10, Lemmas 10.5, 10.7, 10.9, 10.10, 10.12, 10.13, on a bounded
Lipschitz domain `U` (Definition B.1).

The set-level statements use `U` only through `IsL2HodgeSet U` ("bounded, open, nonempty,
`L²_sol,0(U)^⊥ ⊆ L²_pot(U)`"). This file shows that every bounded Lipschitz domain is such a set:

* `h1CoerciveEstimate_of_isLipschitzDomain` (`d ≥ 2`): the mean-zero `L²` Poincaré inequality
  `‖u - (u)_U‖_{L²(U)} ≤ C ‖∇u‖_{L²(U)}` (Proposition B.11 at `s = 2d/(d+2)`, p. 469), in
  the form `H1CoerciveEstimate U` of the coarse-graining library. The library norms are `L²` norms
  with the sup norm on `ℝ^d` for the gradient; the Euclidean norm is at most `d` times it
  (`norm_toHilbertVectorL2OfVecField_le`), so the constant is `√C · d`.
* `nonempty_h1CoerciveEstimate_of_isLipschitzDomain` (every `d`): for `d ≤ 1` a bounded Lipschitz
  domain is convex (a connected subset of `ℝ¹` is an interval), and the library's convex estimate
  applies.
* `isL2HodgeSet_of_isLipschitzDomain`: the library's Hodge criterion
  `hodgeConverseCriterion_of_h1CoerciveEstimate` turns the coercive estimate into
  `L²_sol,0(U)^⊥ ⊆ L²_pot(U)`, as in `isL2HodgeSet_of_domain`.

The Lipschitz forms of Lemmas 10.5–10.13 are direct applications of these set-level results.
-/

open MeasureTheory

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## (P1) on bounded Lipschitz domains -/

/-- **The mean-zero `L²` Poincaré inequality on a bounded Lipschitz domain, `d ≥ 2`**, in the form
of the coarse-graining library (`H1CoerciveEstimate U`), from Proposition B.11 at `s = 2d/(d+2)`
(p. 469). -/
theorem h1CoerciveEstimate_of_isLipschitzDomain (hd : 2 ≤ d) {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    Nonempty (_root_.Homogenization.H1CoerciveEstimate U) := by
  obtain ⟨C, hC0, hC⟩ := exists_poincare_sq_of_isLipschitzDomain hd hU hUb
  have hUfin : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  refine ⟨{ constant := Real.sqrt (C * (d : ℝ) ^ 2)
            constant_nonneg := Real.sqrt_nonneg _
            bound := fun u => ?_ }⟩
  -- the mean of `u` on `U` vanishes
  have hmean : ∫ x in U, u.toH1Function.toFun x = 0 := u.meanZero
  have hav : (⨍ y in U, u.toH1Function.toFun y ∂volume) = 0 := by
    rw [setAverage_eq, hmean, smul_zero]
  -- the Poincaré inequality for the pair `(u, ∇u)`
  have hP := hC u.toH1Function.toFun u.toH1Function.grad (H1.ofH1Function hUfin u.toH1Function)
  simp only [hav, sub_zero] at hP
  -- the library norms as integrals (as in `exists_norm_toScalarL2_le_of_isBounded`)
  have h1 : u.valueL2Norm = Real.sqrt (∫ x in U, u.toH1Function.toFun x ^ 2) := by
    show ‖u.toH1Function.toScalarL2‖ = _
    exact norm_toLp_eq_sqrt u.toH1Function.memL2
  have h2 : ‖u.toH1Function.gradToHilbertVectorL2‖ =
      Real.sqrt (∫ x in U, euclideanSq (u.toH1Function.grad x)) := by
    rw [← norm_toHilbertVectorL2OfVecField_sq u.toH1Function.grad_memVectorL2,
      Real.sqrt_sq (norm_nonneg _)]
    rfl
  -- Euclidean against sup norm on `ℝ^d`
  have h3 : ‖u.toH1Function.gradToHilbertVectorL2‖ ≤ (d : ℝ) * u.gradientL2Norm :=
    _root_.Homogenization.norm_toHilbertVectorL2OfVecField_le u.toH1Function.grad_memVectorL2
  calc u.valueL2Norm = Real.sqrt (∫ x in U, u.toH1Function.toFun x ^ 2) := h1
    _ ≤ Real.sqrt (C * ∫ x in U, euclideanSq (u.toH1Function.grad x)) := Real.sqrt_le_sqrt hP
    _ = Real.sqrt C * ‖u.toH1Function.gradToHilbertVectorL2‖ := by rw [Real.sqrt_mul hC0, h2]
    _ ≤ Real.sqrt C * ((d : ℝ) * u.gradientL2Norm) :=
        mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
    _ = Real.sqrt (C * (d : ℝ) ^ 2) * u.gradientL2Norm := by
        rw [Real.sqrt_mul hC0, Real.sqrt_sq (Nat.cast_nonneg d)]
        ring

/-- **The mean-zero `L²` Poincaré inequality on a bounded Lipschitz domain**, every `d`: for `d ≥ 2`
`h1CoerciveEstimate_of_isLipschitzDomain`; for `d ≤ 1` the domain is convex (for `d = 1` a
connected subset of `ℝ` is an interval) and the library's convex estimate applies. -/
theorem nonempty_h1CoerciveEstimate_of_isLipschitzDomain {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    Nonempty (_root_.Homogenization.H1CoerciveEstimate U) := by
  have : IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn U) :=
    isFiniteMeasure_volumeMeasureOn_of_isBounded hUb
  rcases (show d = 0 ∨ d = 1 ∨ 2 ≤ d by omega) with rfl | rfl | hd
  · exact ⟨_root_.Homogenization.h1CoerciveEstimate_of_isOpenBoundedConvexDomain
      ⟨hU.1, _root_.Homogenization.Bornology.IsBounded.isBoundedDomain hUb,
        Set.subsingleton_of_subsingleton.convex⟩⟩
  · exact ⟨_root_.Homogenization.h1CoerciveEstimate_of_isOpenBoundedConvexDomain
      ⟨hU.1, _root_.Homogenization.Bornology.IsBounded.isBoundedDomain hUb,
        convex_of_isPreconnected_vec_one hU.2.1.isPreconnected⟩⟩
  · exact h1CoerciveEstimate_of_isLipschitzDomain hd hU hUb

/-- **Every bounded Lipschitz domain is an `IsL2HodgeSet`**: the coercive estimate
(`nonempty_h1CoerciveEstimate_of_isLipschitzDomain`) and the library's Hodge criterion
`hodgeConverseCriterion_of_h1CoerciveEstimate` give `L²_sol,0(U)^⊥ ⊆ L²_pot(U)` ((0.33)-(0.36),
pp. xxxiv–xxxv), as in `isL2HodgeSet_of_domain`. -/
theorem isL2HodgeSet_of_isLipschitzDomain {U : Set (Vec d)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) : IsL2HodgeSet U := by
  have : IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn U) :=
    isFiniteMeasure_volumeMeasureOn_of_isBounded hUb
  obtain ⟨hC⟩ := nonempty_h1CoerciveEstimate_of_isLipschitzDomain hU hUb
  refine ⟨hU.1, hUb, hU.2.1.nonempty, fun f hf horth => ?_⟩
  exact _root_.Homogenization.Internal.Ch02.BookCh02.potentialFieldOn_of_isPotentialOn
    (_root_.Homogenization.hodgeConverseCriterion_of_h1CoerciveEstimate hC hf
      fun {g} hg hg0 => horth g ⟨hg, hg0⟩)

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ)

/-! ## Lemma 10.7 -/

/-- **Lemma 10.7** (p. 400) on a bounded Lipschitz domain. -/
theorem lemma_10_7_of_isLipschitzDomain {U : Set (Vec d)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) (p q qs ps : Vec d) :
    a.doubleJ U p q qs ps = a.doubleMu U p q + a.doubleMuStar U qs ps - (dot p qs + dot q ps) :=
  a.lemma_10_7_of_isL2HodgeSet (isL2HodgeSet_of_isLipschitzDomain hU hUb) p q qs ps

/-- **Lemma 10.7**, the maximizer, on a bounded Lipschitz domain. -/
theorem lemma_10_7_maximizer_of_isLipschitzDomain {U : Set (Vec d)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) (p q qs ps : Vec d) {M₁ M₂ S₁ S₂ : Vec d → Vec d}
    (hM : a.IsMuStarMaximizer U qs ps M₁ M₂) (hS : a.IsMuMinimizer U p q S₁ S₂) :
    a.IsResponseMaximizer U p q qs ps (fun x => M₁ x - S₁ x) (fun x => M₂ x - S₂ x) :=
  a.lemma_10_7_maximizer_of_isL2HodgeSet (isL2HodgeSet_of_isLipschitzDomain hU hUb) p q qs ps hM hS

/-- **The maximizer of (10.16)** on a bounded Lipschitz domain. -/
theorem exists_isMuStarMaximizer_of_isLipschitzDomain {U : Set (Vec d)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) (qs ps : Vec d) :
    ∃ M₁ M₂ : Vec d → Vec d, a.IsMuStarMaximizer U qs ps M₁ M₂ :=
  a.exists_isMuStarMaximizer_of_isL2HodgeSet (isL2HodgeSet_of_isLipschitzDomain hU hUb) qs ps

/-! ## Lemma 10.9 -/

/-- **Lemma 10.9** (pp. 404–406) on a bounded Lipschitz domain. -/
theorem lemma_10_9_of_isLipschitzDomain {U : Set (Vec d)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) (S₁ S₂ : Vec d → Vec d) :
    a.IsResponseField U S₁ S₂ ↔
      ∃ (u : Vec d → ℝ) (G : Vec d → Vec d) (u' : Vec d → ℝ) (G' : Vec d → Vec d),
        IsSolutionOn (fun x => a x) U u G ∧ IsSolutionOn (fun x => (a x).transpose) U u' G' ∧
        S₁ =ᵐ[volume.restrict U] (fun x => G x + G' x) ∧
        S₂ =ᵐ[volume.restrict U]
          (fun x => (a x).mulVec (G x) - (a x).transpose.mulVec (G' x)) :=
  a.lemma_10_9_of_isL2HodgeSet (isL2HodgeSet_of_isLipschitzDomain hU hUb) S₁ S₂

/-! ## Lemma 10.10 -/

/-- **Existence of the maximizer** of (10.20) on a bounded Lipschitz domain. -/
theorem exists_isResponseMaximizer_of_isLipschitzDomain {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) (p q qs ps : Vec d) :
    ∃ S₁ S₂ : Vec d → Vec d, a.IsResponseMaximizer U p q qs ps S₁ S₂ :=
  a.exists_isResponseMaximizer_of_isL2HodgeSet (isL2HodgeSet_of_isLipschitzDomain hU hUb) p q qs ps

/-- **Lemma 10.10, (10.41)** on a bounded Lipschitz domain. -/
theorem lemma_10_10_quadratic_of_isLipschitzDomain {U : Set (Vec d)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) (p q qs ps : Vec d) :
    a.doubleJ U p q qs ps =
      (1 / 2 : ℝ) * _root_.Homogenization.blockVecDot (p, q)
          (_root_.Homogenization.blockMatVecMul (a.coarseMatrixOn U) (p, q)) +
        (1 / 2 : ℝ) * _root_.Homogenization.blockVecDot (qs, ps)
          (_root_.Homogenization.blockMatVecMul (a.coarseStarInvOn U) (qs, ps)) -
        (dot p qs + dot q ps) :=
  a.lemma_10_10_quadratic_of_isL2HodgeSet (isL2HodgeSet_of_isLipschitzDomain hU hUb) p q qs ps

/-- **Lemma 10.10**, positive definiteness and the inverse relation, on a bounded Lipschitz
domain. -/
theorem lemma_10_10_posDef_of_isLipschitzDomain {U : Set (Vec d)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) :
    _root_.Homogenization.Book.Ch02.BlockPosDef (a.coarseMatrixOn U) ∧
      _root_.Homogenization.Book.Ch02.BlockPosDef (a.coarseStarOn U) ∧
      _root_.Homogenization.Book.Ch02.BlockPosDef (a.coarseStarInvOn U) ∧
      _root_.Homogenization.Book.Ch02.blockMatMul (a.coarseStarOn U) (a.coarseStarInvOn U) =
        _root_.Homogenization.Book.Ch02.blockIdentity d ∧
      _root_.Homogenization.Book.Ch02.blockMatMul (a.coarseStarInvOn U) (a.coarseStarOn U) =
        _root_.Homogenization.Book.Ch02.blockIdentity d :=
  a.lemma_10_10_posDef_of_isL2HodgeSet (isL2HodgeSet_of_isLipschitzDomain hU hUb)

/-- **Lemma 10.10, (10.44)** for a partition of a bounded Lipschitz domain into Lipschitz domains,
up to a null set (each piece is bounded, as a subset of `U`). -/
theorem lemma_10_10_subadditive_of_isLipschitzDomain {U : Set (Vec d)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) {ι : Type*} [Fintype ι] (Q : ι → Set (Vec d))
    (hQ : ∀ k, IsLipschitzDomain (Q k))
    (hdisj : Pairwise (Function.onFun Disjoint Q)) (hsub : ∀ k, Q k ⊆ U)
    (hcover : volume (U \ ⋃ k, Q k) = 0) (p q qs ps : Vec d) :
    a.doubleJ U p q qs ps ≤
      ∑ k, (volume.real (Q k) / volume.real U) * a.doubleJ (Q k) p q qs ps :=
  a.lemma_10_10_subadditive_of_isL2HodgeSet (isL2HodgeSet_of_isLipschitzDomain hU hUb) Q
    (fun k => isL2HodgeSet_of_isLipschitzDomain (hQ k) (hUb.subset (hsub k))) hdisj hsub hcover
    p q qs ps

/-- **Lemma 10.10, (10.45)** (first variation) on a bounded Lipschitz domain. -/
theorem lemma_10_10_firstVariation_of_isLipschitzDomain {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {p q qs ps : Vec d}
    {S₁ S₂ T₁ T₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer U p q qs ps S₁ S₂) (hT : a.IsResponseField U T₁ T₂) :
    ⨍ x in U, representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x) =
      ⨍ x in U, (-representativePairing (a x) p q (T₁ x) (T₂ x) +
        (dot qs (T₁ x) + dot ps (T₂ x))) := by
  have := (isL2HodgeSet_of_isLipschitzDomain hU hUb).isFiniteMeasure
  exact a.lemma_10_10_firstVariation_on hS hT

/-- **Lemma 10.10, (10.46)** (quadratic response) on a bounded Lipschitz domain. -/
theorem lemma_10_10_quadraticResponse_of_isLipschitzDomain {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {p q qs ps : Vec d}
    {S₁ S₂ T₁ T₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer U p q qs ps S₁ S₂) (hT : a.IsResponseField U T₁ T₂) :
    ⨍ x in U, (1 / 2 : ℝ) *
        representativePairing (a x) (T₁ x - S₁ x) (T₂ x - S₂ x) (T₁ x - S₁ x) (T₂ x - S₂ x) =
      a.doubleJ U p q qs ps - a.responseValue U p q qs ps T₁ T₂ := by
  have := (isL2HodgeSet_of_isLipschitzDomain hU hUb).isFiniteMeasure
  exact a.lemma_10_10_quadraticResponse_on hS hT

/-- **Lemma 10.10, (10.42)** as corrected (erratum 10.42-10.43: at `X* = 0`) on a bounded
Lipschitz domain. -/
theorem lemma_10_10_fluxAverage_of_isLipschitzDomain {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {p q : Vec d}
    {S₁ S₂ : Vec d → Vec d} (hS : a.IsResponseMaximizer U p q 0 0 S₁ S₂) (p' q' : Vec d) :
    -⨍ x in U, representativePairing (a x) p' q' (S₁ x) (S₂ x) =
      _root_.Homogenization.blockVecDot (p', q')
        (_root_.Homogenization.blockMatVecMul (a.coarseMatrixOn U) (p, q)) :=
  a.lemma_10_10_fluxAverage_of_isL2HodgeSet (isL2HodgeSet_of_isLipschitzDomain hU hUb) hS p' q'

/-- **Lemma 10.10, (10.43)** as corrected (erratum 10.42-10.43: at `X = 0`) on a bounded
Lipschitz domain. -/
theorem lemma_10_10_average_of_isLipschitzDomain {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {qs ps : Vec d}
    {S₁ S₂ : Vec d → Vec d} (hS : a.IsResponseMaximizer U 0 0 qs ps S₁ S₂) :
    (∀ i, ⨍ x in U, S₁ x i =
        (_root_.Homogenization.blockMatVecMul (a.coarseStarInvOn U) (qs, ps)).1 i) ∧
      ∀ i, ⨍ x in U, S₂ x i =
        (_root_.Homogenization.blockMatVecMul (a.coarseStarInvOn U) (qs, ps)).2 i :=
  a.lemma_10_10_average_of_isL2HodgeSet (isL2HodgeSet_of_isLipschitzDomain hU hUb) hS

/-! ## Lemma 10.13 -/

/-- **Lemma 10.13** (p. 408) for a partition of a bounded Lipschitz domain into Lipschitz
domains, up to a null set: the maximizers on `U` and on every piece exist, and the identity holds
for all of them. -/
theorem lemma_10_13_of_isLipschitzDomain {U : Set (Vec d)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) {ι : Type*} [Fintype ι] (Q : ι → Set (Vec d))
    (hQ : ∀ k, IsLipschitzDomain (Q k)) (hdisj : Pairwise (Function.onFun Disjoint Q))
    (hsub : ∀ k, Q k ⊆ U) (hcover : volume (U \ ⋃ k, Q k) = 0) (p q qs ps : Vec d) :
    (∃ S₁ S₂ : Vec d → Vec d, a.IsResponseMaximizer U p q qs ps S₁ S₂) ∧
      (∀ k, ∃ T₁ T₂ : Vec d → Vec d, a.IsResponseMaximizer (Q k) p q qs ps T₁ T₂) ∧
      ∀ (S₁ S₂ : Vec d → Vec d) (T₁ T₂ : ι → Vec d → Vec d),
        a.IsResponseMaximizer U p q qs ps S₁ S₂ →
        (∀ k, a.IsResponseMaximizer (Q k) p q qs ps (T₁ k) (T₂ k)) →
        ∑ k, (volume.real (Q k) / volume.real U) *
            ⨍ x in Q k, (1 / 2 : ℝ) * representativePairing (a x)
              (S₁ x - T₁ k x) (S₂ x - T₂ k x) (S₁ x - T₁ k x) (S₂ x - T₂ k x) =
          ∑ k, (volume.real (Q k) / volume.real U) *
            (a.doubleJ (Q k) p q qs ps - a.doubleJ U p q qs ps) :=
  ⟨a.exists_isResponseMaximizer_of_isLipschitzDomain hU hUb p q qs ps,
    fun k => a.exists_isResponseMaximizer_of_isLipschitzDomain (hQ k) (hUb.subset (hsub k))
      p q qs ps,
    fun _ _ _ _ hS hT =>
      a.lemma_10_13_of_isOpen hU.1 hUb hU.2.1.nonempty Q (fun k => (hQ k).1)
        (fun k => (hQ k).2.1.nonempty) hdisj hsub hcover hS hT⟩

end GeneralCoefficientField

/-! ## Lemma 10.10, (10.40) and Lemma 10.12 (uniform constants) -/

/-- **Lemma 10.10, (10.40)** (p. 406) on every bounded Lipschitz domain, with a constant
depending only on `Λ`. -/
theorem lemma_10_10_bounds_of_isLipschitzDomain :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a : GeneralCoefficientField d Λ) (U : Set (Vec d)),
      IsLipschitzDomain U → Bornology.IsBounded U → ∀ p q : Vec d,
      C⁻¹ * (euclideanSq p + euclideanSq q) ≤
          _root_.Homogenization.blockVecDot (p, q)
            (_root_.Homogenization.blockMatVecMul (a.coarseStarOn U) (p, q)) ∧
        _root_.Homogenization.blockVecDot (p, q)
            (_root_.Homogenization.blockMatVecMul (a.coarseStarOn U) (p, q)) ≤
          _root_.Homogenization.blockVecDot (p, q)
            (_root_.Homogenization.blockMatVecMul (a.coarseMatrixOn U) (p, q)) ∧
        _root_.Homogenization.blockVecDot (p, q)
            (_root_.Homogenization.blockMatVecMul (a.coarseMatrixOn U) (p, q)) ≤
          C * (euclideanSq p + euclideanSq q) := by
  obtain ⟨C, hC1, hC⟩ := lemma_10_10_bounds_of_isL2HodgeSet (d := d) (Λ := Λ)
  exact ⟨C, hC1, fun a U hU hUb => hC a U (isL2HodgeSet_of_isLipschitzDomain hU hUb)⟩

open _root_.Homogenization in
/-- **Lemma 10.12** (p. 408) on every bounded Lipschitz domain, with `C` uniform in `U`
(the `U`-dependent Poincaré constant enters the existence of maximizers only). -/
theorem lemma_10_12_of_isLipschitzDomain :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Abar : BlockMat d, IsSymmetricBlockMat Abar →
      (∀ X : BlockVec d,
        Λ⁻¹ * (euclideanSq X.1 + euclideanSq X.2) ≤ blockVecDot X (blockMatVecMul Abar X) ∧
          blockVecDot X (blockMatVecMul Abar X) ≤ Λ * (euclideanSq X.1 + euclideanSq X.2)) →
      ∀ (a : GeneralCoefficientField d Λ) (U : Set (Vec d)),
        IsLipschitzDomain U → Bornology.IsBounded U →
        BddAbove ((fun X : BlockVec d => Real.sqrt (a.doubleJ U X.1 X.2
          (blockMatVecMul Abar X).1 (blockMatVecMul Abar X).2)) '' blockUnitBall d) ∧
        blockFrobeniusDist (a.coarseMatrixOn U) Abar + blockFrobeniusDist (a.coarseStarOn U) Abar ≤
          C * sSup ((fun X : BlockVec d => Real.sqrt (a.doubleJ U X.1 X.2
            (blockMatVecMul Abar X).1 (blockMatVecMul Abar X).2)) '' blockUnitBall d) := by
  obtain ⟨C, hC0, hC⟩ := lemma_10_12_of_isL2HodgeSet (d := d) (Λ := Λ)
  exact ⟨C, hC0, fun Abar hsym hAbar a U hU hUb =>
    hC Abar hsym hAbar a U (isL2HodgeSet_of_isLipschitzDomain hU hUb)⟩

/-- **Lemma 10.5** (pp. 398–399), on a bounded Lipschitz domain: both parts of (10.17),
including the second equality of Exercise 10.6. -/
theorem lemma_10_5_of_isLipschitzDomain (a : GeneralCoefficientField d Λ) (b : CoefficientField d Λ)
    {U : Set (Vec d)} (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U)
    (hab : ∀ᵐ x ∂(volume.restrict U), a x = b x) (p q : Vec d) :
    a.doubleMu U p q = dirichletEnergy b U p + dualEnergy b U q ∧
      a.doubleMuStar U q p = dirichletEnergy b U p + dualEnergy b U q :=
  lemma_10_5_of_isL2HodgeSet a b (isL2HodgeSet_of_isLipschitzDomain hU hUb) hab p q

end QSH
