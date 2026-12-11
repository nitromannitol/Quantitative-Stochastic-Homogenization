import QuantitativeStochasticHomogenization.Ch05.Sec05.CorrectorGFF

/-!
# Lemma 5.35: the limit `∫ F·V(·, e) = W(L_e F)`

Armstrong–Kuusi–Mourrat, Section 5.5, Lemma 5.35, (5.128), and the definition of `V(·, e)` before
(5.126): `p · V(·, e) = ½ (W(·, p + e, ā p) - W(·, p - e, ā p))`. By (5.62) the left side of (5.128)
is a combination of the left sides of (5.77) at `(F_j, e_j ± e, ā e_j)`
(`Ch05/Sec05/Lemma535Steps.lean`), so its limit is the same combination of the limits
`W(F_j ⊗ c(e_j ± e, ā e_j))` of (5.77). This file proves that this combination is `W(L_e F)`,
almost surely, by the linearity of the white noise (step 4 of the proof):
`Σ_j ½ (W(F_j ⊗ c(e_j + e, ā e_j)) - W(F_j ⊗ c(e_j - e, ā e_j))) = W(L_e F)`.

## Main results
* `lpComponent`: the component `F_j ∈ L²(ℝᵈ)` of `F ∈ L²(ℝᵈ; ℝᵈ)`.
* `correctorNoiseMap_eq_sum`: `L_e u = Σ_j u_j ½ (c(e_j + e, ā e_j) - c(e_j - e, ā e_j))`.
* `correctorNoiseMap_compLp_eq_sum`: the same identity in `L²`.
* `whiteNoise_correctorNoiseMap_ae`: the identity for the white noise, almost surely.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The component `F_j` of `F ∈ L²(ℝᵈ; ℝᵈ)`, a class in `L²(ℝᵈ)`. -/
def lpComponent (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) (j : Fin d) :
    Lp ℝ 2 (volume : Measure (Vec d)) :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLp F

theorem lpComponent_ae_eq (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)))
    (j : Fin d) : (lpComponent F j : Vec d → ℝ) =ᵐ[volume] fun x => (F x).ofLp j :=
  ContinuousLinearMap.coeFn_compLp' _ F

/-- The components of `F ∈ L¹ ∩ L^∞` are in `L¹ ∩ L^∞`. -/
theorem lpComponent_integrable_memLp
    {F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}
    (hF : Integrable (F : Vec d → EuclideanSpace ℝ (Fin d)) ∧
      MemLp (F : Vec d → EuclideanSpace ℝ (Fin d)) ⊤ volume) (j : Fin d) :
    Integrable (lpComponent F j : Vec d → ℝ) ∧ MemLp (lpComponent F j : Vec d → ℝ) ⊤ volume := by
  have h := (lpComponent_ae_eq F j).symm
  refine ⟨(((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp
    hF.1)).congr h, ?_⟩
  exact ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp' hF.2).ae_eq h

/-- The coefficient vector `½ (c(e_j + e, ā e_j) - c(e_j - e, ā e_j))` of `L_e e_j`. -/
def correctorNoiseCoeff (A : Mat d) (e : Vec d) (j : Fin d) :
    EuclideanSpace ℝ (Fin ((d + d) * (d + d))) :=
  (1 / 2 : ℝ) • (quadCoeff (unitVector j + e) (A.mulVec (unitVector j)) -
    quadCoeff (unitVector j - e) (A.mulVec (unitVector j)))

/-- `L_e u = Σ_j u_j ½ (c(e_j + e, ā e_j) - c(e_j - e, ā e_j))`: the definition of `V(·, e)`
before (5.126), `p = e_j`, summed against `u`. -/
theorem correctorNoiseMap_eq_sum (A : Mat d) (e : Vec d) (u : EuclideanSpace ℝ (Fin d)) :
    correctorNoiseMap A e u = ∑ j, u.ofLp j • correctorNoiseCoeff A e j := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr u]
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, ← toLp_unitVector,
    correctorNoiseMap_toLp, correctorNoiseCoeff]

/-- **`L_e F = Σ_j ½ (F_j ⊗ c(e_j + e, ā e_j) - F_j ⊗ c(e_j - e, ā e_j))` in `L²`.** -/
theorem correctorNoiseMap_compLp_eq_sum (A : Mat d) (e : Vec d)
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
    (correctorNoiseMap A e).compLp F =
      ∑ j, (1 / 2 : ℝ) • (quadNoiseTest (lpComponent F j) (unitVector j + e)
          (A.mulVec (unitVector j)) -
        quadNoiseTest (lpComponent F j) (unitVector j - e) (A.mulVec (unitVector j))) := by
  obtain ⟨g, hg⟩ : ∃ g : Fin d → Lp (EuclideanSpace ℝ (Fin ((d + d) * (d + d)))) 2
      (volume : Measure (Vec d)), g = fun j => (1 / 2 : ℝ) •
        (quadNoiseTest (lpComponent F j) (unitVector j + e) (A.mulVec (unitVector j)) -
          quadNoiseTest (lpComponent F j) (unitVector j - e) (A.mulVec (unitVector j))) :=
    ⟨_, rfl⟩
  have hsum : (∑ j, (1 / 2 : ℝ) • (quadNoiseTest (lpComponent F j) (unitVector j + e)
        (A.mulVec (unitVector j)) -
      quadNoiseTest (lpComponent F j) (unitVector j - e) (A.mulVec (unitVector j)))) =
      ∑ j, g j := by
    rw [hg]
  rw [hsum]
  refine Lp.ext ?_
  have hj : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ j : Fin d,
      g j x = (F x).ofLp j • correctorNoiseCoeff A e j := by
    refine ae_all_iff.2 fun j => ?_
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (quadNoiseTest (lpComponent F j) (unitVector j + e)
        (A.mulVec (unitVector j)) -
        quadNoiseTest (lpComponent F j) (unitVector j - e) (A.mulVec (unitVector j))),
      Lp.coeFn_sub (quadNoiseTest (lpComponent F j) (unitVector j + e)
        (A.mulVec (unitVector j)))
        (quadNoiseTest (lpComponent F j) (unitVector j - e) (A.mulVec (unitVector j))),
      ContinuousLinearMap.coeFn_compLp' (ContinuousLinearMap.smulRight
        (ContinuousLinearMap.id ℝ ℝ) (quadCoeff (unitVector j + e) (A.mulVec (unitVector j))))
        (lpComponent F j),
      ContinuousLinearMap.coeFn_compLp' (ContinuousLinearMap.smulRight
        (ContinuousLinearMap.id ℝ ℝ) (quadCoeff (unitVector j - e) (A.mulVec (unitVector j))))
        (lpComponent F j),
      lpComponent_ae_eq F j] with x h1 h2 h3 h4 h5
    rw [hg]
    dsimp only
    rw [h1, Pi.smul_apply, h2, Pi.sub_apply]
    simp only [quadNoiseTest] at h3 h4 ⊢
    rw [h3, h4, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, h5, correctorNoiseCoeff, ← smul_sub, smul_comm]
  filter_upwards [ContinuousLinearMap.coeFn_compLp' (correctorNoiseMap A e) F,
    Lp.coeFn_fun_finsetSum Finset.univ g, hj] with x h1 h2 h3
  rw [h1, h2, correctorNoiseMap_eq_sum]
  exact (Finset.sum_congr rfl fun j _ => h3 j).symm

/-- **Step 4 of the proof of Lemma 5.35**: for a vector white noise `W`, almost surely,
`W(L_e F) = Σ_j ½ (W(F_j ⊗ c(e_j + e, ā e_j)) - W(F_j ⊗ c(e_j - e, ā e_j)))`, that is,
`∫ F·V(·, e)` with `p · V(·, e) = ½ (W(·, p + e, ā p) - W(·, p - e, ā p))` (Section 5.5, before
(5.126)) is the corresponding combination of the limits of (5.77). -/
theorem whiteNoise_correctorNoiseMap_ae {Ω : Type*} [MeasurableSpace Ω] {Pw : Measure Ω}
    [IsProbabilityMeasure Pw] {K : Matrix (Fin ((d + d) * (d + d))) (Fin ((d + d) * (d + d))) ℝ}
    {W : Lp (EuclideanSpace ℝ (Fin ((d + d) * (d + d)))) 2 (volume : Measure (Vec d)) → Ω → ℝ}
    (hW : WhiteNoise.IsVectorWhiteNoise d ((d + d) * (d + d)) Pw K W) (A : Mat d) (e : Vec d)
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
    W ((correctorNoiseMap A e).compLp F) =ᵐ[Pw] fun o => ∑ j, (1 / 2 : ℝ) *
      (W (quadNoiseTest (lpComponent F j) (unitVector j + e) (A.mulVec (unitVector j))) o -
        W (quadNoiseTest (lpComponent F j) (unitVector j - e) (A.mulVec (unitVector j))) o) := by
  have hsub : ∀ᵐ o ∂Pw, ∀ j : Fin d,
      W (quadNoiseTest (lpComponent F j) (unitVector j + e) (A.mulVec (unitVector j)) -
        quadNoiseTest (lpComponent F j) (unitVector j - e) (A.mulVec (unitVector j))) o =
      W (quadNoiseTest (lpComponent F j) (unitVector j + e) (A.mulVec (unitVector j))) o -
        W (quadNoiseTest (lpComponent F j) (unitVector j - e) (A.mulVec (unitVector j))) o := by
    refine ae_all_iff.2 fun j => ?_
    filter_upwards [hW.2.1 (-1)
      (quadNoiseTest (lpComponent F j) (unitVector j - e) (A.mulVec (unitVector j)))
      (quadNoiseTest (lpComponent F j) (unitVector j + e) (A.mulVec (unitVector j)))] with o ho
    rw [sub_eq_neg_add, ← neg_one_smul ℝ (quadNoiseTest (lpComponent F j) (unitVector j - e)
      (A.mulVec (unitVector j))), ho, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [correctorNoiseMap_compLp_eq_sum]
  filter_upwards [hW.ae_eq_sum Finset.univ (fun _ => (1 / 2 : ℝ)) fun j =>
      quadNoiseTest (lpComponent F j) (unitVector j + e) (A.mulVec (unitVector j)) -
        quadNoiseTest (lpComponent F j) (unitVector j - e) (A.mulVec (unitVector j)),
    hsub] with o h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun j _ => by rw [h2 j]

end QSH
