import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma1010Subadditivity

/-!
# Lemma 10.13: the quadratic response across a partition

Armstrong–Kuusi–Mourrat, Chapter 10, Section 10.3, Lemma 10.13: for a partition `{U_j}` of `U`,
`Σ_j |U_j|/|U| ⨍_{U_j} ½ (S(·, U) - S(·, U_j))·A (S(·, U) - S(·, U_j)) =
  Σ_j |U_j|/|U| (J(U_j, X, X*) - J(U, X, X*))`,
where `S(·, U) = S(·, U, X, X*)` is the maximizer of (10.20).

The proof is that of Lemma 2.12. On each cell `U_j` the restriction of `S(·, U)` is an element of
`S(U_j)` (Lemma 10.10, subadditivity), so the quadratic response (10.46) on `U_j` computes the
average of the left side as `J(U_j) - ⨍_{U_j} (-½ S·AS - X·AS + X*·S)`. The weighted sum of the
averages of the response integrand over the cells is the average over `U`, that is, `J(U)`, and the
weights `|U_j|/|U|` sum to one.

The statement is proved for bounded open sets `U` and nonempty open cells, for every maximizer on
`U` and on the cells (`lemma_10_13_of_isOpen`); the statement for domains is its special case.
-/

open MeasureTheory

namespace QSH

variable {d : ℕ} {Λ : ℝ}

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ)

private theorem integrable_dot_const_partition {U : Set (Vec d)}
    [IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn U)] (qs : Vec d) {T : Vec d → Vec d}
    (hT : MemLp T 2 (volume.restrict U)) :
    Integrable (fun x => dot qs (T x)) (volume.restrict U) := by
  unfold dot
  exact integrable_finsetSum _ fun i _ =>
    ((_root_.Homogenization.memScalarL2_coord_of_memVectorL2 hT i).integrable
      (by norm_num)).const_mul (qs i)

private theorem integrable_responseIntegrand_partition {U : Set (Vec d)}
    [IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn U)] (p q qs ps : Vec d)
    {S₁ S₂ : Vec d → Vec d} (hS : a.IsResponseField U S₁ S₂) :
    Integrable (fun x => -(1 / 2 : ℝ) * representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x) -
      representativePairing (a x) p q (S₁ x) (S₂ x) + (dot qs (S₁ x) + dot ps (S₂ x)))
      (volume.restrict U) :=
  (((a.integrable_representativePairing hS.1.1 hS.2.1.1 hS.1.1 hS.2.1.1).const_mul _).sub
    (a.integrable_representativePairing (memLp_const p) (memLp_const q) hS.1.1 hS.2.1.1)).add
    ((integrable_dot_const_partition qs hS.1.1).add
      (integrable_dot_const_partition ps hS.2.1.1))

/-- **Lemma 10.13** on bounded open sets: for a partition `{U_j}` of `U` into nonempty open sets,
and for every maximizer `S(·, U)` of (10.20) on `U` and every maximizer `S(·, U_j)` on each
`U_j`, the weighted sum of the normalized `L²` norms
`⨍_{U_j} ½ (S(·, U) - S(·, U_j))·A (S(·, U) - S(·, U_j))` equals the weighted sum of the
differences `J(U_j, X, X*) - J(U, X, X*)`. The maximizers are hypotheses; their existence is
Lemma 10.7 (`exists_isResponseMaximizer_of_isL2HodgeSet`). -/
theorem lemma_10_13_of_isOpen {U : Set (Vec d)} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUne : U.Nonempty) {ι : Type*} [Fintype ι] (Q : ι → Set (Vec d))
    (hQo : ∀ k, IsOpen (Q k)) (hQne : ∀ k, (Q k).Nonempty)
    (hdisj : Pairwise (Function.onFun Disjoint Q)) (hsub : ∀ k, Q k ⊆ U)
    (hcover : volume (U \ ⋃ k, Q k) = 0) {p q qs ps : Vec d}
    {S₁ S₂ : Vec d → Vec d} (hS : a.IsResponseMaximizer U p q qs ps S₁ S₂)
    {T₁ T₂ : ι → Vec d → Vec d} (hT : ∀ k, a.IsResponseMaximizer (Q k) p q qs ps (T₁ k) (T₂ k)) :
    ∑ k, (volume.real (Q k) / volume.real U) *
        ⨍ x in Q k, (1 / 2 : ℝ) * representativePairing (a x)
          (S₁ x - T₁ k x) (S₂ x - T₂ k x) (S₁ x - T₁ k x) (S₂ x - T₂ k x) =
      ∑ k, (volume.real (Q k) / volume.real U) *
        (a.doubleJ (Q k) p q qs ps - a.doubleJ U p q qs ps) := by
  have := isFiniteMeasure_volumeMeasureOn_of_isBounded hUb
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hQtop : ∀ k, volume (Q k) ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top hU (measure_mono (hsub k))
  have hae : U =ᵐ[volume] ⋃ k, Q k := by
    refine ae_eq_set.mpr ⟨hcover, ?_⟩
    rw [Set.sdiff_eq_empty.mpr (Set.iUnion_subset hsub), measure_empty]
  have hD0 : 0 < volume.real U :=
    ENNReal.toReal_pos ((hUo.measure_pos volume hUne).ne') hU
  -- the weights sum to one
  have hw : ∑ k, volume.real (Q k) / volume.real U = 1 := by
    rw [← Finset.sum_div, ← measureReal_iUnion_fintype hdisj
      (fun k => (hQo k).measurableSet) hQtop, ← measureReal_congr hae]
    exact div_self hD0.ne'
  -- the splitting of the response integral over the partition
  have hint := a.integrable_responseIntegrand_partition p q qs ps hS.1
  have hsplit : ∫ x in U, (-(1 / 2 : ℝ) *
      representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x) -
      representativePairing (a x) p q (S₁ x) (S₂ x) + (dot qs (S₁ x) + dot ps (S₂ x))) =
      ∑ k, ∫ x in Q k, (-(1 / 2 : ℝ) *
        representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x) -
        representativePairing (a x) p q (S₁ x) (S₂ x) + (dot qs (S₁ x) + dot ps (S₂ x))) := by
    rw [setIntegral_congr_set hae, integral_iUnion_fintype
      (fun k => (hQo k).measurableSet) hdisj fun k => IntegrableOn.mono_set hint (hsub k)]
  have hrv : ∑ k, (volume.real (Q k) / volume.real U) *
      a.responseValue (Q k) p q qs ps S₁ S₂ = a.doubleJ U p q qs ps := by
    rw [a.doubleJ_eq_responseValue_on hS, responseValue, setAverage_eq, smul_eq_mul, hsplit,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h0 : volume (Q k) ≠ 0 := ((hQo k).measure_pos volume (hQne k)).ne'
    have hpos : 0 < volume.real (Q k) := ENNReal.toReal_pos h0 (hQtop k)
    rw [responseValue, setAverage_eq, smul_eq_mul]
    field_simp
  -- the termwise identity (10.46)
  have hterm : ∀ k, ⨍ x in Q k, (1 / 2 : ℝ) * representativePairing (a x)
      (S₁ x - T₁ k x) (S₂ x - T₂ k x) (S₁ x - T₁ k x) (S₂ x - T₂ k x) =
        a.doubleJ (Q k) p q qs ps - a.responseValue (Q k) p q qs ps S₁ S₂ := fun k => by
    have : IsFiniteMeasure (volume.restrict (Q k)) := isFiniteMeasure_restrict.mpr (hQtop k)
    exact a.lemma_10_10_quadraticResponse_on (hT k) (hS.1.restrict a hUo (hQo k) (hsub k))
  simp only [hterm, mul_sub, Finset.sum_sub_distrib, hrv, ← Finset.sum_mul, hw, one_mul]

/-- **Lemma 10.13**: for a partition `{U_j}` of `U`, the weighted sum of the normalized `L²`
norms `⨍_{U_j} ½ (S(·, U) - S(·, U_j))·A (S(·, U) - S(·, U_j))` equals the weighted sum of the
differences `J(U_j, X, X*) - J(U, X, X*)`. -/
theorem lemma_10_13 (D : _root_.Homogenization.Book.Ch02.Domain d)
    {ι : Type*} [Fintype ι] (Q : ι → _root_.Homogenization.Book.Ch02.Domain d)
    (hdisj : Pairwise (Function.onFun Disjoint fun k => (Q k : Set (Vec d))))
    (hsub : ∀ k, (Q k : Set (Vec d)) ⊆ D)
    (hcover : volume ((D : Set (Vec d)) \ ⋃ k, (Q k : Set (Vec d))) = 0) {p q qs ps : Vec d}
    {S₁ S₂ : Vec d → Vec d} (hS : a.IsResponseMaximizer D p q qs ps S₁ S₂)
    {T₁ T₂ : ι → Vec d → Vec d} (hT : ∀ k, a.IsResponseMaximizer (Q k) p q qs ps (T₁ k) (T₂ k)) :
    ∑ k, (volume.real (Q k : Set (Vec d)) / volume.real (D : Set (Vec d))) *
        ⨍ x in (Q k : Set (Vec d)), (1 / 2 : ℝ) * representativePairing (a x)
          (S₁ x - T₁ k x) (S₂ x - T₂ k x) (S₁ x - T₁ k x) (S₂ x - T₂ k x) =
      ∑ k, (volume.real (Q k : Set (Vec d)) / volume.real (D : Set (Vec d))) *
        (a.doubleJ (Q k) p q qs ps - a.doubleJ D p q qs ps) :=
  a.lemma_10_13_of_isOpen D.isOpen (isL2HodgeSet_of_domain D).isBounded D.nonempty
    (fun k => (Q k : Set (Vec d))) (fun k => (Q k).isOpen) (fun k => (Q k).nonempty) hdisj hsub
    hcover hS hT

end GeneralCoefficientField

end QSH
