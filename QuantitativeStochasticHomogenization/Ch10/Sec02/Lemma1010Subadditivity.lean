import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma1010

/-!
# Lemma 10.10: subadditivity (10.44)

Armstrong–Kuusi–Mourrat, Chapter 10, Section 10.2, Lemma 10.10: if `U₁, …, U_N ⊆ U` are pairwise
disjoint with `|U \ ⋃ Uᵢ| = 0`, then `J(U, X, X*) ≤ Σᵢ |Uᵢ|/|U| J(Uᵢ, X, X*)` (10.44).

The proof is that of Lemma 2.2: the maximizer `S(·, U, X, X*)` restricts to an element of
`S(Uᵢ)`. For this the four spaces `L²_pot`, `L²_sol`, `L²_pot,0`, `L²_sol,0` are compared on a
subdomain: the restriction to `Uᵢ` of a field of `L²_pot(U)` (resp. `L²_sol(U)`) is in
`L²_pot(Uᵢ)` (resp. `L²_sol(Uᵢ)`), and the extension by zero of a field of `L²_pot,0(Uᵢ)` (resp.
`L²_sol,0(Uᵢ)`) is in `L²_pot,0(U)` (resp. `L²_sol,0(U)`).

The statement is proved for a set `U` with the Hodge property and cells `Uᵢ` with the Hodge
property (`lemma_10_10_subadditive_of_isL2HodgeSet`). The version for domains of the library
(bounded open convex nonempty sets, among them the cubes of Section 10.3) is its special case.
-/

open MeasureTheory

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Restriction and extension by zero of the four spaces -/

section Spaces

variable {D Q : Set (Vec d)}

private theorem memVectorL2_of_subset {f : Vec d → Vec d} (hQD : Q ⊆ D)
    (hf : _root_.Homogenization.MemVectorL2 D f) : _root_.Homogenization.MemVectorL2 Q f :=
  hf.mono_measure (Measure.restrict_mono hQD le_rfl)

private theorem memVectorL2_indicator {f : Vec d → Vec d} (hQm : MeasurableSet Q) (hQD : Q ⊆ D)
    (hf : _root_.Homogenization.MemVectorL2 Q f) :
    _root_.Homogenization.MemVectorL2 D (Q.indicator f) := by
  refine (memLp_indicator_iff_restrict hQm).2 ?_
  rwa [Measure.restrict_restrict_of_subset hQD]

private theorem setIntegral_indicator_of_subset (hQm : MeasurableSet Q) (hQD : Q ⊆ D)
    (F : Vec d → ℝ) : ∫ x in D, Q.indicator F x = ∫ x in Q, F x := by
  rw [setIntegral_indicator hQm, Set.inter_eq_right.2 hQD]

/-- The restriction of a field of `L²_pot(D)` to an open `Q ⊆ D` is in `L²_pot(Q)`. -/
theorem IsL2PotOn.restrict {f : Vec d → Vec d} (hQo : IsOpen Q) (hQD : Q ⊆ D)
    (hf : IsL2PotOn D f) : IsL2PotOn Q f := by
  obtain ⟨hmem, u, hu⟩ := hf
  exact ⟨memVectorL2_of_subset hQD hmem, u.restrict hQo hQD,
    ae_restrict_of_ae_restrict_of_subset hQD hu⟩

/-- The restriction of a field of `L²_sol(D)` to an open `Q ⊆ D` is in `L²_sol(Q)`: a test function
of `H¹₀(Q)` is extended by zero to `H¹₀(D)`. -/
theorem IsL2SolOn.restrict {g : Vec d → Vec d} (hDo : IsOpen D) (hQo : IsOpen Q) (hQD : Q ⊆ D)
    (hg : IsL2SolOn D g) : IsL2SolOn Q g := by
  refine ⟨memVectorL2_of_subset hQD hg.1, fun φ => ?_⟩
  have h := hg.2 (φ.extendByZeroToOpenSuperset hQo.measurableSet hDo hQD)
  rw [_root_.Homogenization.H10Function.extendByZeroToOpenSuperset_grad] at h
  have hpt : ∀ x, _root_.Homogenization.vecDot (g x) (φ.zeroExtensionGrad x) =
      Q.indicator (fun x => _root_.Homogenization.vecDot (g x) (φ.toH1Function.grad x)) x := by
    intro x
    by_cases hx : x ∈ Q
    · rw [Set.indicator_of_mem hx, _root_.Homogenization.H10Function.zeroExtensionGrad_apply_of_mem
        φ hx]
    · rw [Set.indicator_of_notMem hx, _root_.Homogenization.H10Function.zeroExtensionGrad_apply_of_not_mem
        φ hx]
      simp [_root_.Homogenization.vecDot]
  simp only [hpt] at h
  rwa [setIntegral_indicator_of_subset hQo.measurableSet hQD] at h

/-- The extension by zero of a field of `L²_pot,0(Q)` is in `L²_pot,0(D)`, for open `Q ⊆ D`. -/
theorem IsL2Pot0On.indicator {f : Vec d → Vec d} (hDo : IsOpen D) (hQo : IsOpen Q) (hQD : Q ⊆ D)
    (hf : IsL2Pot0On Q f) : IsL2Pot0On D (Q.indicator f) := by
  obtain ⟨hmem, u, hu⟩ := hf
  refine ⟨memVectorL2_indicator hQo.measurableSet hQD hmem,
    u.extendByZeroToOpenSuperset hQo.measurableSet hDo hQD, ?_⟩
  rw [_root_.Homogenization.H10Function.extendByZeroToOpenSuperset_grad]
  have hu' : ∀ᵐ x ∂volume, x ∈ Q → f x = u.toH1Function.grad x :=
    (ae_restrict_iff' hQo.measurableSet).1 hu
  filter_upwards [ae_restrict_of_ae hu'] with x hx
  by_cases hxQ : x ∈ Q
  · rw [Set.indicator_of_mem hxQ, _root_.Homogenization.H10Function.zeroExtensionGrad_apply_of_mem
      u hxQ, hx hxQ]
  · rw [Set.indicator_of_notMem hxQ, _root_.Homogenization.H10Function.zeroExtensionGrad_apply_of_not_mem
      u hxQ]

/-- The extension by zero of a field of `L²_sol,0(Q)` is in `L²_sol,0(D)`, for open `Q ⊆ D`: a test
function of `H¹(D)` is restricted to `H¹(Q)`. -/
theorem IsL2Sol0On.indicator {g : Vec d → Vec d} (hQo : IsOpen Q) (hQD : Q ⊆ D)
    (hg : IsL2Sol0On Q g) : IsL2Sol0On D (Q.indicator g) := by
  refine ⟨memVectorL2_indicator hQo.measurableSet hQD hg.1, fun φ => ?_⟩
  have h := hg.2 (φ.restrict hQo hQD)
  have hpt : ∀ x, _root_.Homogenization.vecDot (Q.indicator g x) (φ.grad x) =
      Q.indicator (fun x => _root_.Homogenization.vecDot (g x) (φ.grad x)) x := by
    intro x
    by_cases hx : x ∈ Q
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      simp [_root_.Homogenization.vecDot]
  simp only [hpt]
  rw [setIntegral_indicator_of_subset hQo.measurableSet hQD]
  exact h

end Spaces

/-! ## The restriction of an element of `S(D)` -/

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ)

private theorem representativePairing_zero_zero (m : Mat d) (p q : Vec d) :
    representativePairing m 0 0 p q = 0 := by
  simp [representativePairing, dot]

/-- The restriction to an open `Q ⊆ D` of an element of `S(D)` is an element of `S(Q)`: the
extension by zero of a test field of `L²_pot,0(Q) × L²_sol,0(Q)` is a test field on `D`. -/
theorem IsResponseField.restrict {D Q : Set (Vec d)} {S₁ S₂ : Vec d → Vec d} (hDo : IsOpen D)
    (hQo : IsOpen Q) (hQD : Q ⊆ D) (hS : a.IsResponseField D S₁ S₂) :
    a.IsResponseField Q S₁ S₂ := by
  refine ⟨hS.1.restrict hQo hQD, hS.2.1.restrict hDo hQo hQD, fun T₁ T₂ hT₁ hT₂ => ?_⟩
  have h := hS.2.2 (Q.indicator T₁) (Q.indicator T₂) (hT₁.indicator hDo hQo hQD)
    (hT₂.indicator hQo hQD)
  have hpt : ∀ x, representativePairing (a x) (Q.indicator T₁ x) (Q.indicator T₂ x) (S₁ x) (S₂ x) =
      Q.indicator (fun x => representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x)) x := by
    intro x
    by_cases hx : x ∈ Q
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx,
        representativePairing_zero_zero]
  simp only [hpt] at h
  rwa [setIntegral_indicator_of_subset hQo.measurableSet hQD] at h

/-! ## Subadditivity (10.44) -/

section Subadditivity

private theorem integrable_dot_const_of_memLp {U : Set (Vec d)}
    [IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn U)] (qs : Vec d) {T : Vec d → Vec d}
    (hT : MemLp T 2 (volume.restrict U)) :
    Integrable (fun x => dot qs (T x)) (volume.restrict U) := by
  unfold dot
  exact integrable_finsetSum _ fun i _ =>
    ((_root_.Homogenization.memScalarL2_coord_of_memVectorL2 hT i).integrable
      (by norm_num)).const_mul (qs i)

private theorem integrable_responseIntegrand {U : Set (Vec d)}
    [IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn U)]
    (p q qs ps : Vec d) {S₁ S₂ : Vec d → Vec d} (hS : a.IsResponseField U S₁ S₂) :
    Integrable (fun x => -(1 / 2 : ℝ) * representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x) -
      representativePairing (a x) p q (S₁ x) (S₂ x) + (dot qs (S₁ x) + dot ps (S₂ x)))
      (volume.restrict U) :=
  (((a.integrable_representativePairing hS.1.1 hS.2.1.1 hS.1.1 hS.2.1.1).const_mul _).sub
    (a.integrable_representativePairing (memLp_const p) (memLp_const q) hS.1.1 hS.2.1.1)).add
    ((integrable_dot_const_of_memLp qs hS.1.1).add (integrable_dot_const_of_memLp ps hS.2.1.1))

/-- **Lemma 10.10, subadditivity (10.44)**, on sets with the Hodge property: if
`U₁, …, U_N ⊆ U` are pairwise disjoint with `|U \ ⋃ Uᵢ| = 0`, then
`J(U, X, X*) ≤ Σᵢ |Uᵢ|/|U| J(Uᵢ, X, X*)`. The proof is that of Lemma 2.2: the maximizer
`S(·, U, X, X*)` restricts to an element of `S(Uᵢ)`. -/
theorem lemma_10_10_subadditive_of_isL2HodgeSet {U : Set (Vec d)} (hU : IsL2HodgeSet U)
    {ι : Type*} [Fintype ι] (Q : ι → Set (Vec d)) (hQ : ∀ k, IsL2HodgeSet (Q k))
    (hdisj : Pairwise (Function.onFun Disjoint Q)) (hsub : ∀ k, Q k ⊆ U)
    (hcover : volume (U \ ⋃ k, Q k) = 0) (p q qs ps : Vec d) :
    a.doubleJ U p q qs ps ≤
      ∑ k, (volume.real (Q k) / volume.real U) * a.doubleJ (Q k) p q qs ps := by
  have := hU.isFiniteMeasure
  obtain ⟨S₁, S₂, hS⟩ := a.exists_isResponseMaximizer_of_isL2HodgeSet hU p q qs ps
  have hUt : volume U ≠ ⊤ := hU.isBounded.measure_lt_top.ne
  have hint := a.integrable_responseIntegrand p q qs ps hS.1
  have hae : U =ᵐ[volume] ⋃ k, Q k := by
    refine ae_eq_set.mpr ⟨hcover, ?_⟩
    rw [Set.sdiff_eq_empty.mpr (Set.iUnion_subset hsub), measure_empty]
  have hsplit : ∫ x in U, (-(1 / 2 : ℝ) *
      representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x) -
      representativePairing (a x) p q (S₁ x) (S₂ x) + (dot qs (S₁ x) + dot ps (S₂ x))) =
      ∑ k, ∫ x in Q k, (-(1 / 2 : ℝ) *
        representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x) -
        representativePairing (a x) p q (S₁ x) (S₂ x) + (dot qs (S₁ x) + dot ps (S₂ x))) := by
    rw [setIntegral_congr_set hae, integral_iUnion_fintype
      (fun k => (hQ k).measurableSet) hdisj fun k => IntegrableOn.mono_set hint (hsub k)]
  rw [a.doubleJ_eq_responseValue_on hS, responseValue, setAverage_eq, smul_eq_mul, hsplit,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hQt : volume (Q k) ≠ ⊤ := ne_top_of_le_ne_top hUt (measure_mono (hsub k))
  have h0 : volume (Q k) ≠ 0 := ((hQ k).isOpen.measure_pos volume (hQ k).nonempty).ne'
  have hpos : 0 < volume.real (Q k) := ENNReal.toReal_pos h0 hQt
  obtain ⟨T₁, T₂, hT⟩ := a.exists_isResponseMaximizer_of_isL2HodgeSet (hQ k) p q qs ps
  have hle := hT.2 S₁ S₂ (hS.1.restrict a hU.isOpen (hQ k).isOpen (hsub k))
  rw [responseValue, setAverage_eq, smul_eq_mul, ← a.doubleJ_eq_responseValue_on hT] at hle
  calc (volume.real U)⁻¹ * ∫ x in Q k, (-(1 / 2 : ℝ) *
        representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x) -
        representativePairing (a x) p q (S₁ x) (S₂ x) + (dot qs (S₁ x) + dot ps (S₂ x)))
      = (volume.real (Q k) / volume.real U) *
          ((volume.real (Q k))⁻¹ * ∫ x in Q k, (-(1 / 2 : ℝ) *
            representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x) -
            representativePairing (a x) p q (S₁ x) (S₂ x) + (dot qs (S₁ x) + dot ps (S₂ x)))) := by
        field_simp
    _ ≤ (volume.real (Q k) / volume.real U) * a.doubleJ (Q k) p q qs ps :=
        mul_le_mul_of_nonneg_left hle (div_nonneg measureReal_nonneg measureReal_nonneg)

variable (D : _root_.Homogenization.Book.Ch02.Domain d)

/-- **Lemma 10.10, subadditivity (10.44)**: if `U₁, …, U_N ⊆ U` are pairwise disjoint domains with
`|U \ ⋃ Uᵢ| = 0`, then `J(U, X, X*) ≤ Σᵢ |Uᵢ|/|U| J(Uᵢ, X, X*)`. The cells are domains of the
library, bounded open convex sets, which is how the Lipschitz subdomains of the book are
represented here. -/
theorem lemma_10_10_subadditive {ι : Type*} [Fintype ι]
    (Q : ι → _root_.Homogenization.Book.Ch02.Domain d)
    (hdisj : Pairwise (Function.onFun Disjoint fun k => (Q k : Set (Vec d))))
    (hsub : ∀ k, (Q k : Set (Vec d)) ⊆ D)
    (hcover : volume ((D : Set (Vec d)) \ ⋃ k, (Q k : Set (Vec d))) = 0) (p q qs ps : Vec d) :
    a.doubleJ D p q qs ps ≤
      ∑ k, (volume.real (Q k : Set (Vec d)) / volume.real (D : Set (Vec d))) *
        a.doubleJ (Q k) p q qs ps :=
  a.lemma_10_10_subadditive_of_isL2HodgeSet (isL2HodgeSet_of_domain D)
    (fun k => (Q k : Set (Vec d))) (fun k => isL2HodgeSet_of_domain (Q k)) hdisj hsub hcover
    p q qs ps

end Subadditivity

end GeneralCoefficientField

end QSH
