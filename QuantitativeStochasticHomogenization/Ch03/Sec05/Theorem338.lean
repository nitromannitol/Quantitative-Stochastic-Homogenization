import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem338UniformInduction
import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem338Dimension

/-!
# Theorem 3.38: the finrank induction, (3.150) and `theorem_3_38`

Armstrong–Kuusi–Mourrat, Theorem 3.38 (3.147)-(3.150), pp. 116–117, left as Exercise 3.39
(p. 117): its proof "follows closely that of Theorem 3.8". This file closes the frozen
`Theorem338Statement` (`theorem_3_38`) from
* `theorem_3_38_uniform`: one exponent `δ`, constants before the law, one random
  scale `X`, and above `X` the per-field `(i)_k`, `(ii)_k` (with the trace clause) and, for
  `k ⩾ 1`, the frozen `(iii)_k` (3.149);
* the quotient step of (3.150) (`Theorem338Dimension.lean`):
  `dim A_{k+1}(H_e) + dim Ā_k = dim A_k(H_e) + dim Ā_{k+1}` per field.

(3.150), as the proof of (3.42) (p. 94, model `finrank_classSpan_solutionGrowthSpace`
and `equation_3_42`), by induction on `k`:
* `k = 0` (`finrank_classSpan_halfSpaceGrowthSpace_zero`): `u ↦ p` is injective on the classes of
  `A_0(H_e)`. If `p = 0`, the bound of `(i)_0` gives `‖u‖_{L̲²(E_R)} = 0` for every large `R`,
  so `u = 0` a.e. on `H_e`. `(ii)_0` gives the surjectivity onto `Ā_0`;
* the step: `finrank_classSpan_halfSpaceGrowthSpace_succ_add`. Its trace hypothesis (the kernel
  of `u ↦ p_{k+1}` is `A_k(H_e)`, filled gap at `q = 0`) is discharged almost surely by
  `traceStep_halfSpace`, which applies `mem_halfSpaceGrowthSpace_of_growth` to the
  `HalfSpaceApprox` of `lemma_3_31_half_space`;
* the count: `dim Ā_k(H_e) = dim Ā_k` (`finrank_classSpan_halfSpaceHarmonicSpace`), and
  the count of `Ā_k` (`finrank_classSpan_halfSpaceHarmonicSpace_eq` with
  `posDef_homogenizedMatrix`).

Filled gap: `(iii)_k` with boundary data is
`implication_349_halfSpace` (see `Theorem338Implication349.lean`), used through
`theorem_3_38_uniform`.

Departure from the printed proof (erratum E-T38c-enlarge, extended to Theorem 3.38): the printed prefactor
H^{d/2} (p. 83) is too small because the right-hand sides change scale too; the factors
are H^{d/2+k} ((i), (ii)) and H^{d/2+k+1} ((iii)). The constants are `C(s, k, d, Λ)` through
`H` (p. 83), as the frozen statement records.
-/

open MeasureTheory Filter Set Topology Module MvPolynomial

noncomputable section

namespace QSH

namespace HalfSpace358

open HalfSpace338 HalfSpace346 HalfSpace350

variable {n : ℕ} {Λ : ℝ}

/-- A function with `‖u‖_{L̲²(E_R)} = 0` for every `R ⩾ R₀` vanishes a.e. on `H_e`. -/
private theorem ae_eq_zero_of_scalarRms_halfBall {e : Vec (n + 1)} (he : euclideanNorm e = 1)
    {u : Vec (n + 1) → ℝ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hu : ∀ R : ℝ, R₀ ≤ R →
      MemLp u 2 (volume.restrict (ball (0 : Vec (n + 1)) R ∩ halfSpace e)))
    (h0 : ∀ R : ℝ, R₀ ≤ R → scalarRms volume (ball 0 R ∩ halfSpace e) u = 0) :
    u =ᵐ[volume.restrict (halfSpace e)] 0 := by
  have hE : ∀ R : ℝ, R₀ ≤ R →
      ∀ᵐ x ∂(volume.restrict (ball (0 : Vec (n + 1)) R ∩ halfSpace e)), u x = 0 := by
    intro R hR
    have hEm : MeasurableSet (ball (0 : Vec (n + 1)) R ∩ halfSpace e) :=
      (isOpen_ball 0 R).measurableSet.inter (halfSpace_measurableSet e)
    have hv : 0 < volume.real (ball (0 : Vec (n + 1)) R ∩ halfSpace e) :=
      measureReal_halfBall_dir_pos he (hR₀.trans_le hR)
    have h := h0 R hR
    unfold scalarRms at h
    rw [Real.sqrt_eq_zero', setAverage_eq, smul_eq_mul] at h
    have hI0 : 0 ≤ ∫ x in ball (0 : Vec (n + 1)) R ∩ halfSpace e, u x ^ 2 :=
      setIntegral_nonneg hEm fun x _ => sq_nonneg _
    have hI : ∫ x in ball (0 : Vec (n + 1)) R ∩ halfSpace e, u x ^ 2 = 0 := by
      refine le_antisymm ?_ hI0
      have h1 : (volume.real (ball (0 : Vec (n + 1)) R ∩ halfSpace e))⁻¹ *
          ∫ x in ball (0 : Vec (n + 1)) R ∩ halfSpace e, u x ^ 2 ≤
          (volume.real (ball (0 : Vec (n + 1)) R ∩ halfSpace e))⁻¹ * 0 := by
        rw [mul_zero]; exact h
      exact le_of_mul_le_mul_left h1 (inv_pos.2 hv)
    have h2 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (u x))
      (hu R hR).integrable_sq).1 hI
    filter_upwards [h2] with x hx
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hx
  have hsub : halfSpace e ⊆ ⋃ m : ℕ, ball (0 : Vec (n + 1)) (R₀ + m) ∩ halfSpace e := by
    intro x hx
    obtain ⟨m, hm⟩ := exists_nat_gt (euclideanNorm x)
    refine mem_iUnion.2 ⟨m, ?_, hx⟩
    show euclideanNorm (x - 0) < R₀ + m
    rw [sub_zero]
    linarith
  exact ae_restrict_of_ae_restrict_of_subset hsub
    ((ae_restrict_iUnion_iff _ _).2 fun m => hE _ (le_add_of_nonneg_right m.cast_nonneg))

/-- **`A_0(H_e)` and `Ā_0`** (p. 94 on `H_e`): the per-field `(i)_0` and `(ii)_0` make
`u ↦ p` an isomorphism from the classes of `A_0(H_e)` onto `Ā_0`. -/
theorem finrank_classSpan_halfSpaceGrowthSpace_zero (hd : 2 ≤ n + 1) (hΛ : 1 ≤ Λ)
    {A : Mat (n + 1)} (hA : HomogenizedMatrixBounds A Λ) {e : Vec (n + 1)}
    (he : euclideanNorm e = 1) {a : CoefficientField (n + 1) Λ}
    {r₁ r₂ C₁ C₂ δ₁ δ₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hI : SIh a A e 0 r₁ C₁ δ₁) (hII : SIIh a A e 0 r₂ C₂ δ₂) :
    FiniteDimensional ℝ (classSpan ((halfSpace e).indicator '' halfSpaceGrowthSpace a e 0)) ∧
      finrank ℝ (classSpan ((halfSpace e).indicator '' halfSpaceGrowthSpace a e 0)) =
        finrank ℝ (harmonicPolySpace A 0) := by
  have hc0 : ∀ P ∈ harmonicPolySpace A 0, homogeneousComponent 0 P = P := fun P hP => by
    rw [homogeneousComponent_zero]
    exact (totalDegree_eq_zero_iff_eq_C.1
      (Nat.le_zero.1 (totalDegree_le_of_mem_harmonicPolySpace hP))).symm
  obtain ⟨T, hT⟩ := exists_degreeMapHalf (A := A) he fun u hu =>
    let ⟨P, _, hP, _⟩ := exists_degreeRelHalf_of_sih hd hΛ hA he hC₁ hδ₁ hI hu
    ⟨_, hP⟩
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨u, hux, hrel⟩ := hT x
    obtain ⟨P, hP, hPu, hb⟩ := exists_degreeRelHalf_of_sih hd hΛ hA he hC₁ hδ₁ hI hrel.1
    have hP0 : P = 0 := by
      rw [← hc0 P hP, hPu.unique he hrel EventuallyEq.rfl, hx]
    subst hP0
    have hmem : ∀ R : ℝ, max r₁ 1 ≤ R →
        MemLp u 2 (volume.restrict (ball (0 : Vec (n + 1)) R ∩ halfSpace e)) := fun R hR =>
      (hrel.1.1.choose_spec.2 R (one_pos.trans_le ((le_max_right _ _).trans hR))).choose_spec.1.1
    have hzero : ∀ R : ℝ, max r₁ 1 ≤ R → scalarRms volume (ball 0 R ∩ halfSpace e) u = 0 := by
      intro R hR
      refine le_antisymm ?_ (scalarRms_nonneg _ _)
      have h := hb R ((le_max_left _ _).trans hR)
      simpa [scalarRms_zero_fun] using h
    have h0 := ae_eq_zero_of_scalarRms_halfBall he (lt_max_of_lt_right one_pos) hmem hzero
    apply Subtype.ext
    rw [← hux, Submodule.coe_zero]
    exact (mkQ_eq_iff.2 (indicator_ae_eq_zero_of_restrict_ae_eq_zero
      (halfSpace_measurableSet e) h0)).trans (map_zero _)
  have hrange : LinearMap.range T = harmonicPolySpace A 0 := by
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨u, -, -, P, hP, hPq, -⟩ := hT x
      rw [← hPq, hc0 P hP]
      exact hP
    · intro hq
      obtain ⟨u, hu⟩ := exists_degreeRelHalf_of_siih he hC₂ hδ₂ hII hq
      obtain ⟨w, hw, hwx⟩ := hT ⟨_, mem_classSpan_halfSpaceGrowthSpace.mpr ⟨u, hu.1, rfl⟩⟩
      exact ⟨_, (hwx.unique he hu (ae_restrict_of_mkQ_indicator hw)).trans (hc0 q hq)⟩
  have : FiniteDimensional ℝ (harmonicPolySpace A 0) := finiteDimensional_harmonicPolySpace A 0
  let φ := (LinearEquiv.ofInjective T hinj).trans (LinearEquiv.ofEq _ _ hrange)
  exact ⟨LinearEquiv.finiteDimensional φ.symm, φ.finrank_eq⟩

/-- **The trace step of the kernel** (the hypothesis `hT` of the quotient step): for a field with `HalfSpaceApprox`, `u ∈ A_{k+1}(H_e)` with `‖u‖_{L̲²(E_R)} ⩽ M R^k`
above some `r > 0` lies in `A_k(H_e)` (`mem_halfSpaceGrowthSpace_of_growth`, filled gap at
`q = 0`). -/
theorem traceStep_halfSpace (hd : 2 ≤ n + 1) (hΛ : 1 ≤ Λ)
    {P : Measure (CoefficientField (n + 1) Λ)}
    (hA : HomogenizedMatrixBounds (homogenizedMatrix P) Λ)
    {e : Vec (n + 1)} (he : euclideanNorm e = 1) {α s Ca Xa : ℝ}
    (hβ : 0 < α * (((n + 1 : ℕ) : ℝ) - s)) {a : CoefficientField (n + 1) Λ}
    (ha : HalfSpaceApprox P e α s Ca Xa a) (k : ℕ) :
    ∀ u ∈ halfSpaceGrowthSpace a e (k + 1), ∀ M r : ℝ, 0 < r →
      (∀ R : ℝ, r ≤ R → scalarRms volume (ball 0 R ∩ halfSpace e) u ≤ M * R ^ k) →
      u ∈ halfSpaceGrowthSpace a e k :=
  fun _ hu _ _ hr hM => mem_halfSpaceGrowthSpace_of_growth hd hΛ hA he hβ ha hu hr hM

/-- **(3.150) for one coefficient field**, by induction on `k` (p. 94 on `H_e`, model
`finrank_classSpan_solutionGrowthSpace`): from the per-field `(i)_k`, `(ii)_k` for every `k` and
the trace step, `A_k(H_e)` is finite-dimensional modulo a.e. equality on `H_e` and
`dim A_k(H_e) = dim Ā_k`. -/
theorem finrank_classSpan_halfSpaceGrowthSpace_eq (hd : 2 ≤ n + 1) (hΛ : 1 ≤ Λ)
    {A : Mat (n + 1)} (hA : HomogenizedMatrixBounds A Λ) {e : Vec (n + 1)}
    (he : euclideanNorm e = 1) {a : CoefficientField (n + 1) Λ} {r δ : ℝ} {C : ℕ → ℝ}
    (hC : ∀ k, 0 ≤ C k) (hδ : 0 < δ)
    (hI : ∀ k, SIh a A e k r (C k) δ) (hII : ∀ k, SIIh a A e k r (C k) δ)
    (hT : ∀ k, ∀ u ∈ halfSpaceGrowthSpace a e (k + 1), ∀ M r : ℝ, 0 < r →
      (∀ R : ℝ, r ≤ R → scalarRms volume (ball 0 R ∩ halfSpace e) u ≤ M * R ^ k) →
      u ∈ halfSpaceGrowthSpace a e k) (k : ℕ) :
    FiniteDimensional ℝ (classSpan ((halfSpace e).indicator '' halfSpaceGrowthSpace a e k)) ∧
      finrank ℝ (classSpan ((halfSpace e).indicator '' halfSpaceGrowthSpace a e k)) =
        finrank ℝ (harmonicPolySpace A k) := by
  induction k with
  | zero =>
    exact finrank_classSpan_halfSpaceGrowthSpace_zero hd hΛ hA he (hC 0) (hC 0) hδ hδ
      (hI 0) (hII 0)
  | succ k ih =>
    obtain ⟨hfin, hrank⟩ := ih
    have := hfin
    obtain ⟨hfin', h⟩ := finrank_classSpan_halfSpaceGrowthSpace_succ_add hd hΛ hA he
      (hC (k + 1)) (hC (k + 1)) hδ hδ (hI (k + 1)) (hII (k + 1)) (hT k)
    exact ⟨hfin', by omega⟩

end HalfSpace358

open HalfSpace338 HalfSpace358

/-- **Theorem 3.38** (3.147)-(3.150), pp. 116–117 (Exercise 3.39), the frozen
`Theorem338Statement`. `(i)_k`, `(ii)_k`, `(iii)_k` with the constants, the exponent and the
random scale are those of `theorem_3_38_uniform` (the trace clause of `(ii)_k` dropped). (3.150)
holds almost surely by `finrank_classSpan_halfSpaceGrowthSpace_eq`, with the trace step
discharged by `traceStep_halfSpace` on the event of `lemma_3_31_half_space`, and by the count of
`Ā_k(H_e)`.

Departure from the printed proof (erratum E-T38c-enlarge, extended to Theorem 3.38): the constants are
`C(s, k, d, Λ)`, through the enlargement below `H(k)` (p. 83). Filled gap:
`(iii)_k` with boundary data by `implication_349_halfSpace`. -/
theorem theorem_3_38 {d : ℕ} : Theorem338Statement d := by
  intro hd Λ hΛ s hs hsd
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨δ, hδ0, hδ2, C, Cγ, CX, hC, hCγ, hCX, h⟩ := theorem_3_38_uniform hd hΛ hs hsd
  obtain ⟨α, hα, h331⟩ := lemma_3_31_half_space (n + 1) Λ hd hΛ
  obtain ⟨C31, -, h331s⟩ := h331 s hs hsd
  have hβ : 0 < α * (((n + 1 : ℕ) : ℝ) - s) := mul_pos hα (by linarith)
  refine ⟨δ, hδ0, hδ2, C, Cγ, CX, hC, hCγ, hCX, fun e he P hP => ?_⟩
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  have hbd : HomogenizedMatrixBounds (homogenizedMatrix P) Λ := fun ξ =>
    ⟨euclideanSq_le_dot_homogenizedMatrix hP hΛ0 ξ, (homogenizedMatrix_dot_bounds hP hΛ0 ξ).2⟩
  obtain ⟨X, hXos, hX1, hXae⟩ := h e he P hP
  obtain ⟨XA, -, -, hXAae⟩ := h331s e he P hP
  refine ⟨X, hXos, hX1, ?_⟩
  filter_upwards [hXae, hXAae] with a ha haA k
  obtain ⟨hdim, hrank⟩ := finrank_classSpan_halfSpaceGrowthSpace_eq hd hΛ.le hbd he hC hδ0
    (fun k => (ha k).1) (fun k => (ha k).2.1) (traceStep_halfSpace hd hΛ.le hbd he hβ haA) k
  obtain ⟨hI, hII, hIII⟩ := ha k
  have hH := finrank_classSpan_halfSpaceHarmonicSpace hd hΛ.le hbd he k
  refine ⟨hI, fun p hp => ?_, hIII, hdim, hH.1, ?_,
    finrank_classSpan_halfSpaceHarmonicSpace_eq hd hΛ.le hbd (posDef_homogenizedMatrix hP hΛ0)
      he k⟩
  · obtain ⟨u, hu, -, hb⟩ := hII p hp
    exact ⟨u, hu, hb⟩
  · rw [hrank, hH.2, finrank_span_harmonicPolys_eq]

end QSH
