import QuantitativeStochasticHomogenization.Ch08.Sec04.Dimension
import QuantitativeStochasticHomogenization.Ch08.Sec04.Theorem812Assembly
import QuantitativeStochasticHomogenization.Ch08.Sec04.Implication349
import QuantitativeStochasticHomogenization.Ch08.Sec04.CaloricPartsBound
import QuantitativeStochasticHomogenization.Ch08.Sec04.Base
import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820C11
import QuantitativeStochasticHomogenization.Ch08.Sec04.CauchyDirichletFieldSource
import QuantitativeStochasticHomogenization.AppE.CauchyDirichletSlices
import QuantitativeStochasticHomogenization.Ch11.Sec04.DivergencePairing
import QuantitativeStochasticHomogenization.Ch08.Sec02.ResidualRepresentative
import QuantitativeStochasticHomogenization.Ch03.Sec03.ScalarRmsCalculus
import QuantitativeStochasticHomogenization.Ch03.Sec03.CorrectorIndependence
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricTaylorPolynomial

/-!
# (8.39), the random half: `dim A_k(Q_∞) = (d + k choose d)`

Armstrong–Kuusi–Mourrat, Section 8.4, (8.39) (AKM.txt 19806-19809), whose proof is that of (3.42)
of Theorem 3.8 with cylinders (AKM.txt 19811-19813, 6682-6703): "(i)_k and (ii)_k give us a
canonical isomorphism between the spaces `A_k/A_{k−1}` and `Ā_k/Ā_{k−1}`. Thus, for every `k ≥ 1`,
`dim(A_k/A_{k−1}) = dim(Ā_k/Ā_{k−1})`", by induction on `k` from `A_0 = Ā_0`, the constants.
The elliptic model is `Ch03/Sec03/Theorem38DimensionInduction.lean`.

Dimensions are taken modulo almost-everywhere equality on `Q_∞` (`classSpanQ`). The isomorphism is
`u ↦ p_k`, the part of parabolic weight `k` (`parabolicPartₗ`) of the polynomial `p` of `(i)_k`:

* `p_k` is determined by `u` (`parabolicPartₗ_eq_zero_of_tendsto`, by the parabolic (3.27) and the
  homogeneity of `p_k`), and `u ↦ p_k` is linear (`exists_caloricDegreeMap`);
* `p_k = 0` exactly when `u ∈ A_{k−1}` (`caloricDegreeRel_zero_iff`);
* every `q_k`, `q ∈ Ā_k`, is reached, by `(ii)_k`.

On the side of `Ā_k`, `p ↦ p_k` has kernel `Ā_{k−1}` (`finrank_caloricSubmodule_succ`), and
`dim Ā_k = (d + k choose d)` is `finrank_caloricSubmodule`. The case `k = 0` is `caloric_base_zero`
(Theorem 8.7). The printed form of (8.39) is `caloricGrowthSpace_dimension_statement`
(`caloricGrowthSpace_dimension_of_8_3`, from Theorem 8.3 in its random form through
`theorem_8_7_of_theorem_8_3_only` and `theorem_8_12_per_k_of_8_3`);
`ae_caloricGrowthSpace_span_of_independent_of_8_3` gives that `(d + k choose d)` independent
elements of `A_k(Q_∞)` span it.

## `A_1(Q_∞)` and Theorem 8.20

The description of `A_1(Q_∞)` used in Step 3 of the proof of Theorem 8.20 (AKM.txt 21294-21300,
(8.93)), `CaloricA1Classification`, follows (`caloricA1Classification_of_8_3`): almost surely the
`d + 1` functions `1, ℓ_{e_k} + φ_{e_k}` lie in `A_1(Q_∞)`
(`correctedAffine_mem_caloricGrowthSpace`: a time-independent solution of the elliptic equation
solves the parabolic one, `isParabolicFluxSolution_of_time_independent`, and the growth is that
of Section 3.3), they are independent modulo almost-everywhere equality on `Q_∞`
(`ae_eq_zero_of_correctedAffineGrad_ae_eq_zero`), hence span `A_1(Q_∞)` by (8.39) with `k = 1`.
Then `theorem_8_20_of_scaleInputs_8_3_only` is Theorem 8.20 from `Theorem820ScaleInputs` and
Theorem 8.3 (random form).
-/

open MeasureTheory Filter Set Topology Module
open QSH.CaloricDimension

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Dimension modulo almost-everywhere equality on `Q_∞` -/

/-- The functions on `ℝ^d × ℝ` vanishing almost everywhere on `Q_∞`. -/
def aeNullSubmoduleQ (d : ℕ) : Submodule ℝ (Vec d × ℝ → ℝ) where
  carrier := {f | f =ᵐ[volume.restrict (infiniteParabolicCylinder d)] 0}
  add_mem' := fun {f g} (hf : f =ᵐ[volume.restrict (infiniteParabolicCylinder d)] 0)
      (hg : g =ᵐ[volume.restrict (infiniteParabolicCylinder d)] 0) => by
    show f + g =ᵐ[volume.restrict (infiniteParabolicCylinder d)] 0
    filter_upwards [hf, hg] with x hx hy
    simp [hx, hy]
  zero_mem' := show (0 : Vec d × ℝ → ℝ) =ᵐ[volume.restrict (infiniteParabolicCylinder d)] 0 from
    Filter.EventuallyEq.rfl
  smul_mem' := fun c f (hf : f =ᵐ[volume.restrict (infiniteParabolicCylinder d)] 0) => by
    show c • f =ᵐ[volume.restrict (infiniteParabolicCylinder d)] 0
    filter_upwards [hf] with x hx
    simp [hx]

/-- The span of a set of functions, modulo almost-everywhere equality on `Q_∞`. -/
def classSpanQ (S : Set (Vec d × ℝ → ℝ)) :
    Submodule ℝ ((Vec d × ℝ → ℝ) ⧸ aeNullSubmoduleQ d) :=
  (Submodule.span ℝ S).map (aeNullSubmoduleQ d).mkQ

theorem mkQ_eq_iffQ {u v : Vec d × ℝ → ℝ} :
    (aeNullSubmoduleQ d).mkQ u = (aeNullSubmoduleQ d).mkQ v ↔
      u =ᵐ[volume.restrict (infiniteParabolicCylinder d)] v := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  change (u - v =ᵐ[volume.restrict (infiniteParabolicCylinder d)] 0) ↔ _
  constructor <;> intro h <;> filter_upwards [h] with x hx
  · simpa [sub_eq_zero] using hx
  · simp [hx]

/-! ## `A_k(Q_∞)` as a subspace -/

theorem smul_mem_caloricGrowthSpace {a : CoefficientField d Λ} {k : ℕ} (c : ℝ)
    {u : Vec d × ℝ → ℝ} (hu : u ∈ caloricGrowthSpace a k) : c • u ∈ caloricGrowthSpace a k := by
  refine ⟨fun R hR => show IsCaloricCylinder a R (fun z => c * u z) from (hu.1 R hR).const_mul c,
    ?_⟩
  have h := hu.2.const_mul |c|
  rw [mul_zero] at h
  refine h.congr fun r => ?_
  show |c| * _ = _ * scalarRms volume (parabolicCylinder d r) (fun z => c * u z)
  rw [scalarRms_const_mul_gen]
  ring

/-- `A_k(Q_∞)` as a subspace of the functions on `ℝ^d × ℝ`. -/
def caloricGrowthSubmodule (a : CoefficientField d Λ) (k : ℕ) : Submodule ℝ (Vec d × ℝ → ℝ) where
  carrier := caloricGrowthSpace a k
  add_mem' hu hv := add_mem_caloricGrowthSpace hu hv
  zero_mem' := zero_mem_caloricGrowthSpace a k
  smul_mem' c _ hu := smul_mem_caloricGrowthSpace c hu

theorem mem_classSpanQ_caloricGrowthSpace {a : CoefficientField d Λ} {k : ℕ}
    {x : (Vec d × ℝ → ℝ) ⧸ aeNullSubmoduleQ d} :
    x ∈ classSpanQ (caloricGrowthSpace a k) ↔
      ∃ u ∈ caloricGrowthSpace a k, (aeNullSubmoduleQ d).mkQ u = x := by
  have : Submodule.span ℝ (caloricGrowthSpace a k) = caloricGrowthSubmodule a k :=
    Submodule.span_eq (caloricGrowthSubmodule a k)
  rw [classSpanQ, this, Submodule.mem_map]
  rfl

theorem classSpanQ_mono {S T : Set (Vec d × ℝ → ℝ)} (h : S ⊆ T) : classSpanQ S ≤ classSpanQ T :=
  Submodule.map_mono (Submodule.span_mono h)

/-! ## The part of parabolic weight `k` as a linear map -/

theorem coeff_parabolicPartPoly (P : MvPolynomial (Option (Fin d)) ℝ) (i : ℕ)
    (n : Option (Fin d) →₀ ℕ) :
    (parabolicPartPoly P i).coeff n = if monomialParabolicWeight n = i then P.coeff n else 0 := by
  classical
  unfold parabolicPartPoly
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter, MvPolynomial.mem_support_iff]
  by_cases h : monomialParabolicWeight n = i
  · by_cases hn : P.coeff n = 0 <;> simp [h, hn]
  · simp [h]

/-- `P ↦ P_i`, the part of parabolic weight `i`, as a linear map. -/
def parabolicPartₗ (i : ℕ) :
    MvPolynomial (Option (Fin d)) ℝ →ₗ[ℝ] MvPolynomial (Option (Fin d)) ℝ where
  toFun P := parabolicPartPoly P i
  map_add' P Q := by
    ext n
    simp only [coeff_parabolicPartPoly, AddMonoidAlgebra.coeff_add]
    split_ifs with h <;> simp [coeff_parabolicPartPoly, h]
  map_smul' c P := by
    ext n
    simp only [coeff_parabolicPartPoly, MvPolynomial.coeff_smul, RingHom.id_apply]
    split_ifs <;> simp

theorem parabolicPartₗ_apply (i : ℕ) (P : MvPolynomial (Option (Fin d)) ℝ) :
    parabolicPartₗ i P = parabolicPartPoly P i := rfl

theorem parabolicDegree_le_of_weight_le {P : MvPolynomial (Option (Fin d)) ℝ} {k : ℕ}
    (h : ∀ n ∈ P.support, monomialParabolicWeight n ≤ k) : parabolicDegree P ≤ k := by
  rw [P.as_sum]
  exact parabolicDegree_sum_le fun n hn => (parabolicDegree_monomial_le n _).trans (h n hn)

/-- A polynomial of parabolic degree at most `k + 1` without part of weight `k + 1` has parabolic
degree at most `k`. -/
theorem parabolicDegree_le_of_parabolicPartPoly_eq_zero {P : MvPolynomial (Option (Fin d)) ℝ}
    {k : ℕ} (hP : parabolicDegree P ≤ k + 1) (h0 : parabolicPartPoly P (k + 1) = 0) :
    parabolicDegree P ≤ k := by
  refine parabolicDegree_le_of_weight_le fun n hn => ?_
  have h1 := monomialParabolicWeight_le hP hn
  by_contra hlt
  have hw : monomialParabolicWeight n = k + 1 := by omega
  have hc := congrArg (fun Q : MvPolynomial (Option (Fin d)) ℝ => Q.coeff n) h0
  simp only [coeff_parabolicPartPoly, hw, ite_true, AddMonoidAlgebra.coeff_zero] at hc
  exact (MvPolynomial.mem_support_iff.mp hn) hc

theorem parabolicPartPoly_eq_zero_of_le {P : MvPolynomial (Option (Fin d)) ℝ} {k : ℕ}
    (hP : parabolicDegree P ≤ k) : parabolicPartPoly P (k + 1) = 0 := by
  ext n
  rw [coeff_parabolicPartPoly, AddMonoidAlgebra.coeff_zero]
  split_ifs with hw
  · by_contra hn
    have := monomialParabolicWeight_le hP (MvPolynomial.mem_support_iff.mpr hn)
    omega
  · rfl

/-! ## The side of `Ā_k` -/

theorem finiteDimensional_caloricSubmodule (A : Mat d) (k : ℕ) :
    FiniteDimensional ℝ (caloricSubmodule A k) :=
  Module.finite_of_finrank_pos (by
    rw [finrank_caloricSubmodule]
    exact Nat.choose_pos (Nat.le_add_right d k))

theorem caloricSubmodule_mono (A : Mat d) (k : ℕ) :
    caloricSubmodule A k ≤ caloricSubmodule A (k + 1) := fun _ hP =>
  mem_caloricSubmodule.2 ⟨(mem_caloricSubmodule.1 hP).1.trans (Nat.le_succ k),
    (mem_caloricSubmodule.1 hP).2⟩

/-- On the side of `Ā_k`: `p ↦ p_{k+1}` on `Ā_{k+1}` has kernel `Ā_k`. -/
theorem finrank_caloricSubmodule_succ (A : Mat d) (k : ℕ) :
    finrank ℝ (caloricSubmodule A (k + 1)) = finrank ℝ (caloricSubmodule A k) +
      finrank ℝ ((caloricSubmodule A (k + 1)).map (parabolicPartₗ (k + 1))) := by
  set f := (parabolicPartₗ (d := d) (k + 1)).domRestrict (caloricSubmodule A (k + 1))
  have := finiteDimensional_caloricSubmodule A (k + 1)
  have hker : LinearMap.ker f =
      (caloricSubmodule A k).comap (caloricSubmodule A (k + 1)).subtype := by
    ext ⟨P, hP⟩
    simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_comap,
      Submodule.subtype_apply, f, parabolicPartₗ_apply]
    constructor
    · intro h0
      exact mem_caloricSubmodule.2 ⟨parabolicDegree_le_of_parabolicPartPoly_eq_zero
        (mem_caloricSubmodule.1 hP).1 h0, (mem_caloricSubmodule.1 hP).2⟩
    · intro h
      exact parabolicPartPoly_eq_zero_of_le (mem_caloricSubmodule.1 h).1
  have hrange : LinearMap.range f =
      (caloricSubmodule A (k + 1)).map (parabolicPartₗ (k + 1)) :=
    LinearMap.range_domRestrict _ _
  rw [← LinearMap.finrank_range_add_finrank_ker f, (LinearEquiv.ofEq _ _ hrange).finrank_eq,
    (LinearEquiv.ofEq _ _ hker).finrank_eq,
    (Submodule.comapSubtypeEquivOfLe (caloricSubmodule_mono A k)).finrank_eq, add_comm]

/-! ## The part of weight `k` is determined by the growth -/

theorem evalSpaceTime_mem_caloricPolys {A : Mat d} {k : ℕ} {Q : MvPolynomial (Option (Fin d)) ℝ}
    (hQ : Q ∈ caloricSubmodule A k) : evalSpaceTime Q ∈ caloricPolys A k := by
  rw [caloricPolys_eq_map]
  exact ⟨Q, hQ, rfl⟩

/-- **The part of weight `k` is determined by the growth**: an element `Q` of `Ā_k` with
`r^{-k} ‖Q‖_{L̲²(Q_r)} → 0` has `Q_k = 0`, by the parabolic (3.27) and
`‖Q_k‖_{L̲²(Q_r)} = r^k ‖Q_k‖_{L̲²(Q_1)}`. -/
theorem parabolicPartₗ_eq_zero_of_tendsto {Λ' : ℝ} (hΛ' : 1 ≤ Λ') {A : Mat d}
    (hA : A.transpose = A) (hb : HomogenizedMatrixBounds A Λ') {k : ℕ}
    {Q : MvPolynomial (Option (Fin d)) ℝ} (hQ : Q ∈ caloricSubmodule A k)
    (h : Tendsto (fun r : ℝ => (r ^ k)⁻¹ * scalarRms volume (parabolicCylinder d r)
      (evalSpaceTime Q)) atTop (𝓝 0)) :
    parabolicPartₗ k Q = 0 := by
  obtain ⟨C, -, h27⟩ := scalarRms_parabolicPart_le_of_caloric d hΛ' k
  have key : ∀ r : ℝ, 0 < r →
      scalarRms volume (parabolicCylinder d 1) (parabolicPart Q k) ≤
        C * ((r ^ k)⁻¹ * scalarRms volume (parabolicCylinder d r) (evalSpaceTime Q)) := by
    intro r hr
    have h1 : scalarRms volume (parabolicCylinder d r) (parabolicPart Q k) =
        r ^ k * scalarRms volume (parabolicCylinder d 1) (parabolicPart Q k) :=
      scalarRms_parabolicCylinder_homogeneous (parabolicPart_dilate Q k) hr
    have h2 := h27 A hA hb k Q (evalSpaceTime_mem_caloricPolys hQ) r hr
    rw [h1] at h2
    have hrk : 0 < r ^ k := pow_pos hr k
    rw [← mul_assoc, mul_comm C, mul_assoc, le_inv_mul_iff₀ hrk]
    exact h2
  have h0 : scalarRms volume (parabolicCylinder d 1) (parabolicPart Q k) = 0 := by
    refine le_antisymm ?_ (Real.sqrt_nonneg _)
    have := ge_of_tendsto (h.const_mul C) ((eventually_gt_atTop 0).mono key)
    rwa [mul_zero] at this
  have hae := ae_eq_zero_of_scalarRms_parabolicCylinder_eq_zero one_pos
    (memLp_parabolicPart Q k 1) h0
  exact eq_zero_of_ae_evalSpaceTime_eq_zero one_pos (hae.mono fun z hz => by
    rw [parabolicPartₗ_apply, evalSpaceTime_parabolicPartPoly]
    exact hz)

/-! ## The relation `u ↦ p_k` -/

/-- `u ∈ A_k(Q_∞)` and `q = p_k` for a polynomial `p ∈ Ā_k` with
`r^{-k} ‖u - p‖_{L̲²(Q_r)} → 0`. -/
def CaloricDegreeRel (a : CoefficientField d Λ) (A : Mat d) (k : ℕ) (u : Vec d × ℝ → ℝ)
    (q : MvPolynomial (Option (Fin d)) ℝ) : Prop :=
  u ∈ caloricGrowthSpace a k ∧ ∃ P ∈ caloricSubmodule A k, parabolicPartₗ k P = q ∧
    Tendsto (fun r : ℝ => (r ^ k)⁻¹ * scalarRms volume (parabolicCylinder d r)
      (fun z => u z - evalSpaceTime P z)) atTop (𝓝 0)

private theorem tendsto_zero_of_le_add_q12 {f g h : ℝ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (hh : Tendsto h atTop (𝓝 0)) (hf0 : ∀ᶠ r in atTop, 0 ≤ f r)
    (hle : ∀ᶠ r in atTop, f r ≤ g r + h r) : Tendsto f atTop (𝓝 0) := by
  have := hg.add hh
  rw [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds this hf0 hle

private theorem eventually_rms_nonneg_q12 (k : ℕ) (f : Vec d × ℝ → ℝ) :
    ∀ᶠ r : ℝ in atTop, 0 ≤ (r ^ k)⁻¹ * scalarRms volume (parabolicCylinder d r) f :=
  (eventually_gt_atTop 0).mono fun _ hr =>
    mul_nonneg (inv_nonneg.2 (pow_pos hr k).le) (Real.sqrt_nonneg _)

private theorem memLp_sub_evalSpaceTime_q12 {a : CoefficientField d Λ} {k : ℕ}
    {u : Vec d × ℝ → ℝ} (hu : u ∈ caloricGrowthSpace a k) (P : MvPolynomial (Option (Fin d)) ℝ)
    {r : ℝ} (hr : 0 < r) :
    MemLp (fun z => u z - evalSpaceTime P z) 2 (volume.restrict (parabolicCylinder d r)) :=
  (hu.1 r hr).memLp.sub (memLp_parabolicCylinder_evalSpaceTime P r)

theorem evalSpaceTime_sub (P Q : MvPolynomial (Option (Fin d)) ℝ) (z : Vec d × ℝ) :
    evalSpaceTime (P - Q) z = evalSpaceTime P z - evalSpaceTime Q z := by
  simp [evalSpaceTime]

/-- **The part of weight `k` is well defined** modulo almost-everywhere equality on `Q_∞`. -/
theorem CaloricDegreeRel.unique {Λ' : ℝ} (hΛ' : 1 ≤ Λ') {a : CoefficientField d Λ} {A : Mat d}
    (hA : A.transpose = A) (hb : HomogenizedMatrixBounds A Λ') {k : ℕ} {u v : Vec d × ℝ → ℝ}
    {q q' : MvPolynomial (Option (Fin d)) ℝ} (hu : CaloricDegreeRel a A k u q)
    (hv : CaloricDegreeRel a A k v q')
    (huv : u =ᵐ[volume.restrict (infiniteParabolicCylinder d)] v) : q = q' := by
  obtain ⟨hu, P, hP, rfl, hPt⟩ := hu
  obtain ⟨hv, P', hP', rfl, hP't⟩ := hv
  rw [← sub_eq_zero, ← map_sub]
  refine parabolicPartₗ_eq_zero_of_tendsto hΛ' hA hb (sub_mem hP hP') ?_
  refine tendsto_zero_of_le_add_q12 hPt hP't (eventually_rms_nonneg_q12 _ _) ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (pow_pos hr _).le)
  have he : ∀ᵐ z ∂(volume.restrict (parabolicCylinder d r)), evalSpaceTime (P - P') z =
      (v z - evalSpaceTime P' z) - (u z - evalSpaceTime P z) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (parabolicCylinder_subset_infiniteParabolicCylinder r) huv] with z hz
    rw [hz, evalSpaceTime_sub]
    ring
  rw [scalarRms_congr_ae_spaceTime he, add_comm]
  exact scalarRms_sub_le_of_memLp (memLp_sub_evalSpaceTime_q12 hv P' hr)
    (memLp_sub_evalSpaceTime_q12 hu P hr)

theorem CaloricDegreeRel.add {a : CoefficientField d Λ} {A : Mat d} {k : ℕ}
    {u v : Vec d × ℝ → ℝ} {q q' : MvPolynomial (Option (Fin d)) ℝ}
    (hu : CaloricDegreeRel a A k u q) (hv : CaloricDegreeRel a A k v q') :
    CaloricDegreeRel a A k (u + v) (q + q') := by
  obtain ⟨hu, P, hP, rfl, hPt⟩ := hu
  obtain ⟨hv, P', hP', rfl, hP't⟩ := hv
  refine ⟨add_mem_caloricGrowthSpace hu hv, P + P', add_mem hP hP', map_add _ _ _, ?_⟩
  refine tendsto_zero_of_le_add_q12 hPt hP't (eventually_rms_nonneg_q12 _ _) ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (pow_pos hr _).le)
  have he : (fun z => (u + v) z - evalSpaceTime (P + P') z) =
      fun z => (u z - evalSpaceTime P z) + (v z - evalSpaceTime P' z) := by
    funext z
    simp only [Pi.add_apply, evalSpaceTime, map_add]
    ring
  rw [he]
  exact scalarRms_add_le_of_memLp (memLp_sub_evalSpaceTime_q12 hu P hr)
    (memLp_sub_evalSpaceTime_q12 hv P' hr)

theorem CaloricDegreeRel.smul {a : CoefficientField d Λ} {A : Mat d} {k : ℕ}
    {u : Vec d × ℝ → ℝ} {q : MvPolynomial (Option (Fin d)) ℝ}
    (hu : CaloricDegreeRel a A k u q) (c : ℝ) : CaloricDegreeRel a A k (c • u) (c • q) := by
  obtain ⟨hu, P, hP, rfl, hPt⟩ := hu
  refine ⟨smul_mem_caloricGrowthSpace c hu, c • P, Submodule.smul_mem _ c hP, map_smul _ _ _, ?_⟩
  have h := hPt.const_mul |c|
  rw [mul_zero] at h
  refine h.congr fun r => ?_
  have he : (fun z => (c • u) z - evalSpaceTime (c • P) z) =
      fun z => c * (u z - evalSpaceTime P z) := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, evalSpaceTime, MvPolynomial.smul_eval]
    ring
  rw [he, scalarRms_const_mul_gen]
  ring

theorem CaloricDegreeRel.zero_of_mem {a : CoefficientField d Λ} {A : Mat d} {k : ℕ}
    {u : Vec d × ℝ → ℝ} (hk : u ∈ caloricGrowthSpace a k) : CaloricDegreeRel a A (k + 1) u 0 :=
  ⟨caloricGrowthSpace_mono (Nat.le_succ k) hk, 0, Submodule.zero_mem _, map_zero _,
    by simpa [evalSpaceTime] using hk.2⟩

/-- **The kernel of `u ↦ p_{k+1}` is `A_k(Q_∞)`.** -/
theorem caloricDegreeRel_zero_iff {Λ' : ℝ} (hΛ' : 1 ≤ Λ') {a : CoefficientField d Λ} {A : Mat d}
    (hA : A.transpose = A) (hb : HomogenizedMatrixBounds A Λ') {k : ℕ} {u : Vec d × ℝ → ℝ}
    {q : MvPolynomial (Option (Fin d)) ℝ} (hu : CaloricDegreeRel a A (k + 1) u q) :
    q = 0 ↔ u ∈ caloricGrowthSpace a k := by
  constructor
  · rintro rfl
    obtain ⟨hu, P, hP, hPk, hPt⟩ := hu
    have hPd : parabolicDegree P ≤ k :=
      parabolicDegree_le_of_parabolicPartPoly_eq_zero (mem_caloricSubmodule.1 hP).1 hPk
    refine ⟨hu.1, ?_⟩
    set M := ∑ m ∈ Finset.range (k + 1),
      scalarRms volume (parabolicCylinder d 1) (parabolicPart P m)
    have hP0 : Tendsto (fun r : ℝ => (r ^ (k + 1))⁻¹ * scalarRms volume (parabolicCylinder d r)
        (evalSpaceTime P)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ => M * r⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.const_mul M
      refine tendsto_zero_of_le_add_q12 h1 tendsto_const_nhds
        (eventually_rms_nonneg_q12 _ _) ?_
      filter_upwards [eventually_ge_atTop 1] with r hr
      have h := scalarRms_le_pow_mul_sum_parabolicParts hPd hr
      have hr0 : 0 < r := one_pos.trans_le hr
      have hrk : r ^ k ≠ 0 := (pow_pos hr0 k).ne'
      rw [add_zero]
      calc (r ^ (k + 1))⁻¹ * scalarRms volume (parabolicCylinder d r) (evalSpaceTime P)
          ≤ (r ^ (k + 1))⁻¹ * (r ^ k * M) :=
            mul_le_mul_of_nonneg_left h (inv_nonneg.2 (pow_pos hr0 _).le)
        _ = ((r ^ k)⁻¹ * r ^ k) * (M * r⁻¹) := by rw [pow_succ, mul_inv]; ring
        _ = M * r⁻¹ := by rw [inv_mul_cancel₀ hrk, one_mul]
    refine tendsto_zero_of_le_add_q12 hPt hP0 (eventually_rms_nonneg_q12 _ _) ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (pow_pos hr _).le)
    have he : u = fun z => (u z - evalSpaceTime P z) + evalSpaceTime P z := by
      funext z
      ring
    conv_lhs => rw [he]
    exact scalarRms_add_le_of_memLp (memLp_sub_evalSpaceTime_q12 hu P hr)
      (memLp_parabolicCylinder_evalSpaceTime P r)
  · intro hk
    exact hu.unique hΛ' hA hb (CaloricDegreeRel.zero_of_mem hk) Filter.EventuallyEq.rfl

/-! ## The isomorphism `A_{k+1}/A_k ≅ Ā_{k+1}/Ā_k` -/

/-- **`u ↦ p_k` is a linear map** on `A_k(Q_∞)` modulo almost-everywhere equality on `Q_∞`. -/
theorem exists_caloricDegreeMap {Λ' : ℝ} (hΛ' : 1 ≤ Λ') {a : CoefficientField d Λ} {A : Mat d}
    (hA : A.transpose = A) (hb : HomogenizedMatrixBounds A Λ') {k : ℕ}
    (hI : ∀ u ∈ caloricGrowthSpace a k, ∃ q, CaloricDegreeRel a A k u q) :
    ∃ T : classSpanQ (caloricGrowthSpace a k) →ₗ[ℝ] MvPolynomial (Option (Fin d)) ℝ,
      ∀ x : classSpanQ (caloricGrowthSpace a k), ∃ u,
        (aeNullSubmoduleQ d).mkQ u = (x : (Vec d × ℝ → ℝ) ⧸ aeNullSubmoduleQ d) ∧
          CaloricDegreeRel a A k u (T x) := by
  have hex : ∀ x : classSpanQ (caloricGrowthSpace a k), ∃ q, ∃ u,
      (aeNullSubmoduleQ d).mkQ u = (x : (Vec d × ℝ → ℝ) ⧸ aeNullSubmoduleQ d) ∧
        CaloricDegreeRel a A k u q := by
    intro x
    obtain ⟨u, hu, hux⟩ := mem_classSpanQ_caloricGrowthSpace.mp x.2
    obtain ⟨q, hq⟩ := hI u hu
    exact ⟨q, u, hux, hq⟩
  choose T hT using hex
  refine ⟨{ toFun := T, map_add' := fun x y => ?_, map_smul' := fun c x => ?_ }, hT⟩
  · obtain ⟨u, hu, hux⟩ := hT x
    obtain ⟨v, hv, hvy⟩ := hT y
    obtain ⟨w, hw, hwxy⟩ := hT (x + y)
    refine hwxy.unique hΛ' hA hb (hux.add hvy) (mkQ_eq_iffQ.mp ?_)
    rw [hw, map_add, hu, hv]
    rfl
  · obtain ⟨u, hu, hux⟩ := hT x
    obtain ⟨w, hw, hwx⟩ := hT (c • x)
    refine hwx.unique hΛ' hA hb (hux.smul c) (mkQ_eq_iffQ.mp ?_)
    rw [hw, map_smul, hu]
    rfl

/-- **(i)_{k+1} and (ii)_{k+1} give `dim A_{k+1} = dim A_k + dim (Ā_{k+1}/Ā_k)`**, the last space
realized as the parts of weight `k + 1` of `Ā_{k+1}`. -/
theorem finrank_classSpanQ_caloricGrowthSpace_succ {Λ' : ℝ} (hΛ' : 1 ≤ Λ')
    {a : CoefficientField d Λ} {A : Mat d} (hA : A.transpose = A)
    (hb : HomogenizedMatrixBounds A Λ') {k : ℕ}
    (hI : ∀ u ∈ caloricGrowthSpace a (k + 1), ∃ q, CaloricDegreeRel a A (k + 1) u q)
    (hII : ∀ P ∈ caloricSubmodule A (k + 1), ∃ u,
      CaloricDegreeRel a A (k + 1) u (parabolicPartₗ (k + 1) P))
    [FiniteDimensional ℝ (classSpanQ (caloricGrowthSpace a k))] :
    FiniteDimensional ℝ (classSpanQ (caloricGrowthSpace a (k + 1))) ∧
      finrank ℝ (classSpanQ (caloricGrowthSpace a (k + 1))) =
        finrank ℝ (classSpanQ (caloricGrowthSpace a k)) +
          finrank ℝ ((caloricSubmodule A (k + 1)).map (parabolicPartₗ (k + 1))) := by
  set V := classSpanQ (caloricGrowthSpace a (k + 1))
  set V' := classSpanQ (caloricGrowthSpace a k)
  set H := (caloricSubmodule A (k + 1)).map (parabolicPartₗ (d := d) (k + 1))
  obtain ⟨T, hT⟩ := exists_caloricDegreeMap hΛ' hA hb hI
  have hle : V' ≤ V :=
    classSpanQ_mono fun u hu => caloricGrowthSpace_mono (Nat.le_succ k) hu
  have hker : LinearMap.ker T = V'.comap V.subtype := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply]
    obtain ⟨u, hu, hux⟩ := hT x
    constructor
    · intro h0
      rw [← hu]
      exact mem_classSpanQ_caloricGrowthSpace.mpr
        ⟨u, (caloricDegreeRel_zero_iff hΛ' hA hb hux).mp h0, rfl⟩
    · intro h
      obtain ⟨v, hv, hvx⟩ := mem_classSpanQ_caloricGrowthSpace.mp h
      exact hux.unique hΛ' hA hb (CaloricDegreeRel.zero_of_mem hv)
        (mkQ_eq_iffQ.mp (hu.trans hvx.symm))
  have hrange : LinearMap.range T = H := by
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨u, -, -, P, hP, hPq, -⟩ := hT x
      exact ⟨P, hP, hPq⟩
    · rintro ⟨P, hP, rfl⟩
      obtain ⟨u, hu⟩ := hII P hP
      obtain ⟨w, hw, hwx⟩ := hT ⟨_, mem_classSpanQ_caloricGrowthSpace.mpr ⟨u, hu.1, rfl⟩⟩
      exact ⟨_, hwx.unique hΛ' hA hb hu (mkQ_eq_iffQ.mp hw)⟩
  have hkerV : LinearMap.ker T ≃ₗ[ℝ] V' :=
    (LinearEquiv.ofEq _ _ hker).trans (Submodule.comapSubtypeEquivOfLe hle)
  have := finiteDimensional_caloricSubmodule A (k + 1)
  have hH : FiniteDimensional ℝ (LinearMap.range T) := hrange ▸ inferInstance
  have hK : FiniteDimensional ℝ (LinearMap.ker T) := LinearEquiv.finiteDimensional hkerV.symm
  have hfin : FiniteDimensional ℝ V := by
    refine Module.rank_lt_aleph0_iff.mp ?_
    rw [← LinearMap.rank_range_add_rank_ker T]
    exact Cardinal.add_lt_aleph0 (Module.rank_lt_aleph0 ℝ _) (Module.rank_lt_aleph0 ℝ _)
  refine ⟨hfin, ?_⟩
  rw [← LinearMap.finrank_range_add_finrank_ker T, hkerV.finrank_eq,
    (LinearEquiv.ofEq _ _ hrange).finrank_eq, add_comm]

/-! ## The case `k = 0` and the induction -/

theorem mkQ_one_ne_zeroQ :
    (aeNullSubmoduleQ d).mkQ (fun _ : Vec d × ℝ => (1 : ℝ)) ≠ 0 := by
  intro h
  rw [← map_zero (aeNullSubmoduleQ d).mkQ, mkQ_eq_iffQ] at h
  have hpos := volume_real_parabolicCylinder_pos (d := d) one_pos
  have h1 : ∀ᵐ z ∂(volume.restrict (parabolicCylinder d 1)), False := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (parabolicCylinder_subset_infiniteParabolicCylinder 1) h] with z hz
    exact one_ne_zero hz
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at h1
  simp [measureReal_def, h1] at hpos

/-- **`A_0(Q_∞)` is the line of the constants** modulo almost-everywhere equality on `Q_∞`. -/
theorem finrank_classSpanQ_caloricGrowthSpace_zero {a : CoefficientField d Λ}
    (h0 : ∀ u ∈ caloricGrowthSpace a 0, ∃ c : ℝ,
      u =ᵐ[volume.restrict (infiniteParabolicCylinder d)] fun _ => c) :
    FiniteDimensional ℝ (classSpanQ (caloricGrowthSpace a 0)) ∧
      finrank ℝ (classSpanQ (caloricGrowthSpace a 0)) = 1 := by
  set v := (aeNullSubmoduleQ d).mkQ (fun _ : Vec d × ℝ => (1 : ℝ))
  have he : classSpanQ (caloricGrowthSpace a 0) = Submodule.span ℝ {v} := by
    refine le_antisymm (fun x hx => ?_) ?_
    · obtain ⟨u, hu, rfl⟩ := mem_classSpanQ_caloricGrowthSpace.mp hx
      obtain ⟨c, hc⟩ := h0 u hu
      have : (aeNullSubmoduleQ d).mkQ u = c • v := by
        rw [mkQ_eq_iffQ.mpr hc, ← map_smul]
        congr 1
        funext z
        simp
      rw [this]
      exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact mem_classSpanQ_caloricGrowthSpace.mpr ⟨_, const_mem_caloricGrowthSpace a 1, rfl⟩
  rw [he]
  exact ⟨inferInstance, finrank_span_singleton mkQ_one_ne_zeroQ⟩

/-- **(8.39) for one coefficient field**, by induction on `k`, from `A_0 = Ā_0` and `(i)_k`,
`(ii)_k` for every `k ≥ 1`. -/
theorem finrank_classSpanQ_caloricGrowthSpace {Λ' : ℝ} (hΛ' : 1 ≤ Λ')
    {a : CoefficientField d Λ} {A : Mat d} (hA : A.transpose = A)
    (hb : HomogenizedMatrixBounds A Λ')
    (h0 : ∀ u ∈ caloricGrowthSpace a 0, ∃ c : ℝ,
      u =ᵐ[volume.restrict (infiniteParabolicCylinder d)] fun _ => c)
    (hI : ∀ k, ∀ u ∈ caloricGrowthSpace a (k + 1), ∃ q, CaloricDegreeRel a A (k + 1) u q)
    (hII : ∀ k, ∀ P ∈ caloricSubmodule A (k + 1), ∃ u,
      CaloricDegreeRel a A (k + 1) u (parabolicPartₗ (k + 1) P)) (k : ℕ) :
    FiniteDimensional ℝ (classSpanQ (caloricGrowthSpace a k)) ∧
      finrank ℝ (classSpanQ (caloricGrowthSpace a k)) = (d + k).choose d := by
  induction k with
  | zero =>
    obtain ⟨hfin, hr⟩ := finrank_classSpanQ_caloricGrowthSpace_zero h0
    exact ⟨hfin, by rw [hr, add_zero, Nat.choose_self]⟩
  | succ k ih =>
    obtain ⟨hfin, hrank⟩ := ih
    obtain ⟨hfin', hrank'⟩ := finrank_classSpanQ_caloricGrowthSpace_succ hΛ' hA hb (hI k) (hII k)
    refine ⟨hfin', ?_⟩
    rw [hrank', hrank, ← finrank_caloricSubmodule A k, ← finrank_caloricSubmodule A (k + 1),
      finrank_caloricSubmodule_succ]

/-! ## Almost surely, for every `k` -/

private theorem tendsto_of_rpow_bound_q12 {k : ℕ} {P : MvPolynomial (Option (Fin d)) ℝ}
    (hP : parabolicDegree P ≤ k) {f : ℝ → ℝ} {X C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hf : ∀ R, X ≤ R → f R ≤ C * R ^ (-δ) * scalarRms volume (parabolicCylinder d R)
      (evalSpaceTime P)) (hf0 : ∀ R, 0 ≤ f R) :
    Tendsto (fun R : ℝ => (R ^ k)⁻¹ * f R) atTop (𝓝 0) := by
  set S := ∑ m ∈ Finset.range (k + 1),
    scalarRms volume (parabolicCylinder d 1) (parabolicPart P m)
  have hlim : Tendsto (fun R : ℝ => C * S * R ^ (-δ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hδ).const_mul (C * S)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with R hR
    exact mul_nonneg (inv_nonneg.2 (pow_pos hR k).le) (hf0 R)
  · filter_upwards [eventually_ge_atTop (max X 1)] with R hR
    have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
    have hR0 : 0 < R := one_pos.trans_le hR1
    have hrk : R ^ k ≠ 0 := (pow_pos hR0 k).ne'
    have hgr := scalarRms_le_pow_mul_sum_parabolicParts hP hR1
    have hCR : 0 ≤ C * R ^ (-δ) := mul_nonneg hC (Real.rpow_nonneg hR0.le _)
    calc (R ^ k)⁻¹ * f R ≤ (R ^ k)⁻¹ * (C * R ^ (-δ) * (R ^ k * S)) :=
          mul_le_mul_of_nonneg_left ((hf R ((le_max_left _ _).trans hR)).trans
            (mul_le_mul_of_nonneg_left hgr hCR)) (inv_nonneg.2 (pow_pos hR0 k).le)
      _ = ((R ^ k)⁻¹ * R ^ k) * (C * S * R ^ (-δ)) := by ring
      _ = C * S * R ^ (-δ) := by rw [inv_mul_cancel₀ hrk, one_mul]

theorem exists_caloricSubmodule_of_mem_caloricPolys {A : Mat d} {k : ℕ}
    {p : Vec d × ℝ → ℝ} (hp : p ∈ caloricPolys A k) :
    ∃ P ∈ caloricSubmodule A k, p = evalSpaceTime P := by
  rw [caloricPolys_eq_map] at hp
  obtain ⟨P, hP, hPp⟩ := (Submodule.mem_map).1 hp
  exact ⟨P, hP, hPp.symm⟩

/-- `(i)_k` gives the relation `u ↦ p_k` on `A_k(Q_∞)`, almost surely. -/
theorem ae_exists_caloricDegreeRel {s : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ) (hs : 0 < s) (hsd : s < d)
    {k : ℕ} (hIk : parabolicStatementI d Λ s k) (P : Measure (CoefficientField d Λ))
    (hP : LawHypotheses P) :
    ∀ᵐ a ∂P, ∀ u ∈ caloricGrowthSpace a k, ∃ q, CaloricDegreeRel a (homogenizedMatrix P) k u q := by
  obtain ⟨δ, hδ, -, C, CX, hC, -, hI⟩ := hIk hd hΛ hs hsd
  obtain ⟨X, -, -, hX⟩ := hI P hP
  filter_upwards [hX] with a ha u hu
  obtain ⟨p, hp, hb⟩ := ha u hu
  obtain ⟨Q, hQ, rfl⟩ := exists_caloricSubmodule_of_mem_caloricPolys hp
  exact ⟨_, hu, Q, hQ, rfl, tendsto_of_rpow_bound_q12 (mem_caloricSubmodule.1 hQ).1 hC hδ
    (fun R hR => hb R hR) fun R => Real.sqrt_nonneg _⟩

/-- `(ii)_k` reaches every part of weight `k`, almost surely. -/
theorem ae_caloricDegreeRel_surjective {s : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ) (hs : 0 < s)
    (hsd : s < d) {k : ℕ} (hIIk : parabolicStatementII d Λ s k)
    (P : Measure (CoefficientField d Λ)) (hP : LawHypotheses P) :
    ∀ᵐ a ∂P, ∀ Q ∈ caloricSubmodule (homogenizedMatrix P) k, ∃ u,
      CaloricDegreeRel a (homogenizedMatrix P) k u (parabolicPartₗ k Q) := by
  obtain ⟨δ, hδ, -, C, CX, hC, -, hII⟩ := hIIk hd hΛ hs hsd
  obtain ⟨X, -, -, hX⟩ := hII P hP
  filter_upwards [hX] with a ha Q hQ
  obtain ⟨u, hu, hb⟩ := ha _ (evalSpaceTime_mem_caloricPolys hQ)
  exact ⟨u, hu, Q, hQ, rfl, tendsto_of_rpow_bound_q12 (mem_caloricSubmodule.1 hQ).1 hC hδ
    (fun R hR => hb R hR) fun R => Real.sqrt_nonneg _⟩

/-- `A_0(Q_∞)` is the constants, almost surely, from Theorem 8.7 (`caloric_base_zero`). -/
theorem ae_caloricGrowthSpace_zero_const (h87 : theorem_8_7_statement) {s : ℝ} (hd : 2 ≤ d)
    (hΛ : 1 < Λ) (hs : 0 < s) (hsd : s < d) (P : Measure (CoefficientField d Λ))
    (hP : LawHypotheses P) :
    ∀ᵐ a ∂P, ∀ u ∈ caloricGrowthSpace a 0, ∃ c : ℝ,
      u =ᵐ[volume.restrict (infiniteParabolicCylinder d)] fun _ => c := by
  obtain ⟨C, hC, hX⟩ := h87 d Λ hd hΛ s hs hsd
  obtain ⟨X, -, hX1, hae⟩ := hX P hP
  filter_upwards [hae] with a ha u hu
  obtain ⟨p, hp, hup⟩ :=
    (caloric_base_zero (lt_of_lt_of_le one_pos (hX1 a)) hC.le ha (homogenizedMatrix P)).1 u hu
  obtain ⟨c, rfl⟩ := eq_const_of_mem_caloricPolys_zero hp
  exact ⟨c, hup⟩

/-- **(8.39), the random half, as dimensions**: almost surely, for every `k`, `A_k(Q_∞)` is
finite-dimensional modulo almost-everywhere equality on `Q_∞`, of dimension `(d + k choose d)`, from
Theorem 8.7 and `(i)_k`, `(ii)_k` for every `k`. -/
theorem ae_finrank_classSpanQ_caloricGrowthSpace (h87 : theorem_8_7_statement) {s : ℝ}
    (hd : 2 ≤ d) (hΛ : 1 < Λ) (hs : 0 < s) (hsd : s < d)
    (hI : ∀ k, parabolicStatementI d Λ s k) (hII : ∀ k, parabolicStatementII d Λ s k)
    (P : Measure (CoefficientField d Λ)) (hP : LawHypotheses P) :
    ∀ᵐ a ∂P, ∀ k : ℕ, FiniteDimensional ℝ (classSpanQ (caloricGrowthSpace a k)) ∧
      finrank ℝ (classSpanQ (caloricGrowthSpace a k)) = (d + k).choose d := by
  obtain ⟨hAs, hbA⟩ := homogenizedMatrix_symm_bounds hΛ hP
  filter_upwards [ae_caloricGrowthSpace_zero_const h87 hd hΛ hs hsd P hP,
    ae_all_iff.2 fun k => ae_exists_caloricDegreeRel hd hΛ hs hsd (hI (k + 1)) P hP,
    ae_all_iff.2 fun k => ae_caloricDegreeRel_surjective hd hΛ hs hsd (hII (k + 1)) P hP]
    with a h0 hIa hIIa k
  exact finrank_classSpanQ_caloricGrowthSpace hΛ.le hAs hbA h0 hIa hIIa k

/-! ## Bases of `A_k(Q_∞)` -/

/-- A basis of `classSpanQ (caloricGrowthSpace a k)` with representatives `b i ∈ A_k(Q_∞)` spans
`A_k(Q_∞)` modulo almost-everywhere equality on `Q_∞`. -/
theorem exists_ae_eq_sum_of_basis {a : CoefficientField d Λ} {k : ℕ} {ι : Type*} [Fintype ι]
    (e : Basis ι ℝ (classSpanQ (caloricGrowthSpace a k))) (b : ι → Vec d × ℝ → ℝ)
    (hbe : ∀ i, (aeNullSubmoduleQ d).mkQ (b i) = (e i : (Vec d × ℝ → ℝ) ⧸ aeNullSubmoduleQ d))
    {u : Vec d × ℝ → ℝ} (hu : u ∈ caloricGrowthSpace a k) :
    ∃ c : ι → ℝ, ∀ᵐ z ∂(volume.restrict (infiniteParabolicCylinder d)),
      u z = ∑ i, c i * b i z := by
  set x : classSpanQ (caloricGrowthSpace a k) :=
    ⟨_, mem_classSpanQ_caloricGrowthSpace.mpr ⟨u, hu, rfl⟩⟩
  refine ⟨e.repr x, ?_⟩
  have hsum := congrArg (fun y : classSpanQ (caloricGrowthSpace a k) =>
    (y : (Vec d × ℝ → ℝ) ⧸ aeNullSubmoduleQ d)) (e.sum_repr x)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at hsum
  have hfun : (fun z => ∑ i, e.repr x i * b i z) = ∑ i, e.repr x i • b i := by
    funext z
    simp [Finset.sum_apply]
  have h : (aeNullSubmoduleQ d).mkQ u =
      (aeNullSubmoduleQ d).mkQ (fun z => ∑ i, e.repr x i * b i z) := by
    rw [hfun, map_sum]
    simp only [map_smul, hbe]
    exact hsum.symm
  exact mkQ_eq_iffQ.mp h

/-- Representatives of a family of `classSpanQ`: independent modulo almost-everywhere equality on
`Q_∞` when the family is linearly independent. -/
theorem eq_zero_of_ae_sum_of_linearIndependent {a : CoefficientField d Λ} {k : ℕ} {ι : Type*}
    [Fintype ι] {v : ι → classSpanQ (caloricGrowthSpace a k)} (hv : LinearIndependent ℝ v)
    (b : ι → Vec d × ℝ → ℝ)
    (hbe : ∀ i, (aeNullSubmoduleQ d).mkQ (b i) = (v i : (Vec d × ℝ → ℝ) ⧸ aeNullSubmoduleQ d))
    (c : ι → ℝ) (hc : ∀ᵐ z ∂(volume.restrict (infiniteParabolicCylinder d)),
      ∑ i, c i * b i z = 0) : c = 0 := by
  have h0 : (aeNullSubmoduleQ d).mkQ (fun z => ∑ i, c i * b i z) = 0 := by
    rw [← map_zero (aeNullSubmoduleQ d).mkQ, mkQ_eq_iffQ]
    exact hc
  have hfun : (fun z => ∑ i, c i * b i z) = ∑ i, c i • b i := by
    funext z
    simp [Finset.sum_apply]
  rw [hfun, map_sum] at h0
  simp only [map_smul, hbe] at h0
  have h1 : ∑ i, c i • v i = 0 := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero]
    exact h0
  funext i
  exact Fintype.linearIndependent_iff.mp hv c h1 i

/-- **The form of (8.39)**: a finite-dimensional `classSpanQ A_k` of dimension `(d + k choose d)`
has `(d + k choose d)` elements of `A_k(Q_∞)`, independent modulo almost-everywhere equality on
`Q_∞`, through which every element of `A_k(Q_∞)` factors almost everywhere on `Q_∞`. -/
theorem caloricGrowthSpace_basis_of_finrank {a : CoefficientField d Λ} {k : ℕ}
    [FiniteDimensional ℝ (classSpanQ (caloricGrowthSpace a k))]
    (hr : finrank ℝ (classSpanQ (caloricGrowthSpace a k)) = (d + k).choose d) :
    ∃ b : Fin ((d + k).choose d) → Vec d × ℝ → ℝ, (∀ i, b i ∈ caloricGrowthSpace a k) ∧
      (∀ c : Fin ((d + k).choose d) → ℝ,
        (∀ᵐ z ∂(volume.restrict (infiniteParabolicCylinder d)), ∑ i, c i * b i z = 0) →
          c = 0) ∧
      ∀ u ∈ caloricGrowthSpace a k, ∃ c : Fin ((d + k).choose d) → ℝ,
        ∀ᵐ z ∂(volume.restrict (infiniteParabolicCylinder d)), u z = ∑ i, c i * b i z := by
  set e := Module.finBasisOfFinrankEq ℝ (classSpanQ (caloricGrowthSpace a k)) hr
  have hex : ∀ i, ∃ u ∈ caloricGrowthSpace a k,
      (aeNullSubmoduleQ d).mkQ u = (e i : (Vec d × ℝ → ℝ) ⧸ aeNullSubmoduleQ d) :=
    fun i => mem_classSpanQ_caloricGrowthSpace.mp (e i).2
  choose b hb hbe using hex
  exact ⟨b, hb, eq_zero_of_ae_sum_of_linearIndependent e.linearIndependent b hbe,
    fun u hu => exists_ae_eq_sum_of_basis e b hbe hu⟩

/-- **Independent elements span**: in a `classSpanQ A_k` of dimension `(d + k choose d)`, any
`(d + k choose d)` elements of `A_k(Q_∞)` independent modulo almost-everywhere equality on `Q_∞`
span `A_k(Q_∞)` modulo almost-everywhere equality on `Q_∞`. -/
theorem caloricGrowthSpace_span_of_independent {a : CoefficientField d Λ} {k : ℕ}
    [FiniteDimensional ℝ (classSpanQ (caloricGrowthSpace a k))]
    (hr : finrank ℝ (classSpanQ (caloricGrowthSpace a k)) = (d + k).choose d)
    {ι : Type*} [Fintype ι] (hι : Fintype.card ι = (d + k).choose d)
    (b : ι → Vec d × ℝ → ℝ) (hb : ∀ i, b i ∈ caloricGrowthSpace a k)
    (hind : ∀ c : ι → ℝ,
      (∀ᵐ z ∂(volume.restrict (infiniteParabolicCylinder d)), ∑ i, c i * b i z = 0) → c = 0)
    {u : Vec d × ℝ → ℝ} (hu : u ∈ caloricGrowthSpace a k) :
    ∃ c : ι → ℝ,
      ∀ᵐ z ∂(volume.restrict (infiniteParabolicCylinder d)), u z = ∑ i, c i * b i z := by
  set v : ι → classSpanQ (caloricGrowthSpace a k) := fun i =>
    ⟨_, mem_classSpanQ_caloricGrowthSpace.mpr ⟨b i, hb i, rfl⟩⟩
  have hv : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : (aeNullSubmoduleQ d).mkQ (fun z => ∑ i, c i * b i z) = 0 := by
      have hfun : (fun z => ∑ i, c i * b i z) = ∑ i, c i • b i := by
        funext z
        simp [Finset.sum_apply]
      rw [hfun, map_sum]
      simp only [map_smul]
      have := congrArg (fun y : classSpanQ (caloricGrowthSpace a k) =>
        (y : (Vec d × ℝ → ℝ) ⧸ aeNullSubmoduleQ d)) hc
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, v] using this
    have h := hind c (by
      rw [← map_zero (aeNullSubmoduleQ d).mkQ, mkQ_eq_iffQ] at hc'
      exact hc')
    intro i
    rw [h]
    rfl
  have : Nonempty ι :=
    Fintype.card_pos_iff.1 (by rw [hι]; exact Nat.choose_pos (Nat.le_add_right d k))
  set e := basisOfLinearIndependentOfCardEqFinrank hv (by rw [hι, hr])
  exact exists_ae_eq_sum_of_basis e b (fun i => by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]) hu

/-! ## (8.39) as printed, and `A_1(Q_∞)`, from Theorem 8.3 -/

/-- **(8.39), the random half** (`caloricGrowthSpace_dimension_statement`), from Theorem 8.7 and
`(i)_k`, `(ii)_k` for every `k` at one exponent `s ∈ (0, d)`. -/
theorem caloricGrowthSpace_dimension_of (h87 : theorem_8_7_statement)
    (hI : ∀ s : ℝ, 0 < s → s < d → ∀ k, parabolicStatementI d Λ s k)
    (hII : ∀ s : ℝ, 0 < s → s < d → ∀ k, parabolicStatementII d Λ s k) :
    caloricGrowthSpace_dimension_statement d Λ := by
  intro hd hΛ P hP
  have hs : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  filter_upwards [ae_finrank_classSpanQ_caloricGrowthSpace h87 hd hΛ one_pos hs
    (hI 1 one_pos hs) (hII 1 one_pos hs) P hP] with a ha k
  have := (ha k).1
  exact caloricGrowthSpace_basis_of_finrank (ha k).2

/-- **(8.39), the random half, from Theorem 8.3 (random form)**: Theorem 8.7
(`theorem_8_7_of_theorem_8_3_only`) and `(i)_k`, `(ii)_k` (`theorem_8_12_per_k_of_8_3`). -/
theorem caloricGrowthSpace_dimension_of_8_3 (h83 : theorem_8_3_random_statement) (d : ℕ)
    (Λ : ℝ) : caloricGrowthSpace_dimension_statement d Λ :=
  caloricGrowthSpace_dimension_of (theorem_8_7_of_theorem_8_3_only h83)
    (fun _ _ _ k => (theorem_8_12_per_k_of_8_3 h83 k).1)
    (fun _ _ _ k => (theorem_8_12_per_k_of_8_3 h83 k).2.1)

/-- **Independent elements span `A_k(Q_∞)`, almost surely**, from Theorem 8.3 (random form):
almost surely, for every `k`, any `(d + k choose d)` elements of `A_k(Q_∞)` independent modulo
almost-everywhere equality on `Q_∞` span `A_k(Q_∞)` modulo almost-everywhere equality on `Q_∞`. -/
theorem ae_caloricGrowthSpace_span_of_independent_of_8_3 (h83 : theorem_8_3_random_statement)
    (hd : 2 ≤ d) (hΛ : 1 < Λ) (P : Measure (CoefficientField d Λ)) (hP : LawHypotheses P) :
    ∀ᵐ a ∂P, ∀ (k : ℕ) (ι : Type) [Fintype ι], Fintype.card ι = (d + k).choose d →
      ∀ b : ι → Vec d × ℝ → ℝ, (∀ i, b i ∈ caloricGrowthSpace a k) →
      (∀ c : ι → ℝ,
        (∀ᵐ z ∂(volume.restrict (infiniteParabolicCylinder d)), ∑ i, c i * b i z = 0) →
          c = 0) →
      ∀ u ∈ caloricGrowthSpace a k, ∃ c : ι → ℝ,
        ∀ᵐ z ∂(volume.restrict (infiniteParabolicCylinder d)), u z = ∑ i, c i * b i z := by
  have hs : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  filter_upwards [ae_finrank_classSpanQ_caloricGrowthSpace (theorem_8_7_of_theorem_8_3_only h83)
    hd hΛ one_pos hs (fun k => (theorem_8_12_per_k_of_8_3 (Λ := Λ) (s := 1) h83 k).1)
    (fun k => (theorem_8_12_per_k_of_8_3 (Λ := Λ) (s := 1) h83 k).2.1) P hP]
    with a ha k ι _ hι b hb hind u hu
  have := (ha k).1
  exact caloricGrowthSpace_span_of_independent (ha k).2 hι b hb hind hu

/-! ## `c + ℓ_ξ + φ_ξ` belongs to `A_1(Q_∞)`

A time-independent function whose slice solves the elliptic equation solves the parabolic
equation: the time term vanishes by the fundamental theorem of calculus on each line `{x} × I`
(the test vanishes at both ends of `I`), the space term vanishes on each slice `U × {t}`, the slice
of the test being `C¹` with compact support in `U`, hence in `H¹₀(U)` (`H01_of_contDiff_one`).
The growth `o(r²)` of `c + ℓ_ξ + φ_ξ` is the growth of the element of `A_1` of Section 3.3
(`ae_exists_harmonicA1_correctedAffine`). -/

/-- **A time-independent solution of `∇·F = 0` solves `∂ₜu = ∇·F`**: if `u(x, t) = f(x)` on
`U × (t₁, t₂]` with `f, F ∈ L²(U)` and `∇·F = 0` weakly in `U`, then `∂ₜu = ∇·F` weakly. -/
theorem isParabolicFluxSolution_of_time_independent {U : Set (Vec d)} (hU : IsOpen U)
    (hUf : volume U ≠ ⊤) {t₁ t₂ : ℝ} (u : PDE.ParH1Function U (Ioc t₁ t₂)) {f : Vec d → ℝ}
    {F : Vec d → Vec d} (hu : ∀ z, u.toFun z = f z.1) (hf : MemLp f 2 (volume.restrict U))
    (hF : MemLp F 2 (volume.restrict U)) (hdiv : HasWeakDivergence U F (fun _ => 0)) :
    IsParabolicFluxSolution U (Ioc t₁ t₂) u (fun z => F z.1) := by
  intro φ
  have hφ : ContDiff ℝ 1 φ.toFun := φ.contDiff
  have hφc : HasCompactSupport φ.toFun := φ.hasCompactSupport
  have hsupp : tsupport φ.toFun ⊆ U ×ˢ Ioo t₁ t₂ := by
    simpa only [interior_Ioc] using φ.tsupport_subset
  have hm : MeasurableSet (U ×ˢ Ioc t₁ t₂) := hU.measurableSet.prod measurableSet_Ioc
  have hIf : volume (Ioc t₁ t₂) ≠ ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hprod : (volume : Measure (Vec d × ℝ)).restrict (U ×ˢ Ioc t₁ t₂) =
      (volume.restrict U).prod (volume.restrict (Ioc t₁ t₂)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hUf
  have : IsFiniteMeasure (volume.restrict (Ioc t₁ t₂)) := isFiniteMeasure_restrict.2 hIf
  have : IsFiniteMeasure ((volume : Measure (Vec d × ℝ)).restrict (U ×ˢ Ioc t₁ t₂)) := by
    rw [hprod]
    infer_instance
  have hv : IntegrableOn (fun z : Vec d × ℝ => f z.1) (U ×ˢ Ioc t₁ t₂) :=
    (memLp_comp_fst_pdz hIf hf).integrable one_le_two
  have hG : ∀ i, IntegrableOn (fun z : Vec d × ℝ => F z.1 i) (U ×ˢ Ioc t₁ t₂) := fun i =>
    (memLp_comp_fst_pdz hIf (hF.eval i)).integrable one_le_two
  have hT := integrableOn_parWeakIntegrand_of_hasCompactSupport hv
    (G := fun _ => (0 : Vec d)) (fun _ => integrableOn_zero) hφ hφc
  have hD := integrableOn_parWeakIntegrand_of_hasCompactSupport
    (v := fun _ => (0 : ℝ)) integrableOn_zero (G := fun z => F z.1) hG hφ hφc
  have hT' : IntegrableOn (fun z => f z.1 * PDE.parTimeDeriv φ.toFun z) (U ×ˢ Ioc t₁ t₂) := by
    refine IntegrableOn.congr_fun (Integrable.neg hT) (fun z _ => ?_) hm
    simp [dot]
  have hD' : IntegrableOn (fun z => dot (F z.1) (PDE.parSpaceGrad φ.toFun z))
      (U ×ˢ Ioc t₁ t₂) := by
    refine IntegrableOn.congr_fun hD (fun z _ => ?_) hm
    simp
  -- the time term, line by line
  have hline : ∀ x, ∫ t in Ioc t₁ t₂, PDE.parTimeDeriv φ.toFun (x, t) = 0 := by
    intro x
    have hgd : ContDiff ℝ 1 (fun t : ℝ => φ.toFun (x, t)) :=
      hφ.comp (contDiff_const.prodMk contDiff_id)
    have he : ∀ t, PDE.parTimeDeriv φ.toFun (x, t) = deriv (fun r : ℝ => φ.toFun (x, r)) t :=
      fun t => CaloricTaylor.parTimeDeriv_eq_deriv_slice hφ (x, t)
    have hzero : ∀ t, t ∉ Ioo t₁ t₂ → φ.toFun (x, t) = 0 := fun t ht =>
      image_eq_zero_of_notMem_tsupport fun h => ht (hsupp h).2
    simp_rw [he]
    rcases le_or_gt t₁ t₂ with h12 | h12
    · rw [← intervalIntegral.integral_of_le h12, intervalIntegral.integral_deriv_eq_sub
        (fun t _ => hgd.differentiable (by norm_num) t)
        ((hgd.continuous_deriv (by norm_num)).intervalIntegrable _ _),
        hzero t₂ (fun h => lt_irrefl _ h.2), hzero t₁ (fun h => lt_irrefl _ h.1), sub_zero]
    · rw [Measure.restrict_eq_zero.2 (by rw [Ioc_eq_empty (not_lt.2 h12.le), measure_empty]),
        integral_zero_measure]
  have htime : ∫ z in U ×ˢ Ioc t₁ t₂, f z.1 * PDE.parTimeDeriv φ.toFun z = 0 := by
    have hi : Integrable (fun z : Vec d × ℝ => f z.1 * PDE.parTimeDeriv φ.toFun z)
        ((volume.restrict U).prod (volume.restrict (Ioc t₁ t₂))) := by
      rw [← hprod]
      exact hT'
    rw [hprod, integral_prod _ hi]
    simp [integral_const_mul, hline]
  -- the space term, slice by slice
  have hslice : ∀ t, ∫ x in U, dot (F x) (PDE.parSpaceGrad φ.toFun (x, t)) = 0 := by
    intro t
    have hχd : ContDiff ℝ 1 (fun y : Vec d => φ.toFun (y, t)) :=
      hφ.comp (contDiff_id.prodMk contDiff_const)
    have hsub : Function.support (fun y : Vec d => φ.toFun (y, t)) ⊆
        (fun y : Vec d => (y, t)) ⁻¹' tsupport φ.toFun :=
      fun y hy => subset_tsupport _ hy
    have hcl : IsClosed ((fun y : Vec d => (y, t)) ⁻¹' tsupport φ.toFun) :=
      (isClosed_tsupport _).preimage (continuous_id.prodMk continuous_const)
    have hχU : tsupport (fun y : Vec d => φ.toFun (y, t)) ⊆ U := fun y hy =>
      (hsupp (closure_minimal hsub hcl hy)).1
    have hχc : HasCompactSupport (fun y : Vec d => φ.toFun (y, t)) :=
      HasCompactSupport.intro (hφc.isCompact.image continuous_fst) fun y hy =>
        image_eq_zero_of_notMem_tsupport fun h => hy ⟨(y, t), h, rfl⟩
    have hH := CauchyDirichlet.H01_of_contDiff_one hU hUf hχd hχc hχU
    have h0 := HasWeakDivergence.setIntegral_dot_eq_zero_of_H01 hF hdiv hH
    have hg : ∀ x, gradient (fun y : Vec d => φ.toFun (y, t)) x =
        PDE.parSpaceGrad φ.toFun (x, t) := fun x => CauchyDirichlet.gradient_slice hφ t x
    simpa only [hg] using h0
  have hspace : ∫ z in U ×ˢ Ioc t₁ t₂, dot (F z.1) (PDE.parSpaceGrad φ.toFun z) = 0 := by
    have hi : Integrable (fun z : Vec d × ℝ => dot (F z.1) (PDE.parSpaceGrad φ.toFun z))
        ((volume.restrict U).prod (volume.restrict (Ioc t₁ t₂))) := by
      rw [← hprod]
      exact hD'
    rw [hprod, integral_prod_symm _ hi]
    simp [hslice]
  have hTn : IntegrableOn (fun z => -(f z.1 * PDE.parTimeDeriv φ.toFun z)) (U ×ˢ Ioc t₁ t₂) :=
    Integrable.neg hT'
  simp only [hu]
  refine ⟨hTn.add hD', ?_⟩
  rw [integral_add hTn hD', integral_neg, htime, hspace, neg_zero, add_zero]

/-- The root mean square on `U × J` of a time-independent function is its root mean square on
`U` (`0 < |J| < ∞`). -/
theorem scalarRms_prod_comp_fst {U : Set (Vec d)} {J : Set ℝ} (hJ0 : volume J ≠ 0)
    (hJ : volume J ≠ ⊤) (g : Vec d → ℝ) :
    scalarRms volume (U ×ˢ J) (fun z => g z.1) = scalarRms volume U g := by
  unfold scalarRms
  congr 1
  rw [setAverage_eq, setAverage_eq]
  have hprod : (volume : Measure (Vec d × ℝ)).restrict (U ×ˢ J) =
      (volume.restrict U).prod (volume.restrict J) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hint : ∫ z in U ×ˢ J, g z.1 ^ 2 = volume.real J * ∫ x in U, g x ^ 2 := by
    have h := integral_fun_fst (μ := volume.restrict U) (ν := volume.restrict J)
      (fun x => g x ^ 2)
    rw [hprod, h, smul_eq_mul]
    simp [Measure.real]
  have hvol : volume.real (U ×ˢ J) = volume.real U * volume.real J := by
    simp only [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul]
  have hJr : volume.real J ≠ 0 := by
    simp [Measure.real, ENNReal.toReal_eq_zero_iff, hJ0, hJ]
  rw [hint, hvol, smul_eq_mul, smul_eq_mul, mul_inv, mul_assoc,
    ← mul_assoc (volume.real J)⁻¹, inv_mul_cancel₀ hJr, one_mul]

variable {Pr : Measure (CoefficientField d Λ)}

/-- **`c + ℓ_ξ + φ_ξ` as an element of `H¹_par(Q_R)`**, time independent, with the gradient
`ξ + ∇φ_ξ` (the fields of `correctedAffineParH1`, on `B_R × (-R², 0]`). -/
def correctedAffineCylinderParH1 (S : HomogenizationData Pr) (a : CoefficientField d Λ)
    (hloc : ∀ k : Fin d, ∀ R : ℝ, 0 < R →
      MemLp ((S.corrector (unitVector k)).potential a) 2 (volume.restrict (ball 0 R)) ∧
      MemLp ((S.corrector (unitVector k)).grad a) 2 (volume.restrict (ball 0 R)))
    (hφg : ∀ k : Fin d, HasWeakGradient univ ((S.corrector (unitVector k)).potential a)
      ((S.corrector (unitVector k)).grad a))
    (ξ : Vec d) (c R : ℝ) :
    PDE.ParH1Function (ball (0 : Vec d) R) (Ioc (-R ^ 2) 0) where
  toFun z := c + correctedAffine S a ξ z.1
  grad z := correctedAffineGrad S a ξ z.1
  memL2 := memLp_comp_fst_pdz (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    (memLp_correctedAffine_ball S a hloc ξ c 0 R).1
  gradMemL2 i := memLp_comp_fst_pdz (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    ((memLp_correctedAffine_ball S a hloc ξ c 0 R).2 i)
  sliceWeakGradient := ae_of_all _ fun _ =>
    pde_hasWeakGradientOn_of_hasWeakGradient
      (hasWeakGradient_const_add_correctedAffine S a hφg ξ c).mono_univ
  sliceL2loc _ _ _ _ hKU := (memLp_correctedAffine_ball S a hloc ξ c 0 R).1.mono_measure
    (Measure.restrict_mono hKU le_rfl)
  weakCont ψ _ := (continuousOn_const (c := ∫ y in ball (0 : Vec d) R,
    (c + correctedAffine S a ξ y) * ψ y)).congr fun _ _ => rfl

/-- **`c + ℓ_ξ + φ_ξ` solves the parabolic equation in `Q_R`**, from the elliptic equation
`∇·a(ξ + ∇φ_ξ) = 0` (`isParabolicFluxSolution_of_time_independent`). -/
theorem isParabolicSolution_correctedAffineCylinderParH1 (S : HomogenizationData Pr)
    (a : CoefficientField d Λ)
    (hloc : ∀ k : Fin d, ∀ R : ℝ, 0 < R →
      MemLp ((S.corrector (unitVector k)).potential a) 2 (volume.restrict (ball 0 R)) ∧
      MemLp ((S.corrector (unitVector k)).grad a) 2 (volume.restrict (ball 0 R)))
    (hφg : ∀ k : Fin d, HasWeakGradient univ ((S.corrector (unitVector k)).potential a)
      ((S.corrector (unitVector k)).grad a))
    (ξ : Vec d) (c R : ℝ)
    (hdiv : HasWeakDivergence univ (fun x => (a x).mulVec (correctedAffineGrad S a ξ x))
      (fun _ => 0)) :
    IsParabolicSolution a (ball 0 R) (Ioc (-R ^ 2) 0)
      (correctedAffineCylinderParH1 S a hloc hφg ξ c R) (fun _ => 0) := by
  have hg := memLp_correctedAffine_ball S a hloc ξ c 0 R
  have hG : MemLp (fun x => (a x).mulVec (correctedAffineGrad S a ξ x)) 2
      (volume.restrict (ball (0 : Vec d) R)) :=
    memLp_pi_iff.mpr fun i => memLp_coefficient_mulVec_apply a (memLp_pi_iff.mpr hg.2) i
  have h := isParabolicFluxSolution_of_time_independent (isOpen_ball 0 R)
    (volume_ball_ne_top' 0 R)
    (correctedAffineCylinderParH1 S a hloc hφg ξ c R) (fun _ => rfl) hg.1 hG hdiv.mono_univ
  have e : (correctedAffineCylinderParH1 S a hloc hφg ξ c R).grad =
      fun z => correctedAffineGrad S a ξ z.1 := rfl
  simpa only [IsParabolicSolution, add_zero, e] using h

/-- **`c + ℓ_ξ + φ_ξ ∈ A_1(Q_∞)`**: it solves the equation in every `Q_R`
(`isParabolicSolution_correctedAffineCylinderParH1`), and `r⁻² ‖c + ℓ_ξ + φ_ξ‖_{L̲²(Q_r)}`, the
same quantity on `B_r` (`scalarRms_prod_comp_fst`), tends to `0` by the growth of the element `w`
of `A_1` of Section 3.3 with potential `ℓ_ξ + φ_ξ`. -/
theorem correctedAffine_mem_caloricGrowthSpace (S : HomogenizationData Pr)
    (a : CoefficientField d Λ)
    (hloc : ∀ k : Fin d, ∀ R : ℝ, 0 < R →
      MemLp ((S.corrector (unitVector k)).potential a) 2 (volume.restrict (ball 0 R)) ∧
      MemLp ((S.corrector (unitVector k)).grad a) 2 (volume.restrict (ball 0 R)))
    (hφg : ∀ k : Fin d, HasWeakGradient univ ((S.corrector (unitVector k)).potential a)
      ((S.corrector (unitVector k)).grad a))
    (ξ : Vec d) (c : ℝ) (w : HarmonicA1 a) (hwp : w.potential = correctedAffine S a ξ)
    (hwg : w.grad = correctedAffineGrad S a ξ) :
    (fun z : Vec d × ℝ => c + correctedAffine S a ξ z.1) ∈ caloricGrowthSpace a 1 := by
  refine ⟨fun R _ => ⟨correctedAffineCylinderParH1 S a hloc hφg ξ c R, ?_,
    ae_of_all _ fun _ => rfl⟩, ?_⟩
  · refine isParabolicSolution_correctedAffineCylinderParH1 S a hloc hφg ξ c R ?_
    rw [← hwg]
    exact w.harmonic
  have hup : Tendsto (fun r : ℝ => (r ^ 2)⁻¹ * |c| +
      r ^ (-2 : ℤ) * Real.sqrt (⨍ x in ball 0 r, |w.potential x| ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => (r ^ 2)⁻¹ * |c|) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)).mul_const |c|
    simpa using h1.add w.growth
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hJ0 : volume (Ioc (-r ^ 2) (0 : ℝ)) ≠ 0 := by
    rw [Real.volume_Ioc, Ne, ENNReal.ofReal_eq_zero, not_le]
    simp only [zero_sub, neg_neg]
    positivity
  have e := scalarRms_prod_comp_fst (U := ball (0 : Vec d) r) hJ0
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (fun x => c + correctedAffine S a ξ x)
  have hmem : MemLp (correctedAffine S a ξ) 2 (volume.restrict (ball (0 : Vec d) r)) := by
    rw [← hwp]
    exact (w.local_energy r hr).1
  have hadd := scalarRms_add_le (f := fun _ => c) (g := correctedAffine S a ξ) (memLp_const c) hmem
  have hc : scalarRms volume (ball (0 : Vec d) r) (fun _ => c) = |c| := by
    unfold scalarRms
    rw [setAverage_const (volume_ball_ne_zero' 0 hr) (volume_ball_ne_top' 0 r),
      Real.sqrt_sq_eq_abs]
  have hf : scalarRms volume (ball (0 : Vec d) r) (correctedAffine S a ξ) =
      Real.sqrt (⨍ x in ball 0 r, |w.potential x| ^ 2) := by
    unfold scalarRms
    simp_rw [hwp, sq_abs]
  rw [hc, hf] at hadd
  have hz : r ^ (-2 : ℤ) = (r ^ 2)⁻¹ := by rw [zpow_neg, zpow_two, pow_two]
  show (r ^ (1 + 1))⁻¹ * scalarRms volume (ball 0 r ×ˢ Ioc (-r ^ 2) 0)
    (fun z => c + correctedAffine S a ξ z.1) ≤ _
  rw [e, hz]
  calc (r ^ (1 + 1))⁻¹ * scalarRms volume (ball 0 r) (fun x => c + correctedAffine S a ξ x)
      ≤ (r ^ (1 + 1))⁻¹ * (|c| + Real.sqrt (⨍ x in ball 0 r, |w.potential x| ^ 2)) :=
        mul_le_mul_of_nonneg_left hadd (by positivity)
    _ = _ := by ring

/-! ## The classification of `A_1(Q_∞)` -/

/-- `ℓ_ξ + φ_ξ` is linear in `ξ`. -/
theorem correctedAffine_eq_sum (S : HomogenizationData Pr) (a : CoefficientField d Λ)
    (ξ x : Vec d) :
    correctedAffine S a ξ x = ∑ k, ξ k * correctedAffine S a (unitVector k) x := by
  simp [correctedAffine, dot, unitVector, Pi.single_apply, mul_add, Finset.sum_add_distrib]

theorem correctedAffine_zero (S : HomogenizationData Pr) (a : CoefficientField d Λ)
    (x : Vec d) : correctedAffine S a 0 x = 0 := by
  simp [correctedAffine, dot]

/-- **`CaloricA1Classification` from Theorem 8.3 (random form)** (AKM 19806-19813, the proof of
(8.39) "as in the proof of (3.42)", and 21294-21300): almost surely, the `d + 1` elements
`1, ℓ_{e_k} + φ_{e_k}` of `A_1(Q_∞)` (`correctedAffine_mem_caloricGrowthSpace`) are independent
modulo almost-everywhere equality on `Q_∞` (a vanishing combination `c + ℓ_ξ + φ_ξ` has vanishing
gradient `ξ + ∇φ_ξ`, so `ξ = 0`, `ae_eq_zero_of_correctedAffineGrad_ae_eq_zero`, and then
`c = 0`), so they span `A_1(Q_∞)`, of dimension `d + 1` by (8.39)
(`ae_caloricGrowthSpace_span_of_independent_of_8_3`). -/
theorem caloricA1Classification_of_8_3 (h83 : theorem_8_3_random_statement) :
    CaloricA1Classification := by
  intro d Λ hd hΛ Pr hP S
  have hw := ae_all_iff.2 fun k : Fin d => (S.corrector (unitVector k)).weak_gradient
  have hl := ae_all_iff.2 fun k : Fin d => (S.corrector (unitVector k)).locally_square_integrable
  filter_upwards [hw, hl, ae_exists_harmonicA1_correctedAffine S,
    ae_eq_zero_of_correctedAffineGrad_ae_eq_zero S,
    ae_caloricGrowthSpace_span_of_independent_of_8_3 h83 hd hΛ Pr hP]
    with a hwa hla hH hind hspan u hu
  have hmem : ∀ (ξ : Vec d) (c : ℝ),
      (fun z : Vec d × ℝ => c + correctedAffine S a ξ z.1) ∈ caloricGrowthSpace a 1 := by
    intro ξ c
    obtain ⟨w, hwp, hwg⟩ := hH ξ
    exact correctedAffine_mem_caloricGrowthSpace S a hla hwa ξ c w hwp hwg
  let b : Option (Fin d) → Vec d × ℝ → ℝ := fun i => Option.elim i
    (fun z => 1 + correctedAffine S a 0 z.1) (fun k z => 0 + correctedAffine S a (unitVector k) z.1)
  have hbmem : ∀ i, b i ∈ caloricGrowthSpace a 1 := by
    intro i
    cases i with
    | none => exact hmem 0 1
    | some k => exact hmem (unitVector k) 0
  have hsum : ∀ (c : Option (Fin d) → ℝ) (z : Vec d × ℝ),
      ∑ i, c i * b i z = c none + correctedAffine S a (fun k => c (some k)) z.1 := by
    intro c z
    rw [Fintype.sum_option, correctedAffine_eq_sum S a (fun k => c (some k)) z.1]
    simp [b, correctedAffine_zero]
  have hindep : ∀ c : Option (Fin d) → ℝ,
      (∀ᵐ z ∂(volume.restrict (infiniteParabolicCylinder d)), ∑ i, c i * b i z = 0) → c = 0 := by
    intro c hc
    have hc' : ∀ᵐ z ∂(volume.restrict (infiniteParabolicCylinder d)),
        c none + correctedAffine S a (fun k => c (some k)) z.1 = 0 :=
      hc.mono fun z hz => by rw [← hsum]; exact hz
    have e : (volume : Measure (Vec d × ℝ)).restrict (infiniteParabolicCylinder d) =
        (volume : Measure (Vec d)).prod (volume.restrict (Iic (0 : ℝ))) := by
      unfold infiniteParabolicCylinder
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [e] at hc'
    have : (ae (volume.restrict (Iic (0 : ℝ)))).NeBot := ae_neBot.2 (by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Iic]
      exact ENNReal.top_ne_zero)
    have hx : ∀ᵐ x ∂(volume : Measure (Vec d)),
        c none + correctedAffine S a (fun k => c (some k)) x = 0 := by
      filter_upwards [Measure.ae_ae_of_ae_prod hc'] with x hx
      obtain ⟨t, ht⟩ := hx.exists
      exact ht
    have hg := hasWeakGradient_const_add_correctedAffine S a hwa (fun k => c (some k)) (c none)
    have h0 := HasWeakGradient.ae_eq_zero_of_ae_eq_zero isOpen_univ hg
      (by rw [Measure.restrict_univ]; exact hx)
    have hξ : (fun k => c (some k)) = 0 := hind _ (h0.mono fun x hx => hx (mem_univ x))
    have hcn : ∀ᵐ x ∂(volume : Measure (Vec d)), c none = 0 :=
      hx.mono fun x hx => by rwa [hξ, correctedAffine_zero, add_zero] at hx
    obtain ⟨x, hx0⟩ := hcn.exists
    funext i
    cases i with
    | none => exact hx0
    | some k => exact congrFun hξ k
  obtain ⟨c, hc⟩ := hspan 1 (Option (Fin d)) (by simp [Nat.choose_succ_self_right]) b hbmem
    hindep u hu
  refine ⟨fun k => c (some k), c none, ?_⟩
  filter_upwards [hc] with z hz
  rw [hz, hsum]

/-- **Theorem 8.20 from `Theorem820ScaleInputs` and Theorem 8.3 (random form)**:
`theorem_8_20_of_scaleInputs_8_3` with `CaloricA1Classification` proved
(`caloricA1Classification_of_8_3`). -/
theorem theorem_8_20_of_scaleInputs_8_3_only (hS : Theorem820ScaleInputs)
    (h83 : theorem_8_3_random_statement) : theorem_8_20_statement :=
  theorem_8_20_of_scaleInputs_8_3 hS h83 (caloricA1Classification_of_8_3 h83)

end QSH

#print axioms QSH.aeNullSubmoduleQ
#print axioms QSH.classSpanQ
#print axioms QSH.mkQ_eq_iffQ
#print axioms QSH.smul_mem_caloricGrowthSpace
#print axioms QSH.caloricGrowthSubmodule
#print axioms QSH.mem_classSpanQ_caloricGrowthSpace
#print axioms QSH.classSpanQ_mono
#print axioms QSH.coeff_parabolicPartPoly
#print axioms QSH.parabolicPartₗ
#print axioms QSH.parabolicPartₗ_apply
#print axioms QSH.parabolicDegree_le_of_weight_le
#print axioms QSH.parabolicDegree_le_of_parabolicPartPoly_eq_zero
#print axioms QSH.parabolicPartPoly_eq_zero_of_le
#print axioms QSH.finiteDimensional_caloricSubmodule
#print axioms QSH.caloricSubmodule_mono
#print axioms QSH.finrank_caloricSubmodule_succ
#print axioms QSH.evalSpaceTime_mem_caloricPolys
#print axioms QSH.parabolicPartₗ_eq_zero_of_tendsto
#print axioms QSH.CaloricDegreeRel
#print axioms QSH.evalSpaceTime_sub
#print axioms QSH.CaloricDegreeRel.unique
#print axioms QSH.CaloricDegreeRel.add
#print axioms QSH.CaloricDegreeRel.smul
#print axioms QSH.CaloricDegreeRel.zero_of_mem
#print axioms QSH.caloricDegreeRel_zero_iff
#print axioms QSH.exists_caloricDegreeMap
#print axioms QSH.finrank_classSpanQ_caloricGrowthSpace_succ
#print axioms QSH.mkQ_one_ne_zeroQ
#print axioms QSH.finrank_classSpanQ_caloricGrowthSpace_zero
#print axioms QSH.finrank_classSpanQ_caloricGrowthSpace
#print axioms QSH.exists_caloricSubmodule_of_mem_caloricPolys
#print axioms QSH.ae_exists_caloricDegreeRel
#print axioms QSH.ae_caloricDegreeRel_surjective
#print axioms QSH.ae_caloricGrowthSpace_zero_const
#print axioms QSH.ae_finrank_classSpanQ_caloricGrowthSpace
#print axioms QSH.exists_ae_eq_sum_of_basis
#print axioms QSH.eq_zero_of_ae_sum_of_linearIndependent
#print axioms QSH.caloricGrowthSpace_basis_of_finrank
#print axioms QSH.caloricGrowthSpace_span_of_independent
#print axioms QSH.caloricGrowthSpace_dimension_of
#print axioms QSH.caloricGrowthSpace_dimension_of_8_3
#print axioms QSH.ae_caloricGrowthSpace_span_of_independent_of_8_3
#print axioms QSH.isParabolicFluxSolution_of_time_independent
#print axioms QSH.scalarRms_prod_comp_fst
#print axioms QSH.correctedAffineCylinderParH1
#print axioms QSH.isParabolicSolution_correctedAffineCylinderParH1
#print axioms QSH.correctedAffine_mem_caloricGrowthSpace
#print axioms QSH.correctedAffine_eq_sum
#print axioms QSH.correctedAffine_zero
#print axioms QSH.caloricA1Classification_of_8_3
#print axioms QSH.theorem_8_20_of_scaleInputs_8_3_only
