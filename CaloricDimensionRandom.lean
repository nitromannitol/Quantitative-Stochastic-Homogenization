import QuantitativeStochasticHomogenization.Ch08.Sec04.Dimension
import QuantitativeStochasticHomogenization.Ch08.Sec04.Theorem812Assembly
import QuantitativeStochasticHomogenization.Ch08.Sec04.Implication349
import QuantitativeStochasticHomogenization.Ch08.Sec04.CaloricPartsBound
import QuantitativeStochasticHomogenization.Ch08.Sec04.Base
import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820C11
import QuantitativeStochasticHomogenization.Ch08.Sec04.CauchyDirichletFieldSource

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

end QSH
