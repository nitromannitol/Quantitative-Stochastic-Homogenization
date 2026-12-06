import QuantitativeStochasticHomogenization.Ch10.Sec03.Setting
import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma105
import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma107
import QuantitativeStochasticHomogenization.Ch10.Sec03.RandomSettingAPI
import QuantitativeStochasticHomogenization.Ch01.Sec03.LocalMeasurability

/-!
# Section 10.3, task T2: measurability of `μ` and of the coarse quantities

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 10, Section 10.3: ingredients for the `F(U)`-measurability of the entries of `A(U)`,
`A*(U)⁻¹` and of `J(U, X, X*)`.

* `measurable_setIntegral_comp_generalLocalSigma`: for a jointly measurable `φ`, the map
  `a ↦ ∫_U φ(x, a(x))` is `F(U)`-measurable (local representative of the field of `Ω`).
* `measurable_linearRepresentative_comp`: the density `(10.7)` is a measurable function of the
  matrix and of the arguments.
* `exists_countable_sInf_eq_iInf`: an infimum over a subset of a separable metric space is a
  countable infimum, for a family of functionals which are equicontinuous from above.
* `measurable_doubleMu_generalLocalSigma`: `a ↦ μ(U, p, q)` is `F(U)`-measurable for an open set `U`
  of finite measure with nonempty complement (countable infimum of the energies of fixed trial
  pairs, `doubleTrialEnergy_le` and `doubleTrialEnergy_continuous_above`).
* `doubleMuStar_eq_doubleMu_swap`: `μ*(U, q*, p*) = μ(U, p*, q*)`.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## A jointly measurable local representative for the fields of `Ω` -/

namespace GeneralCoefficientField

theorem locallyIntegrable_apply (a : GeneralCoefficientField d Λ) (i j : Fin d) :
    LocallyIntegrable (fun x => a.field x i j) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hfin : volume K < ⊤ := hK.measure_lt_top
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hfin.ne
  refine Integrable.of_bound (C := Λ)
    (a.aestronglyMeasurable_apply Measure.restrict_le_self.absolutelyContinuous i j)
    (Filter.Eventually.of_forall fun x => ?_)
  simpa [Real.norm_eq_abs] using a.abs_apply_le x i j

theorem continuous_testIntegral_averagingTest (a : GeneralCoefficientField d Λ) (n : ℕ)
    (i j : Fin d) : Continuous fun x => a.testIntegral (averagingTest x n) i j := by
  have h := ((averagingBump d n).hasCompactSupport_normed (μ := volume)).continuous_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) ((averagingBump d n).continuous_normed (μ := volume))
    (a.locallyIntegrable_apply i j)
  convert h using 1
  funext x
  exact (convolution_lsmul_swap (μ := (volume : Measure (Vec d)))
    (f := (averagingBump d n).normed volume) (g := fun y => a.field y i j) (x := x)).symm

theorem ae_tendsto_testIntegral_averagingTest (a : GeneralCoefficientField d Λ) (i j : Fin d) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      Tendsto (fun n => a.testIntegral (averagingTest x n) i j) atTop (𝓝 (a.field x i j)) := by
  have hratio : ∀ᶠ n : ℕ in atTop,
      (averagingBump d n).rOut ≤ (2 : ℝ) * (averagingBump d n).rIn := by
    filter_upwards with n
    dsimp only [averagingBump]
    linarith
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := (volume : Measure (Vec d))) (φ := averagingBump d)
    tendsto_one_div_add_atTop_nhds_zero_nat hratio (a.locallyIntegrable_apply i j)
  simpa only [convolution_eq_swap, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
    testIntegral, averagingTest] using h

end GeneralCoefficientField

/-- The gated average of `a_{ij}` against the bump of radius `1/(n+1)` at `x`. -/
def generalOpenGatedObservation (U : Set (Vec d)) (i j : Fin d) (n : ℕ) (x : Vec d)
    (a : GeneralCoefficientField d Λ) : ℝ :=
  openGate U n x * a.testIntegral (averagingTest x n) i j

/-- The local representative of `a_{ij}` on the open set `U`. -/
def generalOpenRepresentative (U : Set (Vec d)) (i j : Fin d) (a : GeneralCoefficientField d Λ)
    (x : Vec d) : ℝ :=
  limsup (fun n => generalOpenGatedObservation U i j n x a) atTop

theorem measurable_generalOpenGatedObservation (U : Set (Vec d)) (i j : Fin d) (n : ℕ)
    (x : Vec d) :
    @Measurable (GeneralCoefficientField d Λ) ℝ (generalLocalSigma U) _
      (generalOpenGatedObservation U i j n x) := by
  by_cases hx : openGate U n x = 0
  · have : generalOpenGatedObservation (Λ := Λ) U i j n x = fun _ => 0 := by
      funext a; simp [generalOpenGatedObservation, hx]
    rw [this]
    exact @measurable_const _ _ _ (generalLocalSigma U) _
  · exact (measurable_testIntegral_generalLocalSigma (averagingTest x n)
      ((tsupport_averagingTest_subset x n).trans
        (closedBall_subset_of_openGate_ne_zero hx)) i j).const_mul _

theorem measurable_generalOpenRepresentative (U : Set (Vec d)) (i j : Fin d) :
    @Measurable (Vec d × GeneralCoefficientField d Λ) ℝ
      (@Prod.instMeasurableSpace _ _ _ (generalLocalSigma U)) _
      (fun p => generalOpenRepresentative U i j p.2 p.1) := by
  have h : ∀ n, @Measurable (Vec d × GeneralCoefficientField d Λ) ℝ
      (@Prod.instMeasurableSpace _ _ _ (generalLocalSigma U)) _
      (Function.uncurry (generalOpenGatedObservation U i j n)) := fun n =>
    measurable_uncurry_of_continuous_of_measurable (m := generalLocalSigma U)
      (fun a => (continuous_openGate U n).mul
        (GeneralCoefficientField.continuous_testIntegral_averagingTest a n i j))
      (fun x => measurable_generalOpenGatedObservation U i j n x)
  exact Measurable.limsup (mδ := @Prod.instMeasurableSpace _ _ _ (generalLocalSigma U)) h

theorem generalOpenRepresentative_ae_eq {U : Set (Vec d)} (hU : IsOpen U) (hUc : Uᶜ.Nonempty)
    (i j : Fin d) (a : GeneralCoefficientField d Λ) :
    ∀ᵐ x ∂(volume.restrict U), generalOpenRepresentative U i j a x = a.field x i j := by
  rw [ae_restrict_iff' hU.measurableSet]
  filter_upwards [a.ae_tendsto_testIntegral_averagingTest i j] with x hx hxU
  unfold generalOpenRepresentative
  rw [limsup_congr (f := atTop) (v := fun n => a.testIntegral (averagingTest x n) i j)]
  · exact hx.limsup_eq
  · filter_upwards [openGate_eventually_eq_one hU hUc hxU] with n hn
    simp [generalOpenGatedObservation, hn]

/-- **Local integrals of a function of the field are `F(U)`-measurable**: for an open set `U`
with nonempty complement and a jointly measurable `φ`, the map `a ↦ ∫_U φ(x, a(x)) dx` is
`F(U)`-measurable. -/
theorem measurable_setIntegral_comp_generalLocalSigma {U : Set (Vec d)} (hU : IsOpen U)
    (hUc : Uᶜ.Nonempty) {φ : Vec d → (Fin d → Fin d → ℝ) → ℝ}
    (hφ : Measurable fun p : Vec d × (Fin d → Fin d → ℝ) => φ p.1 p.2) :
    @Measurable (GeneralCoefficientField d Λ) ℝ (generalLocalSigma U) _
      fun a => ∫ x in U, φ x (a.field x) := by
  set rep : Vec d → GeneralCoefficientField d Λ → (Fin d → Fin d → ℝ) :=
    fun x a i j => generalOpenRepresentative U i j a x with hrep
  have heq : (fun a : GeneralCoefficientField d Λ => ∫ x in U, φ x (a.field x)) =
      fun a => ∫ x, φ x (rep x a) ∂(volume.restrict U) := by
    funext a
    refine integral_congr_ae ?_
    have hall : ∀ᵐ x ∂(volume.restrict U), ∀ i j,
        generalOpenRepresentative U i j a x = a.field x i j := by
      rw [ae_all_iff]
      intro i
      rw [ae_all_iff]
      intro j
      exact generalOpenRepresentative_ae_eq hU hUc i j a
    filter_upwards [hall] with x hx
    have : rep x a = a.field x := by
      funext i j
      exact hx i j
    simp only [this]
  rw [heq]
  let _ : MeasurableSpace (GeneralCoefficientField d Λ) := generalLocalSigma U
  have hm : Measurable (fun p : Vec d × GeneralCoefficientField d Λ => rep p.1 p.2) := by
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
    exact measurable_generalOpenRepresentative (Λ := Λ) U i j
  have hf : StronglyMeasurable
      (fun p : Vec d × GeneralCoefficientField d Λ => φ p.1 (rep p.1 p.2)) :=
    (hφ.comp (measurable_fst.prodMk hm)).stronglyMeasurable
  exact hf.integral_prod_left'.measurable

/-! ## Measurability of the density (10.7) -/

section Density

variable {α : Type*} [MeasurableSpace α]

/-- Measurability into `Mat d` for the product σ-algebra. -/
private abbrev MeasPi (N : α → Mat d) : Prop :=
  @Measurable α (Mat d) _ MeasurableSpace.pi N

private theorem measPi_of_entries {N : α → Mat d} (h : ∀ i j, Measurable fun x => N x i j) :
    MeasPi N :=
  measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => h i j

private theorem measurable_entry {N : α → Mat d} (hN : MeasPi N) (i j : Fin d) :
    Measurable fun x => N x i j :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hN)

private theorem measurable_mulVec {N : α → Mat d} {w : α → Vec d} (hN : MeasPi N)
    (hw : Measurable w) : Measurable fun x => (N x).mulVec (w x) := by
  refine measurable_pi_iff.2 fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ =>
    (measurable_entry hN i j).mul ((measurable_pi_apply j).comp hw)

private theorem measurable_dot {v w : α → Vec d} (hv : Measurable v) (hw : Measurable w) :
    Measurable fun x => dot (v x) (w x) := by
  simp only [dot]
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hv).mul ((measurable_pi_apply i).comp hw)

/-- **The density (10.7) is a measurable function of the matrix and of its arguments.** -/
theorem measurable_linearRepresentative_comp {M : α → Mat d} {p q : α → Vec d}
    (hM : @Measurable α (Mat d) _ MeasurableSpace.pi M) (hp : Measurable p)
    (hq : Measurable q) :
    Measurable fun x => linearRepresentative (M x) (p x) (q x) := by
  have hS : MeasPi fun x => symmetricPart (M x) := by
    refine measPi_of_entries fun i j => ?_
    simp only [symmetricPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      smul_eq_mul]
    exact measurable_const.mul ((measurable_entry hM i j).add (measurable_entry hM j i))
  have hm : MeasPi fun x => antisymmetricPart (M x) := by
    refine measPi_of_entries fun i j => ?_
    simp only [antisymmetricPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply,
      smul_eq_mul]
    exact measurable_const.mul ((measurable_entry hM i j).sub (measurable_entry hM j i))
  have hSi : MeasPi fun x => (symmetricPart (M x))⁻¹ := by
    refine measPi_of_entries fun i j => ?_
    exact _root_.Homogenization.measurable_matrix_inv_entry
      (A := fun x => (symmetricPart (M x) : Mat d)) hS i j
  have hmp : Measurable fun x => (antisymmetricPart (M x)).mulVec (p x) :=
    measurable_mulVec hm hp
  have hw : Measurable fun x => q x - (antisymmetricPart (M x)).mulVec (p x) := hq.sub hmp
  unfold linearRepresentative
  exact (measurable_const.mul (measurable_dot hp (measurable_mulVec hS hp))).add
    (measurable_const.mul (measurable_dot hw (measurable_mulVec hSi hw)))

/-- The same for a matrix given as a function of two indices. -/
theorem measurable_linearRepresentative_comp_pi {M : α → Fin d → Fin d → ℝ} {p q : α → Vec d}
    (hM : Measurable M) (hp : Measurable p) (hq : Measurable q) :
    Measurable fun x => linearRepresentative (M x : Mat d) (p x) (q x) :=
  measurable_linearRepresentative_comp (M := fun x => (M x : Mat d)) hM hp hq

end Density

/-! ## A countable infimum -/

/-- **An infimum over a subset of a separable metric space is a countable infimum**, for a family
of functionals which are continuous from above (the radius may depend on the functional). -/
theorem exists_countable_sInf_eq_iInf {E : Type*} [PseudoMetricSpace E] [SecondCountableTopology E]
    {ι : Type*} {S : Set E} (hS : S.Nonempty) (f : ι → E → ℝ)
    (hbdd : ∀ i, BddBelow (f i '' S))
    (hcont : ∀ i, ∀ x ∈ S, ∀ ε > 0, ∃ δ > 0, ∀ y ∈ S, dist y x < δ → f i y ≤ f i x + ε) :
    ∃ T : Set E, T.Countable ∧ T.Nonempty ∧ T ⊆ S ∧ ∀ i, sInf (f i '' S) = ⨅ t : T, f i t := by
  obtain ⟨T, hTc, hTS, hST⟩ := TopologicalSpace.exists_countable_dense_subset S
  have hTne : T.Nonempty := by
    by_contra hT
    rw [Set.not_nonempty_iff_eq_empty] at hT
    obtain ⟨x, hx⟩ := hS
    have := hST hx
    rw [hT, closure_empty] at this
    exact this
  have : Nonempty T := hTne.to_subtype
  refine ⟨T, hTc, hTne, hTS, fun i => ?_⟩
  have hbddT : BddBelow (Set.range fun t : T => f i t) := by
    obtain ⟨c, hc⟩ := hbdd i
    exact ⟨c, by rintro _ ⟨t, rfl⟩; exact hc ⟨t, hTS t.2, rfl⟩⟩
  refine le_antisymm (le_ciInf fun t => csInf_le (hbdd i) ⟨t, hTS t.2, rfl⟩) ?_
  refine le_csInf (hS.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := hcont i x hx ε hε
  obtain ⟨t, htT, hdist⟩ := Metric.mem_closure_iff.1 (hST hx) δ hδ
  have h1 : f i t ≤ f i x + ε := h t (hTS htT) (by rw [dist_comm]; exact hdist)
  exact (ciInf_le hbddT ⟨t, htT⟩).trans h1


/-! ## The trial energies of `μ` -/

section TrialEnergies

open scoped ENNReal

/-- The pairs of `L²(U)` fields. -/
abbrev DoubleL2 (U : Set (Vec d)) : Type _ :=
  Lp (Vec d) 2 (volume.restrict U) × Lp (Vec d) 2 (volume.restrict U)

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ)

/-- `X·A(x)X ≥ 0` for the density (10.7). -/
theorem linearRepresentative_nonneg (x : Vec d) (p q : Vec d) :
    0 ≤ linearRepresentative (a x) p q := by
  rw [linearRepresentative_eq_half_representativePairing]
  exact mul_nonneg (by norm_num) (a.representativePairing_self_nonneg x p q)

/-- `A(p, q) ≤ (2 + Λ²)(|p|² + |q|²)`. -/
theorem linearRepresentative_le (x : Vec d) (p q : Vec d) :
    linearRepresentative (a x) p q ≤ (2 + Λ ^ 2) * (euclideanSq p + euclideanSq q) := by
  rw [linearRepresentative_eq_half_representativePairing]
  have h := a.representativePairing_self_le x p q
  have hp := euclideanSq_nonneg p
  have hq := euclideanSq_nonneg q
  have hΛ : 0 ≤ Λ ^ 2 := sq_nonneg Λ
  nlinarith [mul_nonneg hΛ hp, mul_nonneg hΛ hq]

/-- The quadratic form `A(x)` along a sum: `A(X + W) ≤ (1 + t) A(X) + (1 + t⁻¹) A(W)`. -/
theorem linearRepresentative_add_le (x : Vec d) {t : ℝ} (ht : 0 < t) (p q p' q' : Vec d) :
    linearRepresentative (a x) (p + p') (q + q') ≤
      (1 + t) * linearRepresentative (a x) p q +
        (1 + t⁻¹) * linearRepresentative (a x) p' q' := by
  have h0 := a.representativePairing_self_nonneg x (p' + (-t) • p) (q' + (-t) • q)
  rw [representativePairing_add_smul] at h0
  have h1 := representativePairing_add_smul (a x) 1 p q p' q'
  simp only [one_smul] at h1
  have hc := representativePairing_comm (a x) p' q' p q
  rw [hc] at h0
  have key : t * (2 * representativePairing (a x) p q p' q') ≤
      t * (t * representativePairing (a x) p q p q +
        t⁻¹ * representativePairing (a x) p' q' p' q') := by
    rw [mul_add, ← mul_assoc t t⁻¹, mul_inv_cancel₀ ht.ne', one_mul]
    nlinarith
  have h2 := le_of_mul_le_mul_left key ht
  simp only [linearRepresentative_eq_half_representativePairing]
  nlinarith

/-- **The energy** `⨍_U A(X₁, X₂)` of a pair of `L²(U)` fields. -/
def doubleTrialEnergy (U : Set (Vec d)) (X : DoubleL2 U) : ℝ :=
  ⨍ x in U, linearRepresentative (a x) (X.1 x) (X.2 x)

theorem doubleTrialEnergy_nonneg (U : Set (Vec d)) (X : DoubleL2 U) :
    0 ≤ a.doubleTrialEnergy U X :=
  setAverage_nonneg_of_nonneg fun x => a.linearRepresentative_nonneg x _ _

theorem doubleTrialEnergy_toLp {U : Set (Vec d)} {V h : Vec d → Vec d}
    (hV : MemLp V 2 (volume.restrict U)) (hh : MemLp h 2 (volume.restrict U)) :
    a.doubleTrialEnergy U (hV.toLp V, hh.toLp h) =
      ⨍ x in U, linearRepresentative (a x) (V x) (h x) := by
  unfold doubleTrialEnergy
  refine average_congr ?_
  filter_upwards [hV.coeFn_toLp, hh.coeFn_toLp] with x h1 h2
  rw [h1, h2]

/-- **Comparison of energies**: for `t > 0`,
`E(X') ≤ (1 + t) E(X) + (1 + t⁻¹) (2 + Λ²) d |U|⁻¹ (‖X'₁ - X₁‖² + ‖X'₂ - X₂‖²)`. -/
theorem doubleTrialEnergy_le {U : Set (Vec d)} (hU : volume U ≠ ⊤) {t : ℝ} (ht : 0 < t)
    (X X' : DoubleL2 U) :
    a.doubleTrialEnergy U X' ≤ (1 + t) * a.doubleTrialEnergy U X +
      (1 + t⁻¹) * ((2 + Λ ^ 2) * d * (volume.real U)⁻¹ *
        (‖X'.1 - X.1‖ ^ 2 + ‖X'.2 - X.2‖ ^ 2)) := by
  have := isFiniteMeasure_restrict.mpr hU
  have hW1 : MemLp (fun x => X'.1 x - X.1 x) 2 (volume.restrict U) :=
    (Lp.memLp X'.1).sub (Lp.memLp X.1)
  have hW2 : MemLp (fun x => X'.2 x - X.2 x) 2 (volume.restrict U) :=
    (Lp.memLp X'.2).sub (Lp.memLp X.2)
  have i1 := a.integrable_linearRepresentative (Lp.memLp X.1) (Lp.memLp X.2)
  have i2 := a.integrable_linearRepresentative (Lp.memLp X'.1) (Lp.memLp X'.2)
  have i3 := a.integrable_linearRepresentative hW1 hW2
  have iS1 := integrable_euclideanSq_of_memLp hW1
  have iS2 := integrable_euclideanSq_of_memLp hW2
  have hpt : ∀ x, linearRepresentative (a x) (X'.1 x) (X'.2 x) ≤
      (1 + t) * linearRepresentative (a x) (X.1 x) (X.2 x) +
        (1 + t⁻¹) * linearRepresentative (a x) (X'.1 x - X.1 x) (X'.2 x - X.2 x) := by
    intro x
    have h := a.linearRepresentative_add_le x ht (X.1 x) (X.2 x) (X'.1 x - X.1 x)
      (X'.2 x - X.2 x)
    rwa [show X.1 x + (X'.1 x - X.1 x) = X'.1 x by abel,
      show X.2 x + (X'.2 x - X.2 x) = X'.2 x by abel] at h
  have hint : ∫ x in U, linearRepresentative (a x) (X'.1 x) (X'.2 x) ≤
      (1 + t) * (∫ x in U, linearRepresentative (a x) (X.1 x) (X.2 x)) +
        (1 + t⁻¹) * (∫ x in U, linearRepresentative (a x) (X'.1 x - X.1 x) (X'.2 x - X.2 x)) := by
    calc ∫ x in U, linearRepresentative (a x) (X'.1 x) (X'.2 x)
        ≤ ∫ x in U, ((1 + t) * linearRepresentative (a x) (X.1 x) (X.2 x) +
            (1 + t⁻¹) * linearRepresentative (a x) (X'.1 x - X.1 x) (X'.2 x - X.2 x)) :=
          integral_mono i2 ((i1.const_mul _).add (i3.const_mul _)) hpt
      _ = _ := by
          rw [integral_add (i1.const_mul _) (i3.const_mul _), integral_const_mul,
            integral_const_mul]
  have hq : ∫ x in U, linearRepresentative (a x) (X'.1 x - X.1 x) (X'.2 x - X.2 x) ≤
      (2 + Λ ^ 2) * ((∫ x in U, euclideanSq (X'.1 x - X.1 x)) +
        ∫ x in U, euclideanSq (X'.2 x - X.2 x)) := by
    rw [← integral_add iS1 iS2, ← integral_const_mul]
    exact integral_mono i3 ((iS1.add iS2).const_mul _) fun x =>
      a.linearRepresentative_le x _ _
  have hsq1 : ∫ x in U, euclideanSq (X'.1 x - X.1 x) ≤ d * ‖X'.1 - X.1‖ ^ 2 := by
    have h := integral_euclideanSq_le_card_mul_norm_sq (X'.1 - X.1)
    refine le_of_eq_of_le (integral_congr_ae ?_) h
    filter_upwards [Lp.coeFn_sub X'.1 X.1] with x hx
    rw [hx]
    rfl
  have hsq2 : ∫ x in U, euclideanSq (X'.2 x - X.2 x) ≤ d * ‖X'.2 - X.2‖ ^ 2 := by
    have h := integral_euclideanSq_le_card_mul_norm_sq (X'.2 - X.2)
    refine le_of_eq_of_le (integral_congr_ae ?_) h
    filter_upwards [Lp.coeFn_sub X'.2 X.2] with x hx
    rw [hx]
    rfl
  have hΛ : 0 ≤ 2 + Λ ^ 2 := by positivity
  have h1 : ∫ x in U, linearRepresentative (a x) (X'.1 x - X.1 x) (X'.2 x - X.2 x) ≤
      (2 + Λ ^ 2) * (d * ‖X'.1 - X.1‖ ^ 2 + d * ‖X'.2 - X.2‖ ^ 2) :=
    hq.trans (mul_le_mul_of_nonneg_left (add_le_add hsq1 hsq2) hΛ)
  have ht' : 0 ≤ 1 + t⁻¹ := by positivity
  have hmain : ∫ x in U, linearRepresentative (a x) (X'.1 x) (X'.2 x) ≤
      (1 + t) * (∫ x in U, linearRepresentative (a x) (X.1 x) (X.2 x)) +
        (1 + t⁻¹) * ((2 + Λ ^ 2) * (d * ‖X'.1 - X.1‖ ^ 2 + d * ‖X'.2 - X.2‖ ^ 2)) := by
    have := mul_le_mul_of_nonneg_left h1 ht'
    linarith [hint]
  have hV : 0 ≤ (volume.real U)⁻¹ := inv_nonneg.mpr measureReal_nonneg
  unfold doubleTrialEnergy
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  calc (volume.real U)⁻¹ * ∫ x in U, linearRepresentative (a x) (X'.1 x) (X'.2 x)
      ≤ (volume.real U)⁻¹ * ((1 + t) * (∫ x in U, linearRepresentative (a x) (X.1 x) (X.2 x)) +
          (1 + t⁻¹) * ((2 + Λ ^ 2) * (d * ‖X'.1 - X.1‖ ^ 2 + d * ‖X'.2 - X.2‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left hmain hV
    _ = _ := by ring

/-- **The energy is continuous from above**, with a radius depending on the field. -/
theorem doubleTrialEnergy_continuous_above {U : Set (Vec d)} (hU : volume U ≠ ⊤)
    (X : DoubleL2 U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ Y : DoubleL2 U, dist Y X < δ →
      a.doubleTrialEnergy U Y ≤ a.doubleTrialEnergy U X + ε := by
  have hE0n := a.doubleTrialEnergy_nonneg U X
  obtain ⟨E0, hE0⟩ : ∃ E0, E0 = a.doubleTrialEnergy U X := ⟨_, rfl⟩
  rw [← hE0] at hE0n
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = ε / (2 * (E0 + 1)) := ⟨_, rfl⟩
  have ht : 0 < t := by rw [htdef]; positivity
  have hVi : 0 ≤ (volume.real U)⁻¹ := inv_nonneg.mpr measureReal_nonneg
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ,
      K = (1 + t⁻¹) * ((2 + Λ ^ 2) * d * (volume.real U)⁻¹) := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hKdef]; positivity
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min 1 (ε / (4 * (K + 1))) := ⟨_, rfl⟩
  have hδ : 0 < δ := hδdef ▸ lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := hδdef ▸ min_le_left _ _
  have h2 : K * δ ≤ ε / 4 := by
    have hδ2 : δ ≤ ε / (4 * (K + 1)) := hδdef ▸ min_le_right _ _
    calc K * δ ≤ K * (ε / (4 * (K + 1))) := mul_le_mul_of_nonneg_left hδ2 hK
      _ ≤ (K + 1) * (ε / (4 * (K + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 4 := by field_simp
  have h3 : t * E0 ≤ ε / 2 := by
    rw [htdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine ⟨δ, hδ, fun Y hY => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hY
  have hn1 : ‖Y.1 - X.1‖ < δ := by rw [← dist_eq_norm]; exact hY.1
  have hn2 : ‖Y.2 - X.2‖ < δ := by rw [← dist_eq_norm]; exact hY.2
  have hs1 : ‖Y.1 - X.1‖ ^ 2 ≤ δ := by nlinarith [norm_nonneg (Y.1 - X.1)]
  have hs2 : ‖Y.2 - X.2‖ ^ 2 ≤ δ := by nlinarith [norm_nonneg (Y.2 - X.2)]
  have hle := a.doubleTrialEnergy_le hU ht X Y
  have hKS : (1 + t⁻¹) * ((2 + Λ ^ 2) * d * (volume.real U)⁻¹ *
      (‖Y.1 - X.1‖ ^ 2 + ‖Y.2 - X.2‖ ^ 2)) ≤ ε / 2 := by
    have e : (1 + t⁻¹) * ((2 + Λ ^ 2) * d * (volume.real U)⁻¹ *
        (‖Y.1 - X.1‖ ^ 2 + ‖Y.2 - X.2‖ ^ 2)) = K * (‖Y.1 - X.1‖ ^ 2 + ‖Y.2 - X.2‖ ^ 2) := by
      rw [hKdef]; ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) hK]
  rw [← hE0] at hle ⊢
  nlinarith

end GeneralCoefficientField

/-- **`IsL2Pot0On U 0`.** -/
theorem isL2Pot0On_zero (U : Set (Vec d)) : IsL2Pot0On U (fun _ => (0 : Vec d)) := by
  obtain ⟨u, hu⟩ := _root_.Homogenization.isPotentialZeroTraceOn_zero (U := U) (d := d)
  exact ⟨MemLp.zero', u, Filter.EventuallyEq.of_eq (by rw [hu]; rfl)⟩

/-- **`IsL2Sol0On U 0`.** -/
theorem isL2Sol0On_zero (U : Set (Vec d)) : IsL2Sol0On U (fun _ => (0 : Vec d)) :=
  ⟨MemLp.zero', fun φ => _root_.Homogenization.isSolenoidalZeroNormalTraceOn_zero φ⟩

/-- **The trial pairs of `μ(U, p, q)`**: `(∇v, h)` with `∇v - p ∈ L²_pot,0(U)` and
`h - q ∈ L²_sol,0(U)`, as elements of `L²(U) × L²(U)`. -/
def doubleMuTrialSet (U : Set (Vec d)) (p q : Vec d) : Set (DoubleL2 U) :=
  {X | ∃ (V h : Vec d → Vec d) (hV : MemLp V 2 (volume.restrict U))
      (hh : MemLp h 2 (volume.restrict U)),
    IsL2Pot0On U (fun x => V x - p) ∧ IsL2Sol0On U (fun x => h x - q) ∧
      X = (hV.toLp V, hh.toLp h)}

theorem doubleMuTrialSet_nonempty {U : Set (Vec d)} (hU : volume U ≠ ⊤) (p q : Vec d) :
    (doubleMuTrialSet U p q).Nonempty := by
  have := isFiniteMeasure_restrict.mpr hU
  refine ⟨_, fun _ => p, fun _ => q, memLp_const p, memLp_const q, ?_, ?_, rfl⟩
  · have e : (fun x : Vec d => (fun _ : Vec d => p) x - p) = fun _ => 0 := by
      funext x; simp
    rw [e]
    exact isL2Pot0On_zero U
  · have e : (fun x : Vec d => (fun _ : Vec d => q) x - q) = fun _ => 0 := by
      funext x; simp
    rw [e]
    exact isL2Sol0On_zero U

/-- **`μ(U, p, q)` is the infimum of the energies of the trial pairs.** -/
theorem GeneralCoefficientField.doubleMu_eq_sInf_doubleTrialEnergy
    (a : GeneralCoefficientField d Λ) {U : Set (Vec d)} (hU : volume U ≠ ⊤) (p q : Vec d) :
    a.doubleMu U p q = sInf (a.doubleTrialEnergy U '' doubleMuTrialSet U p q) := by
  have := isFiniteMeasure_restrict.mpr hU
  unfold GeneralCoefficientField.doubleMu
  congr 1
  ext E
  constructor
  · rintro ⟨V, h, hV, hh, rfl⟩
    have hV2 : MemLp V 2 (volume.restrict U) := by
      have h1 : MemLp (fun x => (V x - p) + p) 2 (volume.restrict U) :=
        hV.1.add (memLp_const p)
      simpa only [sub_add_cancel] using h1
    have hh2 : MemLp h 2 (volume.restrict U) := by
      have h1 : MemLp (fun x => (h x - q) + q) 2 (volume.restrict U) :=
        hh.1.add (memLp_const q)
      simpa only [sub_add_cancel] using h1
    exact ⟨_, ⟨V, h, hV2, hh2, hV, hh, rfl⟩, a.doubleTrialEnergy_toLp hV2 hh2⟩
  · rintro ⟨X, ⟨V, h, hV, hh, hpot, hsol, rfl⟩, rfl⟩
    exact ⟨V, h, hpot, hsol, a.doubleTrialEnergy_toLp hV hh⟩

/-- An element of `L²(U)`, composed with the first projection, is measurable. -/
theorem measurable_lpFun_comp_fst {U : Set (Vec d)} {β : Type*} [MeasurableSpace β]
    (F : Lp (Vec d) 2 (volume.restrict U)) :
    Measurable fun p : Vec d × β => (F : Vec d → Vec d) p.1 :=
  (Lp.stronglyMeasurable F).measurable.comp measurable_fst

/-- The density along a pair of fixed `L²(U)` fields is jointly measurable in `(x, M)`. -/
theorem measurable_linearRepresentative_lp {U : Set (Vec d)} (X : DoubleL2 U) :
    Measurable fun p : Vec d × (Fin d → Fin d → ℝ) =>
      linearRepresentative (p.2 : Mat d) (X.1 p.1) (X.2 p.1) := by
  have hM : Measurable fun p : Vec d × (Fin d → Fin d → ℝ) => p.2 := measurable_snd
  have hp : Measurable fun p : Vec d × (Fin d → Fin d → ℝ) => (X.1 : Vec d → Vec d) p.1 :=
    measurable_lpFun_comp_fst X.1
  have hq : Measurable fun p : Vec d × (Fin d → Fin d → ℝ) => (X.2 : Vec d → Vec d) p.1 :=
    measurable_lpFun_comp_fst X.2
  exact measurable_linearRepresentative_comp_pi (α := Vec d × (Fin d → Fin d → ℝ))
    (M := fun p => p.2) (p := fun p => (X.1 : Vec d → Vec d) p.1)
    (q := fun p => (X.2 : Vec d → Vec d) p.1) hM hp hq

/-- The integral of the density along a fixed pair of `L²(U)` fields is `F(U)`-measurable. -/
theorem measurable_setIntegral_linearRepresentative_generalLocalSigma {U : Set (Vec d)}
    (hU : IsOpen U) (hUc : Uᶜ.Nonempty) (X : DoubleL2 U) :
    @Measurable (GeneralCoefficientField d Λ) ℝ (generalLocalSigma U) _
      fun a => ∫ x in U, linearRepresentative (a x) (X.1 x) (X.2 x) :=
  measurable_setIntegral_comp_generalLocalSigma hU hUc
    (φ := fun x M => linearRepresentative (M : Mat d) (X.1 x) (X.2 x))
    (measurable_linearRepresentative_lp X)

/-- The energy of a fixed pair of `L²(U)` fields is `F(U)`-measurable. -/
theorem measurable_doubleTrialEnergy_generalLocalSigma {U : Set (Vec d)} (hU : IsOpen U)
    (hUc : Uᶜ.Nonempty) (X : DoubleL2 U) :
    @Measurable (GeneralCoefficientField d Λ) ℝ (generalLocalSigma U) _
      fun a => a.doubleTrialEnergy U X := by
  have hfun : (fun a : GeneralCoefficientField d Λ => a.doubleTrialEnergy U X) = fun a =>
      (volume.real U)⁻¹ * ∫ x in U, linearRepresentative (a x) (X.1 x) (X.2 x) := by
    funext a
    unfold GeneralCoefficientField.doubleTrialEnergy
    rw [setAverage_eq, smul_eq_mul]
  rw [hfun]
  exact (measurable_setIntegral_linearRepresentative_generalLocalSigma hU hUc X).const_mul _

/-- **`μ(U, p, q)` is `F(U)`-measurable** for an open set `U` of finite measure with nonempty
complement. -/
theorem measurable_doubleMu_generalLocalSigma {U : Set (Vec d)} (hU : IsOpen U)
    (hUc : Uᶜ.Nonempty) (hfin : volume U ≠ ⊤) (p q : Vec d) :
    @Measurable (GeneralCoefficientField d Λ) ℝ (generalLocalSigma U) _
      fun a => a.doubleMu U p q := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨T, hTc, hTne, -, key⟩ := exists_countable_sInf_eq_iInf
    (S := doubleMuTrialSet U p q) (doubleMuTrialSet_nonempty hfin p q)
    (fun a : GeneralCoefficientField d Λ => a.doubleTrialEnergy U)
    (fun a => ⟨0, by rintro _ ⟨X, -, rfl⟩; exact a.doubleTrialEnergy_nonneg U X⟩)
    (fun a X _ ε hε => by
      obtain ⟨δ, hδ, h⟩ := a.doubleTrialEnergy_continuous_above hfin X hε
      exact ⟨δ, hδ, fun y _ hy => h y hy⟩)
  have : Countable T := hTc.to_subtype
  have : Nonempty T := hTne.to_subtype
  have heq : (fun a : GeneralCoefficientField d Λ => a.doubleMu U p q) =
      fun a => ⨅ t : T, a.doubleTrialEnergy U t := by
    funext a
    rw [a.doubleMu_eq_sInf_doubleTrialEnergy hfin p q]
    exact key a
  rw [heq]
  exact Measurable.iInf fun t => measurable_doubleTrialEnergy_generalLocalSigma hU hUc t

end TrialEnergies

/-! ## The dual quantity from `μ` -/

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ) (D : _root_.Homogenization.Book.Ch02.Domain d)

/-- **`μ*(U, q*, p*) = μ(U, p*, q*)`**: the dual quantity is `μ` at the reflected vector. -/
theorem doubleMuStar_eq_doubleMu_swap (qs ps : Vec d) :
    a.doubleMuStar D qs ps = a.doubleMu D ps qs := by
  rw [a.doubleMuStar_eq_half_coarseStarInv D, a.doubleMu_eq_half_coarseMatrix D,
    a.coarseStarInv_eq_blockReflect D]
  simp only [_root_.Homogenization.blockVecDot_blockMatVecMul_blockReflect]

/-- **Polarization**: for a symmetric block matrix the entries are given by the quadratic form. -/
theorem blockMatEntry_eq_polarization {A : _root_.Homogenization.BlockMat d}
    (hA : _root_.Homogenization.IsSymmetricBlockMat A)
    (α β : _root_.Homogenization.BlockCoord d) :
    _root_.Homogenization.blockMatEntry A α β =
      (1 / 2 : ℝ) * _root_.Homogenization.blockVecDot
          (_root_.Homogenization.blockBasis α + _root_.Homogenization.blockBasis β)
          (_root_.Homogenization.blockMatVecMul A
            (_root_.Homogenization.blockBasis α + _root_.Homogenization.blockBasis β)) -
        (1 / 2 : ℝ) * _root_.Homogenization.blockVecDot (_root_.Homogenization.blockBasis α)
          (_root_.Homogenization.blockMatVecMul A (_root_.Homogenization.blockBasis α)) -
        (1 / 2 : ℝ) * _root_.Homogenization.blockVecDot (_root_.Homogenization.blockBasis β)
          (_root_.Homogenization.blockMatVecMul A (_root_.Homogenization.blockBasis β)) := by
  rw [_root_.Homogenization.blockBasis_sum_pairing, _root_.Homogenization.blockBasis_pairing,
    _root_.Homogenization.blockBasis_pairing, hA β α]
  ring

end GeneralCoefficientField


/-! ## Assembly: the coarse quantities on a domain -/

/-- The entries of a reflected block matrix are the swapped entries. -/
theorem blockMatEntry_blockReflect (A : _root_.Homogenization.BlockMat d)
    (α β : _root_.Homogenization.BlockCoord d) :
    _root_.Homogenization.blockMatEntry (_root_.Homogenization.blockReflect A) α β =
      _root_.Homogenization.blockMatEntry A (Sum.swap α) (Sum.swap β) := by
  cases α <;> cases β <;> rfl

/-- For `d = 0` the set `Ω` has at most one element. -/
theorem subsingleton_generalCoefficientField_of_eq_zero (hd : d = 0) :
    Subsingleton (GeneralCoefficientField d Λ) := by
  subst hd
  refine ⟨fun a b => GeneralCoefficientField.ext_field ?_⟩
  funext x
  ext i j
  exact i.elim0

section Assembly

variable (D : _root_.Homogenization.Book.Ch02.Domain d)

/-- The complement of a domain is nonempty in positive dimension. -/
theorem compl_domain_nonempty (hd : 0 < d) : (D : Set (Vec d))ᶜ.Nonempty := by
  obtain ⟨R, hR0, hR⟩ := D.isBoundedDomain
  refine ⟨fun _ => R + 1, fun hx => ?_⟩
  have h : |R + 1| ≤ R := hR _ hx ⟨0, hd⟩
  rw [abs_of_pos (by linarith)] at h
  linarith

/-- A domain has finite volume. -/
theorem volume_domain_ne_top : volume (D : Set (Vec d)) ≠ ⊤ := by
  have : IsFiniteMeasure (volume.restrict (D : Set (Vec d))) := inferInstance
  exact isFiniteMeasure_restrict.1 this

/-- For `d = 0` every function on `Ω` is measurable; for `d > 0` it suffices to prove it there. -/
theorem measurable_generalLocalSigma_of_pos {f : GeneralCoefficientField d Λ → ℝ}
    (h : 0 < d → @Measurable (GeneralCoefficientField d Λ) ℝ
      (generalLocalSigma (D : Set (Vec d))) _ f) :
    @Measurable (GeneralCoefficientField d Λ) ℝ (generalLocalSigma (D : Set (Vec d))) _ f := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · have := subsingleton_generalCoefficientField_of_eq_zero (Λ := Λ) hd
    exact fun _ _ => @Subsingleton.measurableSet _ (generalLocalSigma (D : Set (Vec d))) this _
  · exact h hd

/-- A function which is `F(U)`-measurable is `F`-measurable. -/
theorem measurable_of_generalLocalSigma {U : Set (Vec d)} {f : GeneralCoefficientField d Λ → ℝ}
    (h : @Measurable (GeneralCoefficientField d Λ) ℝ (generalLocalSigma U) _ f) :
    Measurable f :=
  Measurable.mono h (generalLocalSigma_le U) le_rfl

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ)

theorem doubleMu_eq_half_blockVecDot (X : _root_.Homogenization.BlockVec d) :
    a.doubleMu D X.1 X.2 = (1 / 2 : ℝ) * _root_.Homogenization.blockVecDot X
      (_root_.Homogenization.blockMatVecMul (a.coarseMatrix D) X) :=
  a.doubleMu_eq_half_coarseMatrix D X.1 X.2

/-- **The entries of `A(D)` by polarization from `μ`.** -/
theorem blockMatEntry_coarseMatrix_eq (α β : _root_.Homogenization.BlockCoord d) :
    _root_.Homogenization.blockMatEntry (a.coarseMatrix D) α β =
      a.doubleMu D (_root_.Homogenization.blockBasis α + _root_.Homogenization.blockBasis β).1
          (_root_.Homogenization.blockBasis α + _root_.Homogenization.blockBasis β).2 -
        a.doubleMu D (_root_.Homogenization.blockBasis α).1
          (_root_.Homogenization.blockBasis α).2 -
        a.doubleMu D (_root_.Homogenization.blockBasis β).1
          (_root_.Homogenization.blockBasis β).2 := by
  rw [blockMatEntry_eq_polarization (a.isSymmetricBlockMat_coarseMatrix D) α β,
    a.doubleMu_eq_half_blockVecDot D (_root_.Homogenization.blockBasis α +
      _root_.Homogenization.blockBasis β),
    a.doubleMu_eq_half_blockVecDot D (_root_.Homogenization.blockBasis α),
    a.doubleMu_eq_half_blockVecDot D (_root_.Homogenization.blockBasis β)]

/-- **The entries of `A*(D)⁻¹` are the swapped entries of `A(D)`.** -/
theorem blockMatEntry_coarseStarInv_eq (α β : _root_.Homogenization.BlockCoord d) :
    _root_.Homogenization.blockMatEntry (a.coarseStarInv D) α β =
      _root_.Homogenization.blockMatEntry (a.coarseMatrix D) (Sum.swap α) (Sum.swap β) := by
  rw [a.coarseStarInv_eq_blockReflect D]
  exact blockMatEntry_blockReflect _ α β

/-- **`J(D, X, X*) = μ(D, X) + μ(D, swap X*) - X·X*`**, from Lemma 10.7 and the reflection. -/
theorem blockJ_eq_doubleMu (X Xs : _root_.Homogenization.BlockVec d) :
    a.blockJ D X Xs =
      a.doubleMu D X.1 X.2 + a.doubleMu D Xs.2 Xs.1 - (dot X.1 Xs.1 + dot X.2 Xs.2) := by
  unfold blockJ
  rw [a.lemma_10_7 D, a.doubleMuStar_eq_doubleMu_swap D]

end GeneralCoefficientField

/-- **`μ(D, p, q)` is `F(D)`-measurable** for every domain `D`. -/
theorem measurable_doubleMu_domain (p q : Vec d) :
    @Measurable (GeneralCoefficientField d Λ) ℝ (generalLocalSigma (D : Set (Vec d))) _
      fun a => a.doubleMu D p q :=
  measurable_generalLocalSigma_of_pos D fun hd =>
    measurable_doubleMu_generalLocalSigma D.isOpen (compl_domain_nonempty D hd)
      (volume_domain_ne_top D) p q

/-- **`μ*(D, q*, p*)` is `F(D)`-measurable** for every domain `D`. -/
theorem measurable_doubleMuStar_domain (qs ps : Vec d) :
    @Measurable (GeneralCoefficientField d Λ) ℝ (generalLocalSigma (D : Set (Vec d))) _
      fun a => a.doubleMuStar D qs ps := by
  have h : (fun a : GeneralCoefficientField d Λ => a.doubleMuStar D qs ps) =
      fun a => a.doubleMu D ps qs := funext fun a => a.doubleMuStar_eq_doubleMu_swap D qs ps
  rw [h]
  exact measurable_doubleMu_domain D ps qs

/-- **The entries of `A(D)` are `F(D)`-measurable** for every domain `D`. -/
theorem measurable_blockMatEntry_coarseMatrix_domain
    (α β : _root_.Homogenization.BlockCoord d) :
    @Measurable (GeneralCoefficientField d Λ) ℝ (generalLocalSigma (D : Set (Vec d))) _
      fun a => _root_.Homogenization.blockMatEntry (a.coarseMatrix D) α β := by
  have h : (fun a : GeneralCoefficientField d Λ =>
      _root_.Homogenization.blockMatEntry (a.coarseMatrix D) α β) = fun a =>
      a.doubleMu D (_root_.Homogenization.blockBasis α + _root_.Homogenization.blockBasis β).1
          (_root_.Homogenization.blockBasis α + _root_.Homogenization.blockBasis β).2 -
        a.doubleMu D (_root_.Homogenization.blockBasis α).1
          (_root_.Homogenization.blockBasis α).2 -
        a.doubleMu D (_root_.Homogenization.blockBasis β).1
          (_root_.Homogenization.blockBasis β).2 :=
    funext fun a => a.blockMatEntry_coarseMatrix_eq D α β
  rw [h]
  exact ((measurable_doubleMu_domain D
      (_root_.Homogenization.blockBasis α + _root_.Homogenization.blockBasis β).1
      (_root_.Homogenization.blockBasis α + _root_.Homogenization.blockBasis β).2).sub
    (measurable_doubleMu_domain D (_root_.Homogenization.blockBasis α).1
      (_root_.Homogenization.blockBasis α).2)).sub
    (measurable_doubleMu_domain D (_root_.Homogenization.blockBasis β).1
      (_root_.Homogenization.blockBasis β).2)

/-- **The entries of `A*(D)⁻¹` are `F(D)`-measurable** for every domain `D`. -/
theorem measurable_blockMatEntry_coarseStarInv_domain
    (α β : _root_.Homogenization.BlockCoord d) :
    @Measurable (GeneralCoefficientField d Λ) ℝ (generalLocalSigma (D : Set (Vec d))) _
      fun a => _root_.Homogenization.blockMatEntry (a.coarseStarInv D) α β := by
  have h : (fun a : GeneralCoefficientField d Λ =>
      _root_.Homogenization.blockMatEntry (a.coarseStarInv D) α β) = fun a =>
      _root_.Homogenization.blockMatEntry (a.coarseMatrix D) (Sum.swap α) (Sum.swap β) :=
    funext fun a => a.blockMatEntry_coarseStarInv_eq D α β
  rw [h]
  exact measurable_blockMatEntry_coarseMatrix_domain D (Sum.swap α) (Sum.swap β)

/-- **`J(D, X, X*)` is `F(D)`-measurable** for every domain `D`. -/
theorem measurable_blockJ_domain (X Xs : _root_.Homogenization.BlockVec d) :
    @Measurable (GeneralCoefficientField d Λ) ℝ (generalLocalSigma (D : Set (Vec d))) _
      fun a => a.blockJ D X Xs := by
  have h : (fun a : GeneralCoefficientField d Λ => a.blockJ D X Xs) = fun a =>
      a.doubleMu D X.1 X.2 + a.doubleMu D Xs.2 Xs.1 - (dot X.1 Xs.1 + dot X.2 Xs.2) :=
    funext fun a => a.blockJ_eq_doubleMu D X Xs
  rw [h]
  exact ((measurable_doubleMu_domain D X.1 X.2).add
    (measurable_doubleMu_domain D Xs.2 Xs.1)).sub measurable_const

/-- **`μ(D, p, q)` is `F`-measurable.** -/
theorem measurable_doubleMu_general (p q : Vec d) :
    Measurable fun a : GeneralCoefficientField d Λ => a.doubleMu D p q :=
  measurable_of_generalLocalSigma (measurable_doubleMu_domain D p q)

/-- **`μ*(D, q*, p*)` is `F`-measurable.** -/
theorem measurable_doubleMuStar_general (qs ps : Vec d) :
    Measurable fun a : GeneralCoefficientField d Λ => a.doubleMuStar D qs ps :=
  measurable_of_generalLocalSigma (measurable_doubleMuStar_domain D qs ps)

/-- **The entries of `A(D)` are `F`-measurable.** -/
theorem measurable_blockMatEntry_coarseMatrix_general
    (α β : _root_.Homogenization.BlockCoord d) :
    Measurable fun a : GeneralCoefficientField d Λ =>
      _root_.Homogenization.blockMatEntry (a.coarseMatrix D) α β :=
  measurable_of_generalLocalSigma (measurable_blockMatEntry_coarseMatrix_domain D α β)

/-- **The entries of `A*(D)⁻¹` are `F`-measurable.** -/
theorem measurable_blockMatEntry_coarseStarInv_general
    (α β : _root_.Homogenization.BlockCoord d) :
    Measurable fun a : GeneralCoefficientField d Λ =>
      _root_.Homogenization.blockMatEntry (a.coarseStarInv D) α β :=
  measurable_of_generalLocalSigma (measurable_blockMatEntry_coarseStarInv_domain D α β)

/-- **`J(D, X, X*)` is `F`-measurable.** -/
theorem measurable_blockJ_general (X Xs : _root_.Homogenization.BlockVec d) :
    Measurable fun a : GeneralCoefficientField d Λ => a.blockJ D X Xs :=
  measurable_of_generalLocalSigma (measurable_blockJ_domain D X Xs)

end Assembly

end QSH
