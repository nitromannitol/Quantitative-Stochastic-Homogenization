import QuantitativeStochasticHomogenization.Ch04.Sec01.MinimalScaleEndpoint
import QuantitativeStochasticHomogenization.Ch03.Sec04.Theorem38Endpoint
import QuantitativeStochasticHomogenization.Ch04.Sec01.MinimalScaleMaximizers

/-!
# Definition 4.5 with one minimal scale for every regularity order

Theorem 3.8 gives a common origin scale independent of the polynomial order.
Its lattice-stationary extension (Remark 3.13) retains this independence. In
transferring (iii) to arbitrary centres, the deterministic threshold ensuring
`C(k) (R/2)^(-δ) ≤ 1/2` depends on `k`. At smaller outer radii the zero solution
suffices, with an increased order-dependent constant. Thus this threshold does
not enter the random scale. Take the maximum with the existing Definition 4.5
scale and the deterministic nondegeneracy threshold to retain all conclusions
of Propositions 3.21 and 4.3.
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

open BaseExponent

variable {d : ℕ} {Λ : ℝ}

/-- The three regularity conclusions of Theorem 3.8 at one centre and order. -/
def RegularityAtOrder (a : CoefficientField d Λ) (A : Mat d) (k : ℕ)
    (x : Vec d) (X δ C : ℝ) : Prop :=
  (∀ u ∈ solutionGrowthSpace a k, ∃ p ∈ harmonicPolys A k, ∀ R : ℝ, X ≤ R →
    scalarRms volume (ball x R) (fun y => u y - p y) ≤
      C * R ^ (-δ) * scalarRms volume (ball x R) p) ∧
  (∀ p ∈ harmonicPolys A k, ∃ u ∈ solutionGrowthSpace a k, ∀ R : ℝ, X ≤ R →
    scalarRms volume (ball x R) (fun y => u y - p y) ≤
      C * R ^ (-δ) * scalarRms volume (ball x R) p) ∧
  (∀ R : ℝ, X ≤ R → ∀ u, IsSolutionBallAt a x R u → ∃ φ ∈ solutionGrowthSpace a k,
    ∀ r : ℝ, X ≤ r → r ≤ R → scalarRms volume (ball x r) (fun y => u y - φ y) ≤
      C * (r / R) ^ (k + 1) * scalarRms volume (ball x R) u)

private theorem regularity_decay_mono {C C' δ δ' R N : ℝ} (hC : 0 ≤ C)
    (hCC : C ≤ C') (hδ : δ' ≤ δ) (hR : 1 ≤ R) (hN : 0 ≤ N) :
    C * R ^ (-δ) * N ≤ C' * R ^ (-δ') * N :=
  mul_le_mul_of_nonneg_right (mul_le_mul hCC
    (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) (by positivity) (hC.trans hCC)) hN

/-- Enlarge the scale, decrease the decay exponent, and increase the constant. -/
theorem RegularityAtOrder.mono {a : CoefficientField d Λ} {A : Mat d} {k : ℕ}
    {x : Vec d} {X X' δ δ' C C' : ℝ} (h : RegularityAtOrder a A k x X δ C)
    (hX : X ≤ X') (hX' : 1 ≤ X') (hδ : δ' ≤ δ) (hC : 0 ≤ C) (hCC : C ≤ C') :
    RegularityAtOrder a A k x X' δ' C' := by
  refine ⟨fun u hu => ?_, fun p hp => ?_, fun R hR u hu => ?_⟩
  · obtain ⟨p, hp, hb⟩ := h.1 u hu
    exact ⟨p, hp, fun R hR => (hb R (hX.trans hR)).trans
      (regularity_decay_mono hC hCC hδ (hX'.trans hR) (scalarRms_nonneg _ _))⟩
  · obtain ⟨u, hu, hb⟩ := h.2.1 p hp
    exact ⟨u, hu, fun R hR => (hb R (hX.trans hR)).trans
      (regularity_decay_mono hC hCC hδ (hX'.trans hR) (scalarRms_nonneg _ _))⟩
  · obtain ⟨φ, hφ, hb⟩ := h.2.2 R (hX.trans hR) u hu
    refine ⟨φ, hφ, fun r hr hrR => (hb r (hX.trans hr) hrR).trans ?_⟩
    have hr0 := one_pos.trans_le (hX'.trans hr)
    have hR0 := hr0.trans_le hrR
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC
      (pow_nonneg (div_nonneg hr0.le hR0.le) _)) (scalarRms_nonneg _ _)

/-- A bounded outer radius can be treated with the zero approximant, with a deterministic
order-dependent constant. This keeps the scale independent of the order. -/
private theorem scalarRms_small_outer_radius {a : CoefficientField d Λ} {x : Vec d}
    {R r L : ℝ} {u : Vec d → ℝ} (hu : IsSolutionBallAt a x R u)
    (hr : 1 ≤ r) (hrR : r ≤ R) (hRL : R ≤ L) (k : ℕ) :
    scalarRms volume (ball x r) u ≤
      (L ^ d * L ^ (k + 1)) * (r / R) ^ (k + 1) * scalarRms volume (ball x R) u := by
  have hr0 := one_pos.trans_le hr
  have hR0 := hr0.trans_le hrR
  have hL1 := (hr.trans hrR).trans hRL
  have hL0 := one_pos.trans_le hL1
  have hq1 : 1 ≤ R / r := (one_le_div hr0).2 hrR
  have hqL : R / r ≤ L := (div_le_iff₀ hr0).2
    (hRL.trans (le_mul_of_one_le_right hL0.le hr))
  have hsub : ball x r ⊆ ball x R := fun y hy => lt_of_lt_of_le hy hrR
  have hnorm := scalarRms_ball_le_of_subset hr0 hsub hu.1
  have hd : Real.sqrt (R ^ d / r ^ d) ≤ L ^ d := by
    rw [← div_pow]
    exact (sqrt_le_self_of_one_le (one_le_pow₀ hq1)).trans (pow_le_pow_left₀ (by positivity) hqL d)
  have hratio : 1 ≤ L * (r / R) := by
    calc 1 = (R / r) * (r / R) := by field_simp
      _ ≤ L * (r / R) := mul_le_mul_of_nonneg_right hqL (by positivity)
  have hp : 1 ≤ L ^ (k + 1) * (r / R) ^ (k + 1) := by
    rw [← mul_pow]
    exact one_le_pow₀ hratio
  refine hnorm.trans (mul_le_mul_of_nonneg_right (hd.trans ?_) (scalarRms_nonneg _ _))
  calc L ^ d ≤ L ^ d * (L ^ (k + 1) * (r / R) ^ (k + 1)) :=
      le_mul_of_one_le_right (by positivity) hp
    _ = (L ^ d * L ^ (k + 1)) * (r / R) ^ (k + 1) := by ring

/-- The conclusions of Theorem 3.8 for every order and every centre, with one common scale. -/
theorem theorem_3_8_all_orders_at_of_one_le (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {s : ℝ}
    (hs : 0 < s) (hsd : s < d) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ (C : ℕ → ℝ) (CX : ℝ),
      (∀ k, 0 ≤ C k) ∧ 0 < CX ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : CoefficientField d Λ → Vec d → ℝ, Measurable (Function.uncurry X) ∧
        (∀ x, OsBound P (fun a => X a x) s CX) ∧ (∀ a x, 1 ≤ X a x) ∧
        ∀ᵐ a ∂P, ∀ x k, RegularityAtOrder a (homogenizedMatrix P) k x (X a x) δ (C k) := by
  obtain ⟨δ, hδ, hδ2, C, CX, hC, hCX, H⟩ := theorem_3_8_uniform_of_one_le hd hΛ hs hsd
  choose K₁ hK₁ hi using fun k => ae_i_at_stationaryScale (d := d) (Λ := Λ) k
  choose K₂ hK₂ hii using fun k => ae_ii_at_stationaryScale (d := d) (Λ := Λ) k
  choose K₃ hK₃ hiii using fun k => scalarRms_iii_two_ball (d := d) (Λ := Λ) k
  let L : ℕ → ℝ := fun k => 2 * max 1 ((2 * C k) ^ δ⁻¹)
  let D : ℕ → ℝ := fun k => max (max (K₁ k * C k) (K₂ k * C k))
    (max (K₃ k * (1 + C k)) (L k ^ d * L k ^ (k + 1)))
  have hD1 (k : ℕ) : K₁ k * C k ≤ D k := (le_max_left _ _).trans (le_max_left _ _)
  have hD2 (k : ℕ) : K₂ k * C k ≤ D k := (le_max_right _ _).trans (le_max_left _ _)
  have hD3 (k : ℕ) : K₃ k * (1 + C k) ≤ D k := (le_max_left _ _).trans (le_max_right _ _)
  have hD4 (k : ℕ) : L k ^ d * L k ^ (k + 1) ≤ D k := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨δ, hδ, hδ2, D,
    2 * (2 ^ s⁻¹ * max (2 * CX) ((2 + 2 * Real.sqrt d) / Real.log 2 ^ s⁻¹)),
    fun k => (mul_nonneg (hK₁ k) (hC k)).trans (hD1 k), by positivity, fun P hP => ?_⟩
  obtain ⟨X, hX, hX1, hae⟩ := H P hP
  let X₀ : CoefficientField d Λ → ℝ := fun a => 2 * X a
  have hX0 : ∀ a, 0 ≤ X₀ a := fun a => by dsimp [X₀]; linarith [hX1 a]
  have hXX₀ : ∀ a, X a ≤ X₀ a := fun a => by dsimp [X₀]; linarith [hX1 a]
  have hY1 (a : CoefficientField d Λ) (x : Vec d) : 1 ≤ stationaryScale X₀ a x :=
    one_le_two.trans (two_le_stationaryScale hX0 a x)
  have hTmp : ∀ z : LatticeIndex d, MeasurePreserving (translate (latticeShift z)) P P :=
    fun z => ⟨measurable_translateCoefficient _, hP.2.1 z⟩
  have hOrigin : ∀ᵐ a ∂P, ∀ z : LatticeIndex d, ∀ k : ℕ,
      RegularityAtOrder (translate (latticeShift z) a) (homogenizedMatrix P) k 0
        (X (translate (latticeShift z) a)) δ (C k) :=
    ae_all_iff.2 fun z => (hTmp z).quasiMeasurePreserving.ae hae
  have hI : ∀ k : ℕ, ∀ᵐ a ∂P, ∀ x : Vec d, ∀ u ∈ solutionGrowthSpace a k,
      ∃ p ∈ harmonicPolys (homogenizedMatrix P) k, ∀ R : ℝ, stationaryScale X₀ a x ≤ R →
        scalarRms volume (ball x R) (fun y => u y - p y) ≤
          K₁ k * C k * R ^ (-δ) * scalarRms volume (ball x R) p :=
    fun k => hi k hP hδ.le (hC k) hXX₀ hX0 (hae.mono fun a ha => (ha k).1)
  have hII : ∀ k : ℕ, ∀ᵐ a ∂P, ∀ x : Vec d, ∀ p ∈ harmonicPolys (homogenizedMatrix P) k,
      ∃ u ∈ solutionGrowthSpace a k, ∀ R : ℝ, stationaryScale X₀ a x ≤ R →
        scalarRms volume (ball x R) (fun y => u y - p y) ≤
          K₂ k * C k * R ^ (-δ) * scalarRms volume (ball x R) p :=
    fun k => hii k hP hδ.le (hC k) hXX₀ hX0 (hae.mono fun a ha => (ha k).2.1)
  refine ⟨stationaryScale X₀, measurable_stationaryScale (hX.const_mul two_pos).1,
    osBound_stationaryScale hP hs (hX.const_mul two_pos) hX0, hY1, ?_⟩
  filter_upwards [ae_all_iff.2 hI, ae_all_iff.2 hII, hOrigin] with a ha₁ ha₂ ha₀ x k
  refine ⟨fun u hu => ?_, fun p hp => ?_, fun R hR u hu => ?_⟩
  · obtain ⟨p, hp, hb⟩ := ha₁ k x u hu
    exact ⟨p, hp, fun R hR => (hb R hR).trans (regularity_decay_mono
      (mul_nonneg (hK₁ k) (hC k)) (hD1 k) le_rfl ((hY1 a x).trans hR) (scalarRms_nonneg _ _))⟩
  · obtain ⟨u, hu, hb⟩ := ha₂ k x p hp
    exact ⟨u, hu, fun R hR => (hb R hR).trans (regularity_decay_mono
      (mul_nonneg (hK₂ k) (hC k)) (hD2 k) le_rfl ((hY1 a x).trans hR) (scalarRms_nonneg _ _))⟩
  · by_cases hlarge : L k ≤ R
    · obtain ⟨z, hz⟩ := exists_centre_stationaryScale (X₀ := X₀) a x
      set v := latticeShift z with hv
      have hn := euclideanNorm_nonneg (x - v)
      have hXt := hX1 (translate v a)
      have hvx : euclideanNorm (v - x) ≤ R / 2 := by
        rw [euclideanNorm_sub_comm]; dsimp [X₀] at hz; linarith
      have hXR : X (translate v a) ≤ R / 2 := by dsimp [X₀] at hz; linarith
      have hsub : ball v (R / 2) ⊆ ball x R := by
        have h := ball_subset_ball_add_of_euclideanNorm_le (R := R / 2) hvx
        rwa [show R / 2 + R / 2 = R by ring] at h
      obtain ⟨φ, hφ, hb⟩ := (ha₀ z k).2.2 (R / 2) hXR (fun y => u (v + y))
        ((isSolutionBall_translate_iff a v _ u).2 (hu.mono hsub))
      obtain ⟨q, hq, hcl⟩ := (ha₀ z k).1 φ hφ
      have hR0 := one_pos.trans_le ((hY1 a x).trans hR)
      have hsmall : C k * (R / 2) ^ (-δ) ≤ 1 / 2 := by
        have hL : (2 * C k) ^ δ⁻¹ ≤ R / 2 := by
          have h := le_max_right (1 : ℝ) ((2 * C k) ^ δ⁻¹)
          dsimp [L] at hlarge; linarith
        exact mul_rpow_neg_le_half_of_le (hC k) hδ hL (by positivity)
      refine ⟨fun y => φ (-v + y), comp_neg_add_mem_solutionGrowthSpace_translate hφ,
        fun r hr hrR => ?_⟩
      have hr0 := one_pos.trans_le ((hY1 a x).trans hr)
      have hdist : 2 * euclideanNorm (x - v) ≤ r := by dsimp [X₀] at hz; linarith
      have hXr : X (translate v a) ≤ 2 * r := by dsimp [X₀] at hz; linarith
      have h := hiii k hu hφ hq hδ.le (hC k) (hC k) hsmall hdist hr0 hrR hXr hXR
        (fun t ht => hcl t (hXR.trans ht)) hb
      exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hD3 k)
        (pow_nonneg (div_nonneg hr0.le hR0.le) _)) (scalarRms_nonneg _ _))
    · refine ⟨fun _ => 0, zero_mem_solutionGrowthSpace a k, fun r hr hrR => ?_⟩
      have hr1 := (hY1 a x).trans hr
      have hr0 := one_pos.trans_le hr1
      have hR0 := hr0.trans_le hrR
      simpa only [sub_zero] using (scalarRms_small_outer_radius hu hr1 hrR
        (le_of_not_ge hlarge) k).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hD4 k) (pow_nonneg (div_nonneg hr0.le hR0.le) _))
          (scalarRms_nonneg _ _))

/-- Definition 4.5 on the common scale for all orders in Theorem 3.8, with the existing
first-order and Gaussian conclusions on that same scale. -/
structure IsMinimalScaleAllOrders (P : Measure (CoefficientField d Λ)) (S : HomogenizationData P)
    (s δ μ C : ℝ) (Ck : ℕ → ℝ) (Y : CoefficientField d Λ → Vec d → ℝ) : Prop where
  base : IsMinimalScale P S s δ μ C Y
  allOrders : ∀ᵐ a ∂P, ∀ x k, RegularityAtOrder a (homogenizedMatrix P) k x (Y a x) δ (Ck k)
  prop321Smallness : ∀ x : Vec d, ∀ᵐ a ∂P, ∀ r : ℝ, Y a x ≤ r →
    GaussianAverageBounds a S.homogenized (correctedField S a) x r (1 / 4)
  prop43Nondegenerate : ∀ x : Vec d, ∀ᵐ a ∂P, ∀ r : ℝ, Y a x ≤ r →
    (∀ p q : Vec d, |J1Heat a x r p q - homogenizedJ1 S.homogenized p q| ≤
      (1 / (4 * Λ)) * (euclideanNorm p ^ 2 + euclideanNorm q ^ 2)) ∧
    J1Nondegenerate S a (heatKernel x r)

/-- Existence of the minimal scale of Definition 4.5, with constants before the law and
one scale for every centre and every regularity order, including unit ellipticity. -/
theorem exists_isMinimalScaleAllOrders_of_one_le (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {s : ℝ}
    (hs : 0 < s) (hsd : s < d) :
    ∃ (δ μ C : ℝ) (Ck : ℕ → ℝ), 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < μ ∧ 0 < C ∧
      (∀ k, 0 ≤ Ck k) ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
        ∃ (S : HomogenizationData P) (Y : CoefficientField d Λ → Vec d → ℝ),
          IsMinimalScaleAllOrders P S s δ μ C Ck Y := by
  obtain ⟨δ₁, μ, C₁, hδ₁, hδ₁2, hμ, hC₁, H₁⟩ := exists_isMinimalScale_of_one_le hd hΛ hs hsd
  obtain ⟨δ₂, hδ₂, hδ₂2, Ck, CX, hCk, hCX, H₂⟩ := theorem_3_8_all_orders_at_of_one_le hd hΛ hs hsd
  let T : ℝ := max 1 ((4 * Λ * C₁) ^ μ⁻¹)
  let C : ℝ := max C₁ (2 ^ s⁻¹ * max (2 ^ s⁻¹ * max C₁ CX) (T / Real.log 2 ^ s⁻¹))
  have hCC₁ : C₁ ≤ C := le_max_left _ _
  have hΛ0 := one_pos.trans_le hΛ
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT0 := one_pos.trans_le hT1
  have hsmall (r : ℝ) (hr : T ≤ r) : C₁ * r ^ (-μ) ≤ 1 / (4 * Λ) := by
    have hr0 := hT0.trans_le hr
    have hpow : 4 * Λ * C₁ ≤ r ^ μ := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity : 0 ≤ 4 * Λ * C₁) μ⁻¹)
        ((le_max_right _ _).trans hr) hμ.le
      rwa [Real.rpow_inv_rpow (by positivity) hμ.ne'] at h
    rw [Real.rpow_neg hr0.le, ← div_eq_mul_inv, div_le_div_iff₀
      (Real.rpow_pos_of_pos hr0 _) (by positivity)]
    nlinarith only [hpow]
  refine ⟨min δ₁ δ₂, μ, C, Ck, lt_min hδ₁ hδ₂, (min_le_left _ _).trans hδ₁2,
    hμ, hC₁.trans_le hCC₁, hCk, fun P hP => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨S, Y₁, hY₁⟩ := H₁ P hP
  obtain ⟨Y₂, hY₂m, hY₂os, hY₂1, hY₂⟩ := H₂ P hP
  let Y : CoefficientField d Λ → Vec d → ℝ := fun a x => max (max (Y₁ a x) (Y₂ a x)) T
  have hY₁le (a : CoefficientField d Λ) (x : Vec d) : Y₁ a x ≤ Y a x :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hY₂le (a : CoefficientField d Λ) (x : Vec d) : Y₂ a x ≤ Y a x :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hTle (a : CoefficientField d Λ) (x : Vec d) : T ≤ Y a x := le_max_right _ _
  have hY1 (a : CoefficientField d Λ) (x : Vec d) : 1 ≤ Y a x := hT1.trans (hTle a x)
  have hTos : OsBound P (fun _ => T) s (T / Real.log 2 ^ s⁻¹) :=
    osBound_of_le_const measurable_const hs hT0 (Eventually.of_forall fun _ => le_rfl)
  refine ⟨S, Y, ⟨⟨(hY₁.measurable.max hY₂m).max measurable_const, hY1,
    fun x => (osBound_max (osBound_max (hY₁.osBound x) (hY₂os x)) hTos).mono_scale
      (le_max_right _ _), hY₁.homogenized, ?_, ?_, ?_, fun x => ?_, fun x => ?_⟩,
      ?_, fun x => ?_, fun x => ?_⟩⟩
  · filter_upwards [hY₁.thm38_i] with a ha x u hu
    obtain ⟨p, hp, hb⟩ := ha x u hu
    exact ⟨p, hp, fun R hR => (hb R ((hY₁le a x).trans hR)).trans
      (regularity_decay_mono hC₁.le hCC₁ (min_le_left _ _) ((hY1 a x).trans hR) (scalarRms_nonneg _ _))⟩
  · filter_upwards [hY₁.thm38_ii] with a ha x p hp
    obtain ⟨u, hu, hb⟩ := ha x p hp
    exact ⟨u, hu, fun R hR => (hb R ((hY₁le a x).trans hR)).trans
      (regularity_decay_mono hC₁.le hCC₁ (min_le_left _ _) ((hY1 a x).trans hR) (scalarRms_nonneg _ _))⟩
  · filter_upwards [hY₁.thm38_iii] with a ha x R hR u hu
    obtain ⟨φ, hφ, hb⟩ := ha x R ((hY₁le a x).trans hR) u hu
    exact ⟨φ, hφ, fun r hr hrR => (hb r ((hY₁le a x).trans hr) hrR).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC₁ (sq_nonneg _)) (scalarRms_nonneg _ _))⟩
  · filter_upwards [hY₁.prop321 x] with a ha r hr
    exact (ha r ((hY₁le a x).trans hr)).mono
      (mul_le_mul_of_nonneg_right hCC₁ (Real.rpow_nonneg (by linarith [hY1 a x]) _))
  · filter_upwards [hY₁.prop43 x] with a ha r hr p q
    exact (ha r ((hY₁le a x).trans hr) p q).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC₁
        (Real.rpow_nonneg (by linarith [hY1 a x]) _)) (by positivity))
  · filter_upwards [hY₂] with a ha x k
    exact (ha x k).mono (hY₂le a x) (hY1 a x) (min_le_right _ _) (hCk k) le_rfl
  · filter_upwards [hY₁.prop321 x] with a ha r hr
    have hε := hsmall r ((hTle a x).trans hr)
    have hq : 1 / (4 * Λ) ≤ (1 : ℝ) / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [hΛ])
    exact (ha r ((hY₁le a x).trans hr)).mono (hε.trans hq)
  · filter_upwards [hY₁.prop43 x] with a ha r hr
    have hε := hsmall r ((hTle a x).trans hr)
    have hJ := ha r ((hY₁le a x).trans hr)
    exact ⟨fun p q => (hJ p q).trans (mul_le_mul_of_nonneg_right hε (by positivity)),
      J1Nondegenerate_of_abs_sub_le (S := S) (a := a) (Ψ := heatKernel x r)
        (S.homogenizedMatrixBounds (zero_le_one.trans hΛ)) hΛ hε hJ⟩

end QSH
