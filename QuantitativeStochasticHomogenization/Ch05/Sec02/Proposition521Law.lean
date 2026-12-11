import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Sample
import QuantitativeStochasticHomogenization.Ch05.Sec02.HelmholtzL2
import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Statement

/-!
# Proposition 5.21: the law of the limit field on one test

Armstrong–Kuusi–Mourrat, Section 5.2, Proposition 5.21, the identification `∇Ψ(f) = W(P_ā f)` of
(5.49) on smooth vector tests. For the sample `S` of `exists_measurable_gradientSample`, the pairing
`S(f)` is, almost surely, the limit of `W(T_k)` with
`T_k = Σ_z τ_{p_z}(χ_{r_k} P_ā(ψ f(· + p_z)))`; these tests converge in `L²` to
`Σ_z τ_{p_z} P_ā(ψ f(· + p_z)) = P_ā f` (`P_ā` commutes with translations, is additive, and
`Σ_z ψ(· − p_z) = 1`), so `S(f)` is a centred Gaussian of variance `∫ P_ā f · Q P_ā f`.

* `isHelmholtzProjection_comp_add_right`: `P_ā` commutes with translations.
* `isHelmholtzProjection_add`, `isHelmholtzProjection_finset_sum`.
* `tendsto_eLpNorm_euclideanCutoff_mul_sub`: `χ_{r_k} h → h` in `L²`.
* `gridLimitField_ae_eq`, `tendsto_eLpNorm_gridStageTest_sub`,
  `tendsto_vecTestVariance_gridStageTest`: `T_k → P_ā f` in `L²`, with the variances.
* `map_eq_gaussianReal_of_tendsto`: almost sure limits of centred Gaussians.
* `exists_isGradientGFFLaw`: the law of the sample is a gradient GFF law on smooth tests
  (`IsGradientGFFLaw`).
* `IsGradientGFFLaw.ae_forall_eq_zero_of_div`: (5.45), the `pot`, on one event (a countable dense
  family of the divergence-free tests, `exists_countable_seq_dense_vec`).
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-! ## `P_ā` commutes with translations; additivity -/

theorem locallyIntegrableOn_univ_comp_add_right {h : Vec d → ℝ}
    (hh : LocallyIntegrableOn h univ volume) (q : Vec d) :
    LocallyIntegrableOn (fun x => h (x + q)) univ volume := by
  rw [locallyIntegrableOn_univ] at hh ⊢
  have e : Measure.map (Homeomorph.addRight q) (volume : Measure (Vec d)) = volume :=
    map_add_right_eq_self volume q
  rw [← e] at hh
  exact (locallyIntegrable_map_homeomorph (Homeomorph.addRight q)).1 hh

theorem isSpatialTest_comp_sub {φ : Vec d → ℝ} (hφ : IsSpatialTest univ φ) (q : Vec d) :
    IsSpatialTest univ (fun x => φ (x - q)) :=
  ⟨hφ.1.comp (contDiff_id.sub contDiff_const), hφ.2.1.comp_homeomorph (Homeomorph.subRight q),
    subset_univ _⟩

/-- **`P_ā` commutes with translations**: `P_ā(f(· + q)) = (P_ā f)(· + q)`. -/
theorem isHelmholtzProjection_comp_add_right {a : Mat d} {f G : Vec d → Vec d}
    (h : IsHelmholtzProjection a f G) (q : Vec d) :
    IsHelmholtzProjection a (fun x => f (x + q)) (fun x => G (x + q)) := by
  obtain ⟨u, hu, hL, hD⟩ := h
  refine ⟨fun x => u (x + q), fun i => ?_,
    hL.comp_measurePreserving (measurePreserving_add_right volume q), ⟨fun i => ?_, ?_,
      fun φ hφ => ?_⟩⟩
  · refine ⟨locallyIntegrableOn_univ_comp_add_right (hu i).1 q,
      locallyIntegrableOn_univ_comp_add_right (hu i).2.1 q, fun φ hφ => ?_⟩
    have k := (hu i).2.2 _ (isSpatialTest_comp_sub hφ q)
    simp only [Measure.restrict_univ, coordinateDerivative_comp_sub_const] at k ⊢
    have e1 := integral_add_right_eq_self
      (μ := (volume : Measure (Vec d))) (fun y => u y * coordinateDerivative i φ (y - q)) q
    have e2 := integral_add_right_eq_self
      (μ := (volume : Measure (Vec d))) (fun y => G y i * φ (y - q)) q
    simp only [add_sub_cancel_right] at e1 e2
    rw [e1, e2, k]
  · exact locallyIntegrableOn_univ_comp_add_right (hD.1 i) q
  · exact hD.2.1
  · have k := hD.2.2 _ (isSpatialTest_comp_sub hφ q)
    simp only [Measure.restrict_univ, zero_mul, integral_zero, neg_zero,
      IsSpatialTest.gradient_comp_sub]
      at k ⊢
    have e1 := integral_add_right_eq_self (μ := (volume : Measure (Vec d)))
      (fun y => dot (a.mulVec (G y) - f y) (gradient φ (y - q))) q
    simp only [add_sub_cancel_right] at e1
    rw [e1, k]

/-- **`P_ā` is additive.** -/
theorem isHelmholtzProjection_add {a : Mat d} {f₁ f₂ G₁ G₂ : Vec d → Vec d}
    (h₁ : IsHelmholtzProjection a f₁ G₁) (h₂ : IsHelmholtzProjection a f₂ G₂) :
    IsHelmholtzProjection a (f₁ + f₂) (G₁ + G₂) := by
  have h := isHelmholtzProjection_sub h₁ (isHelmholtzProjection_smul h₂ (-1))
  simpa only [neg_one_smul, sub_neg_eq_add] using h

/-- **`P_ā` of a finite sum.** -/
theorem isHelmholtzProjection_finset_sum {a : Mat d} {ι : Type*} (s : Finset ι)
    {f G : ι → Vec d → Vec d} (h : ∀ i ∈ s, IsHelmholtzProjection a (f i) (G i))
    (h0 : IsHelmholtzProjection a 0 0) :
    IsHelmholtzProjection a (∑ i ∈ s, f i) (∑ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert i s his ih =>
    rw [Finset.sum_insert his, Finset.sum_insert his]
    exact isHelmholtzProjection_add (h i (Finset.mem_insert_self i s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-! ## `χ_r h → h` in `L²` -/

private theorem eLpNorm_two_eq_ofReal_sqrt' {μ : Measure (Vec d)} {u : Vec d → ℝ}
    (hu : MemLp u 2 μ) :
    eLpNorm u 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, u x ^ 2 ∂μ)) := by
  rw [hu.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, one_div]

theorem tendsto_dyadicRadius_atTop : Tendsto dyadicRadius atTop atTop := by
  unfold dyadicRadius
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop
    (by norm_num)

/-- **`χ_{r_k} h → h` in `L²`** (dominated convergence). -/
theorem tendsto_eLpNorm_euclideanCutoff_mul_sub {h : Vec d → ℝ} (hh : MemLp h 2 volume) :
    Tendsto (fun k => eLpNorm (fun x => euclideanCutoff (dyadicRadius k) x * h x - h x) 2 volume)
      atTop (𝓝 0) := by
  have hc : ∀ k, Continuous (euclideanCutoff (d := d) (dyadicRadius k)) := fun k =>
    (contDiff_euclideanCutoff _).continuous
  have hm : ∀ k, MemLp (fun x => euclideanCutoff (dyadicRadius k) x * h x - h x) 2 volume :=
    fun k => by
      refine (hh.of_le_mul (c := 1) ?_ ?_).sub hh
      · exact ((hc k).aestronglyMeasurable).mul hh.aestronglyMeasurable
      · refine Eventually.of_forall fun x => ?_
        rw [norm_mul, one_mul]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (euclideanCutoff_nonneg _ x)]
        exact euclideanCutoff_le_one _ x
  have hint : Tendsto (fun k => ∫ x, (euclideanCutoff (dyadicRadius k) x * h x - h x) ^ 2)
      atTop (𝓝 (∫ _ : Vec d, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => h x ^ 2)
      (fun k => (hm k).aestronglyMeasurable.pow 2) hh.integrable_sq
      (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · have h0 := euclideanCutoff_nonneg (dyadicRadius k) x
      have h1 := euclideanCutoff_le_one (dyadicRadius k) x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have e : euclideanCutoff (dyadicRadius k) x * h x - h x =
          (euclideanCutoff (dyadicRadius k) x - 1) * h x := by ring
      rw [e, mul_pow]
      refine mul_le_of_le_one_left (sq_nonneg _) ?_
      rw [sq_le_one_iff_abs_le_one, abs_le]
      constructor <;> linarith
    · obtain ⟨K, hK⟩ :=
        eventually_atTop.1 (tendsto_dyadicRadius_atTop.eventually_ge_atTop (euclideanNorm x))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop K] with k hk
      rw [euclideanCutoff_eq_one (dyadicRadius_pos k) (hK k hk)]
      ring
  rw [integral_zero] at hint
  have e : (fun k => eLpNorm (fun x => euclideanCutoff (dyadicRadius k) x * h x - h x) 2 volume) =
      fun k => ENNReal.ofReal (Real.sqrt
        (∫ x, (euclideanCutoff (dyadicRadius k) x * h x - h x) ^ 2)) :=
    funext fun k => eLpNorm_two_eq_ofReal_sqrt' (hm k)
  rw [e]
  have h2 := (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_sqrt.tendsto _).comp hint)
  simpa [Function.comp_def] using h2

/-- **Products converge in `L²`** (polarization). -/
theorem tendsto_integral_mul_of_eLpNorm_sub₂ {F G : ℕ → Vec d → ℝ} {f g : Vec d → ℝ}
    (hF : ∀ n, MemLp (F n) 2 volume) (hG : ∀ n, MemLp (G n) 2 volume) (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume)
    (h₁ : Tendsto (fun n => eLpNorm (fun x => F n x - f x) 2 volume) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => eLpNorm (fun x => G n x - g x) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, F n x * G n x) atTop (𝓝 (∫ x, f x * g x)) := by
  have hsum := h₁.add h₂
  rw [add_zero] at hsum
  have hp : Tendsto (fun n => eLpNorm (fun x => (F n x + G n x) - (f x + g x)) 2 volume) atTop
      (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le)
      fun n => ?_
    have e : (fun x => (F n x + G n x) - (f x + g x)) =
        (fun x => F n x - f x) + fun x => G n x - g x := funext fun x => by simp; ring
    rw [e]
    exact eLpNorm_add_le one_le_two
  have hm : Tendsto (fun n => eLpNorm (fun x => (F n x - G n x) - (f x - g x)) 2 volume) atTop
      (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le)
      fun n => ?_
    have e : (fun x => (F n x - G n x) - (f x - g x)) =
        (fun x => F n x - f x) - fun x => G n x - g x := funext fun x => by simp; ring
    rw [e]
    exact eLpNorm_sub_le one_le_two
  have k₁ := tendsto_integral_sq_of_eLpNorm_sub (fun n => (hF n).add (hG n)) (hf.add hg) hp
  have k₂ := tendsto_integral_sq_of_eLpNorm_sub (fun n => (hF n).sub (hG n)) (hf.sub hg) hm
  have key : ∀ {u v : Vec d → ℝ}, MemLp u 2 volume → MemLp v 2 volume →
      ∫ x, u x * v x = ((∫ x, (u + v) x ^ 2) - ∫ x, (u - v) x ^ 2) / 4 := fun hu hv => by
    rw [← integral_sub (hu.add hv).integrable_sq (hu.sub hv).integrable_sq, ← integral_div]
    congr 1
    funext x
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [key hf hg]
  exact ((k₁.sub k₂).div_const 4).congr fun n => (key (hF n) (hG n)).symm

/-! ## The partition of unity at the grid centers -/

/-- **`Σ_z ψ(x − p_z) = 1`** on `{‖x‖ ≤ R}`, the sum over `gridBox R`. -/
theorem sum_gridBox_gridWeight (hd : 0 < d) {R : ℝ} {x : Vec d} (hx : ‖x‖ ≤ R) :
    ∑ z ∈ gridBox R, gridWeight (x - gridCenter z) = 1 := by
  have hs : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  set y : Vec d := ((d : ℝ) + 1) • x with hy
  have e : ∀ z, gridWeight (x - gridCenter z) = latticePartition d (y - intVec z) := fun z => by
    simp only [gridWeight, gridCenter, hy, smul_sub, smul_inv_smul₀ hs.ne']
  simp only [e]
  rw [← sum_nearCells_latticePartition y]
  symm
  refine Finset.sum_subset (fun z hz => ?_) (fun z _ hz => ?_)
  · simp only [nearCells, Fintype.mem_piFinset, Finset.mem_Icc] at hz
    rw [gridBox, Finset.mem_Icc]
    set T : ℝ := ((d : ℝ) + 1) * (R + 1) with hT
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hyi : ∀ i, |y i| ≤ ((d : ℝ) + 1) * R := fun i => by
      have h1 : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
      simp only [hy, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hs]
      exact mul_le_mul_of_nonneg_left (h1.trans hx) hs.le
    have hTR : ((d : ℝ) + 1) * R + 2 ≤ T := by rw [hT]; nlinarith
    have hc := Int.le_ceil T
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h1 : ((⌊y i⌋ - 1 : ℤ) : ℝ) ≤ z i := by exact_mod_cast (hz i).1
      have h2 := Int.lt_floor_add_one (y i)
      have h3 := (abs_le.1 (hyi i)).1
      have : ((-⌈T⌉ : ℤ) : ℝ) ≤ z i := by push_cast at h1 ⊢; linarith
      exact_mod_cast this
    · have h1 : (z i : ℝ) ≤ ((⌊y i⌋ + 1 : ℤ) : ℝ) := by exact_mod_cast (hz i).2
      have h2 := Int.floor_le (y i)
      have h3 := (abs_le.1 (hyi i)).2
      have : (z i : ℝ) ≤ ((⌈T⌉ : ℤ) : ℝ) := by push_cast at h1; linarith
      exact_mod_cast this
  · apply latticePartition_eq_zero
    by_contra hne
    push Not at hne
    refine hz (mem_nearCells ?_)
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs]
    exact (hne i).le.trans (by norm_num)

/-- **The pieces recombine**: `Σ_z (ψ f(· + p_z))(x − p_z) = f(x)`. -/
theorem sum_gridBox_gridPieceCLM (hd : 0 < d) {f : NoiseTest d} {R : ℝ}
    (hf : tsupport (f : Vec d → ℝ) ⊆ Metric.closedBall 0 R) (x : Vec d) :
    ∑ z ∈ gridBox R, gridPieceCLM z f (x + -gridCenter z) = f x := by
  simp only [gridPieceCLM_apply, ← sub_eq_add_neg, sub_add_cancel]
  rw [← Finset.mul_sum]
  by_cases h : f x = 0
  · rw [h, zero_mul]
  · have hx : x ∈ Metric.closedBall (0 : Vec d) R := hf (subset_tsupport _ h)
    rw [mem_closedBall_zero_iff] at hx
    rw [sum_gridBox_gridWeight hd hx, mul_one]

/-! ## Variances as sums of `L²` products -/

theorem vecTestVariance_eq_sum (Q : Mat d) (f : Fin d → NoiseTest d) :
    vecTestVariance Q f = ∑ i, ∑ l, Q i l * ∫ y, f i y * f l y := by
  unfold vecTestVariance
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ =>
    integrable_test_mul_test (f i) (f l) (Q i l)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun l _ => integrable_test_mul_test (f i) (f l) (Q i l)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)

theorem integral_dot_mulVec_eq_sum (Q : Mat d) {G : Vec d → Vec d}
    (hG : ∀ i, MemLp (fun x => G x i) 2 volume) :
    ∫ x, dot (G x) (Q.mulVec (G x)) = ∑ i, ∑ l, Q i l * ∫ x, G x i * G x l := by
  have hi : ∀ i l, Integrable fun x => G x i * G x l := fun i l => by
    simpa [Pi.mul_def] using (hG i).integrable_mul (hG l)
  have e : (fun x => dot (G x) (Q.mulVec (G x))) =
      fun x => ∑ i, ∑ l, Q i l * (G x i * G x l) := funext fun x => by
    simp only [dot, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  rw [e]
  have h1 : ∫ x, ∑ i, ∑ l, Q i l * (G x i * G x l) =
      ∑ i, ∫ x, ∑ l, Q i l * (G x i * G x l) :=
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => (hi i l).const_mul _
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : ∫ x, ∑ l, Q i l * (G x i * G x l) = ∑ l, ∫ x, Q i l * (G x i * G x l) :=
    integral_finsetSum _ fun l _ => (hi i l).const_mul _
  rw [h2]
  exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _

theorem memLp_noiseTest (f : NoiseTest d) : MemLp (f : Vec d → ℝ) 2 volume :=
  f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport

private theorem noiseTest_sum_apply' {ι : Type*} (s : Finset ι) (φ : ι → NoiseTest d)
    (x : Vec d) : (∑ i ∈ s, φ i) x = ∑ i ∈ s, φ i x := by
  simp

theorem single_noiseTest_apply (j k : Fin d) (φ : NoiseTest d) (y : Vec d) :
    (Pi.single j φ : Fin d → NoiseTest d) k y = if k = j then φ y else 0 := by
  by_cases h : k = j
  · subst h
    simp
  · simp [h]

theorem contDiff_testField (f : Fin d → NoiseTest d) :
    ContDiff ℝ (⊤ : ℕ∞) fun y (k : Fin d) => f k y :=
  contDiff_pi.2 fun k => (f k).contDiff

theorem hasCompactSupport_testField (f : Fin d → NoiseTest d) :
    HasCompactSupport fun y (k : Fin d) => f k y :=
  HasCompactSupport.intro (Finset.univ.isCompact_biUnion fun k _ =>
    (f k).hasCompactSupport.isCompact) fun _ hy => funext fun k =>
      image_eq_zero_of_notMem_tsupport fun h => hy (Set.mem_iUnion₂.2 ⟨k, Finset.mem_univ k, h⟩)

/-! ## The limit field `Σ_z τ_{p_z} P_ā(ψ f(· + p_z)) = P_ā f` -/

section Field

variable {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))

/-- The field `Σ_z Σ_j (P_ā(ψ f_j(· + p_z) e_j))(· − p_z)`. -/
def gridLimitField (a : Mat d) (R : ℝ) (f : Fin d → NoiseTest d) : Vec d → Vec d :=
  ∑ z ∈ gridBox R, ∑ j, fun x => gradient (constantCoefficientPotential a
    fun y k => (Pi.single j (gridPieceCLM z (f j)) : Fin d → NoiseTest d) k y) (x + -gridCenter z)

include hd hsym ha in
/-- **The pieces recombine to `P_ā f`** (translation commutation, additivity, uniqueness). -/
theorem gridLimitField_ae_eq {R : ℝ} {f : Fin d → NoiseTest d}
    (hf : ∀ j, tsupport (f j : Vec d → ℝ) ⊆ Metric.closedBall 0 R) :
    gridLimitField a R f =ᵐ[volume]
      gradient (constantCoefficientPotential a fun y k => f k y) := by
  have hPf := isHelmholtzProjection_gradient_constantCoefficientPotential hd hsym ha
    (contDiff_testField f) (hasCompactSupport_testField f)
  have h0 : IsHelmholtzProjection a 0 0 := by
    simpa using isHelmholtzProjection_smul hPf 0
  have hP : ∀ (z : Fin d → ℤ) (j : Fin d), IsHelmholtzProjection a
      (fun x k => (Pi.single j (gridPieceCLM z (f j)) : Fin d → NoiseTest d) k (x + -gridCenter z))
      (fun x => gradient (constantCoefficientPotential a
        fun y k => (Pi.single j (gridPieceCLM z (f j)) : Fin d → NoiseTest d) k y)
          (x + -gridCenter z)) := fun z j =>
    isHelmholtzProjection_comp_add_right
      (isHelmholtzProjection_gradient_constantCoefficientPotential hd hsym ha
        (contDiff_testField _) (hasCompactSupport_testField _)) _
  have hsum := isHelmholtzProjection_finset_sum (gridBox R)
    (fun z _ => isHelmholtzProjection_finset_sum Finset.univ (fun j _ => hP z j) h0) h0
  have e : (∑ z ∈ gridBox R, ∑ j, fun x k =>
      (Pi.single j (gridPieceCLM z (f j)) : Fin d → NoiseTest d) k (x + -gridCenter z)) =
      fun y k => f k y := by
    funext x k
    simp only [Finset.sum_apply, single_noiseTest_apply]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact sum_gridBox_gridPieceCLM hd (hf k) x
  rw [e] at hsum
  exact ae_eq_of_isHelmholtzProjection hd hsym ha hsum hPf

/-- The stage tests `T_k = Σ_z Σ_j τ_{p_z}(χ_{r_k} P_ā(ψ f_j(· + p_z) e_j))`. -/
def gridStageTest (k : ℕ) (R : ℝ) (f : Fin d → NoiseTest d) : Fin d → NoiseTest d :=
  ∑ z ∈ gridBox R, ∑ j, fun i => translateNoiseTest (-gridCenter z)
    (cutoffProjection hd hsym ha (dyadicRadius_pos k) (Pi.single j (gridPieceCLM z (f j))) i)

theorem gridStageTest_apply (k : ℕ) (R : ℝ) (f : Fin d → NoiseTest d) (i : Fin d) (x : Vec d) :
    gridStageTest hd hsym ha k R f i x = ∑ z ∈ gridBox R, ∑ j,
      euclideanCutoff (dyadicRadius k) (x + -gridCenter z) * coordinateDerivative i
        (constantCoefficientPotential a
          fun y k => (Pi.single j (gridPieceCLM z (f j)) : Fin d → NoiseTest d) k y)
        (x + -gridCenter z) := by
  simp only [gridStageTest, Finset.sum_apply, noiseTest_sum_apply', translateNoiseTest_apply,
    cutoffProjection_apply]

include hd hsym ha in
/-- **`T_k → P_ā f` in `L²`.** -/
theorem tendsto_eLpNorm_gridStageTest_sub {R : ℝ} {f : Fin d → NoiseTest d}
    (hf : ∀ j, tsupport (f j : Vec d → ℝ) ⊆ Metric.closedBall 0 R) (i : Fin d) :
    Tendsto (fun k => eLpNorm (fun x => gridStageTest hd hsym ha k R f i x -
      gradient (constantCoefficientPotential a fun y k => f k y) x i) 2 volume) atTop (𝓝 0) := by
  set h : (Fin d → ℤ) → Fin d → Vec d → ℝ := fun z j => coordinateDerivative i
    (constantCoefficientPotential a
      fun y k => (Pi.single j (gridPieceCLM z (f j)) : Fin d → NoiseTest d) k y) with hh
  have hmem : ∀ z j, MemLp (h z j) 2 volume := fun z j =>
    memLp_pi_iff.1 (memLp_gradient_constantCoefficientPotential hd hsym ha
      (contDiff_testField _) (hasCompactSupport_testField _)) i
  set D : ℕ → (Fin d → ℤ) → Fin d → Vec d → ℝ := fun k z j y =>
    euclideanCutoff (dyadicRadius k) y * h z j y - h z j y with hD
  have hDm : ∀ k z j, AEStronglyMeasurable (D k z j) volume := fun k z j =>
    (((contDiff_euclideanCutoff _).continuous.aestronglyMeasurable).mul
      (hmem z j).aestronglyMeasurable).sub (hmem z j).aestronglyMeasurable
  have hL := gridLimitField_ae_eq hd hsym ha hf
  have e1 : ∀ k, eLpNorm (fun x => gridStageTest hd hsym ha k R f i x -
      gradient (constantCoefficientPotential a fun y k => f k y) x i) 2 volume =
      eLpNorm (∑ z ∈ gridBox R, ∑ j, fun x => D k z j (x + -gridCenter z)) 2 volume := fun k => by
    refine eLpNorm_congr_ae ?_
    filter_upwards [hL] with x hx
    rw [← hx]
    simp only [gridStageTest_apply, gridLimitField, Finset.sum_apply, hD, hh, gradient,
      ← Finset.sum_sub_distrib]
  have hb : ∀ k, eLpNorm (∑ z ∈ gridBox R, ∑ j, fun x => D k z j (x + -gridCenter z)) 2 volume ≤
      ∑ z ∈ gridBox R, ∑ j, eLpNorm (D k z j) 2 volume := fun k => by
    refine (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun z _ => ?_)
    refine (eLpNorm_sum_le one_le_two).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    have := eLpNorm_comp_measurePreserving (p := 2) (hDm k z j)
      (measurePreserving_add_right volume (-gridCenter z))
    simpa only [Function.comp_def] using this
  have hlim : Tendsto (fun k => ∑ z ∈ gridBox R, ∑ j, eLpNorm (D k z j) 2 volume) atTop (𝓝 0) := by
    have := tendsto_finsetSum (gridBox R) fun z _ => tendsto_finsetSum Finset.univ fun j _ =>
      tendsto_eLpNorm_euclideanCutoff_mul_sub (hmem z j)
    simpa only [Finset.sum_const_zero] using this
  simp only [e1]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) hb

include hd hsym ha in
/-- **The variances converge**: `∫ T_k · Q T_k → ∫ P_ā f · Q P_ā f`. -/
theorem tendsto_vecTestVariance_gridStageTest (Q : Mat d) {R : ℝ} {f : Fin d → NoiseTest d}
    (hf : ∀ j, tsupport (f j : Vec d → ℝ) ⊆ Metric.closedBall 0 R) :
    Tendsto (fun k => vecTestVariance Q (gridStageTest hd hsym ha k R f)) atTop
      (𝓝 (∫ x, dot (gradient (constantCoefficientPotential a fun y k => f k y) x)
        (Q.mulVec (gradient (constantCoefficientPotential a fun y k => f k y) x)))) := by
  have hG := memLp_gradient_constantCoefficientPotential hd hsym ha
    (contDiff_testField f) (hasCompactSupport_testField f)
  have hGi : ∀ i, MemLp (fun x => gradient (constantCoefficientPotential a
      fun y k => f k y) x i) 2 volume := fun i => memLp_pi_iff.1 hG i
  simp only [vecTestVariance_eq_sum]
  rw [integral_dot_mulVec_eq_sum Q hGi]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun l _ => Tendsto.const_mul _ ?_
  exact tendsto_integral_mul_of_eLpNorm_sub₂ (fun k => memLp_noiseTest _)
    (fun k => memLp_noiseTest _) (hGi i) (hGi l) (tendsto_eLpNorm_gridStageTest_sub hd hsym ha hf i)
    (tendsto_eLpNorm_gridStageTest_sub hd hsym ha hf l)

end Field

/-! ## Almost sure limits of centred Gaussians -/

/-- **An almost sure limit of centred Gaussians whose variances converge is the centred Gaussian
of the limit variance** (dominated convergence of the characteristic functions). -/
theorem map_eq_gaussianReal_of_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {Z : ℕ → Ω → ℝ} (hY : Measurable Y)
    (hZ : ∀ k, Measurable (Z k)) {v : ℕ → ℝ≥0} {v₀ : ℝ≥0}
    (hlaw : ∀ k, P.map (Z k) = gaussianReal 0 (v k)) (hv : Tendsto v atTop (𝓝 v₀))
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun k => Z k ω) atTop (𝓝 (Y ω))) :
    P.map Y = gaussianReal 0 v₀ := by
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hc : Continuous fun x : ℝ => Complex.exp (t * x * Complex.I) := by fun_prop
  have key : ∀ {X : Ω → ℝ}, Measurable X →
      charFun (P.map X) t = ∫ ω, Complex.exp (t * X ω * Complex.I) ∂P := fun hX => by
    rw [charFun_apply_real, integral_map hX.aemeasurable hc.aestronglyMeasurable]
  have hlim : Tendsto (fun k => ∫ ω, Complex.exp (t * Z k ω * Complex.I) ∂P) atTop
      (𝓝 (∫ ω, Complex.exp (t * Y ω * Complex.I) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun k => (hc.measurable.comp (hZ k)).aestronglyMeasurable) (integrable_const 1)
      (fun k => Eventually.of_forall fun ω => le_of_eq ?_)
      (hconv.mono fun ω h => (hc.tendsto _).comp h)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hcont : Continuous fun s : ℝ≥0 => charFun (gaussianReal 0 s) t := by
    simp only [charFun_gaussianReal]
    fun_prop
  have hlim2 : Tendsto (fun k => ∫ ω, Complex.exp (t * Z k ω * Complex.I) ∂P) atTop
      (𝓝 (charFun (gaussianReal 0 v₀) t)) :=
    ((hcont.tendsto v₀).comp hv).congr fun k => by
      simp only [Function.comp_apply]
      rw [← hlaw k, key (hZ k)]
  rw [key hY]
  exact tendsto_nhds_unique hlim hlim2

/-! ## Countable dense families of vector tests -/

private theorem tendsto_of_tendsto_structureMap {K : TopologicalSpace.Compacts (Vec d)}
    {u : ℕ → ContDiffMapSupportedIn (Vec d) ℝ (⊤ : ℕ∞) K}
    {g : ContDiffMapSupportedIn (Vec d) ℝ (⊤ : ℕ∞) K}
    (h : ∀ i : ℕ, Tendsto (fun k =>
      (ContDiffMapSupportedIn.structureMapCLM ℝ (⊤ : ℕ∞) i (u k)).toContinuousMap) atTop
      (𝓝 (ContDiffMapSupportedIn.structureMapCLM ℝ (⊤ : ℕ∞) i g).toContinuousMap)) :
    Tendsto u atTop (𝓝 g) := by
  rw [(ContDiffMapSupportedIn.isUniformEmbedding_pi_structureMapCLM (𝕜 := ℝ)
    ).toIsUniformInducing.isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  intro i
  simp only [Function.comp_apply, ContinuousLinearMap.pi_apply]
  rw [BoundedContinuousFunction.tendsto_iff_tendstoUniformly]
  have hK := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 (h i)) K
    K.isCompact
  have hz : ∀ (h : ContDiffMapSupportedIn (Vec d) ℝ (⊤ : ℕ∞) K) x, x ∉ (K : Set (Vec d)) →
      ContDiffMapSupportedIn.structureMapCLM ℝ (⊤ : ℕ∞) i h x = 0 := fun h x hx => by
    rw [ContDiffMapSupportedIn.structureMapCLM_top_apply]
    exact h.iteratedFDeriv_zero_on_compl hx
  rw [← tendstoUniformlyOn_univ]
  intro v hv
  filter_upwards [hK v hv] with k hk x _
  by_cases hx : x ∈ (K : Set (Vec d))
  · exact hk x hx
  · rw [hz _ x hx, hz _ x hx]
    exact refl_mem_uniformity hv

/-- Vector tests supported in a compact `K` are sequentially approximable from a countable
subfamily of any given family (`exists_countable_seq_dense`, componentwise). -/
theorem exists_countable_seq_dense_vec (K : TopologicalSpace.Compacts (Vec d))
    (s : Set (Fin d → ContDiffMapSupportedIn (Vec d) ℝ (⊤ : ℕ∞) K)) :
    ∃ D ⊆ s, D.Countable ∧ ∀ g ∈ s, ∃ u : ℕ → Fin d → ContDiffMapSupportedIn (Vec d) ℝ (⊤ : ℕ∞) K,
      (∀ k, u k ∈ D) ∧ Tendsto u atTop (𝓝 g) := by
  classical
  let Ψ : (Fin d → ContDiffMapSupportedIn (Vec d) ℝ (⊤ : ℕ∞) K) →
      Fin d → ∀ i : ℕ, C(Vec d, ContinuousMultilinearMap ℝ (fun _ : Fin i => Vec d) ℝ) :=
    fun g j i => (ContDiffMapSupportedIn.structureMapCLM ℝ (⊤ : ℕ∞) i (g j)).toContinuousMap
  have : ∀ i : ℕ, FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin i => Vec d) ℝ) :=
    fun i => FiniteDimensional.of_injective (ContinuousMultilinearMap.toMultilinearMapLinear
      (R' := ℝ)) ContinuousMultilinearMap.toMultilinearMap_injective
  obtain ⟨t, htc, hts, hst⟩ := TopologicalSpace.exists_countable_dense_subset (Ψ '' s)
  have hpre : ∀ y ∈ t, ∃ g ∈ s, Ψ g = y := fun y hy => hts hy
  choose! φ hφs hφ using hpre
  refine ⟨φ '' t, ?_, htc.image φ, fun g hg => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hφs y hy
  obtain ⟨v, hvt, hv⟩ := mem_closure_iff_seq_limit.1 (hst ⟨g, hg, rfl⟩)
  refine ⟨fun k => φ (v k), fun k => ⟨v k, hvt k, rfl⟩, ?_⟩
  have hΨ : Tendsto (fun k => Ψ (φ (v k))) atTop (𝓝 (Ψ g)) :=
    (tendsto_congr fun k => hφ _ (hvt k)).2 hv
  refine tendsto_pi_nhds.2 fun j => tendsto_of_tendsto_structureMap fun i => ?_
  exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hΨ j) i

/-! ## The law of the sample on one test -/

/-- **The law of a gradient GFF sample on smooth tests**: a probability measure on vector samples
under which each pairing `∇Ψ(f)` is the centred Gaussian of variance `∫ P_ā f · Q P_ā f`
(`P_ā f = ∇u_f`, `isHelmholtzProjection_gradient_constantCoefficientPotential`). -/
def IsGradientGFFLaw (a Q : Mat d) (μ : Measure (VecNoiseSample d)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ f : Fin d → NoiseTest d,
    μ.map (fun s => vecPairing s f) = gaussianReal 0
      (∫ x, dot (gradient (constantCoefficientPotential a fun y k => f k y) x)
        (Q.mulVec (gradient (constantCoefficientPotential a fun y k => f k y) x))).toNNReal

section Law

variable {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))

include hd hsym ha in
/-- **(5.49) on smooth tests: the sample has the law of `W(P_ā f)`.** For `|Q| ≤ 1`, the law of
the sample `S` of `exists_measurable_gradientSample` is a gradient GFF law: almost surely
`S(f) = lim_k W(T_k)` (`gridStageTest`), each `W(T_k)` is centred Gaussian of variance
`∫ T_k · Q T_k`, and `T_k → P_ā f` in `L²`. -/
theorem exists_isGradientGFFLaw {Q : Mat d} (hQ : Q.PosSemidef) (hQ1 : matrixSize Q ≤ 1) :
    ∃ μ : Measure (VecNoiseSample d), IsGradientGFFLaw a Q μ := by
  set α : ℝ≥0 := ⟨(d : ℝ) / 2 + 1, by positivity⟩
  have hα : (d : ℝ) / 2 < α := by
    change (d : ℝ) / 2 < (d : ℝ) / 2 + 1
    linarith
  obtain ⟨C, -, h⟩ := exists_measurable_gradientSample hd hsym ha α hα
  obtain ⟨P, hP, hlaw, M, S, -, hS, hae⟩ := h hQ hQ1
  refine ⟨P.map S, (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 hP, fun f => ?_⟩
  choose R₀ hR₀ using fun j => exists_tsupport_subset_closedBall (f j)
  set R : ℝ := ∑ j, |R₀ j|
  have hf : ∀ j, tsupport (f j : Vec d → ℝ) ⊆ Metric.closedBall 0 R := fun j =>
    (hR₀ j).trans (Metric.closedBall_subset_closedBall ((le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (R₀ j)) (Finset.mem_univ j))))
  rw [Measure.map_map (measurable_vecPairing f) hS]
  refine map_eq_gaussianReal_of_tendsto ((measurable_vecPairing f).comp hS)
    (fun k => (measurable_vecPairing (gridStageTest hd hsym ha k R f)).comp measurable_fst)
    (v := fun k => (vecTestVariance Q (gridStageTest hd hsym ha k R f)).toNNReal)
    (fun k => ?_) ((continuous_real_toNNReal.tendsto _).comp
      (tendsto_vecTestVariance_gridStageTest hd hsym ha Q hf)) ?_
  · have h1 := hlaw.map_vecPairing hQ (gridStageTest hd hsym ha k R f)
    rwa [Measure.map_map (measurable_vecPairing _) measurable_fst] at h1
  · filter_upwards [hae] with w hw
    obtain ⟨hlim, hSeq⟩ := hw
    have e1 : ((fun s => vecPairing s f) ∘ S) w =
        ∑ j, ∑ z ∈ gridBox R, gridLimit hd hsym ha z j w.1 (f j) := by
      simp only [Function.comp_apply, vecPairing, hSeq]
      exact Finset.sum_congr rfl fun j _ =>
        finsum_eq_sum_of_support_subset _ (support_gridLimit_subset hd hsym ha (hf j) j w.1)
    have e2 : ∀ k, ((fun s => vecPairing s (gridStageTest hd hsym ha k R f)) ∘ Prod.fst) w =
        ∑ j, ∑ z ∈ gridBox R, cutoffGradientField hd hsym ha (dyadicRadius_pos k)
          (shiftSample (gridCenter z) w.1) (Pi.single j (gridPieceCLM z (f j))) := fun k => by
      simp only [Function.comp_apply, gridStageTest, vecPairing_finset_sum]
      rw [Finset.sum_comm]
      rfl
    rw [e1]
    simp only [e2]
    exact tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun z _ => (hlim z j (f j)).1

/-! ### (5.45): the sample is a potential field -/

omit hd hsym ha in
theorem coordLineDeriv_apply (i : Fin d) (g : NoiseTest d) (x : Vec d) :
    coordLineDeriv i g x = coordinateDerivative i g x := by
  rw [coordLineDeriv, TestFunction.lineDerivCLM_apply]
  simp only [le_top, ↓reduceIte]
  exact (g.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv

include hd hsym ha in
/-- `∇·f = 0` gives `P_ā f = ∇u_f = 0`. -/
theorem gradient_constantCoefficientPotential_eq_zero_of_div {f : Fin d → NoiseTest d}
    (hdiv : testDivergence f = 0) :
    gradient (constantCoefficientPotential a fun y k => f k y) = 0 := by
  have hdiv' : ∀ x, ∑ j, coordinateDerivative j (f j : Vec d → ℝ) x = 0 := fun x => by
    have h := congrArg (fun g : NoiseTest d => g x) hdiv
    simpa [testDivergence, noiseTest_sum_apply', coordLineDeriv_apply] using h
  have hz : ∀ y, gradient (0 : Vec d → ℝ) y = 0 := fun y => funext fun i => by
    simp [gradient, coordinateDerivative]
  have h0 : (0 : Vec d → ℝ) = constantCoefficientPotential a fun y k => f k y := by
    refine eq_constantCoefficientPotential hd hsym ha contDiff_const HasCompactSupport.zero
      (contDiff_testField f) (hasCompactSupport_testField f) fun x => ?_
    rw [hdiv' x]
    simp [hz, coordinateDerivative]
  rw [← h0]
  funext x i
  simp [gradient, coordinateDerivative]

include hd hsym ha in
/-- **(5.45) on one test**: for `∇·f = 0`, `∇Ψ(f) = 0` almost surely. -/
theorem IsGradientGFFLaw.ae_eq_zero_of_div {Q : Mat d} {μ : Measure (VecNoiseSample d)}
    (hμ : IsGradientGFFLaw a Q μ) {f : Fin d → NoiseTest d} (hdiv : testDivergence f = 0) :
    ∀ᵐ s ∂μ, vecPairing s f = 0 := by
  have hm := hμ.2 f
  rw [gradient_constantCoefficientPotential_eq_zero_of_div hd hsym ha hdiv] at hm
  simp only [Pi.zero_apply, Matrix.mulVec_zero, dot, mul_zero, Finset.sum_const_zero,
    integral_zero, Real.toNNReal_zero, gaussianReal_zero_var] at hm
  have h : ∀ᵐ y ∂(μ.map fun s => vecPairing s f), y = 0 := by
    rw [hm, ae_dirac_eq]
    exact Filter.eventually_pure.2 rfl
  exact ae_of_ae_map (measurable_vecPairing f).aemeasurable h

include hd hsym ha in
/-- **(5.45), the `pot` of `W^{-α,∞}_{pot,loc}`, on one event**: `∇Ψ(f) = 0` for every smooth `f`
with `∇·f = 0` (countable dense families of the divergence-free tests in each `𝓓_{B̄_n}`).

Filled gap: the print argues (5.45) only for `∇Ψ_r` ("clear from the definition of `P_ā`"); for
the limit field, `P_ā f = 0` gives variance `0` for each divergence-free test, and a countable dense
family of these tests gives one event. -/
theorem IsGradientGFFLaw.ae_forall_eq_zero_of_div {Q : Mat d} {μ : Measure (VecNoiseSample d)}
    (hμ : IsGradientGFFLaw a Q μ) :
    ∀ᵐ s ∂μ, ∀ f : Fin d → NoiseTest d, testDivergence f = 0 → vecPairing s f = 0 := by
  classical
  let K : ℕ → TopologicalSpace.Compacts (Vec d) := fun n =>
    ⟨Metric.closedBall 0 n, isCompact_closedBall 0 n⟩
  have hKΩ : ∀ n, (K n : Set (Vec d)) ⊆ (⊤ : TopologicalSpace.Opens (Vec d)) :=
    fun _ _ _ => trivial
  let ι : ∀ n, ContDiffMapSupportedIn (Vec d) ℝ (⊤ : ℕ∞) (K n) →L[ℝ] NoiseTest d := fun n =>
    TestFunction.ofSupportedInCLM ℝ (n := (⊤ : ℕ∞)) (F := ℝ) (hKΩ n)
  let s : ∀ n, Set (Fin d → ContDiffMapSupportedIn (Vec d) ℝ (⊤ : ℕ∞) (K n)) := fun n =>
    {g | testDivergence (fun j => ι n (g j)) = 0}
  choose D hDs hDc hD using fun n => exists_countable_seq_dense_vec (K n) (s n)
  have h := ae_all_iff.2 fun n => (ae_ball_iff (hDc n)).2 fun g hg =>
    hμ.ae_eq_zero_of_div hd hsym ha (f := fun j => ι n (g j)) (hDs n hg)
  filter_upwards [h] with w hw f hf
  choose R₀ hR₀ using fun j => exists_tsupport_subset_closedBall (f j)
  set n : ℕ := ⌈∑ j, |R₀ j|⌉₊
  have hsupp : ∀ j, Function.support (f j : Vec d → ℝ) ⊆ K n := fun j x hx => by
    have h1 := hR₀ j (subset_tsupport _ hx)
    rw [mem_closedBall_zero_iff] at h1
    change x ∈ Metric.closedBall (0 : Vec d) n
    rw [mem_closedBall_zero_iff]
    refine h1.trans ((le_abs_self _).trans ((Finset.single_le_sum
      (fun j _ => abs_nonneg (R₀ j)) (Finset.mem_univ j)).trans (Nat.le_ceil _)))
  let g : Fin d → ContDiffMapSupportedIn (Vec d) ℝ (⊤ : ℕ∞) (K n) := fun j =>
    ContDiffMapSupportedIn.of_support_subset (f j).contDiff (hsupp j)
  have hg : (fun j => ι n (g j)) = f := funext fun j => TestFunction.ext fun x => rfl
  obtain ⟨u, huD, hu⟩ := hD n g (by change testDivergence _ = 0; rw [hg]; exact hf)
  have hcont : Continuous fun g' : Fin d → ContDiffMapSupportedIn (Vec d) ℝ (⊤ : ℕ∞) (K n) =>
      vecPairing w (fun j => ι n (g' j)) := by
    unfold vecPairing
    exact continuous_finsetSum _ fun i _ =>
      (w i).continuous.comp ((ι n).continuous.comp (continuous_apply i))
  have hlim := (hcont.tendsto g).comp hu
  rw [← hg]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k => (hw n (u k) (huD k)).symm)

end Law

end QSH.WhiteNoise
