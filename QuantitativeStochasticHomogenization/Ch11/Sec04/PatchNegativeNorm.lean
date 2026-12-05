import QuantitativeStochasticHomogenization.Ch11.Sec04.HatPairing
import QuantitativeStochasticHomogenization.Ch11.Sec04.PatchOverlap
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleIdentity
import QuantitativeStochasticHomogenization.Ch03.Sec03.KernelSmoothing
import QuantitativeStochasticHomogenization.Ch03.Sec03.TestMollification
import QuantitativeStochasticHomogenization.Ch02.Sec01.DualEnergy

/-!
# The `Ĥ⁻¹` norm of a sum of cut-off patch fields

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, proof of Theorem 11.10, Steps 7–8.

* `H1.cutoff_mul_of_tsupport_subset`: a smooth compactly supported cutoff times an `H¹(U)`
  function lies in `H¹(Q)` for every `Q`, with the product-rule gradient.
* `vectorHatNegativeSobolevNorm_finsetSum_smul_le`: the `Ĥ⁻¹(U)` norm of a sum of cut-off patch
  fields `Σₙ θₙ Fₙ` is controlled by the `Ĥ⁻¹(Qₙ)` norms of the fields `Fₙ` on the patches.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem memLp_of_forall_notMem_eq_zero {E : Type*} [NormedAddCommGroup E]
    {Q : Set (Vec d)} (hQ : MeasurableSet Q) {f : Vec d → E} {p : ENNReal}
    (h : MemLp f p (volume.restrict Q)) (h0 : ∀ x, x ∉ Q → f x = 0) : MemLp f p volume := by
  have e : f = Q.indicator f := by
    funext x
    by_cases hx : x ∈ Q
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, h0 x hx]
  rw [e]
  exact (memLp_indicator_iff_restrict hQ).2 h

/-- **Cutoff products are `H¹` on any set**: if `v ∈ H¹(U)` and `θ` is smooth with compact
support in `U`, then `θ v ∈ H¹(Q)` with gradient `θ ∇v + v ∇θ`, for every set `Q`. -/
theorem H1.cutoff_mul_of_tsupport_subset {U Q : Set (Vec d)} (hU : IsOpen U)
    {v : Vec d → ℝ} {g : Vec d → Vec d} (hv : H1 U v g) {θ : Vec d → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) (hθU : tsupport θ ⊆ U) :
    H1 Q (fun x => θ x * v x) (fun x => θ x • g x + v x • gradient θ x) := by
  obtain ⟨hv2, hg2, hw⟩ := hv
  have hUm := hU.measurableSet
  have hθd : Differentiable ℝ θ := hθ.differentiable (by simp)
  have hθ0 : ∀ x, x ∉ tsupport θ → θ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hdθ0 : ∀ x, x ∉ tsupport θ → ∀ i, coordinateDerivative i θ x = 0 := fun x hx i =>
    coordinateDerivative_eq_zero_of_notMem_tsupport hx i
  have hwU : MemLp (fun x => θ x * v x) 2 (volume.restrict U) :=
    TwoScale.memLp_continuous_mul hθ.continuous hθc hv2
  have hwV : MemLp (fun x => θ x * v x) 2 volume :=
    memLp_of_forall_notMem_eq_zero hUm hwU fun x hx => by
      rw [hθ0 x fun h => hx (hθU h), zero_mul]
  have hgU : ∀ i, MemLp (fun x => (θ x • g x + v x • gradient θ x) i) 2 (volume.restrict U) := by
    intro i
    have h1 := TwoScale.memLp_continuous_mul hθ.continuous hθc (MemLp.eval hg2 i)
    have h2 := TwoScale.memLp_continuous_mul (TwoScale.continuous_gradient_apply hθ i)
      (TwoScale.hasCompactSupport_gradient_apply hθc i) hv2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine h1.add (MemLp.ae_eq (Filter.Eventually.of_forall fun x => ?_) h2)
    simp only [gradient]
    ring
  have hgV : ∀ i, MemLp (fun x => (θ x • g x + v x • gradient θ x) i) 2 volume := fun i =>
    memLp_of_forall_notMem_eq_zero hUm (hgU i) fun x hx => by
      have hx' : x ∉ tsupport θ := fun h => hx (hθU h)
      simp [hθ0 x hx', gradient, hdθ0 x hx']
  refine ⟨hwV.restrict Q, memLp_pi_iff.mpr fun i => (hgV i).restrict Q, fun i => ⟨?_, ?_, ?_⟩⟩
  · exact (hwV.locallyIntegrable one_le_two).locallyIntegrableOn Q
  · exact ((hgV i).locallyIntegrable one_le_two).locallyIntegrableOn Q
  · intro ψ hψ
    have hφ : IsSpatialTest U (fun x => θ x * ψ x) :=
      ⟨hθ.mul hψ.1, hψ.2.1.mul_left, tsupport_mul_subset_left.trans hθU⟩
    have hψd : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
    have hmul : ∀ x, coordinateDerivative i (fun y => θ y * ψ y) x =
        ψ x * coordinateDerivative i θ x + θ x * coordinateDerivative i ψ x := fun x => by
      have := congrFun (TwoScale.gradient_mul_of_differentiable hθd hψd x) i
      simpa [gradient] using this
    have hA := (hw i).2.2 _ hφ
    have hdφ : Continuous (fun x => coordinateDerivative i (fun y => θ y * ψ y) x) :=
      TwoScale.continuous_gradient_apply hφ.1 i
    have hdφc : HasCompactSupport (fun x => coordinateDerivative i (fun y => θ y * ψ y) x) :=
      TwoScale.hasCompactSupport_gradient_apply hφ.2.1 i
    have hA1 : Integrable (fun x => v x * coordinateDerivative i (fun y => θ y * ψ y) x)
        (volume.restrict U) :=
      integrable_mul_of_memLp_two hv2 (hdφ.memLp_of_hasCompactSupport hdφc |>.restrict U)
    have hA2 : Integrable (fun x => g x i * (θ x * ψ x)) (volume.restrict U) :=
      integrable_mul_of_memLp_two (MemLp.eval hg2 i)
        ((hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1).restrict U)
    have hE1 : Integrable (fun x => θ x * v x * coordinateDerivative i ψ x)
        (volume.restrict Q) :=
      integrable_mul_of_memLp_two (hwV.restrict Q)
        ((TwoScale.continuous_gradient_apply hψ.1 i).memLp_of_hasCompactSupport
          (TwoScale.hasCompactSupport_gradient_apply hψ.2.1 i) |>.restrict Q)
    have hE2 : Integrable (fun x => (θ x • g x + v x • gradient θ x) i * ψ x)
        (volume.restrict Q) :=
      integrable_mul_of_memLp_two ((hgV i).restrict Q)
        ((hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1).restrict Q)
    have hpt : ∀ x, v x * coordinateDerivative i (fun y => θ y * ψ y) x + g x i * (θ x * ψ x) =
        θ x * v x * coordinateDerivative i ψ x +
          (θ x • g x + v x • gradient θ x) i * ψ x := fun x => by
      rw [hmul x]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gradient]
      ring
    have hz : ∀ x, x ∉ tsupport θ →
        θ x * v x * coordinateDerivative i ψ x +
          (θ x • g x + v x • gradient θ x) i * ψ x = 0 := fun x hx => by
      simp [hθ0 x hx, gradient, hdθ0 x hx]
    have h1 : ∫ x in U, (v x * coordinateDerivative i (fun y => θ y * ψ y) x +
        g x i * (θ x * ψ x)) = 0 := by
      rw [integral_add hA1 hA2, hA]
      ring
    have h2 : ∫ x, (θ x * v x * coordinateDerivative i ψ x +
        (θ x • g x + v x • gradient θ x) i * ψ x) = 0 := by
      rw [← h1, setIntegral_eq_integral_of_forall_compl_eq_zero]
      · exact integral_congr_ae (Filter.Eventually.of_forall fun x => (hpt x).symm)
      · intro x hx
        rw [hpt x]
        exact hz x fun h => hx (hθU h)
    have h3 : ∫ x in Q, (θ x * v x * coordinateDerivative i ψ x +
        (θ x • g x + v x • gradient θ x) i * ψ x) = 0 := by
      rw [← h2, setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      have hx' : x ∉ tsupport ψ := fun h => hx (hψ.2.2 h)
      simp [image_eq_zero_of_notMem_tsupport hx',
        coordinateDerivative_eq_zero_of_notMem_tsupport hx' i]
    rw [integral_add hE1 hE2] at h3
    linarith

/-! ## Estimates for the cutoff products -/

private theorem gradient_eq_zero_of_eq_zero_of_nonneg {θ : Vec d → ℝ}
    (h0 : ∀ x, 0 ≤ θ x) {x : Vec d} (hx : θ x = 0) :
    gradient θ x = 0 := by
  have hmin : IsLocalMin θ x := Filter.Eventually.of_forall fun y => by rw [hx]; exact h0 y
  have h := hmin.fderiv_eq_zero
  funext i
  simp [gradient, coordinateDerivative, h]

/-- The squared Euclidean norm of a gradient is at most `d * B ^ 2` when every partial
derivative is bounded by `B` in absolute value. -/
theorem euclideanSq_gradient_le {θ : Vec d → ℝ} {B : ℝ} (x : Vec d)
    (h : ∀ i, |coordinateDerivative i θ x| ≤ B) : euclideanSq (gradient θ x) ≤ d * B ^ 2 := by
  calc euclideanSq (gradient θ x) = ∑ i, (coordinateDerivative i θ x) ^ 2 := by
        simp [euclideanSq, dot, gradient, sq]
    _ ≤ ∑ _i : Fin d, B ^ 2 := Finset.sum_le_sum fun i _ => by
        have h1 := h i
        have h2 := abs_nonneg (coordinateDerivative i θ x)
        nlinarith [sq_abs (coordinateDerivative i θ x)]
    _ = d * B ^ 2 := by simp

/-- **Minkowski inequality** for vector fields in `L²` with the squared Euclidean norm. -/
theorem sqrt_integral_euclideanSq_add_le {μ : Measure (Vec d)} {a b : Vec d → Vec d}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    Real.sqrt (∫ x, euclideanSq (a x + b x) ∂μ) ≤
      Real.sqrt (∫ x, euclideanSq (a x) ∂μ) + Real.sqrt (∫ x, euclideanSq (b x) ∂μ) := by
  have hai : ∀ i, MemLp (fun x => a x i) 2 μ := fun i => MemLp.eval ha i
  have hbi : ∀ i, MemLp (fun x => b x i) 2 μ := fun i => MemLp.eval hb i
  have hab : Integrable (fun x => ∑ i, a x i * b x i) μ :=
    integrable_finsetSum _ fun i _ => integrable_mul_of_memLp_two (hai i) (hbi i)
  have e : ∀ x, euclideanSq (a x + b x) =
      euclideanSq (a x) + 2 * (∑ i, a x i * b x i) + euclideanSq (b x) := by
    intro x
    simp only [euclideanSq, dot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hA := integrable_euclideanSq_of_memLp ha
  have hB := integrable_euclideanSq_of_memLp hb
  have hint : ∫ x, euclideanSq (a x + b x) ∂μ = ∫ x, euclideanSq (a x) ∂μ +
      2 * ∫ x, (∑ i, a x i * b x i) ∂μ + ∫ x, euclideanSq (b x) ∂μ := by
    simp_rw [e]
    have hAB : Integrable (fun x => euclideanSq (a x) + 2 * ∑ i, a x i * b x i) μ :=
      hA.add (hab.const_mul 2)
    rw [integral_add hAB hB, integral_add hA (hab.const_mul 2), integral_const_mul]
  have hSA : ∫ x, euclideanSq (a x) ∂μ = ∑ i, ∫ x, a x i ^ 2 ∂μ := by
    simp only [euclideanSq, dot, ← sq]
    exact integral_finsetSum _ fun i _ => (hai i).integrable_sq
  have hSB : ∫ x, euclideanSq (b x) ∂μ = ∑ i, ∫ x, b x i ^ 2 ∂μ := by
    simp only [euclideanSq, dot, ← sq]
    exact integral_finsetSum _ fun i _ => (hbi i).integrable_sq
  have hcs : ∫ x, (∑ i, a x i * b x i) ∂μ ≤
      Real.sqrt (∫ x, euclideanSq (a x) ∂μ) * Real.sqrt (∫ x, euclideanSq (b x) ∂μ) := by
    rw [integral_finsetSum _ fun i _ => integrable_mul_of_memLp_two (hai i) (hbi i)]
    calc ∑ i, ∫ x, a x i * b x i ∂μ
        ≤ ∑ i, Real.sqrt (∫ x, a x i ^ 2 ∂μ) * Real.sqrt (∫ x, b x i ^ 2 ∂μ) :=
          Finset.sum_le_sum fun i _ =>
            (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt (hai i) (hbi i))
      _ ≤ Real.sqrt (∑ i, Real.sqrt (∫ x, a x i ^ 2 ∂μ) ^ 2) *
          Real.sqrt (∑ i, Real.sqrt (∫ x, b x i ^ 2 ∂μ) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = _ := by
          rw [hSA, hSB]
          congr 2
          · exact Finset.sum_congr rfl fun i _ =>
              Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)
          · exact Finset.sum_congr rfl fun i _ =>
              Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)
  have hA0 : 0 ≤ ∫ x, euclideanSq (a x) ∂μ := integral_nonneg fun x => euclideanSq_nonneg _
  have hB0 : 0 ≤ ∫ x, euclideanSq (b x) ∂μ := integral_nonneg fun x => euclideanSq_nonneg _
  rw [hint]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt hA0, Real.sq_sqrt hB0]

/-- The normalized `H¹(Q)` norm of a cutoff product is controlled by the `L²` norms of the
function and its gradient on the set where the cutoff does not vanish. -/
private theorem h1Norm_cutoff_mul_le {U Q : Set (Vec d)} {v : Vec d → ℝ} {g : Vec d → Vec d}
    (hv2 : MemLp v 2 (volume.restrict U)) (hg2 : MemLp g 2 (volume.restrict U))
    {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (hθQ : tsupport θ ⊆ Q ∩ U) (hθ01 : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1) {B : ℝ} (hB : 0 ≤ B)
    (hθ1 : ∀ i x, |coordinateDerivative i θ x| ≤ B)
    (hQB : (volume Q).toReal ^ ((-1 : ℝ) / d) ≤ B) :
    h1Norm Q (fun x => θ x * v x) (fun x => θ x • g x + v x • gradient θ x) ≤
      Real.sqrt (volume Q).toReal⁻¹ * ((B + Real.sqrt d * B) *
        Real.sqrt (∫ x in U, (Function.support θ).indicator (fun y => v y ^ 2) x) +
        Real.sqrt (∫ x in U, (Function.support θ).indicator (fun y => euclideanSq (g y)) x)) := by
  have hQU : tsupport θ ⊆ U := hθQ.trans inter_subset_right
  have hQQ : tsupport θ ⊆ Q := hθQ.trans inter_subset_left
  have hθ0 : ∀ x, x ∉ tsupport θ → θ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hdθ0 : ∀ x, x ∉ tsupport θ → gradient θ x = 0 := fun x hx =>
    gradient_eq_zero_of_notMem_tsupport' hx
  have hsm : MeasurableSet (Function.support θ) :=
    measurableSet_support hθ.continuous.measurable
  have hia : Integrable ((Function.support θ).indicator fun y => v y ^ 2) (volume.restrict U) :=
    hv2.integrable_sq.indicator hsm
  have hig : Integrable ((Function.support θ).indicator fun y => euclideanSq (g y))
      (volume.restrict U) := (integrable_euclideanSq_of_memLp hg2).indicator hsm
  set aU := ∫ x in U, (Function.support θ).indicator (fun y => v y ^ 2) x with haU
  set gU := ∫ x in U, (Function.support θ).indicator (fun y => euclideanSq (g y)) x with hgU
  have haU0 : 0 ≤ aU := integral_nonneg fun x => Set.indicator_nonneg (fun y _ => sq_nonneg _) x
  have hm0 : 0 ≤ (volume Q).toReal⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  -- the scalar part
  have hpt1 : ∀ x, (θ x * v x) ^ 2 ≤ (Function.support θ).indicator (fun y => v y ^ 2) x := by
    intro x
    by_cases h : θ x = 0
    · have hx : x ∉ Function.support θ := fun hx => hx h
      rw [Set.indicator_of_notMem hx, h]
      simp
    · rw [Set.indicator_of_mem (show x ∈ Function.support θ from h), mul_pow]
      have h1 : θ x ^ 2 ≤ 1 := by nlinarith [(hθ01 x).1, (hθ01 x).2]
      nlinarith [sq_nonneg (v x)]
  have hX : ∫ x in Q, (θ x * v x) ^ 2 ≤ aU := by
    have e1 : ∫ x in Q, (θ x * v x) ^ 2 = ∫ x in U, (θ x * v x) ^ 2 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q),
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)]
      · intro x hx
        rw [hθ0 x fun h => hx (hQU h)]
        simp
      · intro x hx
        rw [hθ0 x fun h => hx (hQQ h)]
        simp
    rw [e1]
    exact integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) hia (ae_of_all _ hpt1)
  have hsc : scalarRms volume Q (fun x => θ x * v x) ≤
      Real.sqrt (volume Q).toReal⁻¹ * Real.sqrt aU := by
    unfold scalarRms
    rw [setAverage_eq, smul_eq_mul, measureReal_def, ← Real.sqrt_mul hm0]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hX hm0)
  -- the gradient part
  have hamem : MemLp (fun x => θ x • g x) 2 (volume.restrict U) :=
    memLp_pi_iff.2 fun i => by
      simpa using TwoScale.memLp_continuous_mul hθ.continuous hθc (MemLp.eval hg2 i)
  have hbmem : MemLp (fun x => v x • gradient θ x) 2 (volume.restrict U) :=
    memLp_pi_iff.2 fun i => by
      have h2 := TwoScale.memLp_continuous_mul (TwoScale.continuous_gradient_apply hθ i)
        (TwoScale.hasCompactSupport_gradient_apply hθc i) hv2
      simp only [Pi.smul_apply, smul_eq_mul]
      exact MemLp.ae_eq (Filter.Eventually.of_forall fun x => mul_comm _ _) h2
  have hpa : ∀ x, euclideanSq (θ x • g x) ≤
      (Function.support θ).indicator (fun y => euclideanSq (g y)) x := by
    intro x
    by_cases h : θ x = 0
    · have hx : x ∉ Function.support θ := fun hx => hx h
      rw [Set.indicator_of_notMem hx, h]
      simp [euclideanSq, dot]
    · rw [Set.indicator_of_mem (show x ∈ Function.support θ from h), euclideanSq_smul_eq_sq_mul]
      have h1 : θ x ^ 2 ≤ 1 := by nlinarith [(hθ01 x).1, (hθ01 x).2]
      nlinarith [euclideanSq_nonneg (g x)]
  have hpb : ∀ x, euclideanSq (v x • gradient θ x) ≤
      d * B ^ 2 * (Function.support θ).indicator (fun y => v y ^ 2) x := by
    intro x
    by_cases h : θ x = 0
    · have hx : x ∉ Function.support θ := fun hx => hx h
      rw [Set.indicator_of_notMem hx, gradient_eq_zero_of_eq_zero_of_nonneg
        (fun y => (hθ01 y).1) h]
      simp [euclideanSq, dot]
    · rw [Set.indicator_of_mem (show x ∈ Function.support θ from h), euclideanSq_smul_eq_sq_mul]
      have h1 := euclideanSq_gradient_le (θ := θ) (B := B) x fun i => hθ1 i x
      nlinarith [sq_nonneg (v x)]
  have hga : ∫ x in U, euclideanSq (θ x • g x) ≤ gU :=
    integral_mono_of_nonneg (ae_of_all _ fun x => euclideanSq_nonneg _) hig (ae_of_all _ hpa)
  have hgb : ∫ x in U, euclideanSq (v x • gradient θ x) ≤ d * B ^ 2 * aU := by
    have := integral_mono_of_nonneg (μ := volume.restrict U)
      (ae_of_all _ fun x => euclideanSq_nonneg (v x • gradient θ x)) (hia.const_mul (d * B ^ 2))
      (ae_of_all _ hpb)
    rwa [integral_const_mul] at this
  have hmink : Real.sqrt (∫ x in U, euclideanSq (θ x • g x + v x • gradient θ x)) ≤
      Real.sqrt gU + Real.sqrt d * B * Real.sqrt aU := by
    refine (sqrt_integral_euclideanSq_add_le hamem hbmem).trans ?_
    refine add_le_add (Real.sqrt_le_sqrt hga) ?_
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), Real.sq_sqrt haU0]
    exact hgb
  have hvec : vectorRms volume Q (fun x => θ x • g x + v x • gradient θ x) ≤
      Real.sqrt (volume Q).toReal⁻¹ * (Real.sqrt gU + Real.sqrt d * B * Real.sqrt aU) := by
    have e2 : ∫ x in Q, euclideanSq (θ x • g x + v x • gradient θ x) =
        ∫ x in U, euclideanSq (θ x • g x + v x • gradient θ x) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q),
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)]
      · intro x hx
        have hx' : x ∉ tsupport θ := fun h => hx (hQU h)
        simp [hθ0 x hx', hdθ0 x hx', euclideanSq, dot]
      · intro x hx
        have hx' : x ∉ tsupport θ := fun h => hx (hQQ h)
        simp [hθ0 x hx', hdθ0 x hx', euclideanSq, dot]
    unfold vectorRms
    rw [setAverage_eq, smul_eq_mul, measureReal_def, e2, Real.sqrt_mul hm0]
    exact mul_le_mul_of_nonneg_left hmink (Real.sqrt_nonneg _)
  unfold h1Norm
  calc (volume Q).toReal ^ ((-1 : ℝ) / d) * scalarRms volume Q (fun x => θ x * v x) +
      vectorRms volume Q (fun x => θ x • g x + v x • gradient θ x)
      ≤ B * (Real.sqrt (volume Q).toReal⁻¹ * Real.sqrt aU) +
        Real.sqrt (volume Q).toReal⁻¹ * (Real.sqrt gU + Real.sqrt d * B * Real.sqrt aU) :=
        add_le_add (mul_le_mul hQB hsc (scalarRms_nonneg _ _) hB) hvec
    _ = Real.sqrt (volume Q).toReal⁻¹ *
        ((B + Real.sqrt d * B) * Real.sqrt aU + Real.sqrt gU) := by ring

/-- At most `N` of the cutoffs are nonzero at each point, so the sum of the indicators of their
supports weighted by a nonnegative function is at most `N` times the function. -/
private theorem sum_indicator_support_le {ι : Type*} (S : Finset ι) {θ : ι → Vec d → ℝ} {N : ℕ}
    (hN : ∀ x, (S.filter (fun n => θ n x ≠ 0)).card ≤ N) {f : Vec d → ℝ} (hf : ∀ x, 0 ≤ f x)
    (x : Vec d) : ∑ n ∈ S, (Function.support (θ n)).indicator f x ≤ N * f x := by
  classical
  have h : ∑ n ∈ S, (Function.support (θ n)).indicator f x =
      ∑ n ∈ S.filter (fun n => θ n x ≠ 0), f x := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun n _ => by
      by_cases h : θ n x = 0
      · simp [Set.indicator, h]
      · simp [Set.indicator, h]
  rw [h, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN x) (hf x)

private theorem h1Norm_nonneg' {U : Set (Vec d)} (u : Vec d → ℝ) (g : Vec d → Vec d) :
    0 ≤ h1Norm U u g :=
  add_nonneg (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (scalarRms_nonneg U u))
    (Real.sqrt_nonneg _)

/-- Algebraic identity `m * (c * (√m⁻¹ * X)) = √m * c * X` for `0 < m`. -/
theorem mul_mul_inv_sqrt (m c X : ℝ) (hm : 0 < m) :
    m * (c * ((Real.sqrt m)⁻¹ * X)) = Real.sqrt m * c * X := by
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  calc m * (c * ((Real.sqrt m)⁻¹ * X))
      = (Real.sqrt m * Real.sqrt m) * (c * ((Real.sqrt m)⁻¹ * X)) := by
        rw [Real.mul_self_sqrt hm.le]
    _ = Real.sqrt m * c * X := by field_simp

/-- Cauchy–Schwarz for a sum of the form `∑ r n * c n * (α * a n + g n)` with `0 ≤ α`. -/
theorem sum_mul_add_le {ι : Type*} (S : Finset ι) (r c a g : ι → ℝ) {α : ℝ}
    (hα : 0 ≤ α) : ∑ n ∈ S, r n * c n * (α * a n + g n) ≤
      Real.sqrt (∑ n ∈ S, (r n * c n) ^ 2) *
        (α * Real.sqrt (∑ n ∈ S, a n ^ 2) + Real.sqrt (∑ n ∈ S, g n ^ 2)) := by
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt S (fun n => r n * c n) a
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt S (fun n => r n * c n) g
  have e : ∑ n ∈ S, r n * c n * (α * a n + g n) =
      α * ∑ n ∈ S, r n * c n * a n + ∑ n ∈ S, r n * c n * g n := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h1 hα]

private theorem final_arith {m t u α Pv Pg R sN : ℝ} (hm : 0 < m) (ht : 0 < t) (htu : t * u = 1)
    (hα : 0 ≤ α) (hPv : 0 ≤ Pv) (hPg : 0 ≤ Pg) (hR : 0 ≤ R) (hsN : 0 ≤ sN)
    (hh : u * ((Real.sqrt m)⁻¹ * Pv) + (Real.sqrt m)⁻¹ * Pg ≤ 1) :
    m⁻¹ * (R * (α * (sN * Pv) + sN * Pg)) ≤ sN * (Real.sqrt m)⁻¹ * (α * t + 1) * R := by
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have hu : 0 < u := by
    by_contra h
    nlinarith
  have hsi : 0 < (Real.sqrt m)⁻¹ := inv_pos.2 hs
  have hms : m⁻¹ = (Real.sqrt m)⁻¹ * (Real.sqrt m)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hm.le]
  have h1 : u * ((Real.sqrt m)⁻¹ * Pv) ≤ 1 := by
    nlinarith [mul_nonneg hsi.le hPg]
  have h2 : (Real.sqrt m)⁻¹ * Pg ≤ 1 := by
    nlinarith [mul_nonneg hu.le (mul_nonneg hsi.le hPv)]
  have hPv' : Pv ≤ Real.sqrt m * t := by
    have e : Pv = (Real.sqrt m * t) * (u * ((Real.sqrt m)⁻¹ * Pv)) := by
      calc Pv = (t * u) * (Real.sqrt m * (Real.sqrt m)⁻¹) * Pv := by
            rw [htu, mul_inv_cancel₀ hs.ne']; ring
        _ = _ := by ring
    rw [e]
    calc _ ≤ (Real.sqrt m * t) * 1 :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hs.le ht.le)
      _ = Real.sqrt m * t := mul_one _
  have hPg' : Pg ≤ Real.sqrt m := by
    have e : Pg = Real.sqrt m * ((Real.sqrt m)⁻¹ * Pg) := by
      rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    rw [e]
    calc _ ≤ Real.sqrt m * 1 := mul_le_mul_of_nonneg_left h2 hs.le
      _ = Real.sqrt m := mul_one _
  have hfac : 0 ≤ m⁻¹ * R * sN := by positivity
  calc m⁻¹ * (R * (α * (sN * Pv) + sN * Pg)) = m⁻¹ * R * sN * (α * Pv + Pg) := by ring
    _ ≤ m⁻¹ * R * sN * (α * (Real.sqrt m * t) + Real.sqrt m) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hPv' hα) hPg') hfac
    _ = sN * (Real.sqrt m)⁻¹ * (α * t + 1) * R := by
        rw [hms]
        field_simp

/-- **The pairing of a sum of cut-off patch fields with the unit ball of `H¹(U)`**, for scalar
fields: the bound of `vectorHatNegativeSobolevNorm_finsetSum_smul_le` for one component. -/
private theorem abs_setAverage_finsetSum_mul_le {U : Set (Vec d)} (hU : IsOpen U)
    (hU0 : volume U ≠ 0) (hUt : volume U ≠ ⊤) {ι : Type*} (S : Finset ι)
    {Q : ι → Set (Vec d)} (hQ0 : ∀ n ∈ S, volume (Q n) ≠ 0)
    (hQt : ∀ n ∈ S, volume (Q n) ≠ ⊤)
    {θ : ι → Vec d → ℝ} (hθ : ∀ n ∈ S, ContDiff ℝ (⊤ : ℕ∞) (θ n))
    (hθc : ∀ n ∈ S, HasCompactSupport (θ n)) (hθQ : ∀ n ∈ S, tsupport (θ n) ⊆ Q n ∩ U)
    (hθ01 : ∀ n ∈ S, ∀ x, 0 ≤ θ n x ∧ θ n x ≤ 1) {B : ℝ} (hB : 0 ≤ B)
    (hθ1 : ∀ n ∈ S, ∀ i x, |coordinateDerivative i (θ n) x| ≤ B)
    (hQB : ∀ n ∈ S, (volume (Q n)).toReal ^ ((-1 : ℝ) / d) ≤ B)
    {N : ℕ} (hN : ∀ x, (S.filter (fun n => θ n x ≠ 0)).card ≤ N)
    {F : ι → Vec d → ℝ} (hF : ∀ n ∈ S, MemLp (F n) 2 (volume.restrict (Q n)))
    {c : ι → ℝ} (hc0 : ∀ n ∈ S, 0 ≤ c n)
    (hc : ∀ n ∈ S, hatNegativeSobolevNorm (Q n) (F n) ≤ ENNReal.ofReal (c n))
    {v : Vec d → ℝ} {G : Vec d → Vec d} (hv : H1 U v G) (hh : h1Norm U v G ≤ 1) :
    |⨍ x in U, (∑ n ∈ S, θ n x * F n x) * v x| ≤
      Real.sqrt N * (volume U).toReal ^ ((-1 : ℝ) / 2) *
        ((1 + Real.sqrt d) * B * (volume U).toReal ^ ((1 : ℝ) / d) + 1) *
        Real.sqrt (∑ n ∈ S, (volume (Q n)).toReal * c n ^ 2) := by
  classical
  have hv' := hv
  obtain ⟨hv2, hg2, -⟩ := hv'
  set mU := (volume U).toReal with hmUdef
  have hmU : 0 < mU := ENNReal.toReal_pos hU0 hUt
  have hm : ∀ n ∈ S, 0 < (volume (Q n)).toReal := fun n hn =>
    ENNReal.toReal_pos (hQ0 n hn) (hQt n hn)
  have hH : ∀ n ∈ S, H1 (Q n) (fun x => θ n x * v x)
      (fun x => θ n x • G x + v x • gradient (θ n) x) := fun n hn =>
    H1.cutoff_mul_of_tsupport_subset (Q := Q n) hU hv (hθ n hn) (hθc n hn)
      ((hθQ n hn).trans inter_subset_right)
  have hsm : ∀ n ∈ S, MeasurableSet (Function.support (θ n)) := fun n hn =>
    measurableSet_support (hθ n hn).continuous.measurable
  have hia : ∀ n ∈ S, Integrable ((Function.support (θ n)).indicator fun y => v y ^ 2)
      (volume.restrict U) := fun n hn => hv2.integrable_sq.indicator (hsm n hn)
  have hig : ∀ n ∈ S, Integrable ((Function.support (θ n)).indicator fun y => euclideanSq (G y))
      (volume.restrict U) := fun n hn =>
    (integrable_euclideanSq_of_memLp hg2).indicator (hsm n hn)
  -- the integrands
  have hTint : ∀ n ∈ S, Integrable (fun x => F n x * (θ n x * v x)) volume := by
    intro n hn
    have h1 : Integrable (fun x => F n x * (θ n x * v x)) (volume.restrict (Q n)) :=
      integrable_mul_of_memLp_two (hF n hn) (hH n hn).1
    refine (integrableOn_iff_integrable_of_support_subset ?_).1 h1
    intro x hx
    have hθx : θ n x ≠ 0 := fun h0 => hx (by simp [h0])
    exact (hθQ n hn).trans inter_subset_left (subset_tsupport _ hθx)
  have hvanish : ∀ n ∈ S, ∀ x, x ∉ tsupport (θ n) → F n x * (θ n x * v x) = 0 := by
    intro n hn x hx
    rw [image_eq_zero_of_notMem_tsupport hx]
    simp
  have hsetU : ∀ n ∈ S, ∫ x in U, F n x * (θ n x * v x) = ∫ x in Q n, F n x * (θ n x * v x) := by
    intro n hn
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := U),
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q n)]
    · exact fun x hx => hvanish n hn x fun h => hx ((hθQ n hn h).1)
    · exact fun x hx => hvanish n hn x fun h => hx ((hθQ n hn h).2)
  have hsum : ⨍ x in U, (∑ n ∈ S, θ n x * F n x) * v x =
      mU⁻¹ * ∑ n ∈ S, ∫ x in Q n, F n x * (θ n x * v x) := by
    have e : ∀ x, (∑ n ∈ S, θ n x * F n x) * v x = ∑ n ∈ S, F n x * (θ n x * v x) := fun x => by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ => by ring
    simp_rw [e]
    rw [setAverage_eq, smul_eq_mul, measureReal_def,
      integral_finsetSum _ fun n hn => (hTint n hn).integrableOn]
    exact congrArg _ (Finset.sum_congr rfl hsetU)
  -- the bound for each patch
  have hα0 : 0 ≤ (1 + Real.sqrt d) * B := by positivity
  have hterm : ∀ n ∈ S, |∫ x in Q n, F n x * (θ n x * v x)| ≤
      Real.sqrt (volume (Q n)).toReal * c n *
        ((1 + Real.sqrt d) * B * Real.sqrt (∫ x in U, (Function.support (θ n)).indicator
            (fun y => v y ^ 2) x) +
          Real.sqrt (∫ x in U, (Function.support (θ n)).indicator
            (fun y => euclideanSq (G y)) x)) := by
    intro n hn
    have hmn := hm n hn
    have hhn := h1Norm_cutoff_mul_le hv2 hg2 (hθ n hn) (hθc n hn) (hθQ n hn) (hθ01 n hn) hB
      (hθ1 n hn) (hQB n hn)
    have hpair := ofReal_abs_setAverage_mul_le_h1Norm (hQ0 n hn) (hQt n hn) (f := F n) (hH n hn)
    have hpair2 := hpair.trans (mul_le_mul' (hc n hn) le_rfl)
    rw [← ENNReal.ofReal_mul (hc0 n hn)] at hpair2
    have hpair3 := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (hc0 n hn) (h1Norm_nonneg' _ _))).1 hpair2
    have hint : ∫ x in Q n, F n x * (θ n x * v x) =
        (volume (Q n)).toReal * ⨍ x in Q n, F n x * (θ n x * v x) := by
      rw [setAverage_eq, smul_eq_mul, measureReal_def]
      field_simp
    rw [hint, abs_mul, abs_of_pos hmn]
    calc (volume (Q n)).toReal * |⨍ x in Q n, F n x * (θ n x * v x)|
        ≤ (volume (Q n)).toReal * (c n * h1Norm (Q n) (fun x => θ n x * v x)
          (fun x => θ n x • G x + v x • gradient (θ n) x)) :=
          mul_le_mul_of_nonneg_left hpair3 hmn.le
      _ ≤ (volume (Q n)).toReal * (c n * (Real.sqrt (volume (Q n)).toReal⁻¹ *
          ((B + Real.sqrt d * B) * Real.sqrt (∫ x in U, (Function.support (θ n)).indicator
            (fun y => v y ^ 2) x) +
          Real.sqrt (∫ x in U, (Function.support (θ n)).indicator
            (fun y => euclideanSq (G y)) x)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhn (hc0 n hn)) hmn.le
      _ = _ := by
          rw [Real.sqrt_inv, mul_mul_inv_sqrt _ _ _ hmn]
          ring
  have hCS := sum_mul_add_le S (fun n => Real.sqrt (volume (Q n)).toReal) c
    (fun n => Real.sqrt (∫ x in U, (Function.support (θ n)).indicator (fun y => v y ^ 2) x))
    (fun n => Real.sqrt
      (∫ x in U, (Function.support (θ n)).indicator (fun y => euclideanSq (G y)) x)) hα0
  have hsa : ∑ n ∈ S, Real.sqrt (∫ x in U, (Function.support (θ n)).indicator
      (fun y => v y ^ 2) x) ^ 2 ≤ N * ∫ x in U, v x ^ 2 := by
    calc _ = ∑ n ∈ S, ∫ x in U, (Function.support (θ n)).indicator (fun y => v y ^ 2) x :=
          Finset.sum_congr rfl fun n _ =>
            Real.sq_sqrt (integral_nonneg fun x => Set.indicator_nonneg (fun y _ => sq_nonneg _) x)
      _ = ∫ x in U, ∑ n ∈ S, (Function.support (θ n)).indicator (fun y => v y ^ 2) x :=
          (integral_finsetSum _ hia).symm
      _ ≤ ∫ x in U, (N : ℝ) * v x ^ 2 :=
          integral_mono_of_nonneg
            (ae_of_all _ fun x => Finset.sum_nonneg fun n _ =>
              Set.indicator_nonneg (fun y _ => sq_nonneg _) x)
            (hv2.integrable_sq.const_mul _)
            (ae_of_all _ fun x => sum_indicator_support_le S hN (fun y => sq_nonneg (v y)) x)
      _ = _ := integral_const_mul _ _
  have hsg : ∑ n ∈ S, Real.sqrt (∫ x in U, (Function.support (θ n)).indicator
      (fun y => euclideanSq (G y)) x) ^ 2 ≤ N * ∫ x in U, euclideanSq (G x) := by
    calc _ = ∑ n ∈ S, ∫ x in U, (Function.support (θ n)).indicator
            (fun y => euclideanSq (G y)) x :=
          Finset.sum_congr rfl fun n _ =>
            Real.sq_sqrt (integral_nonneg fun x =>
              Set.indicator_nonneg (fun y _ => euclideanSq_nonneg _) x)
      _ = ∫ x in U, ∑ n ∈ S, (Function.support (θ n)).indicator
            (fun y => euclideanSq (G y)) x :=
          (integral_finsetSum _ hig).symm
      _ ≤ ∫ x in U, (N : ℝ) * euclideanSq (G x) :=
          integral_mono_of_nonneg
            (ae_of_all _ fun x => Finset.sum_nonneg fun n _ =>
              Set.indicator_nonneg (fun y _ => euclideanSq_nonneg _) x)
            ((integrable_euclideanSq_of_memLp hg2).const_mul _)
            (ae_of_all _ fun x =>
              sum_indicator_support_le S hN (fun y => euclideanSq_nonneg (G y)) x)
      _ = _ := integral_const_mul _ _
  have hR : ∑ n ∈ S, (Real.sqrt (volume (Q n)).toReal * c n) ^ 2 =
      ∑ n ∈ S, (volume (Q n)).toReal * c n ^ 2 :=
    Finset.sum_congr rfl fun n hn => by rw [mul_pow, Real.sq_sqrt (hm n hn).le]
  rw [hR] at hCS
  have hinv : 0 ≤ (volume U).toReal⁻¹ := inv_nonneg.2 hmU.le
  have hbound : |⨍ x in U, (∑ n ∈ S, θ n x * F n x) * v x| ≤ (volume U).toReal⁻¹ *
      (Real.sqrt (∑ n ∈ S, (volume (Q n)).toReal * c n ^ 2) *
        ((1 + Real.sqrt d) * B * (Real.sqrt N * Real.sqrt (∫ x in U, v x ^ 2)) +
          Real.sqrt N * Real.sqrt (∫ x in U, euclideanSq (G x)))) := by
    rw [hsum, abs_mul, abs_of_nonneg hinv]
    refine mul_le_mul_of_nonneg_left ?_ hinv
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)).trans (hCS.trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ hα0) ?_
    · rw [← Real.sqrt_mul (Nat.cast_nonneg N)]
      exact Real.sqrt_le_sqrt hsa
    · rw [← Real.sqrt_mul (Nat.cast_nonneg N)]
      exact Real.sqrt_le_sqrt hsg
  refine hbound.trans ?_
  have hhU := hh
  unfold h1Norm scalarRms vectorRms at hhU
  simp only [setAverage_eq, smul_eq_mul, measureReal_def, Real.sqrt_mul hinv,
    Real.sqrt_inv] at hhU
  have ht : 0 < (volume U).toReal ^ ((1 : ℝ) / d) := Real.rpow_pos_of_pos hmU _
  have htu : (volume U).toReal ^ ((1 : ℝ) / d) * (volume U).toReal ^ ((-1 : ℝ) / d) = 1 := by
    rw [← Real.rpow_add hmU, show (1 : ℝ) / d + (-1) / d = 0 by ring, Real.rpow_zero]
  have hhalf : (volume U).toReal ^ ((-1 : ℝ) / 2) = (Real.sqrt (volume U).toReal)⁻¹ := by
    rw [show ((-1 : ℝ) / 2) = -(1 / 2) by ring, Real.rpow_neg hmU.le, ← Real.sqrt_eq_rpow]
  rw [hhalf]
  exact final_arith hmU ht htu hα0 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hhU

/-- **`Ĥ⁻¹` norm of a sum of cut-off patch fields**: with `0 ≤ θₙ ≤ 1`, `|∂ᵢθₙ| ≤ A/ρ`,
`|Qₙ|^{-1/d} ≤ A/ρ`, at most `N` of the `θₙ` nonzero at each point, and
`‖Fₙ‖_{Ĥ⁻¹(Qₙ)} ≤ bₙ`, the field `Σₙ θₙ Fₙ` has
`‖Σₙ θₙ Fₙ‖_{Ĥ⁻¹(U)} ≤ √(2dN) |U|^{-1/2} ((1 + √d) (A/ρ) |U|^{1/d} + 1) (Σₙ |Qₙ| bₙ²)^{1/2}`. -/
theorem vectorHatNegativeSobolevNorm_finsetSum_smul_le {U : Set (Vec d)} (hU : IsOpen U)
    (hU0 : volume U ≠ 0) (hUt : volume U ≠ ⊤) {ι : Type*} (S : Finset ι)
    {Q : ι → Set (Vec d)} (hQ0 : ∀ n ∈ S, volume (Q n) ≠ 0)
    (hQt : ∀ n ∈ S, volume (Q n) ≠ ⊤)
    {θ : ι → Vec d → ℝ} (hθ : ∀ n ∈ S, ContDiff ℝ (⊤ : ℕ∞) (θ n))
    (hθc : ∀ n ∈ S, HasCompactSupport (θ n)) (hθQ : ∀ n ∈ S, tsupport (θ n) ⊆ Q n ∩ U)
    (hθ01 : ∀ n ∈ S, ∀ x, 0 ≤ θ n x ∧ θ n x ≤ 1) {A ρ : ℝ} (hρ : 0 < ρ) (hA : 0 ≤ A)
    (hθ1 : ∀ n ∈ S, ∀ i x, |coordinateDerivative i (θ n) x| ≤ A / ρ)
    (hQρ : ∀ n ∈ S, (volume (Q n)).toReal ^ ((-1 : ℝ) / d) ≤ A / ρ)
    {N : ℕ} (hN : ∀ x, (S.filter (fun n => θ n x ≠ 0)).card ≤ N)
    {F : ι → Vec d → Vec d} (hF : ∀ n ∈ S, MemLp (F n) 2 (volume.restrict (Q n)))
    {b : ι → ℝ} (hb0 : ∀ n ∈ S, 0 ≤ b n)
    (hb : ∀ n ∈ S, vectorHatNegativeSobolevNorm (Q n) (F n) ≤ ENNReal.ofReal (b n)) :
    vectorHatNegativeSobolevNorm U (fun x => ∑ n ∈ S, θ n x • F n x) ≤
      ENNReal.ofReal (Real.sqrt (2 * d * N) * (volume U).toReal ^ ((-1 : ℝ) / 2) *
        ((1 + Real.sqrt d) * (A / ρ) * (volume U).toReal ^ ((1 : ℝ) / d) + 1) *
        Real.sqrt (∑ n ∈ S, (volume (Q n)).toReal * b n ^ 2)) := by
  classical
  have hmU : 0 < (volume U).toReal := ENNReal.toReal_pos hU0 hUt
  have hB : 0 ≤ A / ρ := div_nonneg hA hρ.le
  have hfin : ∀ n ∈ S, ∀ j, hatNegativeSobolevNorm (Q n) (fun x => F n x j) ≠ ⊤ := by
    intro n hn j
    have h1 : hatNegativeSobolevNorm (Q n) (fun x => F n x j) ≤
        vectorHatNegativeSobolevNorm (Q n) (F n) :=
      Finset.single_le_sum (f := fun j => hatNegativeSobolevNorm (Q n) (fun x => F n x j))
        (fun _ _ => bot_le) (Finset.mem_univ j)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h1.trans (hb n hn))
  set c : ι → Fin d → ℝ := fun n j => (hatNegativeSobolevNorm (Q n) (fun x => F n x j)).toReal
    with hcdef
  have hc0 : ∀ n j, 0 ≤ c n j := fun n j => ENNReal.toReal_nonneg
  have hc : ∀ n ∈ S, ∀ j, hatNegativeSobolevNorm (Q n) (fun x => F n x j) ≤
      ENNReal.ofReal (c n j) := fun n hn j => by
    rw [hcdef]
    simp only
    rw [ENNReal.ofReal_toReal (hfin n hn j)]
  have hcsum : ∀ n ∈ S, ∑ j, c n j ≤ b n := by
    intro n hn
    have h1 : (vectorHatNegativeSobolevNorm (Q n) (F n)).toReal = ∑ j, c n j :=
      ENNReal.toReal_sum fun j _ => hfin n hn j
    rw [← h1]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb n hn)).trans
      (ENNReal.toReal_ofReal (hb0 n hn)).le
  have hcsq : ∀ n ∈ S, ∑ j, c n j ^ 2 ≤ b n ^ 2 := fun n hn =>
    (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => hc0 n j).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => hc0 n j) (hcsum n hn) 2)
  set K : ℝ := Real.sqrt N * (volume U).toReal ^ ((-1 : ℝ) / 2) *
    ((1 + Real.sqrt d) * (A / ρ) * (volume U).toReal ^ ((1 : ℝ) / d) + 1) with hK
  have hK0 : 0 ≤ K := by
    have := Real.rpow_nonneg hmU.le ((-1 : ℝ) / 2)
    have := Real.rpow_nonneg hmU.le ((1 : ℝ) / d)
    positivity
  have hcomp : ∀ j, hatNegativeSobolevNorm U (fun x => (∑ n ∈ S, θ n x • F n x) j) ≤
      ENNReal.ofReal (K * Real.sqrt (∑ n ∈ S, (volume (Q n)).toReal * c n j ^ 2)) := by
    intro j
    refine hatNegativeSobolevNorm_le_ofReal fun v G hv hh => ?_
    have e : ∀ x, (∑ n ∈ S, θ n x • F n x) j = ∑ n ∈ S, θ n x * F n x j := fun x => by
      simp [Finset.sum_apply]
    show |⨍ x in U, (∑ n ∈ S, θ n x • F n x) j * v x| ≤ _
    simp_rw [e]
    exact abs_setAverage_finsetSum_mul_le hU hU0 hUt S hQ0 hQt hθ hθc hθQ hθ01 hB hθ1 hQρ hN
      (fun n hn => MemLp.eval (hF n hn) j) (fun n hn => hc0 n j) (fun n hn => hc n hn j) hv hh
  have hRj : ∀ j, 0 ≤ Real.sqrt (∑ n ∈ S, (volume (Q n)).toReal * c n j ^ 2) :=
    fun j => Real.sqrt_nonneg _
  unfold vectorHatNegativeSobolevNorm
  calc ∑ j, hatNegativeSobolevNorm U (fun x => (∑ n ∈ S, θ n x • F n x) j)
      ≤ ∑ j, ENNReal.ofReal (K * Real.sqrt (∑ n ∈ S, (volume (Q n)).toReal * c n j ^ 2)) :=
        Finset.sum_le_sum fun j _ => hcomp j
    _ = ENNReal.ofReal (∑ j, K * Real.sqrt (∑ n ∈ S, (volume (Q n)).toReal * c n j ^ 2)) :=
        (ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg hK0 (hRj j)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.mul_sum]
        have hW : ∑ j, ∑ n ∈ S, (volume (Q n)).toReal * c n j ^ 2 ≤
            ∑ n ∈ S, (volume (Q n)).toReal * b n ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun n hn => ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hcsq n hn)
            (ENNReal.toReal_nonneg)
        have hsj : ∑ j, Real.sqrt (∑ n ∈ S, (volume (Q n)).toReal * c n j ^ 2) ≤
            Real.sqrt d * Real.sqrt (∑ n ∈ S, (volume (Q n)).toReal * b n ^ 2) := by
          have h1 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d)) (fun _ => (1 : ℝ))
            (fun j => Real.sqrt (∑ n ∈ S, (volume (Q n)).toReal * c n j ^ 2))
          simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one] at h1
          refine h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ =>
            Real.sq_sqrt (Finset.sum_nonneg fun n _ =>
              mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)))) hW
        have hsq : Real.sqrt d * Real.sqrt N ≤ Real.sqrt (2 * d * N) := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg d)]
          refine Real.sqrt_le_sqrt ?_
          have : (0 : ℝ) ≤ d * N := by positivity
          nlinarith
        have hrest : 0 ≤ (volume U).toReal ^ ((-1 : ℝ) / 2) *
            ((1 + Real.sqrt d) * (A / ρ) * (volume U).toReal ^ ((1 : ℝ) / d) + 1) *
            Real.sqrt (∑ n ∈ S, (volume (Q n)).toReal * b n ^ 2) := by
          have := Real.rpow_nonneg hmU.le ((-1 : ℝ) / 2)
          have := Real.rpow_nonneg hmU.le ((1 : ℝ) / d)
          positivity
        calc K * ∑ j, Real.sqrt (∑ n ∈ S, (volume (Q n)).toReal * c n j ^ 2)
            ≤ K * (Real.sqrt d * Real.sqrt (∑ n ∈ S, (volume (Q n)).toReal * b n ^ 2)) :=
              mul_le_mul_of_nonneg_left hsj hK0
          _ = Real.sqrt d * Real.sqrt N * ((volume U).toReal ^ ((-1 : ℝ) / 2) *
            ((1 + Real.sqrt d) * (A / ρ) * (volume U).toReal ^ ((1 : ℝ) / d) + 1) *
            Real.sqrt (∑ n ∈ S, (volume (Q n)).toReal * b n ^ 2)) := by
              rw [hK]
              ring
          _ ≤ Real.sqrt (2 * d * N) * ((volume U).toReal ^ ((-1 : ℝ) / 2) *
            ((1 + Real.sqrt d) * (A / ρ) * (volume U).toReal ^ ((1 : ℝ) / d) + 1) *
            Real.sqrt (∑ n ∈ S, (volume (Q n)).toReal * b n ^ 2)) :=
              mul_le_mul_of_nonneg_right hsq hrest
          _ = _ := by ring

end QSH
