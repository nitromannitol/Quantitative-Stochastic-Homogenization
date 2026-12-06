import QuantitativeStochasticHomogenization.Ch01.Sec05.Theorem117
import QuantitativeStochasticHomogenization.Ch10.Sec04.TwoScaleGeneralSteps
import QuantitativeStochasticHomogenization.Ch10.Sec04.TwoScaleGeneralCorrectors
import QuantitativeStochasticHomogenization.Ch10.Sec04.SymmetricPart
import QuantitativeStochasticHomogenization.Ch10.Sec04.Energy

/-!
# Theorem 1.17 for a general (nonsymmetric) field: the two-scale estimate

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 1.5, Theorem 1.17, as needed in Section 10.4: the estimates of the proof of Theorem 1.17
(`exists_twoScale_estimate_of_meyers`) for `a : GeneralCoefficientField d Λ` and a constant matrix
`A` with `|ξ|² ≤ ξ·Aξ` and `|Aξ| ≤ Λ|ξ|` (no symmetry).

* `generalTwoScaleDeviation`: the quantity `E'(ε)` of (1.56) for `a`.
* `rescaledCorrector_facts_general`: the properties of the rescaled finite-volume correctors.
* `exists_twoScale_estimate_general_of_meyers`: the estimates of the proof of Theorem 1.17. The
  correctors are data: `(φ_k, Dφ_k) ∈ H¹(□_{m(ε)})` with `∇·(a(e_k + Dφ_k)) = 0` weakly in
  `□_{m(ε)}`, in place of `IsDirichletMinimizer`. The Meyers estimate (1.62) and the multipliers
  are hypotheses about symmetric constant matrices, as in the original, and are applied to the
  symmetric part of `A`, which has the same weak divergence equation for a weak gradient
  (`hasWeakDivergence_mulVec_iff_symmetricPart`). The energy estimate of Lemma C.8 is
  `lemma_C_8_energy_general`; the steps are `exists_twoScale_steps_general`.

The proof is that of `exists_twoScale_estimate_of_meyers`, split into the lemmas
`generalBoundaryLayer_le`, `generalCorrectorTerm_le` and `generalEnergy_le`.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal Pointwise

noncomputable section

namespace QSH

namespace TwoScale

variable {d : ℕ} {Λ : ℝ}

/-- **The quantity `E'(ε)` of (1.56)** for finite-volume correctors `φ_k` of gradients `Dφ_k` on
`□_m`, `m = m(ε)`: with `V = ε □_m`,
`E'(ε) = ∑_k (‖ε φ_k(·/ε)‖_{L̲²(V)} + ‖a(·/ε)(e_k + ∇φ_k(·/ε)) - A e_k‖_{H̲⁻¹(V)})²`. -/
def generalTwoScaleDeviation (a : GeneralCoefficientField d Λ) (A : Mat d) (ε : ℝ) (φ : Fin d → Vec d → ℝ)
    (Dφ : Fin d → Vec d → Vec d) : ℝ≥0∞ :=
  ∑ k, (ENNReal.ofReal (scalarRms volume (ε • triadicCube d (triadicScale ε))
      (fun x => ε * φ k (ε⁻¹ • x))) +
    vectorNegativeSobolevOneNorm 2 (ε • triadicCube d (triadicScale ε))
      (fun x => (a (ε⁻¹ • x)).mulVec (unitVector k + Dφ k (ε⁻¹ • x)) -
        A.mulVec (unitVector k))) ^ 2

/-- Each term of `E'(ε)` is at most `E'(ε)^{1/2}`. -/
theorem generalTwoScaleDeviation_terms_le (a : GeneralCoefficientField d Λ) (A : Mat d) (ε : ℝ)
    (φ : Fin d → Vec d → ℝ) (Dφ : Fin d → Vec d → Vec d) (k : Fin d) :
    ENNReal.ofReal (scalarRms volume (ε • triadicCube d (triadicScale ε))
        (fun x => ε * φ k (ε⁻¹ • x))) ≤ generalTwoScaleDeviation a A ε φ Dφ ^ (1 / 2 : ℝ) ∧
      ∀ i, negativeSobolevOneNorm 2 (ε • triadicCube d (triadicScale ε))
        (fun x => ((a (ε⁻¹ • x)).mulVec (unitVector k + Dφ k (ε⁻¹ • x)) -
          A.mulVec (unitVector k)) i) 0 ≤ generalTwoScaleDeviation a A ε φ Dφ ^ (1 / 2 : ℝ) := by
  have h : ENNReal.ofReal (scalarRms volume (ε • triadicCube d (triadicScale ε))
        (fun x => ε * φ k (ε⁻¹ • x))) +
      vectorNegativeSobolevOneNorm 2 (ε • triadicCube d (triadicScale ε))
        (fun x => (a (ε⁻¹ • x)).mulVec (unitVector k + Dφ k (ε⁻¹ • x)) -
          A.mulVec (unitVector k)) ≤ generalTwoScaleDeviation a A ε φ Dφ ^ (1 / 2 : ℝ) :=
    le_rpow_half_of_sq_le (Finset.single_le_sum (f := fun k =>
      (ENNReal.ofReal (scalarRms volume (ε • triadicCube d (triadicScale ε))
        (fun x => ε * φ k (ε⁻¹ • x))) +
      vectorNegativeSobolevOneNorm 2 (ε • triadicCube d (triadicScale ε))
        (fun x => (a (ε⁻¹ • x)).mulVec (unitVector k + Dφ k (ε⁻¹ • x)) -
          A.mulVec (unitVector k))) ^ 2) (fun _ _ => zero_le) (Finset.mem_univ k))
  refine ⟨le_self_add.trans h, fun i => le_trans ?_ (le_add_self.trans h)⟩
  exact Finset.single_le_sum (f := fun i => negativeSobolevOneNorm 2
    (ε • triadicCube d (triadicScale ε)) (fun x => ((a (ε⁻¹ • x)).mulVec
      (unitVector k + Dφ k (ε⁻¹ • x)) - A.mulVec (unitVector k)) i) 0)
    (fun _ _ => zero_le) (Finset.mem_univ i)

/-- **The bound of `K₁ + M ∑_j ‖Φ_j‖_{L²(U)}`** from the bounds of its terms. -/
theorem generalStepOneConstant_add_le {U V : Set (Vec d)} (b : GeneralCoefficientField d Λ) (A : Mat d)
    (η : Vec d → ℝ) (g : Vec d → Vec d) (G Φ : Fin d → Vec d → ℝ) {M : ℝ}
    (N : Fin d → Fin d → ℝ) {X t s : ℝ} (hM : 0 ≤ M) (ht0 : 0 ≤ t)
    (ht : t = (volume V).toReal ^ (1 / 2 : ℝ))
    (hBL : ∀ k, l2 U (fun x => ((1 - η x) • ((b x).mulVec (g x) - A.mulVec (g x))) k) ≤ X)
    (hT2 : ∀ j k, l2 U (fun x => (b x).mulVec (Φ j x • gradient (G j) x) k) ≤
      Λ * (d * M) * (t * s))
    (hN : ∀ j i, N j i ≤ s) (hΦ : ∀ j, l2 U (Φ j) ≤ t * s) :
    generalStepOneConstant U V b A η g G Φ M N + M * ∑ j, l2 U (Φ j) ≤
      d * X + M * t * s * (d * d * (Λ * d) + (1 + d) * (d * d) + d) := by
  have h1 := sum_fin_le_mul hBL
  have h2 := sum_fin_le_mul fun j => sum_fin_le_mul fun k => hT2 j k
  have h3 : (volume V).toReal ^ (1 / 2 : ℝ) * ((1 + d) * M) * ∑ j, ∑ i, N j i ≤
      t * ((1 + d) * M) * (d * (d * s)) := by
    rw [← ht]
    exact mul_le_mul_of_nonneg_left (sum_fin_le_mul fun j => sum_fin_le_mul fun i => hN j i)
      (mul_nonneg ht0 (mul_nonneg (by positivity) hM))
  have h4 := mul_le_mul_of_nonneg_left (sum_fin_le_mul hΦ) hM
  unfold generalStepOneConstant
  calc _ ≤ d * X + d * (d * (Λ * (d * M) * (t * s))) + t * ((1 + d) * M) * (d * (d * s)) +
        M * (d * (t * s)) := add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ = _ := by ring

/-- **The rescaled finite-volume correctors** on `V = ε □_m`, `m = m(ε)`, and `U ⊆ □_0`:
`U ⊆ V`, `1 ≤ |V| ≤ 3^d`, `ε φ_j(·/ε) ∈ H¹(U)` with gradient `∇φ_j(·/ε)`, the fluxes
`a(·/ε)(e_j + ∇φ_j(·/ε))` are weakly divergence free in `U`, `E'(ε) < ∞`, the `H̲⁻¹(V)` norms of
the components of the flux errors are at most `E'(ε)^{1/2}` and
`‖ε φ_j(·/ε)‖_{L²(U)} ≤ |V|^{1/2} E'(ε)^{1/2}`. -/
theorem rescaledCorrector_facts_general (a : GeneralCoefficientField d Λ) (A : Mat d) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) {φ : Fin d → Vec d → ℝ} {Dφ : Fin d → Vec d → Vec d}
    (hφ : ∀ k, H1 (triadicCube d (triadicScale ε)) (φ k) (Dφ k))
    (hsol : ∀ k, HasWeakDivergence (triadicCube d (triadicScale ε))
      (fun x => (a x).mulVec (unitVector k + Dφ k x)) (fun _ => 0))
    {U V : Set (Vec d)} (hU : U ⊆ triadicCube d 0)
    (hVdef : V = ε • triadicCube d (triadicScale ε)) :
    generalTwoScaleDeviation a A ε φ Dφ ≠ ⊤ ∧ U ⊆ V ∧ 1 ≤ (volume V).toReal ∧ volume V ≠ ⊤ ∧
      (volume V).toReal ^ (1 / 2 : ℝ) ≤ ((3 : ℝ) ^ d) ^ (1 / 2 : ℝ) ∧
      (∀ j, MemLp (fun x => ε * φ j (ε⁻¹ • x)) 2 (volume.restrict U)) ∧
      (∀ j i, MemLp (fun x => Dφ j (ε⁻¹ • x) i) 2 (volume.restrict U)) ∧
      (∀ j, HasWeakGradient U (fun x => ε * φ j (ε⁻¹ • x)) (fun x => Dφ j (ε⁻¹ • x))) ∧
      (∀ j, HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (unitVector j + Dφ j (ε⁻¹ • x)))
        (fun _ => 0)) ∧
      (∀ j i, negativeSobolevOneNorm 2 V (fun x => ((a (ε⁻¹ • x)).mulVec
        (unitVector j + Dφ j (ε⁻¹ • x)) - A.mulVec (unitVector j)) i) 0 ≠ ⊤) ∧
      (∀ j i, (negativeSobolevOneNorm 2 V (fun x => ((a (ε⁻¹ • x)).mulVec
        (unitVector j + Dφ j (ε⁻¹ • x)) - A.mulVec (unitVector j)) i) 0).toReal ≤
          (generalTwoScaleDeviation a A ε φ Dφ ^ (1 / 2 : ℝ)).toReal) ∧
      (∀ j, l2 U (fun x => ε * φ j (ε⁻¹ • x)) ≤
        (volume V).toReal ^ (1 / 2 : ℝ) * (generalTwoScaleDeviation a A ε φ Dφ ^ (1 / 2 : ℝ)).toReal) := by
  have hεne : ε ≠ 0 := hε.ne'
  obtain ⟨hV0sub, hV1, hV3⟩ := volume_smul_triadicCube_bounds hε hε1
  rw [← hVdef] at hV0sub hV1 hV3
  have hUV : U ⊆ V := hU.trans hV0sub
  have hVt : volume V ≠ ⊤ := fun h => by rw [h, ENNReal.toReal_top] at hV1; linarith
  have hV0 : volume V ≠ 0 := fun h => by rw [h, ENNReal.toReal_zero] at hV1; linarith
  have hVm : MeasurableSet V := by
    rw [hVdef]; exact ((isOpen_triadicCube _).smul₀ hεne).measurableSet
  have hVmap : ∀ x ∈ V, ε⁻¹ • x ∈ triadicCube d (triadicScale ε) := fun x hx => by
    rw [hVdef] at hx
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.1 hx
    rwa [inv_smul_smul₀ hεne]
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.mpr hVt
  have hUVμ : volume.restrict U ≤ volume.restrict V := Measure.restrict_mono hUV le_rfl
  have hh1 := fun k => h1_rescaledCorrector_general (hφ k) hε hVm hVt hVmap
  have hfl := fun k =>
    hasWeakDivergence_rescaledCorrector_general (hφ k) (hsol k) hε hVm hVt hVmap
  have hDe : ∀ j, MemLp (fun x => unitVector j + Dφ j (ε⁻¹ • x)) 2 (volume.restrict V) :=
    fun j => by
      have h1 : MemLp (fun x => Dφ j (ε⁻¹ • x)) 2 (volume.restrict V) :=
        memLp_pi_iff.2 (hh1 j).2.1
      have h0 : MemLp (fun _ : Vec d => unitVector (d := d) j) 2 (volume.restrict V) :=
        memLp_const _
      exact h0.add h1
  have hflL2 : ∀ j i, MemLp (fun x => ((a (ε⁻¹ • x)).mulVec (unitVector j + Dφ j (ε⁻¹ • x)) -
      A.mulVec (unitVector j)) i) 2 (volume.restrict V) := fun j i =>
    (memLp_generalCoefficient_mulVec_apply (rescaledGeneralCoefficientField a hεne) (hDe j) i).sub
      (memLp_const (A.mulVec (unitVector j) i))
  have hne : ∀ j i, negativeSobolevOneNorm 2 V (fun x => ((a (ε⁻¹ • x)).mulVec
      (unitVector j + Dφ j (ε⁻¹ • x)) - A.mulVec (unitVector j)) i) 0 ≠ ⊤ := fun j i =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (negativeSobolevOneNorm_two_le hV0 hVt (hflL2 j i))
  have hEne : generalTwoScaleDeviation a A ε φ Dφ ≠ ⊤ := by
    unfold generalTwoScaleDeviation vectorNegativeSobolevOneNorm
    rw [← hVdef]
    exact ENNReal.sum_ne_top.2 fun k _ => ENNReal.pow_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.ofReal_ne_top, ENNReal.sum_ne_top.2 fun i _ => hne k i⟩)
  have hEs : generalTwoScaleDeviation a A ε φ Dφ ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hEne
  have hs1 : ∀ k, scalarRms volume V (fun x => ε * φ k (ε⁻¹ • x)) ≤
      (generalTwoScaleDeviation a A ε φ Dφ ^ (1 / 2 : ℝ)).toReal := fun k => by
    have h := (generalTwoScaleDeviation_terms_le a A ε φ Dφ k).1
    rw [← hVdef] at h
    have h' := ENNReal.toReal_mono hEs h
    rwa [ENNReal.toReal_ofReal (show 0 ≤ scalarRms volume V (fun x => ε * φ k (ε⁻¹ • x)) from
      Real.sqrt_nonneg _)] at h'
  have ht0 : 0 < (volume V).toReal ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨hEne, hUV, hV1, hVt, Real.rpow_le_rpow ENNReal.toReal_nonneg hV3 (by norm_num),
    fun j => (hh1 j).1.mono_measure hUVμ, fun j i => ((hh1 j).2.1 i).mono_measure hUVμ,
    fun j => HasWeakGradient.mono hUV (hh1 j).2.2, fun j => hasWeakDivergence_mono hUV (hfl j),
    hne, fun j i => ?_, fun j => ?_⟩
  · have h := (generalTwoScaleDeviation_terms_le a A ε φ Dφ j).2 i
    rw [← hVdef] at h
    exact ENNReal.toReal_mono hEs h
  · have h1 : l2 U (fun x => ε * φ j (ε⁻¹ • x)) ≤ l2 V (fun x => ε * φ j (ε⁻¹ • x)) :=
      ENNReal.toReal_mono (hh1 j).1.eLpNorm_ne_top (eLpNorm_mono_measure _ hUVμ)
    have h2 : l2 V (fun x => ε * φ j (ε⁻¹ • x)) = (volume V).toReal ^ (1 / 2 : ℝ) *
        scalarRms volume V (fun x => ε * φ j (ε⁻¹ • x)) := by
      rw [scalarRms_eq_inv_mul_l2 hVt hV0 (hh1 j).1, ← mul_assoc, mul_inv_cancel₀ ht0.ne',
        one_mul]
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hs1 j) ht0.le)

/-- **The boundary layer term (1.63)** in the form used in the proof of Theorem 1.17: if the
`L̲^q(U)` norm of `g` is at most `C_M F`, the layer `{η ≠ 1} ∩ U` has measure at most `L r`, and
`β = 1/2 - 1/q`, then `‖(1 - η)(b g - A g)‖_{L²(U)} ≤ 2 Λ P C_M F (L r)^β`, where
`P = |U|^{1/q}`. -/
theorem generalBoundaryLayer_le (hΛ : 1 ≤ Λ) {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) (b : GeneralCoefficientField d Λ) {A : Mat d}
    (hA : ∀ ξ, euclideanNorm (A.mulVec ξ) ≤ Λ * euclideanNorm ξ) {η : Vec d → ℝ}
    (hηc : Continuous η) (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) {g : Vec d → Vec d}
    (hgi : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict U)) {q β L CM Fr P r : ℝ}
    (hq2 : 2 < q) (hβ : β = 1 / 2 - 1 / q) (hL : 0 ≤ L) (hCM : 0 ≤ CM) (hFr0 : 0 ≤ Fr)
    (hr0 : 0 < r) (hP : P = (volume U ^ (1 / ENNReal.ofReal q).toReal).toReal)
    (hηvol : volume.real {x ∈ U | η x ≠ 1} ≤ L * r)
    (hgq_ne : PDE.eLpMeanNormOn U (ENNReal.ofReal q) (fun x => euclideanNorm (g x)) ≠ ⊤)
    (hgqr : (PDE.eLpMeanNormOn U (ENNReal.ofReal q) (fun x => euclideanNorm (g x))).toReal ≤
      CM * Fr) (k : Fin d) :
    l2 U (fun x => ((1 - η x) • ((b x).mulVec (g x) - A.mulVec (g x))) k) ≤
      2 * Λ * (P * (CM * Fr)) * (L ^ β * r ^ β) := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have hβ0 : 0 < β := by
    have : 1 / q < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hq2
    rw [hβ]; linarith
  have hP0 : 0 ≤ P := by rw [hP]; exact ENNReal.toReal_nonneg
  have h2q : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal hq2.le
  have hgqm : MemLp (fun x => euclideanNorm (g x)) (ENNReal.ofReal q) (volume.restrict U) :=
    memLp_of_eLpMeanNormOn_ne_top hU0 hUt hgq_ne
  have h := l2_boundaryLayer_general_le hΛ hUt b hA hηc hη01 hgi h2q hgqm k
  rw [ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ q), ← hβ] at h
  refine h.trans (mul_le_mul (mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two hΛ0)) ?_
    (Real.rpow_nonneg measureReal_nonneg _)
    (mul_nonneg (mul_nonneg zero_le_two hΛ0) (mul_nonneg hP0 (mul_nonneg hCM hFr0))))
  · rw [eLpNorm_restrict_eq_rpow_mul hU0 hUt, ENNReal.toReal_mul, ← hP]
    exact mul_le_mul_of_nonneg_left hgqr hP0
  · rw [← Real.mul_rpow hL hr0.le]
    exact Real.rpow_le_rpow measureReal_nonneg hηvol hβ0.le

/-- **The corrector term of (1.64)**: `‖b (Φ ∇G)_k‖_{L̲²(U)} ≤ Λ d M ‖Φ‖_{L̲²(U)}` if the first
derivatives of the smooth compactly supported `G` are bounded by `M` and `Φ ∈ L²(U)`. -/
theorem generalCorrectorTerm_le {U : Set (Vec d)} (hΛ0 : 0 ≤ Λ) (b : GeneralCoefficientField d Λ)
    {Φ G : Vec d → ℝ} {M t s : ℝ} (hM0 : 0 ≤ M) (hGs : ContDiff ℝ (⊤ : ℕ∞) G)
    (hGc : HasCompactSupport G) (hG1 : ∀ i x, |coordinateDerivative i G x| ≤ M)
    (hΦU : MemLp Φ 2 (volume.restrict U)) (hΦl2 : l2 U Φ ≤ t * s) (k : Fin d) :
    l2 U (fun x => (b x).mulVec (Φ x • gradient G x) k) ≤ Λ * (d * M) * (t * s) := by
  have hΦG : ∀ i, MemLp (fun x => (Φ x • gradient G x) i) 2 (volume.restrict U) := fun i => by
    have h := memLp_continuous_mul (continuous_gradient_apply hGs i)
      (hasCompactSupport_gradient_apply hGc i) hΦU
    refine h.ae_eq (Eventually.of_forall fun x => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hΦG' : MemLp (fun x => Φ x • gradient G x) 2 (volume.restrict U) := memLp_pi_iff.2 hΦG
  have hm := (memLp_generalCoefficient_mulVec_apply b hΦG' k).aestronglyMeasurable
  have hpt : ∀ x, ‖(b x).mulVec (Φ x • gradient G x) k‖ ≤ (Λ * (d * M)) * ‖Φ x‖ := fun x => by
    have hE : euclideanNorm (gradient G x) ≤ d * M := by
      refine (euclideanNorm_le_sum_abs_apply _).trans ?_
      calc ∑ i, |gradient G x i| ≤ ∑ _i : Fin d, M :=
            Finset.sum_le_sum fun i _ => hG1 i x
        _ = d * M := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    refine (abs_coord_le_euclideanNorm _ k).trans (((b.elliptic x _).2).trans ?_)
    calc Λ * euclideanNorm (Φ x • gradient G x) =
          Λ * euclideanNorm (gradient G x) * |Φ x| := by
          rw [euclideanNorm_smul]; ring
      _ ≤ Λ * (d * M) * |Φ x| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hΛ0) (abs_nonneg _)
  have hc0 : 0 ≤ Λ * (d * M) := mul_nonneg hΛ0 (mul_nonneg (Nat.cast_nonneg d) hM0)
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm (Eventually.of_forall hpt) 2
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    hΦU.eLpNorm_ne_top) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left hΦl2 hc0)

/-- **The energy estimate for `u^ε`**: from the energy estimate of Lemma C.8 for general fields,
`‖∇u^ε - F‖_{L̲²(U)} ≤ C_8 Λ ‖F‖_{L̲²(U)}` if `u^ε - f ∈ H¹₀(U)` has the gradient `gε - F` and
`∇·(b gε) = 0` weakly in `U`. -/
theorem generalEnergy_le (hΛ0 : 0 ≤ Λ) {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) {C8 : ℝ} (hC8 : 0 < C8)
    (h8 : ∀ (a : GeneralCoefficientField d Λ) (u : Vec d → ℝ) (g : Vec d → Vec d)
      (f : Vec d → ℝ) (F : Vec d → Vec d), H01 U u g →
      MemLp f 2 (volume.restrict U) →
      (∀ i, MemLp (fun x => F x i) 2 (volume.restrict U)) →
      HasWeakDivergence U (fun x => (a x).mulVec (g x) + F x) (fun x => -f x) →
      ENNReal.ofReal (vectorRms volume U g) ≤
        ENNReal.ofReal C8 * negativeSobolevOneNorm 2 U f F)
    (b : GeneralCoefficientField d Λ) {uε f : Vec d → ℝ} {gε F : Vec d → Vec d}
    (huε : H01 U (fun x => uε x - f x) (fun x => gε x - F x))
    (hF2i : ∀ i, MemLp (fun x => F x i) 2 (volume.restrict U))
    (hdivε : HasWeakDivergence U (fun x => (b x).mulVec (gε x)) (fun _ => 0)) {Fr : ℝ}
    (hFr0 : 0 ≤ Fr) (hFrms : vectorRms volume U F ≤ Fr) :
    vectorRms volume U (fun x => gε x - F x) ≤ C8 * (Λ * Fr) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hbF : ∀ i, MemLp (fun x => (b x).mulVec (F x) i) 2 (volume.restrict U) := fun i =>
    memLp_generalCoefficient_mulVec_apply b (memLp_pi_iff.2 hF2i) i
  have hE8 := h8 b (fun x => uε x - f x) (fun x => gε x - F x)
    (fun _ => 0) (fun x => (b x).mulVec (F x)) huε (memLp_const 0)
    hbF (by
      convert hdivε using 2 <;> simp [Matrix.mulVec_sub])
  have hb : negativeSobolevOneNorm 2 U (fun _ => 0)
      (fun x => (b x).mulVec (F x)) ≤ ENNReal.ofReal (Λ * Fr) := by
    refine (negativeSobolevOneNorm_two_zero_le hU0 hbF).trans ?_
    rw [eLpMeanNormOn_two_euclideanNorm_eq hU0 hbF]
    exact ENNReal.ofReal_le_ofReal ((vectorRms_mulVec_general_le hΛ0 b hF2i hUt).trans
      (mul_le_mul_of_nonneg_left hFrms hΛ0))
  have h := hE8.trans (mul_le_mul_right hb _)
  rwa [← ENNReal.ofReal_mul hC8.le, ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hC8.le (mul_nonneg hΛ0 hFr0))] at h

/-- **The estimates of the proof of Theorem 1.17** in real form, from the Meyers estimate (1.62)
and the multipliers on `U`: with
`F_δ = ‖∇f‖_{L̲^{2+δ}(U)}` and `Y = F_δ (r^β + r^{-2-d/2} E'(ε)^{1/2})`, the three terms of (1.59)
are at most `C Y`, `E'(ε)` and `F_δ` are finite, `u^ε, u ∈ H¹(U)` and
`‖∇u^ε‖_{L̲²(U)} + ‖∇u‖_{L̲²(U)} ≤ 2 C_e F_δ`. -/
theorem exists_twoScale_estimate_general_of_meyers (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {U : Set (Vec d)}
    (hUo : IsOpen U) (hUne : U.Nonempty) (hU : U ⊆ triadicCube d 0) {δ : ℝ} (hδ : 0 < δ)
    (hMeyers : ∃ δ₀ CM : ℝ, 0 < δ₀ ∧ 0 ≤ CM ∧ ∀ p : ℝ, 2 < p → ∀ A : Mat d, A.transpose = A →
      (∀ ξ, euclideanSq ξ ≤ dot ξ (A.mulVec ξ)) →
      (∀ ξ, dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ) →
      ∀ (u w : Vec d → ℝ) (g G : Vec d → Vec d),
      IsW1p U (ENNReal.ofReal p) w G →
      H01 U (fun x => u x - w x) (fun x => g x - G x) →
      HasWeakDivergence U (fun x => A.mulVec (g x)) (fun _ => 0) →
      PDE.eLpMeanNormOn U (ENNReal.ofReal (min (2 + δ₀) p)) (fun x => euclideanNorm (g x)) ≤
        ENNReal.ofReal CM * PDE.eLpMeanNormOn U (ENNReal.ofReal (min (2 + δ₀) p))
          (fun x => euclideanNorm (G x)))
    (hMultipliers : ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ ∀ (A : Mat d), A.transpose = A →
      (∀ ξ, euclideanSq ξ ≤ dot ξ (A.mulVec ξ)) →
      (∀ ξ, dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ) →
      ∀ (u : Vec d → ℝ) (g : Vec d → Vec d), MemLp u 2 (volume.restrict U) →
      MemLp g 2 (volume.restrict U) → HasWeakGradient U u g →
      HasWeakDivergence U (fun x => A.mulVec (g x)) (fun _ => 0) →
      ∀ r : ℝ, 0 < r → r < 1 → ∃ (η : Vec d → ℝ) (G : Fin d → Vec d → ℝ),
        Continuous η ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        volume.real {x ∈ U | η x ≠ 1} ≤ L * r ∧
        (∀ j, ContDiff ℝ (⊤ : ℕ∞) (G j)) ∧ (∀ j, HasCompactSupport (G j)) ∧
        (∀ j, tsupport (G j) ⊆ U) ∧
        (∀ᵐ x ∂(volume.restrict U), (fun j => G j x) = η x • g x) ∧
        (∀ j x, |G j x| ≤ K * r⁻¹ ^ 2 * Real.sqrt (r⁻¹ ^ d) *
          Real.sqrt (∫ x in U, euclideanSq (g x))) ∧
        (∀ j i x, |coordinateDerivative i (G j) x| ≤ K * r⁻¹ ^ 2 * Real.sqrt (r⁻¹ ^ d) *
          Real.sqrt (∫ x in U, euclideanSq (g x))) ∧
        (∀ j i k x, |coordinateDerivative k (coordinateDerivative i (G j)) x| ≤
          K * r⁻¹ ^ 2 * Real.sqrt (r⁻¹ ^ d) * Real.sqrt (∫ x in U, euclideanSq (g x)))) :
    ∃ β C Ce : ℝ, 0 < β ∧ 0 ≤ C ∧ 0 ≤ Ce ∧
      ∀ (a : GeneralCoefficientField d Λ) (A : Mat d),
      (∀ ξ, euclideanSq ξ ≤ dot ξ (A.mulVec ξ)) →
      (∀ ξ, euclideanNorm (A.mulVec ξ) ≤ Λ * euclideanNorm ξ) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (φ : Fin d → Vec d → ℝ) (Dφ : Fin d → Vec d → Vec d),
      (∀ k, H1 (triadicCube d (triadicScale ε)) (φ k) (Dφ k)) →
      (∀ k, HasWeakDivergence (triadicCube d (triadicScale ε))
        (fun x => (a x).mulVec (unitVector k + Dφ k x)) (fun _ => 0)) →
      ∀ (f : Vec d → ℝ) (F : Vec d → Vec d), IsW1p U (ENNReal.ofReal (2 + δ)) f F →
      ∀ (uε u : Vec d → ℝ) (gε g : Vec d → Vec d),
      H01 U (fun x => uε x - f x) (fun x => gε x - F x) →
      HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gε x)) (fun _ => 0) →
      H01 U (fun x => u x - f x) (fun x => g x - F x) →
      HasWeakDivergence U (fun x => A.mulVec (g x)) (fun _ => 0) →
      ∀ r : ℝ, 0 < r → r < 1 →
      generalTwoScaleDeviation a A ε φ Dφ ≠ ⊤ ∧
      PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x)) ≠ ⊤ ∧
      H1 U uε gε ∧ H1 U u g ∧
      scalarRms volume U (fun x => uε x - u x) ≤
        C * ((PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x))).toReal *
          (r ^ β + r ^ (-(2 + (d : ℝ) / 2)) *
            (generalTwoScaleDeviation a A ε φ Dφ ^ (1 / 2 : ℝ)).toReal)) ∧
      vectorHatNegativeSobolevNorm U (fun x => gε x - g x) ≤
        ENNReal.ofReal (C *
          ((PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x))).toReal *
          (r ^ β + r ^ (-(2 + (d : ℝ) / 2)) *
            (generalTwoScaleDeviation a A ε φ Dφ ^ (1 / 2 : ℝ)).toReal))) ∧
      vectorHatNegativeSobolevNorm U (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - A.mulVec (g x)) ≤
        ENNReal.ofReal (C *
          ((PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x))).toReal *
          (r ^ β + r ^ (-(2 + (d : ℝ) / 2)) *
            (generalTwoScaleDeviation a A ε φ Dφ ^ (1 / 2 : ℝ)).toReal))) ∧
      vectorRms volume U gε ≤
        Ce * (PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x))).toReal ∧
      vectorRms volume U g ≤
        Ce * (PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x))).toReal := by
  have hd0 : 0 < d := by omega
  have : NeZero d := ⟨hd0.ne'⟩
  have hUcube := subset_cube_of_subset_triadicCube_zero hU
  have hUR := subset_ball_of_subset_triadicCube_zero hd0 hU
  have hUb := isBounded_of_subset_ball hUR
  have hU0 : volume U ≠ 0 := (hUo.measure_pos volume hUne).ne'
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have : IsProbabilityMeasure (PDE.normalizedVolumeOn U) :=
    PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top (pos_iff_ne_zero.2 hU0)
      (lt_top_iff_ne_top.2 hUt)
  obtain ⟨δ₀, CM, hδ₀, hCM, hMey⟩ := hMeyers
  obtain ⟨K, L, hK, hL, hmult⟩ := hMultipliers
  obtain ⟨c, hc, hsteps⟩ := exists_twoScale_steps_general hΛ hUo hUb hU0 hUcube
    (lemma_C_8_energy_general hΛ hUo hUb hU0)
  obtain ⟨C8, hC8, h8⟩ := lemma_C_8_energy_general hΛ hUo hUb hU0
  have hΛ0 : 0 ≤ Λ := by linarith
  have hsr : ∀ (W : Set (Vec d)) (h : Vec d → ℝ), 0 ≤ scalarRms volume W h := fun _ _ =>
    Real.sqrt_nonneg _
  have hvr : ∀ (W : Set (Vec d)) (G : Vec d → Vec d), 0 ≤ vectorRms volume W G := fun _ _ =>
    Real.sqrt_nonneg _
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = min (2 + δ₀) (2 + δ) := ⟨_, rfl⟩
  have hq2 : 2 < q := by rw [hq]; exact lt_min (by linarith) (by linarith)
  have hqp : q ≤ 2 + δ := by rw [hq]; exact min_le_right _ _
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 1 / 2 - 1 / q := ⟨_, rfl⟩
  have hβ0 : 0 < β := by
    have : 1 / q < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hq2
    rw [hβ]; linarith
  have hvU : 0 < (volume U).toReal := ENNReal.toReal_pos hU0 hUt
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (volume U ^ (1 / ENNReal.ofReal q).toReal).toReal := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; exact ENNReal.toReal_nonneg
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ,
      C1 = d * (2 * Λ * (P * CM) * L ^ β) := ⟨_, rfl⟩
  have hC10 : 0 ≤ C1 := by
    rw [hC1]
    exact mul_nonneg (Nat.cast_nonneg d) (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hΛ0)
      (mul_nonneg hP0 hCM)) (Real.rpow_nonneg hL β))
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ((3 : ℝ) ^ d) ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ C2 : ℝ, C2 = d * d * (Λ * d) + (1 + d) * (d * d) + d := ⟨_, rfl⟩
  have hd' : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hC20 : 0 ≤ C2 := by
    rw [hC2]
    exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hd' hd') (mul_nonneg hΛ0 hd'))
      (mul_nonneg (by positivity) (mul_nonneg hd' hd'))) hd'
  obtain ⟨KC, hKC⟩ : ∃ KC : ℝ, KC = K * Real.sqrt (volume U).toReal * CM * T * C2 := ⟨_, rfl⟩
  have hKC0 : 0 ≤ KC := by
    rw [hKC, hT]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK (Real.sqrt_nonneg _)) hCM)
      (Real.rpow_nonneg (by positivity) _)) hC20
  have hCe0 : 0 ≤ C8 * Λ + 1 := add_nonneg (mul_nonneg hC8.le hΛ0) zero_le_one
  refine ⟨β, c * (C1 + KC), CM + (C8 * Λ + 1), hβ0, mul_nonneg hc (add_nonneg hC10 hKC0),
    add_nonneg hCM hCe0,
    fun a A hA1 hA2 ε hε hε1 φ Dφ hφ hsol f F hf uε u gε g huε hdivε hu hdiv r hr0 hr1 => ?_⟩
  have hεne : ε ≠ 0 := hε.ne'
  -- the boundary datum
  have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h2q : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal hq2.le
  have hFi : ∀ i, MemLp (fun x => F x i) (ENNReal.ofReal (2 + δ)) (volume.restrict U) :=
    fun i => hf.2.1.eval i
  have hFp := eLpMeanNormOn_ne_top_of_memLp hU0 hUt (memLp_euclideanNorm_of_coord hFi)
  have hF2 : MemLp F 2 (volume.restrict U) := hf.2.1.mono_exponent h2le
  have hF2i : ∀ i, MemLp (fun x => F x i) 2 (volume.restrict U) := fun i => hF2.eval i
  have hf2 : MemLp f 2 (volume.restrict U) := hf.1.mono_exponent h2le
  obtain ⟨Fr, hFr⟩ : ∃ Fr : ℝ, Fr = (PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ))
      (fun x => euclideanNorm (F x))).toReal := ⟨_, rfl⟩
  rw [← hFr]
  have hFr0 : 0 ≤ Fr := by rw [hFr]; exact ENNReal.toReal_nonneg
  -- the solutions
  have hu2 : MemLp u 2 (volume.restrict U) := by
    have e : (fun x => u x - f x) + f = u := by funext x; simp
    rw [← e]; exact hu.1.add hf2
  have huε2 : MemLp uε 2 (volume.restrict U) := by
    have e : (fun x => uε x - f x) + f = uε := by funext x; simp
    rw [← e]; exact huε.1.add hf2
  have hg2 : MemLp g 2 (volume.restrict U) := by
    have e : (fun x => g x - F x) + F = g := by funext x; simp
    rw [← e]; exact hu.2.1.add hF2
  have hgε2 : MemLp gε 2 (volume.restrict U) := by
    have e : (fun x => gε x - F x) + F = gε := by funext x; simp
    rw [← e]; exact huε.2.1.add hF2
  have hug : HasWeakGradient U u g := by
    simpa only [sub_add_cancel] using hasWeakGradient_add hu.2.2.1 hf.2.2
  have hugε : HasWeakGradient U uε gε := by
    simpa only [sub_add_cancel] using hasWeakGradient_add huε.2.2.1 hf.2.2
  have hgi : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict U) := fun i => hg2.eval i
  have hgεi : ∀ i, MemLp (fun x => gε x i) 2 (volume.restrict U) := fun i => hgε2.eval i
  -- the Meyers estimate
  have hAs : (symmetricPart A).transpose = symmetricPart A := symmetricPart_transpose A
  have hA1s := euclideanSq_le_dot_symmetricPart_mulVec hA1
  have hA2s := dot_symmetricPart_mulVec_le hA2
  have hdivs : HasWeakDivergence U (fun x => (symmetricPart A).mulVec (g x)) (fun _ => 0) :=
    (hasWeakDivergence_mulVec_iff_symmetricPart hug A).1 hdiv
  have hMg := hMey (2 + δ) (by linarith) (symmetricPart A) hAs hA1s hA2s u f g F hf hu hdivs
  rw [← hq] at hMg
  have hFq : PDE.eLpMeanNormOn U (ENNReal.ofReal q) (fun x => euclideanNorm (F x)) ≤
      PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x)) :=
    eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hqp)
  have hFCM : ENNReal.ofReal CM *
      PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFp
  have hgq : PDE.eLpMeanNormOn U (ENNReal.ofReal q) (fun x => euclideanNorm (g x)) ≤
      ENNReal.ofReal CM *
        PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x)) :=
    hMg.trans (mul_le_mul_right hFq _)
  have hgq_ne := ne_top_of_le_ne_top hFCM hgq
  have hgqr : (PDE.eLpMeanNormOn U (ENNReal.ofReal q) (fun x => euclideanNorm (g x))).toReal ≤
      CM * Fr := by
    have h := ENNReal.toReal_mono hFCM hgq
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCM, ← hFr] at h
  have hgrms : vectorRms volume U g ≤ CM * Fr := by
    have hle : PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (g x)) ≤
        PDE.eLpMeanNormOn U (ENNReal.ofReal q) (fun x => euclideanNorm (g x)) :=
      eLpNorm_le_eLpNorm_of_exponent_le h2q
    have h := ENNReal.toReal_mono hgq_ne hle
    rw [eLpMeanNormOn_two_euclideanNorm_eq hU0 hgi, ENNReal.toReal_ofReal (hvr _ _)] at h
    exact h.trans hgqr
  have hFrms : vectorRms volume U F ≤ Fr := by
    have hle : PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (F x)) ≤
        PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x)) :=
      eLpNorm_le_eLpNorm_of_exponent_le h2le
    have h := ENNReal.toReal_mono hFp hle
    rwa [eLpMeanNormOn_two_euclideanNorm_eq hU0 hF2i, ENNReal.toReal_ofReal (hvr _ _), ← hFr] at h
  have hint : Real.sqrt (∫ x in U, euclideanSq (g x)) ≤
      Real.sqrt (volume U).toReal * (CM * Fr) := by
    have e : Real.sqrt (∫ x in U, euclideanSq (g x)) =
        Real.sqrt (volume U).toReal * vectorRms volume U g := by
      rw [vectorRms, setAverage_eq, smul_eq_mul, measureReal_def, ← Real.sqrt_mul hvU.le,
        ← mul_assoc, mul_inv_cancel₀ hvU.ne', one_mul]
    rw [e]
    exact mul_le_mul_of_nonneg_left hgrms (Real.sqrt_nonneg _)
  -- the energy estimate for `u^ε`
  have hgεF : vectorRms volume U (fun x => gε x - F x) ≤ C8 * (Λ * Fr) :=
    generalEnergy_le hΛ0 hU0 hUt hC8 h8 (rescaledGeneralCoefficientField a hεne) huε hF2i hdivε
      hFr0 hFrms
  have hgεrms : vectorRms volume U gε ≤ (CM + (C8 * Λ + 1)) * Fr := by
    calc vectorRms volume U gε ≤ vectorRms volume U (fun x => gε x - F x) + vectorRms volume U F :=
          vectorRms_le_sub_add hU0 hUt hgεi hF2i
      _ ≤ C8 * (Λ * Fr) + Fr := add_le_add hgεF hFrms
      _ ≤ (CM + (C8 * Λ + 1)) * Fr := by
          rw [show (CM + (C8 * Λ + 1)) * Fr = CM * Fr + (C8 * (Λ * Fr) + Fr) by ring]
          exact le_add_of_nonneg_left (mul_nonneg hCM hFr0)
  have hgrms' : vectorRms volume U g ≤ (CM + (C8 * Λ + 1)) * Fr :=
    hgrms.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCe0) hFr0)
  -- the multipliers
  obtain ⟨η, G, hηc, hη01, hηvol, hGs, hGc, hGU, hGη, hG0, hG1, hG2⟩ :=
    hmult (symmetricPart A) hAs hA1s hA2s u g hu2 hg2 hug hdivs r hr0 hr1
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = K * r⁻¹ ^ 2 * Real.sqrt (r⁻¹ ^ d) *
      Real.sqrt (∫ x in U, euclideanSq (g x)) := ⟨_, rfl⟩
  rw [← hM] at hG0 hG1 hG2
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact mul_nonneg (mul_nonneg (mul_nonneg hK (pow_nonneg (inv_nonneg.2 hr0.le) 2))
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hR0 : 0 ≤ r ^ (-(2 + (d : ℝ) / 2)) := Real.rpow_nonneg hr0.le _
  have hrβ0 : 0 ≤ r ^ β := Real.rpow_nonneg hr0.le _
  have hMle : M ≤ K * r ^ (-(2 + (d : ℝ) / 2)) * (Real.sqrt (volume U).toReal * (CM * Fr)) := by
    have e : K * r⁻¹ ^ 2 * Real.sqrt (r⁻¹ ^ d) = K * r ^ (-(2 + (d : ℝ) / 2)) := by
      rw [mul_assoc, inv_sq_mul_sqrt_inv_pow hr0 d]
    rw [hM, e]
    exact mul_le_mul_of_nonneg_left hint (mul_nonneg hK hR0)
  -- the cube `V = ε □_m` and the rescaled correctors
  obtain ⟨V, hVdef⟩ : ∃ V : Set (Vec d), V = ε • triadicCube d (triadicScale ε) := ⟨_, rfl⟩
  obtain ⟨hEne, hUV, hV1, hVt, htT, hΦU, hDΦU, hΦw, hflU, hne, hNs, hΦl2⟩ :=
    rescaledCorrector_facts_general a A hε hε1 hφ hsol hU hVdef
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (generalTwoScaleDeviation a A ε φ Dφ ^ (1 / 2 : ℝ)).toReal :=
    ⟨_, rfl⟩
  rw [← hs] at hNs hΦl2
  rw [← hs]
  have hs0 : 0 ≤ s := by rw [hs]; exact ENNReal.toReal_nonneg
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (volume V).toReal ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  rw [← ht] at htT hΦl2
  rw [← hT] at htT
  have ht0 : 0 ≤ t := by rw [ht]; exact Real.rpow_nonneg ENNReal.toReal_nonneg _
  -- Steps 2–4
  have hdiff : H01 U (fun x => uε x - u x) (fun x => gε x - g x) :=
    (huε.sub hu).congr (fun x => sub_sub_sub_cancel_right _ _ _)
      (fun x => sub_sub_sub_cancel_right _ _ _)
  have hS := hsteps V hUV hV1 hVt (rescaledGeneralCoefficientField a hεne) A u uε η g gε G
    (fun j x => ε * φ j (ε⁻¹ • x)) (fun j x => Dφ j (ε⁻¹ • x)) M
    (fun j i => (negativeSobolevOneNorm 2 V (fun x => ((a (ε⁻¹ • x)).mulVec
      (unitVector j + Dφ j (ε⁻¹ • x)) - A.mulVec (unitVector j)) i) 0).toReal)
    hgi hdiv hdiff hdivε hηc hη01 hGs hGc hGU hGη hΦU hDΦU
    hΦw hflU
    hM0 hG0 hG1 hG2 (fun _ _ => ENNReal.toReal_nonneg)
    (fun j i => (ENNReal.ofReal_toReal (hne j i)).ge)
  -- the boundary layer term
  have hBL : ∀ k, l2 U (fun x => ((1 - η x) • ((rescaledGeneralCoefficientField a hεne x).mulVec (g x) -
      A.mulVec (g x))) k) ≤
        2 * Λ * (P * (CM * Fr)) * (L ^ β * r ^ β) := fun k =>
    generalBoundaryLayer_le hΛ hU0 hUt (rescaledGeneralCoefficientField a hεne) hA2 hηc hη01 hgi
      hq2 hβ hL hCM hFr0 hr0 hP hηvol hgq_ne hgqr k
  -- the corrector terms
  have hT2 : ∀ j k, l2 U (fun x => (rescaledGeneralCoefficientField a hεne x).mulVec
      ((ε * φ j (ε⁻¹ • x)) • gradient (G j) x) k) ≤ Λ * (d * M) * (t * s) := fun j k =>
    generalCorrectorTerm_le hΛ0 (rescaledGeneralCoefficientField a hεne) hM0 (hGs j) (hGc j)
      (hG1 j) (hΦU j) (hΦl2 j) k
  have hM' : M * t * s * C2 ≤ KC * (Fr * (r ^ (-(2 + (d : ℝ) / 2)) * s)) := by
    have hM'0 : 0 ≤ K * r ^ (-(2 + (d : ℝ) / 2)) * (Real.sqrt (volume U).toReal * (CM * Fr)) :=
      mul_nonneg (mul_nonneg hK hR0) (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hCM hFr0))
    calc M * t * s * C2 ≤ (K * r ^ (-(2 + (d : ℝ) / 2)) *
          (Real.sqrt (volume U).toReal * (CM * Fr))) * T * s * C2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul hMle htT ht0 hM'0) hs0) hC20
      _ = KC * (Fr * (r ^ (-(2 + (d : ℝ) / 2)) * s)) := by rw [hKC]; ring
  have hX : generalStepOneConstant U V (rescaledGeneralCoefficientField a hεne) A η g G
      (fun j x => ε * φ j (ε⁻¹ • x)) M (fun j i => (negativeSobolevOneNorm 2 V
        (fun x => ((a (ε⁻¹ • x)).mulVec (unitVector j + Dφ j (ε⁻¹ • x)) -
          A.mulVec (unitVector j)) i) 0).toReal) +
        M * ∑ j, l2 U ((fun j x => ε * φ j (ε⁻¹ • x)) j) ≤
      (C1 + KC) * (Fr * (r ^ β + r ^ (-(2 + (d : ℝ) / 2)) * s)) := by
    have e1 : d * (2 * Λ * (P * (CM * Fr)) * (L ^ β * r ^ β)) +
        M * t * s * (d * d * (Λ * d) + (1 + d) * (d * d) + d) =
          C1 * Fr * r ^ β + M * t * s * C2 := by
      rw [hC1, hC2]; ring
    have h1 : 0 ≤ C1 * (Fr * (r ^ (-(2 + (d : ℝ) / 2)) * s)) :=
      mul_nonneg hC10 (mul_nonneg hFr0 (mul_nonneg hR0 hs0))
    have h2 : 0 ≤ KC * (Fr * r ^ β) := mul_nonneg hKC0 (mul_nonneg hFr0 hrβ0)
    calc _ ≤ _ := generalStepOneConstant_add_le (rescaledGeneralCoefficientField a hεne) A η g G
          (fun j x => ε * φ j (ε⁻¹ • x)) _ hM0 ht0 ht hBL hT2 hNs hΦl2
      _ = C1 * Fr * r ^ β + M * t * s * C2 := e1
      _ ≤ C1 * Fr * r ^ β + KC * (Fr * (r ^ (-(2 + (d : ℝ) / 2)) * s)) := add_le_add le_rfl hM'
      _ ≤ (C1 + KC) * (Fr * (r ^ β + r ^ (-(2 + (d : ℝ) / 2)) * s)) := by
          rw [show (C1 + KC) * (Fr * (r ^ β + r ^ (-(2 + (d : ℝ) / 2)) * s)) =
            C1 * Fr * r ^ β + KC * (Fr * (r ^ (-(2 + (d : ℝ) / 2)) * s)) +
              (C1 * (Fr * (r ^ (-(2 + (d : ℝ) / 2)) * s)) + KC * (Fr * r ^ β)) by ring]
          exact le_add_of_nonneg_right (add_nonneg h1 h2)
  have hcX := (mul_le_mul_of_nonneg_left hX hc).trans_eq (mul_assoc c (C1 + KC) _).symm
  obtain ⟨hS1, hS2, hS3⟩ := hS
  exact ⟨hEne, hFp, ⟨huε2, hgε2, hugε⟩, ⟨hu2, hg2, hug⟩, hS1.trans hcX,
    hS2.trans (ENNReal.ofReal_le_ofReal hcX), hS3.trans (ENNReal.ofReal_le_ofReal hcX),
    hgεrms, hgrms'⟩

end TwoScale

end QSH
