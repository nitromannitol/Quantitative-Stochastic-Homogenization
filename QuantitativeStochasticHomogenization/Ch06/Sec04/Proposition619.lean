import QuantitativeStochasticHomogenization.Ch06.Sec04.Proposition618
import QuantitativeStochasticHomogenization.Ch06.Sec04.DualProblem
import QuantitativeStochasticHomogenization.Ch06.Sec04.WeightedCaccioppoli
import QuantitativeStochasticHomogenization.Ch06.Sec03.Estimate652
import QuantitativeStochasticHomogenization.Ch03.Sec03.KernelSmoothing
import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectedGramLowerBound
import QuantitativeStochasticHomogenization.AppB.ConvexLipschitz

/-!
# Section 6.4: Proposition 6.19 with the regularity (6.78) of the dual problem as a hypothesis

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.4, Proposition 6.19 and its proof.

* `DualRegularity U Λ C₀` is the regularity (6.78) of the homogenized dual problem on `U`, in the form
  consumed by Proposition 6.18 at `(α₁, p₁, γ₁) = (3/4, dualProblemExponent d, 1/p₁)`.
* `proposition_6_19_of_dual_regularity` is `proposition_6_19_statement` for a bounded Lipschitz
  domain `U` with `∃ C₀, DualRegularity U Λ C₀` in place of the convexity or `C^{1,1}` hypothesis.
* `proposition_6_19_of_dual_regularity_convexOrC11` derives the shape of `proposition_6_19_statement`
  from the regularity on bounded convex or `C^{1,1}` domains.

The proof is the book's. Step 1: with `h = v^ε`, the solution `ψ^ε ∈ H¹₀(U)` of `-∇·(a^ε ∇ψ^ε) = h`
and `T_ε` of (6.41), the identity (6.74) and Hölder give (6.75), that is
`‖v^ε‖² ≤ ‖v^ε‖ ‖T_ε‖ + Λ ‖∇T_ε‖ ‖∇ψ^ε‖_{L²(U \ U_{3R(ε)})}` (`eLpNorm_mul_self_le_dual`). The
gradient of `ψ^ε` on the layer is bounded by Proposition 6.18 applied to the extension `Ψ` of the
homogenized solution (`DualRegularity`) at `r = 3R(ε)` if `3R(ε) ≤ 1`, and by the global energy bound
and `Y ≥ 1` otherwise. Lemma 6.13 bounds `T_ε`. Step 2: the weighted Caccioppoli inequality
(`weighted_caccioppoli_rescaled`) and (6.52).
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The regularity (6.78) of the dual problem -/

/-- **The regularity (6.78) of the homogenized dual problem on `U`**, with constant `C₀`: for every
symmetric `A` with ellipticity `[1, Λ]`, every `h ∈ L²(U)` and every solution `ψ ∈ H¹₀(U)` (weak
gradient `Dψ`) of `-∇·(A∇ψ) = h` in `U` there are `Ψ, DΨ` on `ℝ^d` with `Ψ = ψ` and `DΨ = Dψ` almost
everywhere in `U`, `Ψ ∈ W^{1,p₁}(ℝ^d)` with weak gradient `DΨ` (`p₁ = dualProblemExponent d`), and
`‖Ψ‖_{W^{1+3/4, p₁}(ℝ^d)} ≤ C₀ ‖h‖_{L²(U)}`.

This is what Proposition 6.18 at `(α₁, p₁, γ₁) = (3/4, p₁, 1/p₁)` consumes, with `u = Ψ` (the
second derivatives are not used since `α₁ < 1`). It follows from the three inputs of the book with no
further one: Proposition B.18 (after the linear change of variables `x ↦ A^{-1/2} x`, which preserves
convexity and `C^{1,1}`) gives `‖ψ‖_{H²(U)} ≤ C ‖h‖_{L²(U)}` (6.77), uniformly for the matrices `A`
of ellipticity `[1, Λ]`; Proposition B.14 (`H²` case) gives an extension `Ψ ∈ H²(ℝ^d)` of `ψ` with
`‖Ψ‖_{H²(ℝ^d)} ≤ C ‖ψ‖_{H²(U)}`, which may be taken with compact support; and the fractional
Sobolev embedding `H²(ℝ^d) ⊆ W^{1 + α₁, p₁}(ℝ^d)` applied to `Ψ` and to each `∂_k Ψ ∈ H¹(ℝ^d)`
(`α₁ < 1 - d (1/2 - 1/p₁) = 7/8`, `dualProblem_exponents_admissible`) gives the bound (6.78). -/
def DualRegularity (U : Set (Vec d)) (Λ C₀ : ℝ) : Prop :=
  ∀ A : Mat d, A.transpose = A →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (A.mulVec ξ) ∧ dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ h : Vec d → ℝ, MemLp h 2 (volume.restrict U) →
    ∀ (ψ : Vec d → ℝ) (Dψ : Vec d → Vec d), IsDualDirichletSolution (fun _ => A) U h ψ Dψ →
    ∃ (Ψ : Vec d → ℝ) (DΨ : Vec d → Vec d),
      (∀ᵐ x ∂(volume.restrict U), Ψ x = ψ x ∧ DΨ x = Dψ x) ∧
      IsW1p Set.univ (dualProblemExponent d) Ψ DΨ ∧
      sobolevOnePlusNorm (3 / 4) (dualProblemExponent d) Ψ DΨ (fun _ _ => 0) ≤
        ENNReal.ofReal C₀ * eLpNorm h 2 (volume.restrict U)

/-- The regularity (6.78) with a constant `C₀` holds with every larger constant. -/
theorem DualRegularity.mono {U : Set (Vec d)} {Λ C₀ C₁ : ℝ} (h : DualRegularity U Λ C₀)
    (hC : C₀ ≤ C₁) : DualRegularity U Λ C₁ := by
  intro A hA hell g hg ψ Dψ hψ
  obtain ⟨Ψ, DΨ, hae, hΨ, hN⟩ := h A hA hell g hg ψ Dψ hψ
  exact ⟨Ψ, DΨ, hae, hΨ, hN.trans (by gcongr)⟩

/-! ## Elementary facts -/

/-- The `L²` norm through the integral of the square. -/
theorem eLpNorm_two_eq_ofReal_sqrt_integral {μ : Measure (Vec d)} {k : Vec d → ℝ}
    (hk : MemLp k 2 μ) :
    eLpNorm k 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, k x ^ 2 ∂μ)) := by
  rw [hk.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  congr 1
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [Real.sqrt_eq_rpow, one_div]

/-- The layer `U \ U_r` of an open set is measurable. -/
theorem measurableSet_diff_innerParallelSet {U : Set (Vec d)} (hU : IsOpen U) (r : ℝ) :
    MeasurableSet (U \ innerParallelSet U r) := by
  have e : innerParallelSet U r = U ∩ {x | r < Metric.infDist x Uᶜ} := rfl
  rw [e]
  exact hU.measurableSet.diff (hU.measurableSet.inter
    (measurableSet_lt measurable_const (Metric.continuous_infDist_pt _).measurable))

/-- `H¹₀(U)` is unchanged when the function and the gradient are modified on null sets of `U`. -/
theorem H01.congr_ae {U : Set (Vec d)} (hU : IsOpen U) {u u' : Vec d → ℝ} {g g' : Vec d → Vec d}
    (h : H01 U u g) (hu : u =ᵐ[volume.restrict U] u') (hg : g =ᵐ[volume.restrict U] g') :
    H01 U u' g' := by
  obtain ⟨hu2, hg2, hw, v, hv, hvu, hvg⟩ := h
  refine ⟨hu2.ae_eq hu, hg2.ae_eq hg, hasWeakGradient_congr_ae hU hw hu hg, v, hv,
    hvu.congr fun n => integral_congr_ae ?_, hvg.congr fun n => integral_congr_ae ?_⟩
  · filter_upwards [hu] with x hx
    simp only [hx]
  · filter_upwards [hg] with x hx
    simp only [hx]

/-! ## The duality identity (6.74) and the bound (6.75) -/

/-- **(6.74)-(6.75).** Let `v - T ∈ H¹₀(U)` with `∇·(b ∇v) = 0` weakly, `ψ` the solution of
`-∇·(b∇ψ) = v` in `H¹₀(U)`, and `∇T = 0` outside `S`. Then
`‖v‖² ≤ ‖v‖ ‖T‖ + Λ ‖∇T‖ ‖∇ψ‖_{L²(S)}` (all norms in `L²(U)` unless indicated). -/
theorem eLpNorm_mul_self_le_dual {Λ : ℝ} (hΛ : 1 ≤ Λ) {b : Vec d → Mat d}
    (hb : IsSymmetricEllipticField Λ b) {U S : Set (Vec d)} (hS : MeasurableSet S)
    {v T ψ : Vec d → ℝ} {gv DT Dψ : Vec d → Vec d}
    (hv : MemLp v 2 (volume.restrict U)) (hT : MemLp T 2 (volume.restrict U))
    (hgv : MemLp gv 2 (volume.restrict U)) (hDT : MemLp DT 2 (volume.restrict U))
    (hz : H01 U (fun x => v x - T x) (fun x => gv x - DT x))
    (hdiv : HasWeakDivergence U (fun x => (b x).mulVec (gv x)) (fun _ => 0))
    (hψ : IsDualDirichletSolution b U v ψ Dψ)
    (hDTS : ∀ᵐ x ∂(volume.restrict U), x ∉ S → DT x = 0) :
    eLpNorm v 2 (volume.restrict U) * eLpNorm v 2 (volume.restrict U) ≤
      eLpNorm v 2 (volume.restrict U) * eLpNorm T 2 (volume.restrict U) +
        ENNReal.ofReal Λ * eLpNorm (fun x => euclideanNorm (DT x)) 2 (volume.restrict U) *
          eLpNorm (S.indicator fun x => euclideanNorm (Dψ x)) 2 (volume.restrict U) := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have hDψ : MemLp Dψ 2 (volume.restrict U) := hψ.1.2.1
  have hbgv := hb.memLp_mulVec hgv
  have e1 := hψ.2.1 (fun x => v x - T x) (fun x => gv x - DT x) hz
  have e2 := HasWeakDivergence.setIntegral_dot_eq_zero_of_H01 hbgv hdiv hψ.1
  have e3 : ∫ x in U, dot (gv x) ((b x).mulVec (Dψ x)) = 0 := by
    rw [← e2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
      (BaseExponent.dot_mulVec_comm (hb.symmetric x) (gv x) (Dψ x)).trans (dot_comm' _ _))
  have i1 := hb.integrable_dot_mulVec (U := U) hgv hDψ
  have i2 := hb.integrable_dot_mulVec (U := U) hDT hDψ
  have e4 : ∫ x in U, dot (gv x - DT x) ((b x).mulVec (Dψ x)) =
      (∫ x in U, dot (gv x) ((b x).mulVec (Dψ x))) -
        ∫ x in U, dot (DT x) ((b x).mulVec (Dψ x)) := by
    rw [← integral_sub i1 i2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have j1 : Integrable (fun x => v x * v x) (volume.restrict U) := hv.integrable_mul hv
  have j2 : Integrable (fun x => T x * v x) (volume.restrict U) := hT.integrable_mul hv
  have e5 : ∫ x in U, (v x - T x) * v x =
      (∫ x in U, v x * v x) - ∫ x in U, T x * v x := by
    rw [← integral_sub j1 j2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  have hI : ∫ x in U, v x * v x =
      (∫ x in U, T x * v x) - ∫ x in U, dot (DT x) ((b x).mulVec (Dψ x)) := by
    rw [e4, e3, e5] at e1
    linarith
  have hf : MemLp (fun x => euclideanNorm (DT x)) 2 (volume.restrict U) :=
    memLp_euclideanNorm_of_memLp_two hDT
  have hg : MemLp (S.indicator fun x => euclideanNorm (Dψ x)) 2 (volume.restrict U) :=
    (memLp_euclideanNorm_of_memLp_two hDψ).indicator hS
  have hpt : ∀ᵐ x ∂(volume.restrict U), ‖dot (DT x) ((b x).mulVec (Dψ x))‖ ≤
      Λ * (euclideanNorm (DT x) * S.indicator (fun x => euclideanNorm (Dψ x)) x) := by
    filter_upwards [hDTS] with x hx
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS, Real.norm_eq_abs]
      calc |dot (DT x) ((b x).mulVec (Dψ x))|
          ≤ euclideanNorm (DT x) * euclideanNorm ((b x).mulVec (Dψ x)) :=
            abs_dot_le_euclideanNorm_mul _ _
        _ ≤ euclideanNorm (DT x) * (Λ * euclideanNorm (Dψ x)) :=
            mul_le_mul_of_nonneg_left (hb.elliptic x _).2 (euclideanNorm_nonneg _)
        _ = Λ * (euclideanNorm (DT x) * euclideanNorm (Dψ x)) := by ring
    · have h0 : dot (0 : Vec d) ((b x).mulVec (Dψ x)) = 0 := by simp [dot]
      rw [hx hxS, h0, Set.indicator_of_notMem hxS]
      simp
  have hint : ‖∫ x in U, dot (DT x) ((b x).mulVec (Dψ x))‖ ≤
      Λ * ∫ x in U, euclideanNorm (DT x) * S.indicator (fun x => euclideanNorm (Dψ x)) x := by
    have h := norm_integral_le_of_norm_le ((hf.integrable_mul hg).const_mul Λ) hpt
    rwa [integral_const_mul] at h
  have hcs : |∫ x in U, euclideanNorm (DT x) * S.indicator (fun x => euclideanNorm (Dψ x)) x| ≤
      Real.sqrt (∫ x in U, euclideanNorm (DT x) ^ 2) *
        Real.sqrt (∫ x in U, (S.indicator fun x => euclideanNorm (Dψ x)) x ^ 2) :=
    abs_integral_mul_le_sqrt_mul_sqrt hf hg
  have hcs2 : |∫ x in U, T x * v x| ≤
      Real.sqrt (∫ x in U, T x ^ 2) * Real.sqrt (∫ x in U, v x ^ 2) :=
    abs_integral_mul_le_sqrt_mul_sqrt hT hv
  have hA0 : 0 ≤ Real.sqrt (∫ x in U, v x ^ 2) := Real.sqrt_nonneg _
  have hBt0 : 0 ≤ Real.sqrt (∫ x in U, T x ^ 2) := Real.sqrt_nonneg _
  have hFn0 : 0 ≤ Real.sqrt (∫ x in U, euclideanNorm (DT x) ^ 2) := Real.sqrt_nonneg _
  have hGn0 : 0 ≤ Real.sqrt (∫ x in U, (S.indicator fun x => euclideanNorm (Dψ x)) x ^ 2) :=
    Real.sqrt_nonneg _
  have hvv : ∫ x in U, v x * v x = Real.sqrt (∫ x in U, v x ^ 2) * Real.sqrt (∫ x in U, v x ^ 2) := by
    rw [Real.mul_self_sqrt (integral_nonneg fun x => sq_nonneg _)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (sq (v x)).symm)
  have hreal : Real.sqrt (∫ x in U, v x ^ 2) * Real.sqrt (∫ x in U, v x ^ 2) ≤
      Real.sqrt (∫ x in U, v x ^ 2) * Real.sqrt (∫ x in U, T x ^ 2) +
        Λ * Real.sqrt (∫ x in U, euclideanNorm (DT x) ^ 2) *
          Real.sqrt (∫ x in U, (S.indicator fun x => euclideanNorm (Dψ x)) x ^ 2) := by
    have h1 : ∫ x in U, T x * v x ≤ |∫ x in U, T x * v x| := le_abs_self _
    have h2 : -∫ x in U, dot (DT x) ((b x).mulVec (Dψ x)) ≤
        ‖∫ x in U, dot (DT x) ((b x).mulVec (Dψ x))‖ := by
      rw [Real.norm_eq_abs]
      exact neg_le_abs _
    have h3 : ∫ x in U, euclideanNorm (DT x) *
        S.indicator (fun x => euclideanNorm (Dψ x)) x ≤
        |∫ x in U, euclideanNorm (DT x) * S.indicator (fun x => euclideanNorm (Dψ x)) x| :=
      le_abs_self _
    have h4 := mul_le_mul_of_nonneg_left (h3.trans hcs) hΛ0
    rw [hvv] at hI
    nlinarith [hI, hint, hcs2, h1, h2, h4]
  rw [eLpNorm_two_eq_ofReal_sqrt_integral hv, eLpNorm_two_eq_ofReal_sqrt_integral hT,
    eLpNorm_two_eq_ofReal_sqrt_integral hf, eLpNorm_two_eq_ofReal_sqrt_integral hg]
  have h := ENNReal.ofReal_le_ofReal hreal
  rwa [ENNReal.ofReal_add (mul_nonneg hA0 hBt0) (mul_nonneg (mul_nonneg hΛ0 hFn0) hGn0),
    ENNReal.ofReal_mul hA0, ENNReal.ofReal_mul hA0,
    ENNReal.ofReal_mul (mul_nonneg hΛ0 hFn0), ENNReal.ofReal_mul hΛ0] at h

/-! ## The weighted estimate of Step 2 -/

/-- **Step 2 of the proof of Proposition 6.19.** If `v ∈ H¹(U)` with weak gradient `gv` and
`∇·(a^ε gv) = 0` weakly in `U`, then
`‖ρ_U^ε ∇v‖_{L²(U)} ≤ C(d, Λ)^{1/2} ‖v‖_{L²(U)} + ε ‖∇v‖_{L²(U)}`. -/
theorem eLpNorm_boundaryWeight_mul_le {Λ : ℝ} (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {ε : ℝ}
    (hε : 0 < ε) {U : Set (Vec d)} {v : Vec d → ℝ} {gv : Vec d → Vec d} (hv : H1 U v gv)
    (hdiv : HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gv x)) (fun _ => 0)) :
    eLpNorm (fun x => boundaryWeight U ε x * euclideanNorm (gv x)) 2 (volume.restrict U) ≤
      ENNReal.ofReal (Real.sqrt (weightedCaccioppoliConstant d Λ)) *
          eLpNorm v 2 (volume.restrict U) +
        ENNReal.ofReal ε * eLpNorm (fun x => euclideanNorm (gv x)) 2 (volume.restrict U) := by
  have hwc := weighted_caccioppoli_rescaled hΛ a hε hv hdiv
  have hint := (weighted_caccioppoli_infDist hΛ (rescaledCoefficientField a hε.ne') hv hdiv).1
  have hgi := integrable_euclideanSq_of_memLp hv.2.1
  have hmeas : AEStronglyMeasurable
      (fun x => euclideanSq (gv x) * (max ε (Metric.infDist x Uᶜ)) ^ 2) (volume.restrict U) :=
    hgi.aestronglyMeasurable.mul
      ((continuous_const.max (Metric.continuous_infDist_pt Uᶜ)).pow 2).aestronglyMeasurable
  have hint2 : Integrable (fun x => euclideanSq (gv x) * (max ε (Metric.infDist x Uᶜ)) ^ 2)
      (volume.restrict U) := by
    refine (hint.add (hgi.const_mul (ε ^ 2))).mono' hmeas (Filter.Eventually.of_forall fun x => ?_)
    have h1 : (max ε (Metric.infDist x Uᶜ)) ^ 2 ≤ ε ^ 2 + Metric.infDist x Uᶜ ^ 2 := by
      rcases le_total ε (Metric.infDist x Uᶜ) with h | h
      · rw [max_eq_right h]
        nlinarith [sq_nonneg ε]
      · rw [max_eq_left h]
        nlinarith [sq_nonneg (Metric.infDist x Uᶜ)]
    have h2 := mul_le_mul_of_nonneg_left h1 (euclideanSq_nonneg (gv x))
    rw [Real.norm_of_nonneg (mul_nonneg (euclideanSq_nonneg _) (sq_nonneg _))]
    show _ ≤ euclideanSq (gv x) * Metric.infDist x Uᶜ ^ 2 + ε ^ 2 * euclideanSq (gv x)
    nlinarith
  have hnorm : ∀ x, euclideanNorm (gv x) ^ 2 = euclideanSq (gv x) := fun x =>
    Real.sq_sqrt (euclideanSq_nonneg _)
  have hmeas2 : AEStronglyMeasurable
      (fun x => boundaryWeight U ε x * euclideanNorm (gv x)) (volume.restrict U) := by
    have h1 := (memLp_euclideanNorm_of_memLp_two hv.2.1).aestronglyMeasurable
    exact ((continuous_const.max (Metric.continuous_infDist_pt Uᶜ)).aestronglyMeasurable).mul h1
  have hρ : MemLp (fun x => boundaryWeight U ε x * euclideanNorm (gv x)) 2
      (volume.restrict U) := by
    refine (memLp_two_iff_integrable_sq hmeas2).2 ?_
    refine hint2.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [boundaryWeight, mul_pow, hnorm]
    ring
  have hgn : MemLp (fun x => euclideanNorm (gv x)) 2 (volume.restrict U) :=
    memLp_euclideanNorm_of_memLp_two hv.2.1
  rw [eLpNorm_two_eq_ofReal_sqrt_integral hρ, eLpNorm_two_eq_ofReal_sqrt_integral hv.1,
    eLpNorm_two_eq_ofReal_sqrt_integral hgn]
  have hC0 : 0 ≤ weightedCaccioppoliConstant d Λ := weightedCaccioppoliConstant_nonneg d hΛ
  have hI1 : ∫ x in U, (boundaryWeight U ε x * euclideanNorm (gv x)) ^ 2 ≤
      weightedCaccioppoliConstant d Λ * (∫ x in U, v x ^ 2) +
        ε ^ 2 * ∫ x in U, euclideanNorm (gv x) ^ 2 := by
    have e1 : ∫ x in U, (boundaryWeight U ε x * euclideanNorm (gv x)) ^ 2 =
        ∫ x in U, euclideanSq (gv x) * (max ε (Metric.infDist x Uᶜ)) ^ 2 :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => by
        simp only [boundaryWeight, mul_pow, hnorm]
        ring)
    have e2 : ∫ x in U, euclideanNorm (gv x) ^ 2 = ∫ x in U, euclideanSq (gv x) :=
      integral_congr_ae (Filter.Eventually.of_forall hnorm)
    rw [e1, e2]
    exact hwc
  have hv0 : 0 ≤ ∫ x in U, v x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hg0 : 0 ≤ ∫ x in U, euclideanNorm (gv x) ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hs : Real.sqrt (∫ x in U, (boundaryWeight U ε x * euclideanNorm (gv x)) ^ 2) ≤
      Real.sqrt (weightedCaccioppoliConstant d Λ) * Real.sqrt (∫ x in U, v x ^ 2) +
        ε * Real.sqrt (∫ x in U, euclideanNorm (gv x) ^ 2) := by
    refine (Real.sqrt_le_sqrt hI1).trans ?_
    have hx := Real.sqrt_nonneg (weightedCaccioppoliConstant d Λ)
    have hy := Real.sqrt_nonneg (∫ x in U, v x ^ 2)
    have hz := Real.sqrt_nonneg (∫ x in U, euclideanNorm (gv x) ^ 2)
    rw [Real.sqrt_le_left (by positivity)]
    have e1 := Real.sq_sqrt hC0
    have e2 := Real.sq_sqrt hv0
    have e3 := Real.sq_sqrt hg0
    nlinarith [mul_nonneg (mul_nonneg hx hy) (mul_nonneg hε.le hz)]
  calc ENNReal.ofReal (Real.sqrt (∫ x in U, (boundaryWeight U ε x * euclideanNorm (gv x)) ^ 2))
      ≤ ENNReal.ofReal (Real.sqrt (weightedCaccioppoliConstant d Λ) *
          Real.sqrt (∫ x in U, v x ^ 2) +
            ε * Real.sqrt (∫ x in U, euclideanNorm (gv x) ^ 2)) := ENNReal.ofReal_le_ofReal hs
    _ = _ := by
      rw [ENNReal.ofReal_add (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg hε.le (Real.sqrt_nonneg _)), ENNReal.ofReal_mul (Real.sqrt_nonneg _),
        ENNReal.ofReal_mul hε.le]

/-! ## The extension of the homogenized dual solution -/

/-- If `ψ^ε` and `ψ̄` solve the dual problems for `b` and the constant matrix `A` with the same
source, and `Ψ = ψ̄`, `DΨ = Dψ̄` almost everywhere in `U`, then `ψ^ε - Ψ ∈ H¹₀(U)` and
`∇·(b ∇ψ^ε - A ∇Ψ) = 0` weakly in `U`: the hypotheses of Proposition 6.18 for the dual problem. -/
theorem dual_extension_data {U : Set (Vec d)} (hU : IsOpen U) {b : Vec d → Mat d} {A : Mat d}
    {h : Vec d → ℝ} {ψε ψb Ψ : Vec d → ℝ} {Dψε Dψb DΨ : Vec d → Vec d}
    (hε : IsDualDirichletSolution b U h ψε Dψε)
    (hb : IsDualDirichletSolution (fun _ => A) U h ψb Dψb)
    (hae : ∀ᵐ x ∂(volume.restrict U), Ψ x = ψb x ∧ DΨ x = Dψb x) :
    H01 U (fun x => ψε x - Ψ x) (fun x => Dψε x - DΨ x) ∧
      HasWeakDivergence U (fun x => (b x).mulVec (Dψε x) - A.mulVec (DΨ x)) (fun _ => 0) := by
  refine ⟨(hε.1.sub hb.1).congr_ae hU ?_ ?_, ?_⟩
  · filter_upwards [hae] with x hx
    simp only [hx.1]
  · filter_upwards [hae] with x hx
    simp only [hx.2]
  · have h1 := hasWeakDivergence_sub hε.2.2 hb.2.2
    have h2 : (fun x => -h x - -h x) = fun _ => 0 := funext fun x => sub_self _
    rw [h2] at h1
    refine h1.congr_ae_restrict hU ?_
    filter_upwards [hae] with x hx
    simp only [hx.2]

/-! ## Proposition 6.19 with (6.78) as a hypothesis -/

/-- **Proposition 6.19** (6.71), deterministic form, for a bounded Lipschitz domain `U` on which the
regularity (6.78) of the dual problem holds (`DualRegularity`): the body of
`proposition_6_19_statement` with `IsConvexOrC11Domain U` replaced by `IsLipschitzDomain U` and
`∃ C₀, DualRegularity U Λ C₀`. -/
def proposition_6_19_of_dual_regularity_statement : Prop :=
  ∀ (d : ℕ) (Λ α γ : ℝ) (p : ℝ≥0∞), 2 ≤ d → 0 < α → α ≤ 1 → 2 < p → 0 ≤ γ →
    γ ≤ 1 / p.toReal → γ < α →
  ∀ U : Set (Vec d), Bornology.IsBounded U → IsLipschitzDomain U →
    (∃ C₀ : ℝ, DualRegularity U Λ C₀) →
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d), aBar.transpose = aBar →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ (D : CorrectorData a aBar) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
    ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
    IsW1p Set.univ p u Du → (α = 1 → ∀ k : Fin d, IsW1p Set.univ p (fun x => Du x k) (D2u k)) →
    ∀ Dw : Vec d → Vec d, HasWeakGradient U (twoScaleExpansion ε u Du D.φ) Dw →
    ∀ (vε : Vec d → ℝ) (gv : Vec d → Vec d),
    H01 U (fun x => vε x - (twoScaleExpansion ε u Du D.φ x - u x))
      (fun x => gv x - (Dw x - Du x)) →
    HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gv x)) (fun _ => 0) →
      eLpNorm vε 2 (volume.restrict U) +
          eLpNorm (fun x => boundaryWeight U ε x * euclideanNorm (gv x)) 2 (volume.restrict U) ≤
        ENNReal.ofReal C * boundaryLayerSolutionX U ε p α γ D.φ D.Dφ D.S *
          sobolevOnePlusNorm α p u Du D2u

/-- **Proposition 6.19** (6.71), deterministic form, from the regularity (6.78) of the dual problem
(`proposition_6_19_of_dual_regularity_statement`). -/
theorem proposition_6_19_of_dual_regularity : proposition_6_19_of_dual_regularity_statement := by
  intro d Λ α γ p hd hα0 hα1 hp hγ0 hγp hγα U hUb hUl hdr
  have : NeZero d := ⟨by omega⟩
  have hUo : IsOpen U := hUl.1
  obtain ⟨C₀, hC₀⟩ := hdr
  have hC₁ : DualRegularity U Λ (max C₀ 1) := hC₀.mono (le_max_left _ _)
  have hC₁pos : 0 < max C₀ 1 := lt_max_of_lt_right one_pos
  obtain ⟨hp₁, hγ₁0, hγ₁α, -, -⟩ := dualProblem_exponents_admissible (d := d) (by omega)
  obtain ⟨C18, hC18, h18⟩ := proposition_6_18 d Λ (3 / 4) (1 / (dualProblemExponent d).toReal)
    (dualProblemExponent d) hd (by norm_num) (by norm_num) hp₁ hγ₁0 le_rfl hγ₁α U hUl hUb
  obtain ⟨C13, hC13, h13⟩ := lemma_6_13 d p α γ hd hp hα0 hα1 hγ0 hγp hγα U hUl hUb
  obtain ⟨C52, hC52, h52⟩ := estimate_6_52 d Λ α γ p hd hα0 hα1 hp hγ0 hγp hγα U hUl hUb
  obtain ⟨Cd, hCd, hdual⟩ := exists_dual_dirichlet_solution_coefficientField (d := d) hUb
  obtain ⟨Cc, hCc, hdualc⟩ := exists_dual_dirichlet_solution_const (d := d) hUb
  obtain ⟨K1, hK1a, hK1b, hK1pos⟩ : ∃ K1 : ℝ, C18 * Real.sqrt 3 * max C₀ 1 ≤ K1 ∧
      Real.sqrt Cd * Real.sqrt 3 ≤ K1 ∧ 0 < K1 :=
    ⟨max (C18 * Real.sqrt 3 * max C₀ 1) (Real.sqrt Cd * Real.sqrt 3), le_max_left _ _,
      le_max_right _ _, lt_of_lt_of_le (by positivity) (le_max_left _ _)⟩
  have hΛ1 : 0 < max Λ 1 := lt_max_of_lt_right one_pos
  refine ⟨C13 * (1 + max Λ 1 * K1) * (1 + Real.sqrt (weightedCaccioppoliConstant d (max Λ 1))) +
    2 * C52, by positivity, ?_⟩
  intro a aBar hsym hell D ε hε hε2 u Du D2u hu hu1 Dw hDw vε gv hH hdiv
  have hΛ : 1 ≤ Λ := a.one_le (by omega)
  have hmax : max Λ 1 = Λ := max_eq_left hΛ
  rw [hmax]
  have hΛ0 : 0 < Λ := by linarith
  have hR : 0 < boundaryLayerWidth d ε := boundaryLayerWidth_pos hε hε2
  have hR1 : boundaryLayerWidth d ε ≤ 1 := boundaryLayerWidth_le_one hε hε2
  have hεR : ε ≤ 2 * boundaryLayerWidth d ε := le_two_mul_boundaryLayerWidth hε hε2
  have hRsq : boundaryLayerWidth d ε ≤ Real.sqrt (boundaryLayerWidth d ε) := by
    refine (Real.le_sqrt' hR).2 ?_
    nlinarith
  have hu' : IsH1Loc u Du := hu.isH1Loc hp.le
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = dirichletLayerY U (3 * boundaryLayerWidth d ε) ε
      (dualProblemExponent d) (3 / 4) (1 / (dualProblemExponent d).toReal) D.φ D.Dφ D.S :=
    ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := by
    rw [hYdef]
    unfold dirichletLayerY
    exact le_trans le_add_self (le_trans le_self_add le_self_add)
  obtain ⟨Z, hZdef⟩ : ∃ Z, Z = boundaryLayerZ U ε p α γ D.φ D.Dφ := ⟨_, rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ N, N = sobolevOnePlusNorm α p u Du D2u := ⟨_, rfl⟩
  unfold boundaryLayerSolutionX
  rw [← hYdef, ← hZdef, ← hNdef]
  set C : ℝ := C13 * (1 + Λ * K1) * (1 + Real.sqrt (weightedCaccioppoliConstant d Λ)) +
    2 * C52 with hCdef
  have hCpos : 0 < C := by positivity
  by_cases hZN : Z * N = ⊤
  · have e : ENNReal.ofReal C * (ENNReal.ofReal (Real.sqrt (boundaryLayerWidth d ε)) * Y * Z) * N =
        (ENNReal.ofReal C * ENNReal.ofReal (Real.sqrt (boundaryLayerWidth d ε)) * Y) * (Z * N) := by
      ring
    rw [e, hZN, ENNReal.mul_top (mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.2 hCpos).ne'
      (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hR)).ne') (zero_lt_one.trans_le hY1).ne')]
    exact le_top
  have hZNlt : Z * N < ⊤ := lt_top_iff_ne_top.2 hZN
  -- Lemma 6.13
  obtain ⟨⟨DT, hDT0⟩, hb13⟩ := h13 Λ a aBar D ε hε hε2 u Du D2u hu hu1
  have hDT : HasWeakGradient U (boundaryLayerTest U ε u Du D.φ) DT :=
    hDT0.mono (Set.subset_univ U)
  have hB := hb13 DT hDT
  rw [← hZdef, ← hNdef] at hB
  have hBfin : ENNReal.ofReal C13 * Z * N < ⊤ := by
    rw [mul_assoc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hZNlt
  have hDTn : eLpNorm (fun x => euclideanNorm (DT x)) 2 (volume.restrict U) ≤
      ENNReal.ofReal C13 * Z * N := le_trans le_add_self hB
  have hTn : eLpNorm (boundaryLayerTest U ε u Du D.φ) 2 (volume.restrict U) ≤
      ENNReal.ofReal (boundaryLayerWidth d ε) * (ENNReal.ofReal C13 * Z * N) := by
    have h1 : ENNReal.ofReal (boundaryLayerWidth d ε)⁻¹ *
        eLpNorm (boundaryLayerTest U ε u Du D.φ) 2 (volume.restrict U) ≤
        ENNReal.ofReal C13 * Z * N := le_trans le_self_add hB
    calc eLpNorm (boundaryLayerTest U ε u Du D.φ) 2 (volume.restrict U)
        = ENNReal.ofReal (boundaryLayerWidth d ε) *
            (ENNReal.ofReal (boundaryLayerWidth d ε)⁻¹ *
              eLpNorm (boundaryLayerTest U ε u Du D.φ) 2 (volume.restrict U)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hR.le, mul_inv_cancel₀ hR.ne', ENNReal.ofReal_one,
            one_mul]
      _ ≤ _ := by gcongr
  have hDT2 : MemLp DT 2 (volume.restrict U) :=
    memLp_two_of_eLpNorm_euclideanNorm_lt_top (fun i => (hDT i).2.1.aestronglyMeasurable)
      (lt_of_le_of_lt hDTn hBfin)
  have hT2 : MemLp (boundaryLayerTest U ε u Du D.φ) 2 (volume.restrict U) :=
    lt_of_le_of_lt hTn (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBfin)
  obtain ⟨hwu2, hDw2⟩ := memLp_twoScaleExpansion_sub_of_isBounded D hε hu' hUo hUb hDw
  have hu1' : HasWeakGradient U u Du := hu.2.2.mono (Set.subset_univ U)
  have hTH := h01_boundaryLayerTest_sub hUo hUb hε hε2 hu1' hDw hwu2 hDw2 hDT
  have hz : H01 U (fun x => vε x - boundaryLayerTest U ε u Du D.φ x)
      (fun x => gv x - DT x) :=
    (hH.sub hTH).congr (fun x => by ring) (fun x => by
      funext i
      simp only [Pi.sub_apply]
      ring)
  have hDw2' : MemLp (fun x => Dw x - Du x) 2 (volume.restrict U) := memLp_pi_iff.mpr hDw2
  have hgv : MemLp gv 2 (volume.restrict U) := by
    have e : gv = fun x => (gv x - (Dw x - Du x)) + (Dw x - Du x) :=
      funext fun x => (sub_add_cancel _ _).symm
    rw [e]
    exact hH.2.1.add hDw2'
  have hvL2 : MemLp vε 2 (volume.restrict U) := by
    have e : vε = fun x => (vε x - boundaryLayerTest U ε u Du D.φ x) +
        boundaryLayerTest U ε u Du D.φ x := funext fun x => (sub_add_cancel _ _).symm
    rw [e]
    exact hz.1.add hT2
  have hvgrad : HasWeakGradient U vε gv := by
    have h := hasWeakGradient_add hz.2.2.1 hDT
    have e1 : (fun x => (vε x - boundaryLayerTest U ε u Du D.φ x) +
        boundaryLayerTest U ε u Du D.φ x) = vε := funext fun x => sub_add_cancel _ _
    have e2 : (fun x => (gv x - DT x) + DT x) = gv := funext fun x => sub_add_cancel _ _
    rwa [e1, e2] at h
  -- the dual problems
  have hb := IsSymmetricEllipticField.of_coefficientField hΛ a hε
  obtain ⟨ψε, Dψε, hψε, hψεE⟩ := hdual hΛ a hε hvL2
  obtain ⟨ψb, Dψb, hψb, -⟩ := hdualc hΛ hsym hell hvL2
  obtain ⟨Ψ, DΨ, hae, hΨ, hΨN⟩ := hC₁ aBar hsym hell vε hvL2 ψb Dψb hψb
  obtain ⟨hHψ, hdivψ⟩ := dual_extension_data hUo hψε hψb hae
  have hS := measurableSet_diff_innerParallelSet hUo (3 * boundaryLayerWidth d ε)
  obtain ⟨W, hW⟩ : ∃ W, W = ENNReal.ofReal (Real.sqrt (boundaryLayerWidth d ε)) * Y := ⟨_, rfl⟩
  -- the gradient of the dual solution on the layer
  have hlayer : eLpNorm (fun x => euclideanNorm (Dψε x)) 2
      (volume.restrict (U \ innerParallelSet U (3 * boundaryLayerWidth d ε))) ≤
      ENNReal.ofReal K1 * W * eLpNorm vε 2 (volume.restrict U) := by
    by_cases h3R : 3 * boundaryLayerWidth d ε ≤ 1
    · have h := h18 a aBar hsym hell D ε hε hε2 (3 * boundaryLayerWidth d ε) (by linarith) h3R Ψ
        DΨ (fun _ _ => 0) hΨ (fun h => absurd h (by norm_num)) ψε Dψε hHψ hdivψ
      rw [← hYdef] at h
      refine h.trans ?_
      have hmin : min (3 / 4 : ℝ) (1 / 2) = 1 / 2 := by norm_num
      have hsq : (3 * boundaryLayerWidth d ε) ^ (1 / 2 : ℝ) =
          Real.sqrt 3 * Real.sqrt (boundaryLayerWidth d ε) := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]
      rw [hmin, hsq]
      have e : ENNReal.ofReal (C18 * (Real.sqrt 3 * Real.sqrt (boundaryLayerWidth d ε))) =
          ENNReal.ofReal (C18 * Real.sqrt 3) *
            ENNReal.ofReal (Real.sqrt (boundaryLayerWidth d ε)) := by
        rw [← mul_assoc, ENNReal.ofReal_mul (by positivity)]
      calc ENNReal.ofReal (C18 * (Real.sqrt 3 * Real.sqrt (boundaryLayerWidth d ε))) * Y *
            sobolevOnePlusNorm (3 / 4) (dualProblemExponent d) Ψ DΨ (fun _ _ => 0)
          ≤ ENNReal.ofReal (C18 * Real.sqrt 3) *
              ENNReal.ofReal (Real.sqrt (boundaryLayerWidth d ε)) * Y *
              (ENNReal.ofReal (max C₀ 1) * eLpNorm vε 2 (volume.restrict U)) := by
            rw [e]
            gcongr
        _ = ENNReal.ofReal (C18 * Real.sqrt 3 * max C₀ 1) * W *
              eLpNorm vε 2 (volume.restrict U) := by
            rw [ENNReal.ofReal_mul (mul_nonneg hC18.le (Real.sqrt_nonneg 3)),
              ENNReal.ofReal_mul hC18.le, hW]
            ring
        _ ≤ _ := by
            gcongr
    · rw [not_le] at h3R
      have h1 : 1 ≤ Real.sqrt 3 * Real.sqrt (boundaryLayerWidth d ε) := by
        rw [← Real.sqrt_mul (by norm_num)]
        exact Real.one_le_sqrt.2 (by linarith)
      have henergy : eLpNorm (fun x => euclideanNorm (Dψε x)) 2 (volume.restrict U) ≤
          ENNReal.ofReal (Real.sqrt Cd) * eLpNorm vε 2 (volume.restrict U) := by
        refine eLpNorm_le_mul_of_integral_sq_le (memLp_euclideanNorm_of_memLp_two hψε.1.2.1) hvL2
          (Real.sqrt_nonneg _) ?_
        have e1 : ∫ x, euclideanNorm (Dψε x) ^ 2 ∂(volume.restrict U) =
            ∫ x in U, euclideanSq (Dψε x) :=
          integral_congr_ae (Filter.Eventually.of_forall fun x => Real.sq_sqrt (euclideanSq_nonneg _))
        rw [e1, Real.sq_sqrt hCd]
        exact hψεE
      have hc : ENNReal.ofReal (Real.sqrt Cd) ≤ ENNReal.ofReal K1 * W := by
        calc ENNReal.ofReal (Real.sqrt Cd)
            ≤ ENNReal.ofReal (Real.sqrt Cd * Real.sqrt 3 *
                Real.sqrt (boundaryLayerWidth d ε)) :=
              ENNReal.ofReal_le_ofReal (by nlinarith [Real.sqrt_nonneg Cd])
          _ = ENNReal.ofReal (Real.sqrt Cd * Real.sqrt 3) *
                ENNReal.ofReal (Real.sqrt (boundaryLayerWidth d ε)) :=
              ENNReal.ofReal_mul (by positivity)
          _ ≤ ENNReal.ofReal K1 * ENNReal.ofReal (Real.sqrt (boundaryLayerWidth d ε)) * 1 := by
              rw [mul_one]
              gcongr
          _ ≤ ENNReal.ofReal K1 * W := by
              rw [hW, ← mul_assoc]
              gcongr
      calc eLpNorm (fun x => euclideanNorm (Dψε x)) 2
            (volume.restrict (U \ innerParallelSet U (3 * boundaryLayerWidth d ε)))
          ≤ eLpNorm (fun x => euclideanNorm (Dψε x)) 2 (volume.restrict U) :=
            eLpNorm_mono_measure _ (Measure.restrict_mono Set.sdiff_subset le_rfl)
        _ ≤ ENNReal.ofReal (Real.sqrt Cd) * eLpNorm vε 2 (volume.restrict U) := henergy
        _ ≤ _ := by gcongr
  -- the gradient of `T_ε` vanishes outside the layer
  have hDTS : ∀ᵐ x ∂(volume.restrict U),
      x ∉ U \ innerParallelSet U (3 * boundaryLayerWidth d ε) → DT x = 0 := by
    have hae' : DT =ᵐ[volume.restrict U] boundaryLayerTestGradient U ε u Du D.φ D.Dφ :=
      hasWeakGradient_ae_eq_of_isOpen hUo hDT
        ((hasWeakGradient_boundaryLayerTest_of_isW1p hUo.measurableSet D hε hε2 hp.le hu).mono
          (Set.subset_univ U))
    filter_upwards [hae', ae_restrict_mem hUo.measurableSet] with x hx hxU hxS
    rw [hx]
    refine boundaryLayerTestGradient_eq_zero_of_le_infDist hR D.φ D.Dφ u Du ?_
    by_contra hlt
    exact hxS ⟨hxU, fun h => hlt h.2.le⟩
  have hdl := eLpNorm_mul_self_le_dual hΛ hb hS hvL2 hT2 hgv hDT2 hz hdiv hψε hDTS
  have hind : eLpNorm ((U \ innerParallelSet U (3 * boundaryLayerWidth d ε)).indicator
      fun x => euclideanNorm (Dψε x)) 2 (volume.restrict U) =
      eLpNorm (fun x => euclideanNorm (Dψε x)) 2
        (volume.restrict (U \ innerParallelSet U (3 * boundaryLayerWidth d ε))) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hS,
      Measure.restrict_restrict_of_subset Set.sdiff_subset]
  rw [hind] at hdl
  -- Step 1: the estimate of `v^ε`
  have hV : eLpNorm vε 2 (volume.restrict U) ≤
      ENNReal.ofReal (C13 * (1 + Λ * K1)) *
        (ENNReal.ofReal (Real.sqrt (boundaryLayerWidth d ε)) * Y * Z) * N := by
    by_cases ha0 : eLpNorm vε 2 (volume.restrict U) = 0
    · rw [ha0]
      exact bot_le
    have ha_top : eLpNorm vε 2 (volume.restrict U) ≠ ⊤ := hvL2.ne
    have h2 : eLpNorm vε 2 (volume.restrict U) * eLpNorm vε 2 (volume.restrict U) ≤
        eLpNorm vε 2 (volume.restrict U) *
          (eLpNorm (boundaryLayerTest U ε u Du D.φ) 2 (volume.restrict U) +
            ENNReal.ofReal Λ * eLpNorm (fun x => euclideanNorm (DT x)) 2 (volume.restrict U) *
              (ENNReal.ofReal K1 * W)) := by
      calc eLpNorm vε 2 (volume.restrict U) * eLpNorm vε 2 (volume.restrict U)
          ≤ eLpNorm vε 2 (volume.restrict U) *
              eLpNorm (boundaryLayerTest U ε u Du D.φ) 2 (volume.restrict U) +
            ENNReal.ofReal Λ * eLpNorm (fun x => euclideanNorm (DT x)) 2 (volume.restrict U) *
              (ENNReal.ofReal K1 * W * eLpNorm vε 2 (volume.restrict U)) := by
            refine hdl.trans ?_
            gcongr
        _ = _ := by ring
    have h3 := (ENNReal.mul_le_mul_iff_right ha0 ha_top).1 h2
    refine h3.trans ?_
    have hq1 : ENNReal.ofReal (boundaryLayerWidth d ε) * (ENNReal.ofReal C13 * Z * N) ≤
        ENNReal.ofReal C13 *
          (ENNReal.ofReal (Real.sqrt (boundaryLayerWidth d ε)) * Y * Z) * N := by
      calc ENNReal.ofReal (boundaryLayerWidth d ε) * (ENNReal.ofReal C13 * Z * N)
          = ENNReal.ofReal C13 * (ENNReal.ofReal (boundaryLayerWidth d ε) * 1 * Z) * N := by ring
        _ ≤ _ := by gcongr
    have hq2 : ENNReal.ofReal Λ * (ENNReal.ofReal C13 * Z * N) * (ENNReal.ofReal K1 * W) =
        ENNReal.ofReal (C13 * Λ * K1) *
          (ENNReal.ofReal (Real.sqrt (boundaryLayerWidth d ε)) * Y * Z) * N := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), hW]
      ring
    have hq3 : ENNReal.ofReal (C13 * (1 + Λ * K1)) =
        ENNReal.ofReal C13 + ENNReal.ofReal (C13 * Λ * K1) := by
      rw [← ENNReal.ofReal_add hC13.le (by positivity)]
      congr 1
      ring
    calc eLpNorm (boundaryLayerTest U ε u Du D.φ) 2 (volume.restrict U) +
          ENNReal.ofReal Λ * eLpNorm (fun x => euclideanNorm (DT x)) 2 (volume.restrict U) *
            (ENNReal.ofReal K1 * W)
        ≤ ENNReal.ofReal (boundaryLayerWidth d ε) * (ENNReal.ofReal C13 * Z * N) +
            ENNReal.ofReal Λ * (ENNReal.ofReal C13 * Z * N) * (ENNReal.ofReal K1 * W) := by
          gcongr
      _ ≤ ENNReal.ofReal C13 *
              (ENNReal.ofReal (Real.sqrt (boundaryLayerWidth d ε)) * Y * Z) * N +
            ENNReal.ofReal (C13 * Λ * K1) *
              (ENNReal.ofReal (Real.sqrt (boundaryLayerWidth d ε)) * Y * Z) * N := by
          rw [hq2]
          gcongr
      _ = _ := by
          rw [hq3]
          ring
  -- Step 2: the weighted estimate
  have hH1 : H1 U vε gv := ⟨hvL2, hgv, hvgrad⟩
  have hrho := eLpNorm_boundaryWeight_mul_le hΛ a hε hH1 hdiv
  have hgvn : eLpNorm (fun x => euclideanNorm (gv x)) 2 (volume.restrict U) ≤
      ENNReal.ofReal C52 * Z * N := by
    have h := h52 a aBar D ε hε hε2 u Du D2u hu hu1 Dw hDw vε gv hH hdiv
    rwa [← hZdef, ← hNdef] at h
  have hεW : ENNReal.ofReal ε ≤ 2 * ENNReal.ofReal (Real.sqrt (boundaryLayerWidth d ε)) := by
    calc ENNReal.ofReal ε ≤ ENNReal.ofReal (2 * Real.sqrt (boundaryLayerWidth d ε)) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = _ := by
          rw [ENNReal.ofReal_mul (by norm_num)]
          simp
  have hCeq : ENNReal.ofReal C = ENNReal.ofReal (C13 * (1 + Λ * K1)) *
      (1 + ENNReal.ofReal (Real.sqrt (weightedCaccioppoliConstant d Λ))) +
        2 * ENNReal.ofReal C52 := by
    have hK2 : 0 ≤ C13 * (1 + Λ * K1) := by positivity
    have h1 : 0 ≤ Real.sqrt (weightedCaccioppoliConstant d Λ) := Real.sqrt_nonneg _
    have e1 : ENNReal.ofReal (1 + Real.sqrt (weightedCaccioppoliConstant d Λ)) =
        1 + ENNReal.ofReal (Real.sqrt (weightedCaccioppoliConstant d Λ)) := by
      rw [ENNReal.ofReal_add zero_le_one h1, ENNReal.ofReal_one]
    rw [hCdef, ENNReal.ofReal_add (mul_nonneg hK2 (by linarith)) (by positivity),
      ENNReal.ofReal_mul hK2, e1, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_ofNat]
  calc eLpNorm vε 2 (volume.restrict U) +
        eLpNorm (fun x => boundaryWeight U ε x * euclideanNorm (gv x)) 2 (volume.restrict U)
      ≤ eLpNorm vε 2 (volume.restrict U) +
          (ENNReal.ofReal (Real.sqrt (weightedCaccioppoliConstant d Λ)) *
              eLpNorm vε 2 (volume.restrict U) +
            ENNReal.ofReal ε * (ENNReal.ofReal C52 * Z * N)) := by
        gcongr
        exact hrho.trans (by gcongr)
    _ = (1 + ENNReal.ofReal (Real.sqrt (weightedCaccioppoliConstant d Λ))) *
          eLpNorm vε 2 (volume.restrict U) +
        ENNReal.ofReal ε * (ENNReal.ofReal C52 * Z * N) := by ring
    _ ≤ (1 + ENNReal.ofReal (Real.sqrt (weightedCaccioppoliConstant d Λ))) *
          (ENNReal.ofReal (C13 * (1 + Λ * K1)) *
            (ENNReal.ofReal (Real.sqrt (boundaryLayerWidth d ε)) * Y * Z) * N) +
        2 * ENNReal.ofReal (Real.sqrt (boundaryLayerWidth d ε)) *
          (ENNReal.ofReal C52 * Z * N) := by
        gcongr
    _ ≤ (1 + ENNReal.ofReal (Real.sqrt (weightedCaccioppoliConstant d Λ))) *
          (ENNReal.ofReal (C13 * (1 + Λ * K1)) *
            (ENNReal.ofReal (Real.sqrt (boundaryLayerWidth d ε)) * Y * Z) * N) +
        2 * ENNReal.ofReal C52 *
          (ENNReal.ofReal (Real.sqrt (boundaryLayerWidth d ε)) * Y * Z) * N := by
        refine add_le_add le_rfl ?_
        calc 2 * ENNReal.ofReal (Real.sqrt (boundaryLayerWidth d ε)) *
              (ENNReal.ofReal C52 * Z * N)
            = 2 * ENNReal.ofReal C52 *
                (ENNReal.ofReal (Real.sqrt (boundaryLayerWidth d ε)) * 1 * Z) * N := by ring
          _ ≤ _ := by gcongr
    _ = _ := by
        rw [hCeq]
        ring


/-- **Proposition 6.19 on bounded convex or `C^{1,1}` domains**, in the shape of
`proposition_6_19_statement`, from the regularity (6.78) of the dual problem on these domains
(`hreg`) and the fact that a bounded `C^{1,1}` domain is a Lipschitz domain (`hC11`; the convex case
is `isLipschitzDomain_of_convex`). -/
theorem proposition_6_19_of_dual_regularity_convexOrC11
    (hC11 : ∀ (d : ℕ) (U : Set (Vec d)), Bornology.IsBounded U → IsCkAlphaDomain 1 1 U →
      IsLipschitzDomain U)
    (hreg : ∀ (d : ℕ) (Λ : ℝ) (U : Set (Vec d)), Bornology.IsBounded U → IsConvexOrC11Domain U →
      ∃ C₀ : ℝ, DualRegularity U Λ C₀) :
    proposition_6_19_statement := by
  intro d Λ α γ p hd hα0 hα1 hp hγ0 hγp hγα U hUb hU
  have hL : IsLipschitzDomain U := by
    rcases hU with ⟨ho, hne, hc⟩ | h
    · exact isLipschitzDomain_of_convex ho hne hc hUb
    · exact hC11 d U hUb h
  exact proposition_6_19_of_dual_regularity d Λ α γ p hd hα0 hα1 hp hγ0 hγp hγα U hUb hL
    (hreg d Λ U hUb hU)

end QSH
