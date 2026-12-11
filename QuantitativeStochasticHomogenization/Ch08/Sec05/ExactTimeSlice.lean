import QuantitativeStochasticHomogenization.Ch08.Sec05.Statements
import QuantitativeStochasticHomogenization.AppB.DifferenceQuotientH1
import QuantitativeStochasticHomogenization.AppB.ExtensionH2C11
import QuantitativeStochasticHomogenization.Ch03.Sec03.KernelSmoothing
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakProduct
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatVarianceWeakGradient

/-!
# Section 8.5, task M4: the gradient bound at an exact time slice

Armstrong–Kuusi–Mourrat, proof of (8.51) in Theorem 8.15 (AKM.txt 20090–20101), as filled in
the ruling on erratum 8.5-c (i) ("NOT AN ERROR (FILL)": the slice bound at the time `t` is
Remark 8.8, the slice corollary of Theorem 8.7 by Lemmas 8.1 and 8.2; the top slice needs the
centre `(t + δ, x)` or time continuity).

Lemma 8.2 bounds `‖∇u(τ, ·)‖_{L²(B)}` for almost every time `τ`, while (8.51) is a bound at the
single time `t`. The step from almost every `τ` near `t` to `τ = t` is the lower semicontinuity
of the `L²` norm under weak convergence: if `u(τ, ·) → u(t, ·)` locally uniformly and
`‖∇u(τ, ·)‖_{L²(B)} ⩽ M` for almost every `τ ∈ (t, t + δ)`, then `‖∇u(t, ·)‖_{L²(B)} ⩽ M`
(plan, E5: "`P(t', ·) → P(t, ·)` locally uniformly by continuity, the gradients are bounded in
`L²`, so they converge weakly, and the norm is lower semicontinuous").

The weak convergence is tested on smooth compactly supported functions:
`∫ ∂_iu(τ) φ = -∫ u(τ) ∂_iφ → -∫ u(t) ∂_iφ = ∫ ∂_iu(t) φ`. Along a subsequence on which the
norms of the components converge, the limit functional is represented by an `L²` function
(`exists_memLp_eq_integral_mul`), which is `∂_iu(t)` by the uniqueness of weak derivatives.

* `integral_sq_le_of_tendsto_weakPartialDerivative`: one component;
* `integral_euclideanSq_le_of_tendsto_weakGradient`: the gradient, along a sequence;
* `slice_integral_euclideanSq_le_of_ae`: the exact-time slice, for `u` continuous on
  `U × [t, t + δ]` with weak gradients at every time;
* `slice_vectorRms_le_of_ae`: the same in the normalized norm `‖·‖_{L̲²(U)}` of the statements.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem memLp_two_of_isSpatialTest_et {U : Set (Vec d)} {φ : Vec d → ℝ}
    (hφ : IsSpatialTest U φ) (V : Set (Vec d)) : MemLp φ 2 (volume.restrict V) :=
  (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1).restrict V

private theorem locallyIntegrableOn_of_memLp_two_et {U : Set (Vec d)} (hU : IsOpen U)
    {h : Vec d → ℝ} (hh : MemLp h 2 (volume.restrict U)) : LocallyIntegrableOn h U volume := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro k hk hkc
  have hk2 : MemLp h 2 (volume.restrict k) := hh.mono_measure (Measure.restrict_mono hk le_rfl)
  have : IsFiniteMeasure (volume.restrict k) :=
    isFiniteMeasure_restrict.2 hkc.measure_lt_top.ne
  exact hk2.integrable (by norm_num)

/-! ## Lower semicontinuity of the `L²` norm of weak derivatives -/

/-- **One component.** On an open `U`, let `g` be the weak `∂_i` of `f`, and `gₙ ∈ L²(U)` the weak
`∂_i` of `fₙ`, with `∫_U fₙ ∂_iφ → ∫_U f ∂_iφ` for every test function `φ` and
`(∫_U gₙ²)^{1/2} → a`. Then `g ∈ L²(U)` and `∫_U g² ⩽ a²`. -/
theorem integral_sq_le_of_tendsto_weakPartialDerivative {U : Set (Vec d)} (hU : IsOpen U)
    {i : Fin d} {f g : Vec d → ℝ} (hg : HasWeakPartialDerivative U i f g)
    {fn gn : ℕ → Vec d → ℝ} (hgn : ∀ n, HasWeakPartialDerivative U i (fn n) (gn n))
    (hgn2 : ∀ n, MemLp (gn n) 2 (volume.restrict U))
    (hlim : ∀ φ, IsSpatialTest U φ →
      Tendsto (fun n => ∫ x in U, fn n x * coordinateDerivative i φ x) atTop
        (𝓝 (∫ x in U, f x * coordinateDerivative i φ x)))
    {a : ℝ} (ha : Tendsto (fun n => Real.sqrt (∫ x in U, gn n x ^ 2)) atTop (𝓝 a)) :
    MemLp g 2 (volume.restrict U) ∧ ∫ x in U, g x ^ 2 ≤ a ^ 2 := by
  have ha0 : 0 ≤ a := ge_of_tendsto' ha fun n => Real.sqrt_nonneg _
  -- `|∫_U g φ| ⩽ a ‖φ‖_{L²(U)}` on the tests
  have hbd : ∀ φ, IsSpatialTest U φ →
      |∫ x in U, g x * φ x| ≤ a * (eLpNorm φ 2 (volume.restrict U)).toReal := by
    intro φ hφ
    have hφ2 := memLp_two_of_isSpatialTest_et hφ U
    have hnφ : (eLpNorm φ 2 (volume.restrict U)).toReal = Real.sqrt (∫ x in U, φ x ^ 2) := by
      rw [eLpNorm_two_eq_sqrt_integral hφ2, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    rw [hnφ]
    have e : ∀ n, ∫ x in U, gn n x * φ x = -∫ x in U, fn n x * coordinateDerivative i φ x :=
      fun n => by rw [(hgn n).2.2 φ hφ, neg_neg]
    have e0 : ∫ x in U, g x * φ x = -∫ x in U, f x * coordinateDerivative i φ x := by
      rw [hg.2.2 φ hφ, neg_neg]
    have hT : Tendsto (fun n => |∫ x in U, gn n x * φ x|) atTop
        (𝓝 |∫ x in U, g x * φ x|) := by
      simp only [e, e0]
      exact ((hlim φ hφ).neg).abs
    exact le_of_tendsto_of_tendsto' hT (ha.mul_const _) fun n =>
      abs_integral_mul_le_sqrt_mul_sqrt (hgn2 n) hφ2
  -- the Riesz representation of `φ ↦ ∫_U g φ`
  let L : spatialTestSubmodule U →ₗ[ℝ] ℝ :=
    { toFun := fun φ => ∫ x in U, g x * (φ : Vec d → ℝ) x
      map_add' := fun φ ψ => by
        simp only [Submodule.coe_add, Pi.add_apply, mul_add]
        exact integral_add (integrableOn_mul_spatialTest hg.2.1 φ.2)
          (integrableOn_mul_spatialTest hg.2.1 ψ.2)
      map_smul' := fun c φ => by
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← integral_const_mul]
        congr 1
        funext x
        ring }
  obtain ⟨h, hh2, hhn, hhL⟩ := exists_memLp_eq_integral_mul hU L (M := a) fun φ => hbd φ φ.2
  have hwk : HasWeakPartialDerivative U i f h := by
    refine ⟨hg.1, locallyIntegrableOn_of_memLp_two_et hU hh2, fun φ hφ => ?_⟩
    rw [hg.2.2 φ hφ]
    exact congrArg Neg.neg (hhL ⟨φ, hφ⟩)
  have hae' : g =ᵐ[volume.restrict U] h :=
    (ae_restrict_iff' hU.measurableSet).2 (HasWeakPartialDerivative.ae_eq hU hg hwk)
  refine ⟨hh2.ae_eq hae'.symm, ?_⟩
  have hint : ∫ x in U, g x ^ 2 = ∫ x in U, h x ^ 2 :=
    integral_congr_ae (hae'.mono fun x hx => by simp only [hx])
  rw [hint]
  have hs : Real.sqrt (∫ x in U, h x ^ 2) ≤ a := by
    rw [eLpNorm_two_eq_sqrt_integral hh2] at hhn
    exact (ENNReal.ofReal_le_ofReal_iff ha0).1 hhn
  have h0 : 0 ≤ ∫ x in U, h x ^ 2 := integral_nonneg fun x => sq_nonneg _
  calc ∫ x in U, h x ^ 2 = Real.sqrt (∫ x in U, h x ^ 2) ^ 2 := (Real.sq_sqrt h0).symm
    _ ≤ a ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2

/-- `∫_U |G|² = ∑_i ∫_U G_i²` for `G ∈ L²(U)`. -/
private theorem integral_euclideanSq_eq_sum_et {U : Set (Vec d)} {G : Vec d → Vec d}
    (hG : ∀ i, MemLp (fun x => G x i) 2 (volume.restrict U)) :
    ∫ x in U, euclideanSq (G x) = ∑ i, ∫ x in U, G x i ^ 2 := by
  rw [← integral_finsetSum _ fun i _ => (hG i).integrable_sq]
  congr 1
  funext x
  simp [euclideanSq, dot, sq]

/-- **The gradient, along a sequence.** On an open `U`, let `g` be the weak gradient of `f` and
`gₙ ∈ L²(U)` that of `fₙ`, with `∫_U fₙ ∂_iφ → ∫_U f ∂_iφ` for every test function `φ` and every
`i`, and `∫_U |gₙ|² ⩽ M`. Then `g ∈ L²(U)` and `∫_U |g|² ⩽ M`. -/
theorem integral_euclideanSq_le_of_tendsto_weakGradient {U : Set (Vec d)} (hU : IsOpen U)
    {f : Vec d → ℝ} {g : Vec d → Vec d} (hg : HasWeakGradient U f g)
    {fn : ℕ → Vec d → ℝ} {gn : ℕ → Vec d → Vec d} (hgn : ∀ n, HasWeakGradient U (fn n) (gn n))
    (hgn2 : ∀ n i, MemLp (fun x => gn n x i) 2 (volume.restrict U))
    (hlim : ∀ φ, IsSpatialTest U φ → ∀ i,
      Tendsto (fun n => ∫ x in U, fn n x * coordinateDerivative i φ x) atTop
        (𝓝 (∫ x in U, f x * coordinateDerivative i φ x)))
    {M : ℝ} (hM : ∀ n, ∫ x in U, euclideanSq (gn n x) ≤ M) :
    (∀ i, MemLp (fun x => g x i) 2 (volume.restrict U)) ∧ ∫ x in U, euclideanSq (g x) ≤ M := by
  set e : ℕ → Fin d → ℝ := fun n i => Real.sqrt (∫ x in U, gn n x i ^ 2) with he
  set S : Set (Fin d → ℝ) := {v | (∀ i, 0 ≤ v i) ∧ ∑ i, v i ^ 2 ≤ M} with hSdef
  have hS : IsClosed S := by
    have : S = (⋂ i, {v : Fin d → ℝ | 0 ≤ v i}) ∩ {v | ∑ i, v i ^ 2 ≤ M} := by
      ext v
      simp [hSdef]
    rw [this]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (by fun_prop) continuous_const)
  have hSb : Bornology.IsBounded S := by
    refine (isCompact_Icc (a := (0 : Fin d → ℝ)) (b := fun _ => Real.sqrt M)).isBounded.subset ?_
    intro v hv
    refine ⟨fun i => hv.1 i, fun i => ?_⟩
    have hle : v i ^ 2 ≤ M := (Finset.single_le_sum (fun j _ => sq_nonneg (v j))
      (Finset.mem_univ i)).trans hv.2
    exact (le_abs_self _).trans (Real.abs_le_sqrt hle)
  have heS : ∀ n, e n ∈ S := by
    intro n
    refine ⟨fun i => Real.sqrt_nonneg _, ?_⟩
    have h1 : ∀ i, e n i ^ 2 = ∫ x in U, gn n x i ^ 2 := fun i =>
      Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)
    simp only [h1]
    rw [← integral_euclideanSq_eq_sum_et (hgn2 n)]
    exact hM n
  obtain ⟨a, haS, φ, hφ, hφt⟩ := tendsto_subseq_of_bounded hSb heS
  rw [hS.closure_eq] at haS
  have hcomp : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict U) ∧
      ∫ x in U, g x i ^ 2 ≤ a i ^ 2 := fun i =>
    integral_sq_le_of_tendsto_weakPartialDerivative hU (hg i) (fun n => hgn (φ n) i)
      (fun n => hgn2 (φ n) i) (fun ψ hψ => (hlim ψ hψ i).comp hφ.tendsto_atTop)
      (((continuous_apply i).tendsto a).comp hφt)
  refine ⟨fun i => (hcomp i).1, ?_⟩
  rw [integral_euclideanSq_eq_sum_et fun i => (hcomp i).1]
  exact (Finset.sum_le_sum fun i _ => (hcomp i).2).trans haS.2

/-! ## The exact-time slice -/

/-- **The gradient at an exact time slice** (the fill of erratum 8.5-c (i)). On an open `U`, let
`v` be continuous on `U × [t₀, t₀ + δ]`, with weak gradient `Dv(·, t₀)` of `v(·, t₀)` in `U`, and
for almost every `τ ∈ (t₀, t₀ + δ)` let `Dv(·, τ) ∈ L²(U)` be the weak gradient of `v(·, τ)` with
`∫_U |Dv(·, τ)|² ⩽ M`. Then `Dv(·, t₀) ∈ L²(U)` and `∫_U |Dv(·, t₀)|² ⩽ M`. -/
theorem slice_integral_euclideanSq_le_of_ae {U : Set (Vec d)} (hU : IsOpen U)
    {v : Vec d × ℝ → ℝ} {Dv : Vec d × ℝ → Vec d} {t₀ δ M : ℝ} (hδ : 0 < δ)
    (hv : ContinuousOn v (U ×ˢ Icc t₀ (t₀ + δ)))
    (h₀ : HasWeakGradient U (fun x => v (x, t₀)) (fun x => Dv (x, t₀)))
    (hae : ∀ᵐ τ ∂(volume.restrict (Ioo t₀ (t₀ + δ))),
      HasWeakGradient U (fun x => v (x, τ)) (fun x => Dv (x, τ)) ∧
        (∀ i, MemLp (fun x => Dv (x, τ) i) 2 (volume.restrict U)) ∧
        ∫ x in U, euclideanSq (Dv (x, τ)) ≤ M) :
    (∀ i, MemLp (fun x => Dv (x, t₀) i) 2 (volume.restrict U)) ∧
      ∫ x in U, euclideanSq (Dv (x, t₀)) ≤ M := by
  -- good times `τₙ ∈ (t₀, t₀ + δ/(n+1))`
  have hgood : ∀ n : ℕ, ∃ τ, τ ∈ Ioo t₀ (t₀ + δ * (1 / ((n : ℝ) + 1))) ∧
      (HasWeakGradient U (fun x => v (x, τ)) (fun x => Dv (x, τ)) ∧
        (∀ i, MemLp (fun x => Dv (x, τ) i) 2 (volume.restrict U)) ∧
        ∫ x in U, euclideanSq (Dv (x, τ)) ≤ M) := by
    intro n
    have hpos : 0 < δ * (1 / ((n : ℝ) + 1)) := by positivity
    have hle : δ * (1 / ((n : ℝ) + 1)) ≤ δ := by
      have : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      nlinarith
    have hsub : Ioo t₀ (t₀ + δ * (1 / ((n : ℝ) + 1))) ⊆ Ioo t₀ (t₀ + δ) :=
      Ioo_subset_Ioo_right (by linarith)
    refine Measure.exists_mem_of_measure_ne_zero_of_ae ?_ (ae_restrict_of_ae_restrict_of_subset hsub hae)
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  choose τ hτ hτg using hgood
  have hτI : ∀ n, τ n ∈ Icc t₀ (t₀ + δ) := fun n => by
    have hle : δ * (1 / ((n : ℝ) + 1)) ≤ δ := by
      have : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      nlinarith
    exact ⟨(hτ n).1.le, by linarith [(hτ n).2]⟩
  have hτt : Tendsto τ atTop (𝓝 t₀) := by
    have hup : Tendsto (fun n : ℕ => t₀ + δ * (1 / ((n : ℝ) + 1))) atTop (𝓝 t₀) := by
      have := (tendsto_const_nhds (x := t₀)).add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ)
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n => (hτ n).1.le) (fun n => (hτ n).2.le)
  -- the integrals against `∂_iφ` converge (dominated convergence)
  have hlim : ∀ φ, IsSpatialTest U φ → ∀ i,
      Tendsto (fun n => ∫ x in U, v (x, τ n) * coordinateDerivative i φ x) atTop
        (𝓝 (∫ x in U, v (x, t₀) * coordinateDerivative i φ x)) := by
    intro φ hφ i
    have hK : IsCompact (tsupport φ) := hφ.2.1
    obtain ⟨B, hB⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn
      (hv.mono (prod_mono hφ.2.2 subset_rfl) : ContinuousOn v (tsupport φ ×ˢ Icc t₀ (t₀ + δ)))
    have hdφ : Continuous (coordinateDerivative i φ) :=
      (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdφc : HasCompactSupport (coordinateDerivative i φ) :=
      hφ.2.1.fderiv_apply (𝕜 := ℝ) (unitVector i)
    have hz : ∀ x, x ∉ tsupport φ → coordinateDerivative i φ x = 0 := fun x hx => by
      have : fderiv ℝ φ x = 0 := by
        by_contra hne
        exact hx (support_fderiv_subset ℝ (Function.mem_support.2 hne))
      simp [coordinateDerivative, this]
    have hslice : ∀ s ∈ Icc t₀ (t₀ + δ), ContinuousOn (fun x => v (x, s)) U := fun s hs =>
      hv.comp (Continuous.continuousOn (by fun_prop)) fun x hx => ⟨hx, hs⟩
    refine tendsto_integral_of_dominated_convergence (fun x => B * |coordinateDerivative i φ x|)
      (fun n => ((hslice _ (hτI n)).mul hdφ.continuousOn).aestronglyMeasurable hU.measurableSet)
      ((hdφ.integrable_of_hasCompactSupport hdφc).abs.const_mul B).integrableOn
      (fun n => ae_of_all _ fun x => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul]
      by_cases hx : x ∈ tsupport φ
      · have := hB (x, τ n) ⟨hx, hτI n⟩
        rw [Real.norm_eq_abs] at this
        exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
      · simp [hz x hx]
    · refine (ae_restrict_iff' hU.measurableSet).2 (ae_of_all _ fun x hx => ?_)
      have hc : ContinuousWithinAt v (U ×ˢ Icc t₀ (t₀ + δ)) (x, t₀) :=
        hv (x, t₀) ⟨hx, left_mem_Icc.2 (by linarith)⟩
      have hT : Tendsto (fun n => (x, τ n)) atTop (𝓝[U ×ˢ Icc t₀ (t₀ + δ)] (x, t₀)) :=
        tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds hτt,
          Eventually.of_forall fun n => ⟨hx, hτI n⟩⟩
      exact (hc.tendsto.comp hT).mul_const _
  exact integral_euclideanSq_le_of_tendsto_weakGradient hU h₀ (fun n => (hτg n).1)
    (fun n => (hτg n).2.1) hlim (fun n => (hτg n).2.2)

/-- **The exact-time slice in the normalized norm** `‖·‖_{L̲²(U)}` (`vectorRms`), for `U` of
finite positive measure: if `‖Dv(·, τ)‖_{L̲²(U)} ⩽ m` for almost every `τ ∈ (t₀, t₀ + δ)`, then
`‖Dv(·, t₀)‖_{L̲²(U)} ⩽ m`. -/
theorem slice_vectorRms_le_of_ae {U : Set (Vec d)} (hU : IsOpen U) (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) {v : Vec d × ℝ → ℝ} {Dv : Vec d × ℝ → Vec d} {t₀ δ m : ℝ}
    (hδ : 0 < δ) (hm : 0 ≤ m) (hv : ContinuousOn v (U ×ˢ Icc t₀ (t₀ + δ)))
    (h₀ : HasWeakGradient U (fun x => v (x, t₀)) (fun x => Dv (x, t₀)))
    (hae : ∀ᵐ τ ∂(volume.restrict (Ioo t₀ (t₀ + δ))),
      HasWeakGradient U (fun x => v (x, τ)) (fun x => Dv (x, τ)) ∧
        (∀ i, MemLp (fun x => Dv (x, τ) i) 2 (volume.restrict U)) ∧
        vectorRms volume U (fun x => Dv (x, τ)) ≤ m) :
    (∀ i, MemLp (fun x => Dv (x, t₀) i) 2 (volume.restrict U)) ∧
      vectorRms volume U (fun x => Dv (x, t₀)) ≤ m := by
  set c := volume.real U with hc
  have hc0 : 0 < c := ENNReal.toReal_pos hU0 hUt
  have hiff : ∀ G : Vec d → Vec d,
      vectorRms volume U G ≤ m ↔ ∫ x in U, euclideanSq (G x) ≤ m ^ 2 * c := by
    intro G
    have hI0 : 0 ≤ ∫ x in U, euclideanSq (G x) := integral_nonneg fun x => by
      simp only [euclideanSq, dot]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hA : ⨍ x in U, euclideanSq (G x) = c⁻¹ * ∫ x in U, euclideanSq (G x) := by
      rw [setAverage_eq, smul_eq_mul]
    have hA0 : 0 ≤ ⨍ x in U, euclideanSq (G x) := by
      rw [hA]
      exact mul_nonneg (inv_nonneg.2 hc0.le) hI0
    unfold vectorRms
    constructor
    · intro h
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      rw [Real.sq_sqrt hA0, hA] at h2
      rwa [inv_mul_le_iff₀ hc0, mul_comm] at h2
    · intro h
      refine (Real.sqrt_le_sqrt (?_ : ⨍ x in U, euclideanSq (G x) ≤ m ^ 2)).trans_eq
        (Real.sqrt_sq hm)
      rw [hA, inv_mul_le_iff₀ hc0, mul_comm]
      exact h
  have h := slice_integral_euclideanSq_le_of_ae (M := m ^ 2 * c) hU hδ hv h₀
    (hae.mono fun τ hτ => ⟨hτ.1, hτ.2.1, (hiff _).1 hτ.2.2⟩)
  exact ⟨h.1, (hiff _).2 h.2⟩

end QSH
