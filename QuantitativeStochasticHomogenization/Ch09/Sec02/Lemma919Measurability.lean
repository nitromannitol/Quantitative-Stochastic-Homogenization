import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919SliceAE
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma914Derivative
import QuantitativeStochasticHomogenization.Front.Assumptions.MeasurableVersion
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919GreenL2

/-!
# Lemma 9.19: the measurability in `(a, t′)` of the space integral of (9.84)

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, AKM.txt 23644-24037. The random variable of
`lemma_9_19_statement` is `|∫_t^{t+s} I(a, t′) dt′|` with
`I(a, t′) = ∫ (∂ₜK(t′, z, y)P(t + s − t′, x, z) + a(z)∇K(t′, z, y) · ∇_zP(t + s − t′, x, z)) dz`,
and "integrating over time and applying Lemma A.4" (AKM.txt 24035-24037) needs `I` (and its
majorants) measurable in `(a, t′)`.

Filled gap: the book does not discuss the measurability. `IsGreenFamily` gives the joint
measurability of `P` only (`measurable_green`); the other objects are replaced, at each fixed
coefficient field and almost everywhere in `z`, by jointly measurable versions:
* `∇_zP` by its mollified version `gradYVersion` (`measurable_gradYVersion_family`, file
  `GreenGradientVersion`; it equals `DyG` almost everywhere in `z` by `gradYVersion_ae_eq`);
* `a(z)` by `coefficientVersion` (`ae_coefficientVersion_eq`);
* `K` and `∇K` are combinations `∑_l c_l(t′)H_l(t′, z − y)` with `H_l` smooth at positive times
  and `c_l` built from `m(t′, y)` and the heat averages of the correctors
  (`kernelCoeffA_eq_combFun`, `kernelCoeffB_eq_combFun`), hence jointly measurable
  (`measurable_kernelPos`, `measurable_kernelGradPos`);
* `∂ₜK` is the limit of the difference quotients of `K` where `K(·, z, y)` is differentiable
  (`derivPos`), that is at every `t′ > 0` (`hasDerivAt_twoScaleFirstMoment`: Lemma 9.14 and the
  heat calculus of the correctors).
`exists_measurable_integrand_9_19`: a measurable `Ĩ(a, t′)` equal to `I(a, t′)` for all
`t′ ∈ (0, t + s)` at every coefficient field where the heat averages of the correctors are
differentiable.
Lemma A.4 is applied to `1_N|Ĩ|`, with `N` a measurable full-measure set of times on which (9.87)
holds a.s.; `∫|I| = ∫1_N|Ĩ|` a.s. (`lemmaA4_time`, `step1_9_86_of`; RULING c95-A4t). `N` is given by
`ae_ae_memLp_gradY`, and the bound at each `t′ ∈ N` combines (9.101), (9.91), (9.97) through (9.87)
(`perTime_9_86`).
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

namespace Lemma919

open Lemma914 GreenGradientVersion

variable {d : ℕ}

/-- `H` at positive times, `0` else. -/
def posTime (H : ℝ × Vec d → ℝ) (p : ℝ × Vec d) : ℝ := if 0 < p.1 then H p else 0

theorem measurable_posTime {H : ℝ × Vec d → ℝ} (hH : ContinuousOn H (Ioi (0 : ℝ) ×ˢ univ)) :
    Measurable (posTime H) := by
  classical
  have e : posTime H = (Ioi (0 : ℝ) ×ˢ (univ : Set (Vec d))).piecewise H (fun _ => 0) := by
    funext p
    by_cases hp : 0 < p.1
    · simp [posTime, hp, Set.piecewise, Set.mem_prod]
    · simp [posTime, hp, Set.piecewise, Set.mem_prod]
  rw [e]
  exact hH.measurable_piecewise continuousOn_const (measurableSet_Ioi.prod MeasurableSet.univ)

/-- **A combination `∑_l c_l(t′)H_l(t′, z − y)` with measurable coefficients is jointly
measurable** (at positive times). -/
theorem measurable_combFun_family {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    {c : ι → Ω → ℝ → ℝ} (hc : ∀ l, Measurable fun p : Ω × ℝ => c l p.1 p.2)
    {H : ι → ℝ × Vec d → ℝ} (hH : ∀ l, ContinuousOn (H l) (Ioi (0 : ℝ) ×ˢ univ)) (y : Vec d) :
    Measurable fun q : Ω × ℝ × Vec d =>
      if 0 < q.2.1 then combFun (fun l => c l q.1) H y q.2.1 q.2.2 else 0 := by
  have e : (fun q : Ω × ℝ × Vec d =>
      if 0 < q.2.1 then combFun (fun l => c l q.1) H y q.2.1 q.2.2 else 0) =
      fun q => ∑ l, c l q.1 q.2.1 * posTime (H l) (q.2.1, q.2.2 - y) := by
    funext q
    by_cases hq : 0 < q.2.1
    · simp [hq, combFun, posTime]
    · simp [hq, posTime]
  rw [e]
  exact Finset.measurable_sum _ fun l _ =>
    ((hc l).comp (measurable_fst.prodMk measurable_snd.fst)).mul
      ((measurable_posTime (hH l)).comp (measurable_snd.fst.prodMk
        (measurable_snd.snd.sub measurable_const)))

variable {Λ : ℝ}

theorem measurable_greenFirstMoment_joint {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    (hG : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      G p.1 p.2.1 p.2.2.1 p.2.2.2)) (y : Vec d) :
    Measurable (fun p : CoefficientField d Λ × ℝ => greenFirstMoment (G p.1) p.2 y) := by
  have hm : Measurable (fun q : (CoefficientField d Λ × ℝ) × Vec d =>
      G q.1.1 q.1.2 q.2 y • (q.2 - y)) :=
    (hG.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk
      (measurable_snd.prodMk measurable_const)))).smul (measurable_snd.sub measurable_const)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vec d)))).measurable

theorem measurable_correctorHeatAverage_joint {f : CoefficientField d Λ → Vec d → ℝ}
    (hf : Measurable (fun p : CoefficientField d Λ × Vec d => f p.1 p.2)) (y : Vec d) :
    Measurable (fun p : CoefficientField d Λ × ℝ => correctorHeatAverage (f p.1) p.2 y) := by
  have hm : Measurable (fun q : (CoefficientField d Λ × ℝ) × Vec d =>
      f q.1.1 q.2 * euclideanHeatKernel q.1.2 (y - q.2)) :=
    (hf.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (measurable_euclideanHeatKernel_joint.comp
        (measurable_fst.snd.prodMk (measurable_const.sub measurable_snd)))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vec d)))).measurable

variable {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}

theorem measurable_qCoeff_joint
    (hG : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      G p.1 p.2.1 p.2.2.1 p.2.2.2)) (y : Vec d) (l : Option (Fin d)) :
    Measurable (fun p : CoefficientField d Λ × ℝ => qCoeff (G p.1) y l p.2) := by
  cases l with
  | none => exact measurable_const
  | some j =>
    exact ((measurable_pi_apply j).comp (measurable_greenFirstMoment_joint hG y)).neg

theorem measurable_aCoeff_joint
    (hG : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      G p.1 p.2.1 p.2.2.1 p.2.2.2)) {u : Fin d → CoefficientField d Λ → Vec d → ℝ}
    (hu : ∀ k, Measurable (fun p : CoefficientField d Λ × Vec d => u k p.1 p.2)) (y : Vec d)
    (l : Option (Fin d) ⊕ (Fin d × Option (Fin d))) :
    Measurable (fun p : CoefficientField d Λ × ℝ =>
      aCoeff (G p.1) (heatAvg (fun k => u k p.1) y) y l p.2) := by
  rcases l with l | kl
  · exact measurable_qCoeff_joint hG y l
  · exact ((measurable_correctorHeatAverage_joint (hu kl.1) y).mul
      (measurable_qCoeff_joint hG y kl.2)).neg

/-- `K(t′, z, y)` (9.59) at positive times `t′`, `0` else, as a function of `(a, t′, z)`. -/
def kernelPos (A : Mat d) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (u : Fin d → CoefficientField d Λ → Vec d → ℝ) (y : Vec d)
    (q : CoefficientField d Λ × ℝ × Vec d) : ℝ :=
  if 0 < q.2.1 then twoScaleFirstMoment A (G q.1) (fun k => u k q.1) q.2.1 q.2.2 y else 0

theorem measurable_kernelPos (A : Mat d)
    (hG : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      G p.1 p.2.1 p.2.2.1 p.2.2.2)) {u : Fin d → CoefficientField d Λ → Vec d → ℝ}
    (hu : ∀ k, Measurable (fun p : CoefficientField d Λ × Vec d => u k p.1 p.2)) (y : Vec d) :
    Measurable (kernelPos A G u y) := by
  have hA := measurable_combFun_family
    (c := fun l (a : CoefficientField d Λ) τ => aCoeff (G a) (heatAvg (fun k => u k a) y) y l τ)
    (fun l => measurable_aCoeff_joint hG hu y l) (H := aFun A)
    (fun l => (contDiffOn_aFun A l).continuousOn) y
  have hB := fun k : Fin d => measurable_combFun_family
    (c := fun l (a : CoefficientField d Λ) τ => qCoeff (G a) y l τ)
    (fun l => measurable_qCoeff_joint hG y l) (H := fun l => sliceD k (qFun A l))
    (fun l => (contDiffOn_sliceD (contDiffOn_qFun A l) k).continuousOn) y
  have e : kernelPos A G u y = fun q =>
      (if 0 < q.2.1 then combFun (fun l => aCoeff (G q.1) (heatAvg (fun k => u k q.1) y) y l)
        (aFun A) y q.2.1 q.2.2 else 0) +
      ∑ k, (if 0 < q.2.1 then combFun (fun l => qCoeff (G q.1) y l)
        (fun l => sliceD k (qFun A l)) y q.2.1 q.2.2 else 0) * u k q.1 q.2.2 := by
    funext q
    unfold kernelPos
    by_cases hq : 0 < q.2.1
    · simp only [hq, ↓reduceIte]
      rw [kernel_eq_twoScaleClass, twoScaleClass, kernelCoeffA_eq_combFun A _ _ y hq]
      simp_rw [kernelCoeffB_eq_combFun A _ y _ hq]
    · simp [hq]
  rw [e]
  exact hA.add (Finset.measurable_sum _ fun k _ =>
    (hB k).mul ((hu k).comp (measurable_fst.prodMk measurable_snd.snd)))

/-- `∇K(t′, z, y)` at positive times `t′`, `0` else, as a function of `(a, t′, z)`. -/
def kernelGradPos (A : Mat d) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (u : Fin d → CoefficientField d Λ → Vec d → ℝ)
    (Du : Fin d → CoefficientField d Λ → Vec d → Vec d)
    (y : Vec d) (q : CoefficientField d Λ × ℝ × Vec d) : Vec d :=
  if 0 < q.2.1 then
    twoScaleFirstMomentGrad A (G q.1) (fun k => u k q.1) (fun k => Du k q.1) q.2.1 q.2.2 y
  else 0

/-- The entries of `∇K` as combinations. -/
theorem twoScaleFirstMomentGrad_apply_eq (A : Mat d) (G : ℝ → Vec d → Vec d → ℝ)
    (φ : Fin d → Vec d → ℝ) (Dφ : Fin d → Vec d → Vec d) (y : Vec d) {t : ℝ} (ht : 0 < t)
    (z : Vec d) (i : Fin d) :
    twoScaleFirstMomentGrad A G φ Dφ t z y i =
      combFun (qCoeff G y) (fun l => sliceD i (qFun A l)) y t z +
        ∑ k, (combFun (qCoeff G y) (fun l => sliceD k (qFun A l)) y t z * Dφ k z i +
          (φ k z - correctorHeatAverage (φ k) t y) *
            combFun (qCoeff G y) (fun l => sliceD i (sliceD k (qFun A l))) y t z) := by
  have hF : (fun x' => firstMomentHeatKernel A G t x' y) = combFun (qCoeff G y) (qFun A) y t :=
    funext fun x' => firstMomentHeatKernel_eq_combFun A G t x' y
  have hB : ∀ k, coordinateDerivative k (fun x' => firstMomentHeatKernel A G t x' y) =
      combFun (qCoeff G y) (fun l => sliceD k (qFun A l)) y t := fun k => funext fun z' => by
    rw [← kernelCoeffB_eq_combFun A G y k ht z']; rfl
  unfold twoScaleFirstMomentGrad
  simp_rw [hB]
  rw [hF, gradient_combFun (contDiffOn_qFun A) ht y z]
  simp_rw [gradient_combFun (fun l => contDiffOn_sliceD (contDiffOn_qFun A l) _) ht y z]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem measurable_kernelGradPos (A : Mat d)
    (hG : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      G p.1 p.2.1 p.2.2.1 p.2.2.2)) {u : Fin d → CoefficientField d Λ → Vec d → ℝ}
    (hu : ∀ k, Measurable (fun p : CoefficientField d Λ × Vec d => u k p.1 p.2))
    {Du : Fin d → CoefficientField d Λ → Vec d → Vec d}
    (hDu : ∀ k, Measurable (fun p : CoefficientField d Λ × Vec d => Du k p.1 p.2)) (y : Vec d) :
    Measurable (kernelGradPos A G u Du y) := by
  have hc := fun l => measurable_qCoeff_joint hG y l
  have hm : ∀ H : Option (Fin d) → ℝ × Vec d → ℝ,
      (∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (H l) (Ioi (0 : ℝ) ×ˢ univ)) →
      Measurable fun q : CoefficientField d Λ × ℝ × Vec d =>
        if 0 < q.2.1 then combFun (fun l => qCoeff (G q.1) y l) H y q.2.1 q.2.2 else 0 :=
    fun H hH => measurable_combFun_family (c := fun l (a : CoefficientField d Λ) τ =>
      qCoeff (G a) y l τ) hc (fun l => (hH l).continuousOn) y
  have hq := fun l => contDiffOn_qFun A l
  refine measurable_pi_iff.2 fun i => ?_
  have e : (fun q => kernelGradPos A G u Du y q i) = fun q =>
      (if 0 < q.2.1 then combFun (fun l => qCoeff (G q.1) y l) (fun l => sliceD i (qFun A l)) y
        q.2.1 q.2.2 else 0) +
      ∑ k, ((if 0 < q.2.1 then combFun (fun l => qCoeff (G q.1) y l)
          (fun l => sliceD k (qFun A l)) y q.2.1 q.2.2 else 0) * Du k q.1 q.2.2 i +
        (u k q.1 q.2.2 - correctorHeatAverage (u k q.1) q.2.1 y) *
          (if 0 < q.2.1 then combFun (fun l => qCoeff (G q.1) y l)
            (fun l => sliceD i (sliceD k (qFun A l))) y q.2.1 q.2.2 else 0)) := by
    funext q
    unfold kernelGradPos
    by_cases h : 0 < q.2.1
    · simp only [h, ↓reduceIte]
      exact twoScaleFirstMomentGrad_apply_eq A (G q.1) _ _ y h q.2.2 i
    · simp [h]
  rw [e]
  have hz : Measurable fun q : CoefficientField d Λ × ℝ × Vec d => (q.1, q.2.2) :=
    measurable_fst.prodMk measurable_snd.snd
  refine (hm _ fun l => contDiffOn_sliceD (hq l) i).add (Finset.measurable_sum _ fun k _ => ?_)
  refine ((hm _ fun l => contDiffOn_sliceD (hq l) k).mul
    ((measurable_pi_apply i).comp ((hDu k).comp hz))).add ?_
  exact (((hu k).comp hz).sub ((measurable_correctorHeatAverage_joint (hu k) y).comp
    (measurable_fst.prodMk measurable_snd.fst))).mul
    (hm _ fun l => contDiffOn_sliceD (contDiffOn_sliceD (hq l) k) i)

/-- `∂ₜK(t′, z, y)` as the limit of the difference quotients `(n + 1)(K(t′ + 1/(n + 1)) − K(t′))`
(and `0` where the limit does not exist). -/
def derivPos (A : Mat d) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (u : Fin d → CoefficientField d Λ → Vec d → ℝ) (y : Vec d)
    (q : CoefficientField d Λ × ℝ × Vec d) : ℝ :=
  limUnder atTop (fun n : ℕ => ((n : ℝ) + 1) *
    (kernelPos A G u y (q.1, q.2.1 + 1 / ((n : ℝ) + 1), q.2.2) - kernelPos A G u y q))

theorem measurable_derivPos (A : Mat d)
    (hG : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      G p.1 p.2.1 p.2.2.1 p.2.2.2)) {u : Fin d → CoefficientField d Λ → Vec d → ℝ}
    (hu : ∀ k, Measurable (fun p : CoefficientField d Λ × Vec d => u k p.1 p.2)) (y : Vec d) :
    Measurable (derivPos A G u y) := by
  have hK := measurable_kernelPos A hG hu y
  refine (StronglyMeasurable.limUnder (l := atTop)
    (f := fun (n : ℕ) (q : CoefficientField d Λ × ℝ × Vec d) => ((n : ℝ) + 1) *
      (kernelPos A G u y (q.1, q.2.1 + 1 / ((n : ℝ) + 1), q.2.2) - kernelPos A G u y q))
    fun n => ?_).measurable
  exact (((hK.comp (measurable_fst.prodMk ((measurable_snd.fst.add_const _).prodMk
    measurable_snd.snd))).sub hK).const_mul _).stronglyMeasurable

theorem derivPos_eq (A : Mat d) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (u : Fin d → CoefficientField d Λ → Vec d → ℝ) (y : Vec d)
    {q : CoefficientField d Λ × ℝ × Vec d} (hq : 0 < q.2.1) {D : ℝ}
    (hD :
      HasDerivAt (fun τ => twoScaleFirstMoment A (G q.1) (fun k => u k q.1) τ q.2.2 y) D q.2.1) :
    derivPos A G u y q = D := by
  have hs : Tendsto (fun n : ℕ => q.2.1 + 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] q.2.1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n => ?_)
    · have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using (tendsto_const_nhds (x := q.2.1)).add h0
    · have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      simp only [mem_compl_iff, mem_singleton_iff]
      linarith
  have h := (hasDerivAt_iff_tendsto_slope.1 hD).comp hs
  unfold derivPos
  refine Tendsto.limUnder_eq (h.congr fun n => ?_)
  have h1 : 0 < q.2.1 + 1 / ((n : ℝ) + 1) := by positivity
  simp only [Function.comp, slope, vsub_eq_sub, smul_eq_mul, kernelPos, h1, hq, ↓reduceIte]
  rw [add_sub_cancel_left, one_div, inv_inv]

/-- The version of the integrand of `lemma_9_19_statement` at `(a, t′, z)`, `T = t + s`:
`∂ₜK P + coefficientVersion(z)∇K · gradYVersion`. -/
def integrandVersion (A : Mat d) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (u : Fin d → CoefficientField d Λ → Vec d → ℝ)
    (Du : Fin d → CoefficientField d Λ → Vec d → Vec d)
    (x y : Vec d) (T : ℝ) (q : CoefficientField d Λ × ℝ × Vec d) : ℝ :=
  derivPos A G u y q * G q.1 (T - q.2.1) x q.2.2 +
    ∑ i, (∑ j, coefficientVersionEntry i j q.1 q.2.2 * kernelGradPos A G u Du y q j) *
      gradYVersion (G q.1) (T - q.2.1) x q.2.2 i

theorem measurable_integrandVersion (A : Mat d)
    (hG : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      G p.1 p.2.1 p.2.2.1 p.2.2.2)) {u : Fin d → CoefficientField d Λ → Vec d → ℝ}
    (hu : ∀ k, Measurable (fun p : CoefficientField d Λ × Vec d => u k p.1 p.2))
    {Du : Fin d → CoefficientField d Λ → Vec d → Vec d}
    (hDu : ∀ k, Measurable (fun p : CoefficientField d Λ × Vec d => Du k p.1 p.2))
    (x y : Vec d) (T : ℝ) : Measurable (integrandVersion A G u Du x y T) := by
  have hp : Measurable fun q : CoefficientField d Λ × ℝ × Vec d => (q.1, T - q.2.1, x, q.2.2) :=
    measurable_fst.prodMk ((measurable_const.sub measurable_snd.fst).prodMk
      (measurable_const.prodMk measurable_snd.snd))
  have hz : Measurable fun q : CoefficientField d Λ × ℝ × Vec d => (q.1, q.2.2) :=
    measurable_fst.prodMk measurable_snd.snd
  refine ((measurable_derivPos A hG hu y).mul (hG.comp hp)).add
    (Finset.measurable_sum _ fun i _ => ?_)
  refine (Finset.measurable_sum _ fun j _ => ?_).mul
    ((measurable_pi_apply i).comp ((measurable_gradYVersion_family hG).comp hp))
  exact ((measurable_coefficientVersionEntry i j).comp hz).mul
    ((measurable_pi_apply j).comp (measurable_kernelGradPos A hG hu hDu y))

/-- **The space integral of `lemma_9_19_statement` is measurable in `(a, t′)`** (filled gap): a
measurable `Ĩ` equal to it at every `t′ ∈ (0, T)`, at every coefficient field where `m(·, y)`
(Lemma 9.14) and the heat averages `(φ_{e_k} ∗ Φ(·))(y)` are differentiable at positive times.
Lemma A.4 is applied to `1_N|Ĩ|`, with `N` a measurable full-measure set of times on which (9.87)
holds a.s.; `∫|I| = ∫1_N|Ĩ|` a.s. (`step1_9_86_of`). -/
theorem exists_measurable_integrand_9_19 (A : Mat d) {DxG DyG : CoefficientField d Λ → ℝ →
    Vec d → Vec d → Vec d} (hG : IsGreenFamily G DxG DyG)
    {u : Fin d → CoefficientField d Λ → Vec d → ℝ}
    (hu : ∀ k, Measurable (fun p : CoefficientField d Λ × Vec d => u k p.1 p.2))
    {Du : Fin d → CoefficientField d Λ → Vec d → Vec d}
    (hDu : ∀ k, Measurable (fun p : CoefficientField d Λ × Vec d => Du k p.1 p.2))
    (x y : Vec d) (T : ℝ) :
    ∃ I : CoefficientField d Λ × ℝ → ℝ, Measurable I ∧ ∀ a : CoefficientField d Λ,
      (∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment (G a) τ y) t) →
      (∀ k t, 0 < t → DifferentiableAt ℝ (fun τ => correctorHeatAverage (u k a) τ y) t) →
      ∀ t' ∈ Ioo (0 : ℝ) T,
        ∫ z, (deriv (fun τ => twoScaleFirstMoment A (G a) (fun k => u k a) τ z y) t' *
            G a (T - t') x z +
          dot ((a z).mulVec (twoScaleFirstMomentGrad A (G a) (fun k => u k a)
            (fun k => Du k a) t' z y)) (DyG a (T - t') x z)) = I (a, t') := by
  have hm := measurable_integrandVersion A hG.measurable_green hu hDu x y T
  refine ⟨fun p => ∫ z, integrandVersion A G u Du x y T (p.1, p.2, z), ?_, ?_⟩
  · have hm' : Measurable fun q : (CoefficientField d Λ × ℝ) × Vec d =>
        integrandVersion A G u Du x y T (q.1.1, q.1.2, q.2) :=
      hm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    exact (hm'.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vec d)))).measurable
  · intro a hma hha t' ht'
    have hT : 0 < T - t' := by linarith [ht'.2]
    refine integral_congr_ae ?_
    filter_upwards [ae_coefficientVersion_eq a,
      gradYVersion_ae_eq (hG.sliceGradY a) hT x] with z hz1 hz2
    have hD := hasDerivAt_twoScaleFirstMoment A (G a) (fun k => u k a) y hma
      (h' := fun k t => deriv (heatAvg (fun k => u k a) y k) t)
      (fun k t ht => (hha k t ht).hasDerivAt) ht'.1 z
    have e1 : deriv (fun τ => twoScaleFirstMoment A (G a) (fun k => u k a) τ z y) t' =
        derivPos A G u y (a, t', z) := by
      rw [hD.deriv, derivPos_eq A G u y (q := (a, t', z)) ht'.1 hD]
    have e2 : kernelGradPos A G u Du y (a, t', z) =
        twoScaleFirstMomentGrad A (G a) (fun k => u k a) (fun k => Du k a) t' z y := by
      simp [kernelGradPos, ht'.1]
    simp only [integrandVersion, e1, e2, ← hz2, dot, Matrix.mulVec, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show coefficientVersionEntry i j a z = coefficientVersion a z i j from rfl, hz1]

/-- **"For almost every `t′`, almost surely" from "almost surely, for almost every `t′`"** for the
square integrability of `∇_zP(s, x, ·)` (`ae_memLp_gradY_of_E1`, Proposition E.1), by Fubini: the
set of `(a, s)` where it holds is measurable through `gradYVersion` (filled gap, as above). It gives
the measurable full-measure set `N` of times of Lemma A.4 in time (`step1_9_86_of`), on which the
hypothesis of `abs_integral_le_9_87_fixed` is discharged. -/
theorem ae_ae_memLp_gradY {P : Measure (CoefficientField d Λ)} [SFinite P]
    (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ) {DxG DyG : CoefficientField d Λ → ℝ →
    Vec d → Vec d → Vec d} (hG : IsGreenFamily G DxG DyG) (x : Vec d) :
    ∀ᵐ s ∂(volume : Measure ℝ), 0 < s → ∀ᵐ a ∂P, ∀ i, MemLp (fun z => DyG a s x z i) 2 volume := by
  have hgm : ∀ i, Measurable fun q : (CoefficientField d Λ × ℝ) × Vec d =>
      gradYVersion (G q.1.1) q.1.2 x q.2 i := fun i =>
    (measurable_pi_apply i).comp ((measurable_gradYVersion_family hG.measurable_green).comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk (measurable_const.prodMk
        measurable_snd))))
  set S : Set (CoefficientField d Λ × ℝ) := {p | p.2 ≤ 0} ∪
    ⋂ i, {p | ∫⁻ z, ‖gradYVersion (G p.1) p.2 x z i‖ₑ ^ (2 : ℝ) < ⊤} with hS
  have hSm : MeasurableSet S :=
    (measurableSet_le measurable_snd measurable_const).union (MeasurableSet.iInter fun i =>
      measurableSet_lt ((hgm i).enorm.pow_const _).lintegral_prod_right' measurable_const)
  have key : ∀ a : CoefficientField d Λ, ∀ s : ℝ, 0 < s →
      ((∀ i, MemLp (fun z => DyG a s x z i) 2 volume) ↔ (a, s) ∈ S) := by
    intro a s hs
    have hae := gradYVersion_ae_eq (hG.sliceGradY a) hs x
    have hm : ∀ i, Measurable fun z => gradYVersion (G a) s x z i := fun i =>
      (measurable_pi_apply i).comp ((measurable_gradYVersion_family hG.measurable_green).comp
        (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
          measurable_id))))
    have hS' : (a, s) ∈ S ↔ ∀ i, ∫⁻ z, ‖gradYVersion (G a) s x z i‖ₑ ^ (2 : ℝ) < ⊤ := by
      simp only [hS, mem_union, mem_iInter, mem_ofPred_eq, not_le.2 hs, false_or]
    rw [hS']
    refine forall_congr' fun i => ?_
    have hc : (fun z => DyG a s x z i) =ᵐ[volume] fun z => gradYVersion (G a) s x z i :=
      hae.mono fun z hz => by simp only [hz]
    rw [memLp_congr_ae hc]
    show eLpNorm _ 2 volume < ⊤ ↔ _
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat]
    constructor
    · intro h2
      exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 h2
    · intro h
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) h.ne
    exact (hm i).aestronglyMeasurable
  have hall : ∀ᵐ a ∂P, ∀ᵐ s ∂(volume : Measure ℝ), (a, s) ∈ S :=
    Eventually.of_forall fun a => by
      filter_upwards [ae_memLp_gradY_of_E1 hE1 hΛ (hG.green a) (hG.sliceGradY a) x] with s hs
      by_cases h0 : 0 < s
      · exact (key a s h0).1 (hs h0)
      · exact Or.inl (not_lt.1 h0)
  have hswap := (Measure.ae_ae_comm (μ := P) (ν := (volume : Measure ℝ))
    (p := fun a s => (a, s) ∈ S) hSm).1 hall
  filter_upwards [hswap] with s hs h0
  filter_upwards [hs] with a ha
  exact (key a s h0).2 ha

end Lemma919

end QSH
