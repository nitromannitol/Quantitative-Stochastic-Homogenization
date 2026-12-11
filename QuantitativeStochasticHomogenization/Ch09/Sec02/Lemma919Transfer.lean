import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Display85
import QuantitativeStochasticHomogenization.Ch09.Sec02.MeasurableCorrectorsProof
import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorGradAeEq
import QuantitativeStochasticHomogenization.Ch03.Sec04.WeakGradientSub
import QuantitativeStochasticHomogenization.Ch03.Sec04.ZeroWeakGradientConstant
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakCongruence

/-!
# Lemma 9.19, setup (ninth part): the transfer to continuous correctors

`lemma_9_19_statement` has no continuity hypothesis on the potentials `φ_{e_k}`, while b20
(`duhamelTwoScale_statement`), hence (9.84) and (9.85), needs it (ruling L915-cont).

Filled gap (c95g): the random variable of `lemma_9_19_statement` does not depend on the choice of
the correctors. Two correctors of the same slope have almost surely the same gradient
(`Corrector.ae_grad_eq`), so their potentials differ by a constant `c` almost everywhere in space;
the heat averages `(φ_{e_k} ∗ Φ(t′, ·))(y)` then differ by the same `c` (`∫ Φ = 1`), so
`K(t′, z, y)`, `∂ₜK` and `∇zK` are unchanged at almost every `z` (the constants cancel in
`φ_{e_k}(z) − (φ_{e_k} ∗ Φ(t′, ·))(y)`), and so is the integrand in `z`. Hence the statement may be
proved for the correctors with continuous, jointly measurable potentials of
`measurableCorrectors` (b19, proved).

* `integrand_eq_of_ae_sub_const`: at one coefficient field, the space integral of the integrand of
  `lemma_9_19_statement` at a time `t′ > 0` is unchanged under `φ_k ↦ φ_k + c_k` a.e. and
  `∇φ_k ↦ ∇φ_k` a.e.;
* `ae_integral_transfer`: almost surely, the time integral is the same for any two families of
  correctors;
* `exists_continuous_transfer`: correctors with continuous, jointly measurable potentials for which
  the random variable of the statement agrees almost surely with that of any given correctors.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

namespace Lemma919

variable {d : ℕ}

/-- Two weak potentials of the same gradient on `ℝ^d` differ by an almost everywhere constant (as
in `StationaryPotentialUniqueness`, where the lemma is private). -/
theorem ae_sub_const_of_hasWeakGradient_919 (hd : 2 ≤ d) {f₁ f₂ : Vec d → ℝ}
    {g : Vec d → Vec d} (h₁ : HasWeakGradient Set.univ f₁ g)
    (h₂ : HasWeakGradient Set.univ f₂ g) :
    ∃ c : ℝ, (fun x => f₁ x - f₂ x) =ᵐ[volume] fun _ => c := by
  have hweak := hasWeakGradient_sub h₁ h₂
  have hweak0 := hasWeakGradient_congr_ae isOpen_univ hweak (ae_eq_refl _)
    (f' := fun x => f₁ x - f₂ x) (G' := fun _ => (0 : Vec d))
    (Eventually.of_forall fun x => by ext l; simp)
  have hloc : LocallyIntegrable (fun x => f₁ x - f₂ x) volume :=
    locallyIntegrableOn_univ.mp (hweak ⟨0, by omega⟩).1
  exact ae_eq_const_of_zero_weak_gradient hloc
    (fun l ψ hψ => by
      have h := (hweak0 l).2.2 ψ hψ
      simpa only [Measure.restrict_univ, Pi.zero_apply, zero_mul,
        integral_zero, neg_zero] using h)

/-- A potential with the heat calculus is integrable against every Gaussian `Φ(τ, y − ·)`. -/
theorem integrable_mul_heatKernel_of_heatCalculus {f : Vec d → ℝ} {g : Vec d → Vec d}
    (H : HeatCalculusData f g) {τ : ℝ} (hτ : 0 < τ) (y : Vec d) :
    Integrable fun z => f z * euclideanHeatKernel τ (y - z) := by
  have hΦ := integrable_euclideanHeatKernel_sub hτ y
  refine (H.integrable_abs hτ y).mono' (H.aestronglyMeasurable.mul hΦ.aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  have h0 : 0 ≤ euclideanHeatKernel τ (y - z) := by
    unfold euclideanHeatKernel
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, mul_comm]

/-- **The heat averages shift with the potential**: if `f − g = c` almost everywhere, then
`(f ∗ Φ(τ, ·))(y) = (g ∗ Φ(τ, ·))(y) + c` for `τ > 0` (`∫ Φ = 1`). -/
theorem correctorHeatAverage_eq_add_const {f g : Vec d → ℝ} {c τ : ℝ} {y : Vec d}
    (hfg : (fun x => f x - g x) =ᵐ[volume] fun _ => c)
    (hg : Integrable fun z => g z * euclideanHeatKernel τ (y - z)) (hτ : 0 < τ) :
    correctorHeatAverage f τ y = correctorHeatAverage g τ y + c := by
  unfold correctorHeatAverage
  have e : (fun z => f z * euclideanHeatKernel τ (y - z)) =ᵐ[volume]
      fun z => g z * euclideanHeatKernel τ (y - z) + c * euclideanHeatKernel τ (y - z) :=
    hfg.mono fun z hz => by
      have hz' : f z = g z + c := by simp only at hz; linarith
      beta_reduce
      rw [hz']
      ring
  rw [integral_congr_ae e, integral_add hg ((integrable_euclideanHeatKernel_sub hτ y).const_mul c),
    integral_const_mul, integral_euclideanHeatKernel_sub hτ y, mul_one]

/-- Filled gap (c95g). **The integrand of `lemma_9_19_statement` does not see the representative**: at one coefficient
field, if `f_k − g_k = c_k` and `Df_k = Dg_k` almost everywhere, then at every time `t′ > 0` the
space integrals of the integrands for `(f, Df)` and `(g, Dg)` agree. -/
theorem integrand_eq_of_ae_sub_const {Λ : ℝ} (a : CoefficientField d Λ) (A : Mat d)
    (G : ℝ → Vec d → Vec d → ℝ) (DyG : ℝ → Vec d → Vec d → Vec d)
    {f g : Fin d → Vec d → ℝ} {Df Dg : Fin d → Vec d → Vec d} {c : Fin d → ℝ}
    (hfg : ∀ k, (fun x => f k x - g k x) =ᵐ[volume] fun _ => c k)
    (hD : ∀ k, Df k =ᵐ[volume] Dg k)
    (hg : ∀ k, ∀ τ : ℝ, 0 < τ → ∀ y : Vec d,
      Integrable fun z => g k z * euclideanHeatKernel τ (y - z))
    (x y : Vec d) (T : ℝ) {t' : ℝ} (ht' : 0 < t') :
    ∫ z, (deriv (fun τ => twoScaleFirstMoment A G f τ z y) t' * G (T - t') x z +
        dot ((a z).mulVec (twoScaleFirstMomentGrad A G f Df t' z y)) (DyG (T - t') x z)) =
      ∫ z, (deriv (fun τ => twoScaleFirstMoment A G g τ z y) t' * G (T - t') x z +
        dot ((a z).mulVec (twoScaleFirstMomentGrad A G g Dg t' z y)) (DyG (T - t') x z)) := by
  have hz : ∀ᵐ z ∂(volume : Measure (Vec d)), (∀ k, f k z - g k z = c k) ∧ ∀ k, Df k z = Dg k z := by
    filter_upwards [ae_all_iff.2 hfg, ae_all_iff.2 hD] with z h1 h2
    exact ⟨h1, h2⟩
  refine integral_congr_ae (hz.mono fun z hz => ?_)
  have hf : ∀ k, f k z = g k z + c k := fun k => by linarith [hz.1 k]
  have hsh : ∀ k τ, 0 < τ → f k z - correctorHeatAverage (f k) τ y =
      g k z - correctorHeatAverage (g k) τ y := fun k τ hτ => by
    rw [correctorHeatAverage_eq_add_const (hfg k) (hg k τ hτ y) hτ, hf k]
    ring
  have hK : ∀ τ, 0 < τ → twoScaleFirstMoment A G f τ z y = twoScaleFirstMoment A G g τ z y := by
    intro τ hτ
    unfold twoScaleFirstMoment
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [hsh k τ hτ]
  have hderiv : deriv (fun τ => twoScaleFirstMoment A G f τ z y) t' =
      deriv (fun τ => twoScaleFirstMoment A G g τ z y) t' :=
    Filter.EventuallyEq.deriv_eq (by
      filter_upwards [Ioi_mem_nhds ht'] with τ hτ
      exact hK τ hτ)
  have hgrad : twoScaleFirstMomentGrad A G f Df t' z y = twoScaleFirstMomentGrad A G g Dg t' z y := by
    unfold twoScaleFirstMomentGrad
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [hsh k t' ht', hz.2 k]
  simp only [hderiv, hgrad]

/-- Filled gap (c95g). **The transfer, almost surely**: for two families of correctors `φ`, `ψ` of the coordinate
slopes, almost surely, for every `0 < t`, `0 ≤ s` and `x`, `y`, the time integral of the
statement of Lemma 9.19 is the same for `φ` and for `ψ`. -/
theorem ae_integral_transfer (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P)
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
    (φ ψ : (k : Fin d) → Corrector P (unitVector k)) (A : Mat d) :
    ∀ᵐ a ∂P, ∀ x y : Vec d, ∀ t s : ℝ, 0 < t → 0 ≤ s →
      (∫ t' in t..(t + s), ∫ z,
          (deriv (fun τ => twoScaleFirstMoment A (G a) (fun k => (φ k).potential a) τ z y) t' *
              G a (t + s - t') x z +
            dot ((a z).mulVec (twoScaleFirstMomentGrad A (G a) (fun k => (φ k).potential a)
                (fun k => (φ k).grad a) t' z y)) (DyG a (t + s - t') x z))) =
        ∫ t' in t..(t + s), ∫ z,
          (deriv (fun τ => twoScaleFirstMoment A (G a) (fun k => (ψ k).potential a) τ z y) t' *
              G a (t + s - t') x z +
            dot ((a z).mulVec (twoScaleFirstMomentGrad A (G a) (fun k => (ψ k).potential a)
                (fun k => (ψ k).grad a) t' z y)) (DyG a (t + s - t') x z)) := by
  filter_upwards [ae_all_iff.2 fun k => Corrector.ae_grad_eq hd hΛ hP (φ k) (ψ k),
    ae_all_iff.2 fun k => (φ k).weak_gradient, ae_all_iff.2 fun k => (ψ k).weak_gradient,
    ae_all_iff.2 fun k => (ψ k).ae_heatCalculusData hΛ] with a hgr hwφ hwψ hHψ
  intro x y t s ht hs
  have hc : ∀ k, ∃ c : ℝ, (fun z => (φ k).potential a z - (ψ k).potential a z) =ᵐ[volume]
      fun _ => c := fun k =>
    ae_sub_const_of_hasWeakGradient_919 hd (hwφ k)
      (hasWeakGradient_congr_ae isOpen_univ (hwψ k) (ae_eq_refl _)
        (by rw [Measure.restrict_univ]; exact (hgr k).symm))
  choose c hc using hc
  refine intervalIntegral.integral_congr fun t' ht' => ?_
  rw [uIcc_of_le (by linarith)] at ht'
  exact integrand_eq_of_ae_sub_const a A (G a) (DyG a) hc hgr
    (fun k τ hτ y => integrable_mul_heatKernel_of_heatCalculus (hHψ k) hτ y) x y (t + s)
    (lt_of_lt_of_le ht ht'.1)

/-- **Continuous correctors for Lemma 9.19**: for `d ≥ 2`, `Λ ≥ 1` and every law, there are
correctors with jointly measurable, almost surely continuous potentials (`measurableCorrectors`),
and for any correctors `φ` the random variable of `lemma_9_19_statement` for `φ` agrees almost
surely with the one for these correctors (`ae_integral_transfer`). -/
theorem exists_continuous_transfer (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P)
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
    (φ : (k : Fin d) → Corrector P (unitVector k)) :
    ∃ ψ : (k : Fin d) → Corrector P (unitVector k),
      (∀ k : Fin d, Measurable (fun p : CoefficientField d Λ × Vec d => (ψ k).potential p.1 p.2)) ∧
      (∀ k : Fin d, ∀ᵐ a ∂P, Continuous ((ψ k).potential a)) ∧
      ∀ x y : Vec d, ∀ t s : ℝ, 0 < t → 0 ≤ s →
        (fun a => |∫ t' in t..(t + s), ∫ z,
          (deriv (fun τ => twoScaleFirstMoment (homogenizedMatrix P) (G a)
              (fun k => (φ k).potential a) τ z y) t' * G a (t + s - t') x z +
            dot ((a z).mulVec (twoScaleFirstMomentGrad (homogenizedMatrix P) (G a)
                (fun k => (φ k).potential a) (fun k => (φ k).grad a) t' z y))
              (DyG a (t + s - t') x z))|) =ᵐ[P]
        fun a => |∫ t' in t..(t + s), ∫ z,
          (deriv (fun τ => twoScaleFirstMoment (homogenizedMatrix P) (G a)
              (fun k => (ψ k).potential a) τ z y) t' * G a (t + s - t') x z +
            dot ((a z).mulVec (twoScaleFirstMomentGrad (homogenizedMatrix P) (G a)
                (fun k => (ψ k).potential a) (fun k => (ψ k).grad a) t' z y))
              (DyG a (t + s - t') x z))| := by
  obtain ⟨ψ, hψ⟩ := measurableCorrectors d hd Λ hΛ P hP
  refine ⟨ψ, fun k => (hψ k).1, fun k => (hψ k).2, fun x y t s ht hs => ?_⟩
  filter_upwards [ae_integral_transfer hd hΛ hP G DyG φ ψ (homogenizedMatrix P)] with a h
  rw [h x y t s ht hs]

end Lemma919

end QSH
