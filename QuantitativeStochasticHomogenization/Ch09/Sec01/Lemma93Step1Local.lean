import QuantitativeStochasticHomogenization.Ch09.Sec01.LocalSliceEnergy
import QuantitativeStochasticHomogenization.Ch09.Sec01.GreenDuhamelStatement
import QuantitativeStochasticHomogenization.Ch03.Sec03.FirstOrderLiouvilleReduction
import QuantitativeStochasticHomogenization.Ch03.Sec03.QuarterExcessStep
import QuantitativeStochasticHomogenization.Ch04.Sec01.Proposition43
import QuantitativeStochasticHomogenization.Ch04.Sec04.HarmonicPairSpace
import EllipticRegularity.Parabolic.Chain.Integral

/-!
# Lemma 9.3, Step 1: the local tools

Armstrong–Kuusi–Mourrat, proof of Lemma 9.3, Step 1 (AKM.txt 21749-21791). The printed estimate
of the Duhamel integral (9.16) bounds, for each time `s`, the integral of
`|∇_z P(t − s, y, z)| |∇_z P_{x',r}(s, x, z)|` over `ℝ^d \ (x' + 2r□₀)` by Hölder's inequality on
balls `B_√s/2(z')` and the covering of `ℝ^d \ (x' + 2r□₀)` by such balls. Here:

* `lintegral_mul_le_of_balls`: the covering, written as the average over the centres
  (`lintegral_lintegral_ball`), with Hölder's inequality on each ball;
* `abs_greenDuhamelIntegrand_le`: the integrand of (9.16) is bounded by
  `2dΛ |∇_z P(t − s, y, z)| |∇_z Q(s, x, z)|` and vanishes where the two fields agree;
* `exists_lintegral_ball_slice_le_of_osc`: Lemmas 8.1 and 8.2 for a solution whose oscillation on
  a cylinder is at most `M` (the slice energy on `B_R` is at most `|B_R| (K M / R)²`), which turns
  the Hölder gain of the Green function into the gradient bound used on `s ∈ (t/2, t)`
  (row 9.16-t2).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Constants are solutions -/

/-- The constant `c` as a parabolic energy function on `U × I` (`U × I` of finite measure). -/
def constParH1Local {U : Set (Vec d)} {I : Set ℝ} (hfin : volume (U ×ˢ I) ≠ ∞) (c : ℝ) :
    PDE.ParH1Function U I where
  toFun _ := c
  grad _ := 0
  memL2 := by
    have : IsFiniteMeasure (volume.restrict (U ×ˢ I)) := isFiniteMeasure_restrict.2 hfin
    exact memLp_const c
  gradMemL2 _ := by
    have : IsFiniteMeasure (volume.restrict (U ×ˢ I)) := isFiniteMeasure_restrict.2 hfin
    exact memLp_const (0 : ℝ)
  sliceWeakGradient := ae_of_all _ fun t => by
    have h := PDE.HasWeakGradientOn.of_contDiff (U := U) (contDiff_const (c := c))
    intro i φ hφ hφc hφs
    have hi := h i φ hφ hφc hφs
    simpa [PDE.parSlice] using hi
  sliceL2loc _ _ K hK _ := by
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    exact memLp_const c
  weakCont _ _ := continuousOn_const

/-- **Constants solve the parabolic equation**: `(∂ₜ − ∇·b∇)c = 0` in `(0, ∞) × ℝ^d`. -/
theorem isHalfSpaceParabolicSolution_const {Λ : ℝ} (b : CoefficientField d Λ) (c : ℝ) :
    IsHalfSpaceParabolicSolution b (fun _ => c) (fun _ => 0) := by
  intro R _ t₀ t₁ _ _
  have hfin : volume (ball (0 : Vec d) R ×ˢ Icc t₀ t₁) ≠ ∞ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (volume_ball_ne_top' 0 R) (by simp)
  refine ⟨constParH1Local hfin c, fun z _ => ⟨rfl, rfl⟩, fun φ => ?_⟩
  have hint : Integrable (PDE.parTimeDeriv φ.toFun) :=
    PDE.Parabolic.Chain.integrable_parTimeDeriv φ.toFun φ.contDiff φ.hasCompactSupport
  have heq : (fun z : Vec d × ℝ =>
      -((constParH1Local hfin c).toFun z * PDE.parTimeDeriv φ.toFun z) +
      dot ((b z.1).mulVec ((constParH1Local hfin c).grad z) + (fun _ => (0 : Vec d)) z)
        (PDE.parSpaceGrad φ.toFun z)) = fun z => -c * PDE.parTimeDeriv φ.toFun z := by
    funext z
    simp only [constParH1Local, Matrix.mulVec_zero, add_zero]
    rw [show dot (0 : Vec d) (PDE.parSpaceGrad φ.toFun z) = 0 by simp [dot]]
    ring
  rw [heq]
  refine ⟨(hint.const_mul (-c)).integrableOn, ?_⟩
  have hsupp : ∀ z ∉ ball (0 : Vec d) R ×ˢ Icc t₀ t₁, -c * PDE.parTimeDeriv φ.toFun z = 0 := by
    intro z hz
    have hz' : z ∉ tsupport φ.toFun := fun h => hz (prod_mono subset_rfl interior_subset
      (φ.tsupport_subset h))
    have h0 : fderiv ℝ φ.toFun z = 0 :=
      Function.notMem_support.1 fun h => hz' (support_fderiv_subset ℝ h)
    simp [PDE.parTimeDeriv, h0]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, integral_const_mul,
    PDE.Parabolic.Chain.integral_parTimeDeriv_eq_zero φ.toFun φ.contDiff φ.hasCompactSupport, mul_zero]

/-! ## Lemmas 8.1 and 8.2 from an oscillation bound -/

/-- **The slice energy from the oscillation** (Lemmas 8.1 and 8.2, as in
`exists_lintegral_ball_slice_sub_le` with the constant `c` as second solution): if
`(∂ₜ − ∇·b∇)v = 0` in `(0, ∞) × ℝ^d`, `(4R)² < t`, `Dv(·, t)` is the weak gradient of `v(·, t)` and
`|v − c| ⩽ M` on `B_{4R}(y) × [t − (4R)², t]`, then `∫_{B_R(y)} |∇v(t, ·)|² ⩽ |B_R| (K M / R)²`. -/
theorem exists_lintegral_ball_slice_le_of_osc {Λ : ℝ} (hΛ : 1 ≤ Λ) (hd : 0 < d) :
    ∃ K : ℝ, 0 < K ∧ ∀ (b : CoefficientField d Λ) (v : Vec d × ℝ → ℝ) (Dv : Vec d × ℝ → Vec d),
      IsHalfSpaceParabolicSolution b v Dv → Measurable Dv →
      ∀ (t : ℝ) (y : Vec d) (R : ℝ), 0 < R → (4 * R) ^ 2 < t →
      HasWeakGradient univ (fun x => v (x, t)) (fun x => Dv (x, t)) →
      ∀ c M : ℝ, 0 ≤ M →
      (∀ z ∈ ball y (4 * R), ∀ s ∈ Icc (t - (4 * R) ^ 2) t, |v (z, s) - c| ≤ M) →
      ∫⁻ x in ball y R, ENNReal.ofReal (euclideanSq (Dv (x, t))) ≤
        ENNReal.ofReal (volume.real (ball (0 : Vec d) R) * (K * M / R) ^ 2) := by
  obtain ⟨K, hK, h⟩ := exists_lintegral_ball_slice_sub_le (d := d) hΛ hd
  refine ⟨K, hK, fun b v Dv hv hDm t y R hR hRt hw c M hM hosc => ?_⟩
  have h1 := h b b v (fun _ => c) Dv (fun _ => 0) hv (isHalfSpaceParabolicSolution_const b c) hDm
    measurable_const t y R hR hRt (fun _ _ => rfl) hw (hasWeakGradient_const c) M hM hosc
  simpa only [sub_zero] using h1

/-! ## The covering by balls -/

/-- **The covering of AKM.txt 21767-21780, with Hölder's inequality on each ball**: if for every
`z'` whose ball `B_ρ(z')` meets `A` the product of the `L²(B_ρ(z'))` norms of `f` and `g` is at
most `H(z')`, then `|B_ρ| ∫_A f g ⩽ ∫ H`. The covering is written as the average over the centres
(`lintegral_lintegral_ball`). -/
theorem lintegral_mul_le_of_balls {f g : Vec d → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    {A : Set (Vec d)} (hA : MeasurableSet A) {ρ : ℝ} (hρ : 0 < ρ) (H : Vec d → ℝ≥0∞)
    (hH : ∀ z', (ball z' ρ ∩ A).Nonempty →
      (∫⁻ z in ball z' ρ, f z ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (∫⁻ z in ball z' ρ, g z ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ H z') :
    volume (ball (0 : Vec d) ρ) * ∫⁻ z in A, f z * g z ≤ ∫⁻ z', H z' := by
  have h := lintegral_lintegral_ball (A.indicator fun z => f z * g z) ((hf.mul hg).indicator hA) hρ
  rw [lintegral_indicator hA] at h
  rw [← h]
  refine lintegral_mono fun z' => ?_
  by_cases hne : (ball z' ρ ∩ A).Nonempty
  · refine le_trans ?_ (hH z' hne)
    calc ∫⁻ z in ball z' ρ, A.indicator (fun z => f z * g z) z
        ≤ ∫⁻ z in ball z' ρ, f z * g z := lintegral_mono fun z => indicator_le_self _ _ z
      _ ≤ _ := by
          have := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (ball z' ρ))
            Real.HolderConjugate.two_two hf.aemeasurable hg.aemeasurable
          simpa only [Pi.mul_apply, one_div] using this
  · have h0 : EqOn (A.indicator fun z => f z * g z) (fun _ => 0) (ball z' ρ) := fun z hz =>
      indicator_of_notMem (fun hzA => hne ⟨z, hz, hzA⟩) _
    rw [setLIntegral_congr_fun (isOpen_ball z' ρ).measurableSet h0, lintegral_zero]
    exact zero_le

/-! ## The integrand of (9.16) -/

/-- **The integrand of (9.16)**: `|∇_z P(t − s, y, z)·(b − a)(z)∇_z Q(s, x, z)|` is at most
`2dΛ |∇_z P(t − s, y, z)| |∇_z Q(s, x, z)|`, and it vanishes where `a(z) = b(z)`. -/
theorem abs_greenDuhamelIntegrand_le {Λ : ℝ} (hΛ : 0 ≤ Λ) (a b : CoefficientField d Λ)
    (DyP DyQ : ℝ → Vec d → Vec d → Vec d) (t : ℝ) (x y : Vec d) (p : ℝ × Vec d) :
    |greenDuhamelIntegrand a b DyP DyQ t x y p| ≤
      (if a.field p.2 = b.field p.2 then 0 else 2 * d * Λ) *
        (euclideanNorm (DyP (t - p.1) y p.2) * euclideanNorm (DyQ p.1 x p.2)) := by
  unfold greenDuhamelIntegrand
  split_ifs with hab
  · rw [hab, sub_self, Matrix.zero_mulVec]
    simp [dot]
  set M := b.field p.2 - a.field p.2 with hM
  have hentry : ∀ i j, M i j ^ 2 ≤ (2 * Λ) ^ 2 := by
    intro i j
    have h1 := CoefficientField.abs_apply_le b p.2 i j
    have h2 := CoefficientField.abs_apply_le a p.2 i j
    have h3 : |M i j| ≤ 2 * Λ := by
      rw [hM, Matrix.sub_apply]
      calc |b.field p.2 i j - a.field p.2 i j| ≤ |b.field p.2 i j| + |a.field p.2 i j| :=
            abs_sub _ _
        _ ≤ 2 * Λ := by linarith
    exact sq_le_sq' (by linarith [neg_abs_le (M i j)]) (le_trans (le_abs_self _) h3)
  have hsum : Real.sqrt (∑ i, ∑ j, M i j ^ 2) ≤ 2 * d * Λ := by
    rw [show 2 * (d : ℝ) * Λ = Real.sqrt ((2 * d * Λ) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i, ∑ j, M i j ^ 2 ≤ ∑ _i : Fin d, ∑ _j : Fin d, (2 * Λ) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
      _ = (d : ℝ) ^ 2 * (2 * Λ) ^ 2 := by simp [Finset.sum_const]; ring
      _ ≤ (2 * d * Λ) ^ 2 := by nlinarith [sq_nonneg ((d : ℝ) * Λ)]
  have hn1 : 0 ≤ euclideanNorm (DyP (t - p.1) y p.2) := Real.sqrt_nonneg _
  have hn2 : 0 ≤ euclideanNorm (DyQ p.1 x p.2) := Real.sqrt_nonneg _
  calc |dot (DyP (t - p.1) y p.2) (M.mulVec (DyQ p.1 x p.2))|
      ≤ euclideanNorm (DyP (t - p.1) y p.2) * euclideanNorm (M.mulVec (DyQ p.1 x p.2)) :=
        BaseExponent.abs_dot_le _ _
    _ ≤ euclideanNorm (DyP (t - p.1) y p.2) *
          (Real.sqrt (∑ i, ∑ j, M i j ^ 2) * euclideanNorm (DyQ p.1 x p.2)) :=
        mul_le_mul_of_nonneg_left (euclideanNorm_mulVec_le M _) hn1
    _ ≤ euclideanNorm (DyP (t - p.1) y p.2) * (2 * d * Λ * euclideanNorm (DyQ p.1 x p.2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum hn2) hn1
    _ = 2 * d * Λ * (euclideanNorm (DyP (t - p.1) y p.2) * euclideanNorm (DyQ p.1 x p.2)) := by
        ring

end QSH
