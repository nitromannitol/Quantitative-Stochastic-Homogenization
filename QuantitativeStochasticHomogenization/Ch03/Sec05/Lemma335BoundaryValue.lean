import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma335Duality
import QuantitativeStochasticHomogenization.Ch03.Sec02.HarmonicPolynomialGrowth

/-!
# Step 35.6 of Lemma 3.35: the Taylor polynomial of `v_r` vanishes on `∂H_e`

The proof of Lemma 3.35 (AKM 7872-7880) takes for `p − q` the Taylor polynomial at `0` of the
replacement `v_r`, which vanishes on `B_r ∩ ∂H_e`; so this polynomial vanishes on `∂H_e` (its
purely tangential coefficients are tangential derivatives of `v_r = 0` at `0`). Here `v_r = 0`
on `∂H_e` is in the sense of traces (`VanishesOnFrontierWithin`) and `v_r` is smooth in the open
half ball (Lemma 3.30); this module reads off the pointwise statement.

* `abs_le_of_vanishesOnFrontierWithin`: a `C¹` function `V` on `E_ρ = B_ρ ∩ H_e` with
  `|V| ⩽ M₀`, `|DV| ⩽ M₁` and zero trace satisfies `|V(y + t e)| ⩽ M₁ t` for `y ∈ ∂H_e`. The
  divergence theorem on `H_e` (`integral_halfSpace_coordinateDerivative`) applied to
  `φ(x) χ(x · e) V(x + τ e)` (`χ` a cutoff equal to `1` on `H_e`), compared as `τ → 0` with the
  weak form of the zero trace (dominated convergence), gives `∫_{∂H_e} φ V(· + τ e) → 0`;
  for a bump `φ` near `y` this forces `|V(y + t e)| ⩽ M₁ (t + η)` for every `η > 0`.
* `eval_eq_zero_of_abs_le_pow`: a polynomial of degree at most `k` with `|P(y)| ⩽ K ‖y‖^{k+1}`
  for `y ∈ ∂H_e` near `0` vanishes on `∂H_e` (its homogeneous components are combinations of the
  dilates `P(t_j ·)`, `exists_vandermonde_combination`).
-/

open Set Filter Topology MvPolynomial MeasureTheory

noncomputable section

namespace QSH

namespace HalfSpace335

variable {n : ℕ}

private theorem sum_mul_coordinateDerivative (f : Vec (n + 1) → ℝ) (x e : Vec (n + 1)) :
    ∑ i, e i * coordinateDerivative i f x = fderiv ℝ f x e := by
  have he : ∑ i, e i • unitVector i = e := by
    funext j; simp [unitVector, Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [← he]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, coordinateDerivative]

private theorem norm_le_one_of_euclideanNorm {e : Vec (n + 1)} (he : euclideanNorm e = 1) :
    ‖e‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    rw [Real.norm_eq_abs, ← he]; exact abs_apply_le_euclideanNorm e i

/-- The cutoff `χ_τ(s)`: `0` for `s ⩽ −τ/2`, `1` for `s ⩾ 0`. -/
private def cutoff (τ s : ℝ) : ℝ := Real.smoothTransition (2 / τ * s + 1)

private theorem cutoff_eq_one {τ s : ℝ} (hτ : 0 < τ) (hs : 0 ≤ s) : cutoff τ s = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have := mul_nonneg (by positivity : 0 ≤ 2 / τ) hs; linarith)

private theorem cutoff_eq_zero {τ s : ℝ} (hτ : 0 < τ) (hs : s ≤ -(τ / 2)) : cutoff τ s = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 2 / τ * s ≤ 2 / τ * -(τ / 2) := mul_le_mul_of_nonneg_left hs (by positivity)
  rw [show 2 / τ * -(τ / 2) = -1 by field_simp] at this
  linarith

/-- The shifted field `F_τ(x) = φ(x) χ_τ(x · e) V(x + τ e)`. -/
private def shifted (e : Vec (n + 1)) (φ V : Vec (n + 1) → ℝ) (τ : ℝ) (x : Vec (n + 1)) : ℝ :=
  φ x * (cutoff τ (dot x e) * V (x + τ • e))

private theorem continuous_dot_right' (e : Vec (n + 1)) :
    Continuous fun x : Vec (n + 1) => dot x e :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const

private theorem euclideanNorm_add_le' (x y : Vec (n + 1)) :
    euclideanNorm (x + y) ≤ euclideanNorm x + euclideanNorm y :=
  PDE.vecEuclideanNorm_add_le x y

/-- Every point of `∂H_e` is `M(y, 0)` (as `exists_halfSpaceChart_eq`, Lemma335Pieces.lean). -/
private theorem exists_chart_eq {e : Vec (n + 1)} (he : euclideanNorm e = 1) {x : Vec (n + 1)}
    (hx : dot x e = 0) : ∃ y : Fin n → ℝ, halfSpaceChart he (y, 0) = x := by
  obtain ⟨hQt, hQQ, -⟩ := halfSpaceFrame_spec he
  set z := (halfSpaceFrame he).mulVec x with hz
  have hz0 : z 0 = 0 := by rw [hz, halfSpaceFrame_mulVec_zero he, hx]
  refine ⟨Fin.tail z, ?_⟩
  rw [halfSpaceChart, kadlecChartCLM_apply, hQt]
  have e1 : (Fin.insertNth 0 (0 : ℝ) (Fin.tail z) : Vec (n + 1)) = z := by
    rw [Fin.insertNth_zero', ← hz0, Fin.cons_self_tail]
  simp only at e1 ⊢
  rw [e1, hz, mulVec_mulVec_self_of_orth hQQ]

private theorem dot_add_smul_self {e : Vec (n + 1)} (he : euclideanNorm e = 1) (x : Vec (n + 1))
    (τ : ℝ) : dot (x + τ • e) e = dot x e + τ := by
  have h1 := dot_self_eq_one he
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib] at h1 ⊢
  rw [show ∑ i, τ * e i * e i = τ * ∑ i, e i * e i by rw [Finset.mul_sum]; ring_nf, h1, mul_one]

/-- `F_τ` is `C¹` for `0 < τ`, `ρ' + τ ⩽ ρ`, `tsupport φ ⊆ B_{ρ'}`: near a point `x` with
`x + τ e ∉ E_ρ`, either `φ = 0` or `χ_τ(· · e) = 0`. -/
private theorem contDiff_shifted {e : Vec (n + 1)} (he : euclideanNorm e = 1) {ρ ρ' τ : ℝ}
    (hτ : 0 < τ) (hτρ : ρ' + τ ≤ ρ) {φ V : Vec (n + 1) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφs : tsupport φ ⊆ ball 0 ρ') (hV : ContDiffOn ℝ 1 V (ball 0 ρ ∩ halfSpace e)) :
    ContDiff ℝ 1 (shifted e φ V τ) := by
  have hO : IsOpen (ball (0 : Vec (n + 1)) ρ ∩ halfSpace e) :=
    (isOpen_ball 0 ρ).inter (halfSpace_isOpen e)
  have hdot : ContDiff ℝ 1 fun x : Vec (n + 1) => dot x e :=
    ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul contDiff_const
  have hχ : ContDiff ℝ 1 fun x : Vec (n + 1) => cutoff τ (dot x e) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul hdot).add contDiff_const)
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x + τ • e ∈ ball 0 ρ ∩ halfSpace e
  · have hVx : ContDiffAt ℝ 1 (fun y => V (y + τ • e)) x :=
      (hV.contDiffAt (hO.mem_nhds hx)).comp x (contDiff_id.add contDiff_const).contDiffAt
    exact hφ.contDiffAt.mul (hχ.contDiffAt.mul hVx)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    by_cases hxs : x ∈ tsupport φ
    · have hxB : x + τ • e ∈ ball (0 : Vec (n + 1)) ρ := by
        have h1 := mem_ball_zero_iff'.1 (hφs hxs)
        refine mem_ball_zero_iff'.2 (lt_of_le_of_lt (euclideanNorm_add_le' _ _) ?_)
        rw [euclideanNorm_smul_of_zero_le _ hτ.le, he]; linarith
      have hxe : dot x e ≤ -τ := by
        have h : ¬ 0 < dot (x + τ • e) e := fun h => hx ⟨hxB, h⟩
        rw [dot_add_smul_self he] at h; linarith
      have hev : ∀ᶠ y in 𝓝 x, dot y e < -(τ / 2) :=
        (continuous_dot_right' e).continuousAt.eventually_lt continuousAt_const (by linarith)
      filter_upwards [hev] with y hy
      simp [shifted, cutoff_eq_zero hτ hy.le]
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hxs] with y hy
      simp [shifted, hy]

private theorem shifted_eventuallyEq {e : Vec (n + 1)} {τ : ℝ} (hτ : 0 < τ)
    {φ V : Vec (n + 1) → ℝ} {x : Vec (n + 1)} (hx : x ∈ halfSpace e) :
    shifted e φ V τ =ᶠ[𝓝 x] fun y => φ y * V (y + τ • e) := by
  filter_upwards [(halfSpace_isOpen e).mem_nhds hx] with y hy
  simp only [shifted, cutoff_eq_one hτ (show 0 < dot y e from hy).le, one_mul]

private theorem fderiv_shifted_apply {e : Vec (n + 1)} {ρ τ : ℝ} (hτ : 0 < τ)
    {φ V : Vec (n + 1) → ℝ} (hφ : ContDiff ℝ 1 φ) (hV : ContDiffOn ℝ 1 V (ball 0 ρ ∩ halfSpace e))
    {x : Vec (n + 1)} (hx : x ∈ halfSpace e) (hxτ : x + τ • e ∈ ball 0 ρ ∩ halfSpace e) :
    fderiv ℝ (shifted e φ V τ) x e =
      fderiv ℝ φ x e * V (x + τ • e) + φ x * fderiv ℝ V (x + τ • e) e := by
  have hO : IsOpen (ball (0 : Vec (n + 1)) ρ ∩ halfSpace e) :=
    (isOpen_ball 0 ρ).inter (halfSpace_isOpen e)
  have hVd : DifferentiableAt ℝ V (x + τ • e) :=
    (hV.contDiffAt (hO.mem_nhds hxτ)).differentiableAt one_ne_zero
  have hVτ : DifferentiableAt ℝ (fun y => V (y + τ • e)) x :=
    hVd.comp x (differentiableAt_id.add_const _)
  rw [(shifted_eventuallyEq hτ hx).fderiv_eq, fderiv_fun_mul (hφ.differentiable one_ne_zero x) hVτ,
    fderiv_comp_add_right]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- The divergence theorem on `H_e` in the direction `e`: `∫_{H_e} DF e = -∫ F(M(y, 0)) dy`. -/
private theorem integral_fderiv_apply_self {e : Vec (n + 1)} (he : euclideanNorm e = 1)
    {F : Vec (n + 1) → ℝ} (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) :
    ∫ x in halfSpace e, fderiv ℝ F x e = -∫ y, F (halfSpaceChart he (y, 0)) := by
  have hint : ∀ i, Integrable (fun x => e i * coordinateDerivative i F x)
      (volume.restrict (halfSpace e)) := fun i =>
    (((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hFc.fderiv_apply ℝ (unitVector i))).integrableOn.const_mul (e i)
  simp_rw [← sum_mul_coordinateDerivative F _ e]
  rw [integral_finsetSum _ fun i _ => hint i]
  simp_rw [integral_const_mul, integral_halfSpace_coordinateDerivative he hF hFc,
    integral_mul_const]
  have h2 := dot_self_eq_one he
  simp only [dot] at h2
  rw [show ∑ i, e i * -((∫ y, F (halfSpaceChart he (y, 0))) * e i) =
      -(∫ y, F (halfSpaceChart he (y, 0))) * ∑ i, e i * e i by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, h2, mul_one]

private theorem integrableOn_halfSpace_of_indicator {ρ : ℝ} {e : Vec (n + 1)}
    {f ψ : Vec (n + 1) → ℝ} (hf : LocallyIntegrableOn ((halfSpace e).indicator f) (ball 0 ρ) volume)
    (hψ : IsSpatialTest (ball 0 ρ) ψ) : IntegrableOn (fun x => f x * ψ x) (halfSpace e) := by
  have h1 := integrableOn_mul_spatialTest hf hψ
  have hs : Function.support (fun x => (halfSpace e).indicator f x * ψ x) ⊆ ball 0 ρ :=
    fun x hx => hψ.2.2 (subset_tsupport ψ (right_ne_zero_of_mul hx))
  have h2 := ((integrableOn_iff_integrable_of_support_subset hs).1 h1).integrableOn
    (s := halfSpace e)
  exact h2.congr_fun (fun x hx => by simp only [indicator_of_mem hx]) (halfSpace_measurableSet e)

/-- The weak form of the zero trace in the direction `e`: `∫_{H_e} (V Dφ e + DV e φ) = 0`. -/
private theorem integral_weak_eq_zero {e : Vec (n + 1)} {ρ : ℝ} {V φ : Vec (n + 1) → ℝ}
    (hvan : VanishesOnFrontierWithin (ball 0 ρ) (halfSpace e) V (gradient V))
    (hφ : IsSpatialTest (ball 0 ρ) φ) :
    ∫ x in halfSpace e, (V x * fderiv ℝ φ x e + fderiv ℝ V x e * φ x) = 0 := by
  have hHm := halfSpace_measurableSet e
  have hd : ∀ i, IsSpatialTest (ball 0 ρ) (coordinateDerivative i φ) := fun i =>
    ⟨contDiff_coordinateDerivative' hφ.1 i, hφ.2.1.fderiv_apply ℝ (unitVector i),
      (tsupport_fderiv_apply_subset ℝ (unitVector i)).trans hφ.2.2⟩
  have hG : ∀ i x, (halfSpace e).indicator (gradient V) x i =
      (halfSpace e).indicator (fun x => coordinateDerivative i V x) x := fun i x => by
    by_cases hx : x ∈ halfSpace e <;> simp [hx, gradient]
  have hw : ∀ i, ∫ x in halfSpace e, V x * coordinateDerivative i φ x =
      -∫ x in halfSpace e, coordinateDerivative i V x * φ x := fun i => by
    have h := (hvan i).2.2 φ hφ
    simp only [hG i] at h
    rwa [setIntegral_indicator_mul_of_tsupport hHm (hd i).2.2,
      setIntegral_indicator_mul_of_tsupport hHm hφ.2.2] at h
  have hi1 : ∀ i, IntegrableOn (fun x => V x * coordinateDerivative i φ x) (halfSpace e) :=
    fun i => integrableOn_halfSpace_of_indicator (hvan i).1 (hd i)
  have hi2 : ∀ i, IntegrableOn (fun x => coordinateDerivative i V x * φ x) (halfSpace e) :=
    fun i => by
      have h := (hvan i).2.1
      simp only [hG i] at h
      exact integrableOn_halfSpace_of_indicator h hφ
  have hsum : ∀ x, V x * fderiv ℝ φ x e + fderiv ℝ V x e * φ x =
      ∑ i, e i * (V x * coordinateDerivative i φ x + coordinateDerivative i V x * φ x) :=
    fun x => by
      rw [← sum_mul_coordinateDerivative φ x e, ← sum_mul_coordinateDerivative V x e,
        Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hsum]
  rw [integral_finsetSum (f := fun i x =>
    e i * (V x * coordinateDerivative i φ x + coordinateDerivative i V x * φ x))
    _ fun i _ => ((hi1 i).add (hi2 i)).const_mul (e i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul, integral_add (hi1 i) (hi2 i), hw i, neg_add_cancel, mul_zero]

private theorem mem_of_shift {e : Vec (n + 1)} (he : euclideanNorm e = 1) {ρ ρ' τ : ℝ}
    (hτ : 0 < τ) (hτρ : ρ' + τ ≤ ρ) {x : Vec (n + 1)} (hx : 0 ≤ dot x e)
    (hxρ : x ∈ ball 0 ρ') : x + τ • e ∈ ball 0 ρ ∩ halfSpace e := by
  refine ⟨mem_ball_zero_iff'.2 ?_, ?_⟩
  · have h1 := mem_ball_zero_iff'.1 hxρ
    refine lt_of_le_of_lt (euclideanNorm_add_le' _ _) ?_
    rw [euclideanNorm_smul_of_zero_le _ hτ.le, he]; linarith
  · show 0 < dot (x + τ • e) e
    rw [dot_add_smul_self he]; linarith

private theorem fderiv_eq_zero_of_notMem {e : Vec (n + 1)} {φ V : Vec (n + 1) → ℝ} (τ : ℝ)
    {x : Vec (n + 1)} (hx : x ∉ tsupport φ) :
    fderiv ℝ (shifted e φ V τ) x = 0 ∧ fderiv ℝ φ x = 0 ∧ φ x = 0 := by
  have h := notMem_tsupport_iff_eventuallyEq.1 hx
  have h' : shifted e φ V τ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h] with y hy; simp [shifted, hy]
  refine ⟨?_, ?_, image_eq_zero_of_notMem_tsupport hx⟩
  · rw [h'.fderiv_eq]; simp
  · rw [h.fderiv_eq]; simp

/-- Dominated convergence as `τ → 0`: `∫_{H_e} DF_τ e → ∫_{H_e} (V Dφ e + DV e φ)`. -/
private theorem tendsto_integral_shifted {e : Vec (n + 1)} (he : euclideanNorm e = 1)
    {ρ ρ' M₀ M₁ : ℝ} (hρ' : ρ' < ρ) {V φ : Vec (n + 1) → ℝ}
    (hV : ContDiffOn ℝ 1 V (ball 0 ρ ∩ halfSpace e))
    (hM₀ : ∀ x ∈ ball 0 ρ ∩ halfSpace e, |V x| ≤ M₀)
    (hM₁ : ∀ x ∈ ball 0 ρ ∩ halfSpace e, ‖fderiv ℝ V x‖ ≤ M₁)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ ball 0 ρ') :
    Tendsto (fun τ => ∫ x in halfSpace e, fderiv ℝ (shifted e φ V τ) x e) (𝓝[>] 0)
      (𝓝 (∫ x in halfSpace e, (V x * fderiv ℝ φ x e + fderiv ℝ V x e * φ x))) := by
  have hO : IsOpen (ball (0 : Vec (n + 1)) ρ ∩ halfSpace e) :=
    (isOpen_ball 0 ρ).inter (halfSpace_isOpen e)
  have he1 := norm_le_one_of_euclideanNorm he
  have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ ∧ ρ' + τ ≤ ρ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_le_nhds (sub_pos.2 hρ'))]
      with τ h1 h2
    exact ⟨h1, by linarith⟩
  have hin : ∀ τ, 0 < τ → ρ' + τ ≤ ρ → ∀ x ∈ halfSpace e, x ∈ tsupport φ →
      x + τ • e ∈ ball 0 ρ ∩ halfSpace e := fun τ hτ hτρ x hx hxs =>
    mem_of_shift he hτ hτρ (show 0 < dot x e from hx).le (hφs hxs)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖fderiv ℝ φ x‖ * M₀ + |φ x| * M₁) ?_ ?_ ?_ ?_
  · filter_upwards [hev] with τ hτ
    exact (((contDiff_shifted he hτ.1 hτ.2 hφ hφs hV).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).aestronglyMeasurable
  · filter_upwards [hev] with τ hτ
    refine (ae_restrict_iff' (halfSpace_measurableSet e)).2 (Eventually.of_forall fun x hx => ?_)
    by_cases hxs : x ∈ tsupport φ
    · have hxU := hin τ hτ.1 hτ.2 x hx hxs
      rw [Real.norm_eq_abs, fderiv_shifted_apply hτ.1 hφ hV hx hxU]
      have h1 : |fderiv ℝ φ x e| ≤ ‖fderiv ℝ φ x‖ := by
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ φ x).le_opNorm e).trans (mul_le_of_le_one_right (norm_nonneg _) he1)
      have h2 : |fderiv ℝ V (x + τ • e) e| ≤ M₁ := by
        rw [← Real.norm_eq_abs]
        exact (((fderiv ℝ V (x + τ • e)).le_opNorm e).trans
          (mul_le_of_le_one_right (norm_nonneg _) he1)).trans (hM₁ _ hxU)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h3 : |φ x| * |fderiv ℝ V (x + τ • e) e| ≤ |φ x| * M₁ :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      exact add_le_add (mul_le_mul h1 (hM₀ _ hxU) (abs_nonneg _) (norm_nonneg _)) h3
    · obtain ⟨h1, h2, h3⟩ := fderiv_eq_zero_of_notMem (e := e) (V := V) τ hxs
      simp [h1, h2, h3]
  · have hc : Continuous fun x => ‖fderiv ℝ φ x‖ * M₀ + |φ x| * M₁ :=
      ((hφ.continuous_fderiv one_ne_zero).norm.mul continuous_const).add
        (hφ.continuous.abs.mul continuous_const)
    have hcs : HasCompactSupport fun x => ‖fderiv ℝ φ x‖ * M₀ + |φ x| * M₁ :=
      hφc.mono' fun x hx => by
        by_contra hxs
        obtain ⟨-, h2, h3⟩ := fderiv_eq_zero_of_notMem (e := e) (V := V) 0 hxs
        exact hx (by simp [h2, h3])
    exact (hc.integrable_of_hasCompactSupport hcs).integrableOn
  · refine (ae_restrict_iff' (halfSpace_measurableSet e)).2 (Eventually.of_forall fun x hx => ?_)
    by_cases hxs : x ∈ tsupport φ
    · have hxU : x ∈ ball 0 ρ ∩ halfSpace e :=
        ⟨mem_ball_zero_iff'.2 ((mem_ball_zero_iff'.1 (hφs hxs)).trans hρ'), hx⟩
      have hcV : ContinuousAt V x := hV.continuousOn.continuousAt (hO.mem_nhds hxU)
      have hcDV : ContinuousAt (fderiv ℝ V) x :=
        (hV.continuousOn_fderiv_of_isOpen hO le_rfl).continuousAt (hO.mem_nhds hxU)
      have hpath : Tendsto (fun τ : ℝ => x + τ • e) (𝓝[>] 0) (𝓝 x) := by
        have h : Tendsto (fun τ : ℝ => x + τ • e) (𝓝 0) (𝓝 (x + (0 : ℝ) • e)) :=
          (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
        rw [zero_smul, add_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      have hap : Continuous fun L : Vec (n + 1) →L[ℝ] ℝ => L e :=
        continuous_id.clm_apply continuous_const
      have h1 : Tendsto (fun τ : ℝ => fderiv ℝ φ x e * V (x + τ • e)) (𝓝[>] 0)
          (𝓝 (fderiv ℝ φ x e * V x)) := (hcV.tendsto.comp hpath).const_mul _
      have h2 : Tendsto (fun τ : ℝ => φ x * fderiv ℝ V (x + τ • e) e) (𝓝[>] 0)
          (𝓝 (φ x * fderiv ℝ V x e)) :=
        ((hap.tendsto _).comp (hcDV.tendsto.comp hpath)).const_mul _
      rw [show V x * fderiv ℝ φ x e + fderiv ℝ V x e * φ x =
        fderiv ℝ φ x e * V x + φ x * fderiv ℝ V x e by ring]
      refine (h1.add h2).congr' ?_
      filter_upwards [hev] with τ hτ
      exact (fderiv_shifted_apply hτ.1 hφ hV hx (hin τ hτ.1 hτ.2 x hx hxs)).symm
    · have h0 : ∀ τ, fderiv ℝ (shifted e φ V τ) x e = 0 := fun τ => by
        rw [(fderiv_eq_zero_of_notMem (e := e) (V := V) τ hxs).1]; rfl
      obtain ⟨-, h2, h3⟩ := fderiv_eq_zero_of_notMem (e := e) (V := V) 0 hxs
      simp only [h0, h2, h3, zero_apply, mul_zero, add_zero]
      exact tendsto_const_nhds

/-- **A `C¹` function with zero trace vanishes on the flat boundary, quantitatively**: if `V` is
`C¹` in `E_ρ = B_ρ ∩ H_e` with `|V| ⩽ M₀`, `‖DV‖ ⩽ M₁` there, and `1_{H_e} V` has the weak gradient
`1_{H_e} ∇V` in `B_ρ`, then `|V(y + t e)| ⩽ M₁ t` for `y ∈ ∂H_e ∩ B_ρ` and `y + t e ∈ E_ρ`. -/
theorem abs_le_of_vanishesOnFrontierWithin {e : Vec (n + 1)} (he : euclideanNorm e = 1)
    {ρ M₀ M₁ : ℝ} {V : Vec (n + 1) → ℝ} (hV : ContDiffOn ℝ 1 V (ball 0 ρ ∩ halfSpace e))
    (hM₀ : ∀ x ∈ ball 0 ρ ∩ halfSpace e, |V x| ≤ M₀)
    (hM₁ : ∀ x ∈ ball 0 ρ ∩ halfSpace e, ‖fderiv ℝ V x‖ ≤ M₁)
    (hvan : VanishesOnFrontierWithin (ball 0 ρ) (halfSpace e) V (gradient V))
    {y : Vec (n + 1)} (hy : dot y e = 0) (hyρ : euclideanNorm y < ρ) {t : ℝ} (ht : 0 < t)
    (hyt : y + t • e ∈ ball 0 ρ ∩ halfSpace e) : |V (y + t • e)| ≤ M₁ * t := by
  have hO : IsOpen (ball (0 : Vec (n + 1)) ρ ∩ halfSpace e) :=
    (isOpen_ball 0 ρ).inter (halfSpace_isOpen e)
  have hUc : Convex ℝ (ball (0 : Vec (n + 1)) ρ ∩ halfSpace e) := convex_ball_halfSpace ρ e
  have he1 := norm_le_one_of_euclideanNorm he
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ _ hyt)
  set ρ' := (euclideanNorm y + ρ) / 2 with hρ'
  have hρ'ρ : ρ' < ρ := by rw [hρ']; linarith
  have hBB : ball (0 : Vec (n + 1)) ρ' ⊆ ball 0 ρ := fun x hx =>
    mem_ball_zero_iff'.2 ((mem_ball_zero_iff'.1 hx).trans hρ'ρ)
  -- the chart of `∂H_e`
  set c : (Fin n → ℝ) → Vec (n + 1) := fun z => halfSpaceChart he (z, 0) with hc
  have hcc : Continuous c :=
    (halfSpaceChart he).continuous.comp (continuous_id.prodMk continuous_const)
  have hcdot : ∀ z, dot (c z) e = 0 := fun z => by simp only [hc, dot_halfSpaceChart]
  have hinj : Function.Injective c := by
    intro z z' hzz
    obtain ⟨hQt, hQQ, -⟩ := halfSpaceFrame_spec he
    simp only [hc, halfSpaceChart, kadlecChartCLM_apply, hQt] at hzz
    have h := congrArg (fun w => (halfSpaceFrame he).mulVec w) hzz
    simp only [mulVec_mulVec_self_of_orth hQQ, Fin.insertNth_zero'] at h
    exact (Fin.cons_inj.1 h).2
  have hcemb : Topology.IsClosedEmbedding c := by
    let cL : (Fin n → ℝ) →ₗ[ℝ] Vec (n + 1) :=
      ((halfSpaceChart he).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)).toLinearMap
    exact LinearMap.isClosedEmbedding_of_injective (f := cL) (LinearMap.ker_eq_bot.2 hinj)
  -- for every small `η > 0`, `|V(y + t e)| ⩽ M₁ (t + η)`
  have key : ∀ η, 0 < η → η * ((n + 1 : ℕ) : ℝ) < ρ' - euclideanNorm y →
      |V (y + t • e)| ≤ M₁ * (t + η) := by
    intro η hη hηρ
    let b : ContDiffBump y := ⟨η / 2, η, by positivity, by linarith⟩
    have hφ : ContDiff ℝ 1 (b : Vec (n + 1) → ℝ) := b.contDiff
    have hφc : HasCompactSupport (b : Vec (n + 1) → ℝ) := b.hasCompactSupport
    have hφs : tsupport (b : Vec (n + 1) → ℝ) ⊆ ball 0 ρ' := by
      rw [b.tsupport_eq]
      intro x hx
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      have h1 : euclideanNorm (x - y) ≤ ((n + 1 : ℕ) : ℝ) * η :=
        BoundaryChartNormal.euclideanNorm_le_card_mul_of_abs_le hη.le fun j => by
          rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ j).trans hx
      have h2 := euclideanNorm_add_le' (x - y) y
      rw [sub_add_cancel] at h2
      exact mem_ball_zero_iff'.2 (by linarith)
    have hcomp : HasCompactSupport fun z => b (c z) := hφc.comp_isClosedEmbedding hcemb
    obtain ⟨z₀, hz₀⟩ := exists_chart_eq he hy
    have hJ : 0 < ∫ z, b (c z) :=
      (b.continuous.comp hcc).integral_pos_of_hasCompactSupport_nonneg_nonzero hcomp
        (fun z => b.nonneg) (x := z₀) (by
          simp only [hc, hz₀]
          rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]
          exact one_ne_zero)
    have hint1 : Integrable fun z => b (c z) :=
      (b.continuous.comp hcc).integrable_of_hasCompactSupport hcomp
    -- `|∫ F_τ(M(z, 0)) dz − V(y + t e) J| ⩽ M₁ (t + η) J`
    have hclose : ∀ τ, 0 < τ → τ ≤ t → ρ' + τ ≤ ρ →
        |(∫ z, shifted e b V τ (c z)) - V (y + t • e) * ∫ z, b (c z)| ≤
          M₁ * (t + η) * ∫ z, b (c z) := by
      intro τ hτ hτt hτρ
      have hpt : ∀ z, |shifted e b V τ (c z) - V (y + t • e) * b (c z)| ≤
          M₁ * (t + η) * b (c z) := by
        intro z
        by_cases hz : c z ∈ tsupport (b : Vec (n + 1) → ℝ)
        · have hzU := mem_of_shift he hτ hτρ (hcdot z).ge (hφs hz)
          have hL := hUc.norm_image_sub_le_of_norm_fderiv_le
            (fun x hx => (hV.contDiffAt (hO.mem_nhds hx)).differentiableAt one_ne_zero) hM₁ hzU hyt
          have hd : ‖(y + t • e) - (c z + τ • e)‖ ≤ t + η := by
            have hz' : ‖c z - y‖ ≤ η := by
              rw [b.tsupport_eq, Metric.mem_closedBall, dist_eq_norm] at hz; exact hz
            have e1 : (y + t • e) - (c z + τ • e) = (t - τ) • e - (c z - y) := by
              rw [sub_smul]; abel
            rw [e1]
            refine (norm_sub_le _ _).trans ?_
            rw [norm_smul, Real.norm_of_nonneg (by linarith)]
            have : (t - τ) * ‖e‖ ≤ t := by nlinarith [norm_nonneg e]
            linarith
          simp only [shifted, hcdot, cutoff_eq_one hτ le_rfl, one_mul]
          rw [show b (c z) * V (c z + τ • e) - V (y + t • e) * b (c z) =
            b (c z) * (V (c z + τ • e) - V (y + t • e)) by ring, abs_mul, abs_of_nonneg b.nonneg,
            mul_comm (M₁ * (t + η))]
          refine mul_le_mul_of_nonneg_left ?_ b.nonneg
          rw [abs_sub_comm, ← Real.norm_eq_abs]
          exact hL.trans (mul_le_mul_of_nonneg_left hd hM₁0)
        · have h0 : b (c z) = 0 := image_eq_zero_of_notMem_tsupport hz
          simp [shifted, h0]
      have hint2 : Integrable fun z => shifted e b V τ (c z) :=
        ((contDiff_shifted he hτ hτρ hφ hφs hV).continuous.comp hcc).integrable_of_hasCompactSupport
          (hcomp.mul_right (f' := fun z => cutoff τ (dot (c z) e) * V (c z + τ • e)))
      rw [← integral_const_mul, ← integral_sub hint2 (hint1.const_mul _), ← integral_const_mul,
        ← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le (hint1.const_mul _)
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hpt z)
    -- `∫ F_τ(M(z, 0)) dz → 0`
    have hI : Tendsto (fun τ => ∫ z, shifted e b V τ (c z)) (𝓝[>] 0) (𝓝 0) := by
      have h := tendsto_integral_shifted he hρ'ρ hV hM₀ hM₁ hφ hφc hφs
      rw [integral_weak_eq_zero hvan ⟨b.contDiff, hφc, hφs.trans hBB⟩] at h
      have h' := h.neg
      rw [neg_zero] at h'
      refine h'.congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (eventually_le_nhds (sub_pos.2 hρ'ρ))] with τ h1 h2
      have hτ : (0 : ℝ) < τ := h1
      rw [integral_fderiv_apply_self he (contDiff_shifted he hτ (by linarith) hφ hφs hV)
        (hφc.mul_right (f' := fun x => cutoff τ (dot x e) * V (x + τ • e))), neg_neg]
    have hle : |V (y + t • e)| * ∫ z, b (c z) ≤ M₁ * (t + η) * ∫ z, b (c z) := by
      refine ge_of_tendsto (by simpa using hI.abs.add_const (M₁ * (t + η) * ∫ z, b (c z))) ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (eventually_le_nhds (sub_pos.2 hρ'ρ)),
        nhdsWithin_le_nhds (eventually_le_nhds ht)] with τ h1 h2 h3
      have hτ : (0 : ℝ) < τ := h1
      have hc' := hclose τ hτ h3 (by linarith)
      have htri := abs_add_le (∫ z, shifted e b V τ (c z))
        (-((∫ z, shifted e b V τ (c z)) - V (y + t • e) * ∫ z, b (c z)))
      rw [abs_neg, show (∫ z, shifted e b V τ (c z)) +
          -((∫ z, shifted e b V τ (c z)) - V (y + t • e) * ∫ z, b (c z)) =
          V (y + t • e) * ∫ z, b (c z) by ring, abs_mul, abs_of_pos hJ] at htri
      linarith
    exact le_of_mul_le_mul_right hle hJ
  refine ge_of_tendsto (?_ : Tendsto (fun η => M₁ * (t + η)) (𝓝[>] 0) (𝓝 (M₁ * t))) ?_
  · have h : Tendsto (fun η : ℝ => M₁ * (t + η)) (𝓝 0) (𝓝 (M₁ * (t + 0))) :=
      (tendsto_const_nhds.add tendsto_id).const_mul M₁
    simpa using h.mono_left nhdsWithin_le_nhds
  · have hpos : 0 < (ρ' - euclideanNorm y) / ((n + 1 : ℕ) : ℝ) := by
      have : 0 < ρ' - euclideanNorm y := by rw [hρ']; linarith
      positivity
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds hpos)]
      with η h1 h2
    exact key η h1 (by rwa [lt_div_iff₀ (by positivity)] at h2)

/-- A polynomial of degree at most `k` with `|P(y)| ⩽ K ‖y‖^{k+1}` for `y ∈ ∂H_e ∩ B_s` vanishes on
`∂H_e`: by `exists_vandermonde_combination`, each homogeneous component `P_m(σ y) = σ^m P_m(y)`,
`m ⩽ k`, is a combination of the dilates `P(t_j σ y)`, so `|P_m(y)| ⩽ B σ^{k+1-m} → 0`. -/
theorem eval_eq_zero_of_abs_le_pow {e : Vec (n + 1)} {k : ℕ} {P : MvPolynomial (Fin (n + 1)) ℝ}
    (hP : P.totalDegree ≤ k) {s K : ℝ} (hs : 0 < s) (hK : 0 ≤ K)
    (hb : ∀ y, dot y e = 0 → euclideanNorm y < s → |eval y P| ≤ K * ‖y‖ ^ (k + 1))
    {y : Vec (n + 1)} (hy : dot y e = 0) : eval y P = 0 := by
  obtain ⟨t, L, ht0, ht1, hcomb⟩ := exists_vandermonde_combination (d := n + 1) k
  rw [eval_eq_sum_homogeneousComponent hP y, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_eq_zero fun m _ => ?_
  set c := eval y (homogeneousComponent (m : ℕ) P) with hc
  set B := (∑ j, |L m j|) * K * ‖y‖ ^ (k + 1) with hB
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _) hK)
    (pow_nonneg (norm_nonneg _) _)
  have hdot : ∀ σ : ℝ, dot (σ • y) e = 0 := fun σ => by
    show ∑ i, (σ • y) i * e i = 0
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [show ∑ i, y i * e i = 0 from hy, mul_zero]
  have hσ : ∀ σ : ℝ, 0 < σ → σ ≤ 1 → σ * euclideanNorm y < s → |c| ≤ B * σ := by
    intro σ hσ0 hσ1 hσs
    have h1 : eval (σ • y) (homogeneousComponent (m : ℕ) P) = σ ^ (m : ℕ) * c :=
      PDE.eval_smul_of_isHomogeneous (homogeneousComponent_isHomogeneous _ P) σ y
    have h2 := hcomb P hP m (σ • y)
    have h3 : ∀ j, |L m j * eval (t j • σ • y) P| ≤
        |L m j| * K * ‖y‖ ^ (k + 1) * σ ^ (k + 1) := by
      intro j
      have htj := ht0 j
      have hj : euclideanNorm (t j • σ • y) < s := by
        rw [smul_smul, euclideanNorm_smul_of_zero_le _ (by positivity)]
        have := mul_le_mul_of_nonneg_right (ht1 j) (mul_nonneg hσ0.le (euclideanNorm_nonneg y))
        nlinarith
      have hb' := hb _ (by rw [smul_smul]; exact hdot _) hj
      have hn : ‖t j • σ • y‖ ^ (k + 1) ≤ σ ^ (k + 1) * ‖y‖ ^ (k + 1) := by
        rw [smul_smul, norm_smul, Real.norm_of_nonneg (by positivity), ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        have := mul_le_mul_of_nonneg_right (ht1 j) (mul_nonneg hσ0.le (norm_nonneg y))
        nlinarith
      rw [abs_mul]
      calc |L m j| * |eval (t j • σ • y) P| ≤ |L m j| * (K * (σ ^ (k + 1) * ‖y‖ ^ (k + 1))) :=
            mul_le_mul_of_nonneg_left (hb'.trans (mul_le_mul_of_nonneg_left hn hK)) (abs_nonneg _)
        _ = _ := by ring
    have h4 : σ ^ (m : ℕ) * |c| ≤ B * σ ^ (k + 1) := by
      rw [← abs_of_pos (pow_pos hσ0 (m : ℕ)), ← abs_mul, ← h1, h2]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun j _ => h3 j).trans (le_of_eq ?_))
      simp only [hB, Finset.sum_mul]
    have hmk : (m : ℕ) ≤ k := Nat.lt_succ_iff.1 m.isLt
    have h5 : B * σ ^ (k + 1) ≤ σ ^ (m : ℕ) * (B * σ) := by
      have hpow : σ ^ (k - (m : ℕ)) ≤ 1 := pow_le_one₀ hσ0.le hσ1
      have hsplit : σ ^ (k + 1) = σ ^ (m : ℕ) * σ * σ ^ (k - (m : ℕ)) := by
        rw [← pow_succ, ← pow_add]; congr 1; omega
      calc B * σ ^ (k + 1) = (B * σ ^ (m : ℕ) * σ) * σ ^ (k - (m : ℕ)) := by
            rw [hsplit]; ring
        _ ≤ (B * σ ^ (m : ℕ) * σ) * 1 :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = σ ^ (m : ℕ) * (B * σ) := by ring
    exact le_of_mul_le_mul_left (h4.trans h5) (pow_pos hσ0 _)
  have hle : |c| ≤ 0 := by
    refine ge_of_tendsto (?_ : Tendsto (fun σ : ℝ => B * σ) (𝓝[>] 0) (𝓝 0)) ?_
    · simpa using (tendsto_id.const_mul B).mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))
    · have hev3 : ∀ᶠ σ in 𝓝 (0 : ℝ), σ * euclideanNorm y < s := by
        have h : Tendsto (fun σ : ℝ => σ * euclideanNorm y) (𝓝 0) (𝓝 (0 * euclideanNorm y)) :=
          tendsto_id.mul_const _
        rw [zero_mul] at h
        exact h.eventually (eventually_lt_nhds hs)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_le_nhds one_pos),
        nhdsWithin_le_nhds hev3] with σ h1 h2 h3
      exact hσ σ h1 h2 h3
  exact abs_eq_zero.1 (le_antisymm hle (abs_nonneg _))

/-- **The Taylor polynomial at `0` of a function with zero trace vanishes on `∂H_e`**: if `V` is as
in `abs_le_of_vanishesOnFrontierWithin` and `|V(x) − P(x)| ⩽ K ‖x‖^{k+1}` in `E_ρ`,
`deg P ⩽ k`, then `P = 0` on `∂H_e` (`|P(y)| ⩽ K ‖y‖^{k+1}` on `∂H_e ∩ B_{ρ/2}`, letting
`y + t e → y`). -/
theorem eval_eq_zero_of_vanishesOnFrontierWithin {e : Vec (n + 1)} (he : euclideanNorm e = 1)
    {ρ M₀ M₁ K : ℝ} (hρ : 0 < ρ) (hK : 0 ≤ K) {V : Vec (n + 1) → ℝ}
    (hV : ContDiffOn ℝ 1 V (ball 0 ρ ∩ halfSpace e))
    (hM₀ : ∀ x ∈ ball 0 ρ ∩ halfSpace e, |V x| ≤ M₀)
    (hM₁ : ∀ x ∈ ball 0 ρ ∩ halfSpace e, ‖fderiv ℝ V x‖ ≤ M₁)
    (hvan : VanishesOnFrontierWithin (ball 0 ρ) (halfSpace e) V (gradient V)) {k : ℕ}
    {P : MvPolynomial (Fin (n + 1)) ℝ} (hP : P.totalDegree ≤ k)
    (hrem : ∀ x ∈ ball 0 ρ ∩ halfSpace e, |V x - eval x P| ≤ K * ‖x‖ ^ (k + 1))
    {y : Vec (n + 1)} (hy : dot y e = 0) : eval y P = 0 := by
  refine eval_eq_zero_of_abs_le_pow hP (half_pos hρ) hK (fun z hz hzρ => ?_) hy
  have hpath : Tendsto (fun t : ℝ => z + t • e) (𝓝[>] 0) (𝓝 z) := by
    have h : Tendsto (fun t : ℝ => z + t • e) (𝓝 0) (𝓝 (z + (0 : ℝ) • e)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    rw [zero_smul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hP1 : Tendsto (fun t : ℝ => |eval (z + t • e) P|) (𝓝[>] 0) (𝓝 |eval z P|) :=
    (((PDE.contDiff_eval_mvPolynomial (n := 0) P).continuous.abs).tendsto z).comp hpath
  have hP2 : Tendsto (fun t : ℝ => M₁ * t + K * ‖z + t • e‖ ^ (k + 1)) (𝓝[>] 0)
      (𝓝 (K * ‖z‖ ^ (k + 1))) := by
    have h1 : Tendsto (fun t : ℝ => M₁ * t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id.const_mul M₁).mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))
    have h2 := ((continuous_norm.pow (k + 1)).tendsto z).comp hpath
    simpa using h1.add (h2.const_mul K)
  refine le_of_tendsto_of_tendsto hP1 hP2 ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds (half_pos hρ))]
    with t ht htρ
  have ht0 : (0 : ℝ) < t := ht
  have hzt : z + t • e ∈ ball 0 ρ ∩ halfSpace e := by
    refine ⟨mem_ball_zero_iff'.2 (lt_of_le_of_lt (euclideanNorm_add_le' _ _) ?_), ?_⟩
    · rw [euclideanNorm_smul_of_zero_le _ ht0.le, he]; linarith
    · show 0 < dot (z + t • e) e
      rw [dot_add_smul_self he, hz]; linarith
  have h1 := abs_le_of_vanishesOnFrontierWithin he hV hM₀ hM₁ hvan hz (by linarith) ht0 hzt
  have h2 := hrem _ hzt
  have h3 := abs_sub_abs_le_abs_sub (V (z + t • e)) (eval (z + t • e) P)
  rw [abs_sub_comm] at h2
  have h4 := abs_sub_abs_le_abs_sub (eval (z + t • e) P) (V (z + t • e))
  linarith

end HalfSpace335

end QSH
