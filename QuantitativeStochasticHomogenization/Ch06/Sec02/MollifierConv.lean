import QuantitativeStochasticHomogenization.Ch06.Sec02.Mollifier
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp

/-!
# Mollification `ζ_ε ∗ f`

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 6.2, (6.19), (6.22).

For `f ∈ L¹_loc(ℝ^d)` the function `mollifierConv ε f = ζ_ε ∗ f` is `C^∞`, and its derivatives fall
on the kernel:
`∂_k (ζ_ε ∗ f) (x) = ∫ ∂_k ζ_ε (x - y) f(y) dy`.
For `u` with a weak gradient `Du`, the derivative falls on `u` instead:
`∂_k (ζ_ε ∗ u) = ζ_ε ∗ ∂_k u`.

Everything is also proved locally, since Lemmas 6.8 and 6.9 only assume that `g` is in `L^p` of
a thickening of `U`: if `f` is locally integrable on an open set `V` containing the closed
Euclidean ball of radius `ε` around `x`, then `ζ_ε ∗ f` is `C^∞` near `x`, and if `f` has a weak
gradient in `V`, then `∂_k (ζ_ε ∗ f) (x) = (ζ_ε ∗ ∂_k f) (x)`. The value of `ζ_ε ∗ f` at `x` only
depends on `f` on the open Euclidean ball of radius `ε` around `x` (`mollifierConv_congr_of_eqOn`).
-/

open MeasureTheory Filter Set
open scoped Topology Convolution

noncomputable section

namespace QSH

variable {d : ℕ} {ε : ℝ}

/-! ## Convolution with a smooth compactly supported kernel -/

/-- The convolution `κ ∗ F` is symmetric in the two functions. -/
theorem kconv_comm (κ F : Vec d → ℝ) : kconv κ F = kconv F κ := by
  funext x
  rw [kconv_apply, kconv_apply]
  calc ∫ y, κ (x - y) * F y = ∫ y, κ (x - (x - y)) * F (x - y) :=
        (integral_sub_left_eq_self (fun y => κ (x - y) * F y) volume x).symm
    _ = ∫ y, F (x - y) * κ y := by
        congr 1
        ext y
        rw [sub_sub_cancel, mul_comm]

/-- The convolution of a smooth compactly supported kernel with a locally integrable function is
`C^∞`. -/
theorem contDiff_kconv_left {κ f : Vec d → ℝ} (hκ : IsSmoothCompact κ)
    (hf : LocallyIntegrable f volume) : ContDiff ℝ (⊤ : ℕ∞) (kconv κ f) :=
  hκ.2.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hκ.1 hf

/-- Differentiation falls on the smooth compactly supported kernel. -/
theorem coordinateDerivative_kconv_left {κ f : Vec d → ℝ} (hκ : IsSmoothCompact κ)
    (hf : LocallyIntegrable f volume) (i : Fin d) :
    coordinateDerivative i (kconv κ f) = kconv (coordinateDerivative i κ) f := by
  rw [kconv_comm κ f, coordinateDerivative_kconv hf hκ i, kconv_comm]

/-! ## The mollification `ζ_ε ∗ f` for `f ∈ L¹_loc` -/

theorem mollifierConv_eq_kconv (ε : ℝ) (f : Vec d → ℝ) :
    mollifierConv ε f = kconv (scaledMollifier ε) f :=
  funext fun x => (kconv_apply _ _ x).symm

/-- **`ζ_ε ∗ f` is `C^∞`** for `f ∈ L¹_loc`. -/
theorem contDiff_mollifierConv (hε : 0 < ε) {f : Vec d → ℝ} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifierConv ε f) := by
  rw [mollifierConv_eq_kconv]
  exact contDiff_kconv_left (isSmoothCompact_scaledMollifier hε) hf

/-- **The gradient of `ζ_ε ∗ f`**: `∂_k (ζ_ε ∗ f) (x) = ∫ ∂_k ζ_ε (x - y) f(y) dy`. -/
theorem coordinateDerivative_mollifierConv (hε : 0 < ε) {f : Vec d → ℝ}
    (hf : LocallyIntegrable f volume) (k : Fin d) (x : Vec d) :
    coordinateDerivative k (mollifierConv ε f) x =
      ∫ y, coordinateDerivative k (scaledMollifier ε) (x - y) * f y := by
  rw [mollifierConv_eq_kconv, coordinateDerivative_kconv_left (isSmoothCompact_scaledMollifier hε)
    hf, kconv_apply]

/-- **Second derivatives of `ζ_ε ∗ f`**:
`∂_j ∂_k (ζ_ε ∗ f) (x) = ∫ ∂_j ∂_k ζ_ε (x - y) f(y) dy`. -/
theorem coordinateDerivative_coordinateDerivative_mollifierConv (hε : 0 < ε) {f : Vec d → ℝ}
    (hf : LocallyIntegrable f volume) (j k : Fin d) (x : Vec d) :
    coordinateDerivative j (coordinateDerivative k (mollifierConv ε f)) x =
      ∫ y, coordinateDerivative j (coordinateDerivative k (scaledMollifier ε)) (x - y) * f y := by
  rw [mollifierConv_eq_kconv, coordinateDerivative_kconv_left (isSmoothCompact_scaledMollifier hε)
    hf k, coordinateDerivative_kconv_left
    (isSmoothCompact_coordinateDerivative_scaledMollifier hε k) hf j, kconv_apply]

/-! ## The value at a point depends on the ball only -/

/-- The value `(ζ_ε ∗ f)(x)` only depends on `f` on the open Euclidean ball `B_ε(x)`. -/
theorem mollifierConv_congr_of_eqOn (hε : 0 < ε) {x : Vec d} {f f' : Vec d → ℝ}
    (h : ∀ y ∈ ball x ε, f y = f' y) : mollifierConv ε f x = mollifierConv ε f' x := by
  unfold mollifierConv
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ ball x ε
  · simp only [h y hy]
  · have hy' : ε ≤ euclideanNorm (y - x) := not_lt.1 hy
    simp only [scaledMollifier_sub_eq_zero_of_le hε hy', zero_mul]

/-- `ζ_ε ∗ c = c` for a constant `c`. -/
theorem mollifierConv_const (hε : 0 < ε) (c : ℝ) (x : Vec d) :
    mollifierConv ε (fun _ => c) x = c := by
  unfold mollifierConv
  rw [integral_mul_const, integral_scaledMollifier_sub hε, one_mul]

/-- If `f` is integrable on the Euclidean ball `B_ε(x)`, then `y ↦ ζ_ε (x - y) f(y)` is
integrable. -/
theorem integrable_scaledMollifier_sub_mul (hε : 0 < ε) {x : Vec d} {f : Vec d → ℝ}
    (hf : IntegrableOn f (ball x ε)) :
    Integrable (fun y => scaledMollifier ε (x - y) * f y) := by
  obtain ⟨C, -, hC⟩ := exists_abs_scaledMollifier_le (d := d)
  have hcont : Continuous (fun y : Vec d => scaledMollifier ε (x - y)) :=
    contDiff_scaledMollifier.continuous.comp (continuous_const.sub continuous_id)
  have h1 : IntegrableOn (fun y => scaledMollifier ε (x - y) * f y) (ball x ε) :=
    Integrable.bdd_mul (c := C * (ε ^ d)⁻¹) hf hcont.aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]
        exact hC ε hε (x - y))
  refine (integrableOn_iff_integrable_of_support_subset (fun y hy => ?_)).1 h1
  by_contra hyb
  have hyb' : ε ≤ euclideanNorm (y - x) := not_lt.1 hyb
  exact hy (by simp only [scaledMollifier_sub_eq_zero_of_le hε hyb', zero_mul])

/-- **Jensen's starting point**: for `f` integrable on `B_ε(x)` and a constant `c`,
`(ζ_ε ∗ f)(x) - c = ∫ ζ_ε (x - y) (f(y) - c) dy`. -/
theorem mollifierConv_sub_const (hε : 0 < ε) {x : Vec d} {f : Vec d → ℝ}
    (hf : IntegrableOn f (ball x ε)) (c : ℝ) :
    mollifierConv ε f x - c = ∫ y, scaledMollifier ε (x - y) * (f y - c) := by
  have h1 := integrable_scaledMollifier_sub_mul hε hf
  have h2 : Integrable (fun y => scaledMollifier ε (x - y) * c) :=
    (integrable_scaledMollifier_sub hε x).mul_const c
  simp_rw [mul_sub]
  rw [integral_sub h1 h2, integral_mul_const, integral_scaledMollifier_sub hε, one_mul]
  rfl

/-- **`g - ζ_ε ∗ g` as an average**: for `f` integrable on `B_ε(x)` and a constant `c`,
`c - (ζ_ε ∗ f)(x) = ∫ ζ_ε (x - y) (c - f(y)) dy`. -/
theorem sub_mollifierConv_eq (hε : 0 < ε) {x : Vec d} {f : Vec d → ℝ}
    (hf : IntegrableOn f (ball x ε)) (c : ℝ) :
    c - mollifierConv ε f x = ∫ y, scaledMollifier ε (x - y) * (c - f y) := by
  have h := mollifierConv_sub_const hε hf c
  have e : ∀ y : Vec d, scaledMollifier ε (x - y) * (c - f y) =
      -(scaledMollifier ε (x - y) * (f y - c)) := fun y => by ring
  simp_rw [e]
  rw [integral_neg, ← h]
  ring

/-! ## Weak derivatives -/

private theorem mollifierConv_continuous_euclideanNorm_sub (x : Vec d) :
    Continuous (fun y : Vec d => euclideanNorm (y - x)) :=
  mollifier_continuous_euclideanNorm.comp (continuous_id.sub continuous_const)

private theorem coordinateDerivative_comp_sub_left {κ : Vec d → ℝ} (hκ : Differentiable ℝ κ)
    (x : Vec d) (k : Fin d) (y : Vec d) :
    coordinateDerivative k (fun y => κ (x - y)) y = -coordinateDerivative k κ (x - y) := by
  have h : HasFDerivAt (fun y : Vec d => κ (x - y))
      ((fderiv ℝ κ (x - y)).comp (0 - ContinuousLinearMap.id ℝ (Vec d))) y :=
    (hκ (x - y)).hasFDerivAt.comp y ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
  unfold coordinateDerivative
  rw [h.fderiv]
  simp

/-- The test function `y ↦ ζ_ε (x - y)` on a set containing the closed ball `B̄_ε(x)`. -/
private theorem isSpatialTest_scaledMollifier_sub (hε : 0 < ε) {V : Set (Vec d)} {x : Vec d}
    (hx : ∀ y, euclideanNorm (y - x) ≤ ε → y ∈ V) :
    IsSpatialTest V (fun y => scaledMollifier ε (x - y)) := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec d => x - y) := contDiff_const.sub contDiff_id
  have hzero : ∀ y, ε < ‖y - x‖ → scaledMollifier ε (x - y) = 0 := fun y hy =>
    scaledMollifier_sub_eq_zero_of_le hε
      (hy.le.trans (mollifier_norm_le_euclideanNorm (y - x)))
  refine ⟨contDiff_scaledMollifier.comp hs, ?_, ?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall x ε) fun y hy => hzero y ?_
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    exact not_le.1 hy
  · refine fun y hy => hx y ?_
    have hy' : y ∈ closure (Function.support fun y => scaledMollifier ε (x - y)) := hy
    have hsub : closure (Function.support fun y => scaledMollifier ε (x - y)) ⊆
        {y | euclideanNorm (y - x) ≤ ε} := by
      refine closure_minimal (fun z hz => ?_)
        (isClosed_le (mollifierConv_continuous_euclideanNorm_sub x) continuous_const)
      by_contra hlt
      exact hz (scaledMollifier_sub_eq_zero_of_le hε (not_le.1 hlt).le)
    exact hsub hy'

/-- **The weak derivative tested against `ζ_ε (x - ·)`**: if `u` has weak gradient `Du` in `V`
and `V` contains the closed Euclidean ball `B̄_ε(x)`, then
`∫ ∂_k ζ_ε (x - y) u(y) dy = ∫ ζ_ε (x - y) ∂_k u(y) dy`. -/
theorem integral_coordinateDerivative_scaledMollifier_sub_mul (hε : 0 < ε) {V : Set (Vec d)}
    {u : Vec d → ℝ} {Du : Vec d → Vec d} (hu : HasWeakGradient V u Du) {x : Vec d}
    (hx : ∀ y, euclideanNorm (y - x) ≤ ε → y ∈ V) (k : Fin d) :
    ∫ y, coordinateDerivative k (scaledMollifier ε) (x - y) * u y =
      ∫ y, scaledMollifier ε (x - y) * Du y k := by
  have hdiff : Differentiable ℝ (scaledMollifier ε : Vec d → ℝ) :=
    contDiff_scaledMollifier.differentiable (by simp)
  have h := (hu k).2.2 _ (isSpatialTest_scaledMollifier_sub hε hx)
  simp_rw [coordinateDerivative_comp_sub_left hdiff] at h
  have hout : ∀ y, y ∉ V → euclideanNorm (y - x) ≥ ε := fun y hy =>
    not_lt.1 fun hlt => hy (hx y hlt.le)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      rw [coordinateDerivative_scaledMollifier_sub_eq_zero_of_le hε (hout y hy), neg_zero,
        mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      rw [scaledMollifier_sub_eq_zero_of_le hε (hout y hy), mul_zero])] at h
  simp_rw [mul_neg, integral_neg] at h
  have h' := neg_inj.1 h
  calc ∫ y, coordinateDerivative k (scaledMollifier ε) (x - y) * u y
      = ∫ y, u y * coordinateDerivative k (scaledMollifier ε) (x - y) :=
        integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
    _ = ∫ y, Du y k * scaledMollifier ε (x - y) := h'
    _ = ∫ y, scaledMollifier ε (x - y) * Du y k :=
        integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)

/-- **`∂_k (ζ_ε ∗ u) = ζ_ε ∗ ∂_k u`** for `u` with a weak gradient `Du` in `ℝ^d`. -/
theorem coordinateDerivative_mollifierConv_of_hasWeakGradient (hε : 0 < ε) {u : Vec d → ℝ}
    {Du : Vec d → Vec d} (hu : HasWeakGradient Set.univ u Du) (k : Fin d) :
    coordinateDerivative k (mollifierConv ε u) = mollifierConv ε (fun y => Du y k) := by
  have hloc : LocallyIntegrable u volume := locallyIntegrableOn_univ.1 (hu k).1
  funext x
  rw [coordinateDerivative_mollifierConv hε hloc k x]
  exact integral_coordinateDerivative_scaledMollifier_sub_mul hε hu (fun _ _ => mem_univ _) k

/-- `∂_k (ζ_ε ∗ u) = ζ_ε ∗ ∂_k u` for `u ∈ H¹_loc`. -/
theorem coordinateDerivative_mollifierConv_of_isH1Loc (hε : 0 < ε) {u : Vec d → ℝ}
    {Du : Vec d → Vec d} (hu : IsH1Loc u Du) (k : Fin d) :
    coordinateDerivative k (mollifierConv ε u) = mollifierConv ε (fun y => Du y k) :=
  coordinateDerivative_mollifierConv_of_hasWeakGradient hε hu.2 k

/-- **`∂_j ∂_k (ζ_ε ∗ u) = ∂_j (ζ_ε ∗ ∂_k u)`**, the form used for `F^ε` in (6.28). -/
theorem coordinateDerivative_coordinateDerivative_mollifierConv_of_hasWeakGradient
    (hε : 0 < ε) {u : Vec d → ℝ} {Du : Vec d → Vec d} (hu : HasWeakGradient Set.univ u Du)
    (j k : Fin d) :
    coordinateDerivative j (coordinateDerivative k (mollifierConv ε u)) =
      coordinateDerivative j (mollifierConv ε (fun y => Du y k)) := by
  rw [coordinateDerivative_mollifierConv_of_hasWeakGradient hε hu k]

/-! ## Local versions -/

private theorem mollifierConv_isCompact_closedEuclideanBall (x : Vec d) (r : ℝ) :
    IsCompact {y : Vec d | euclideanNorm (y - x) ≤ r} := by
  refine (isCompact_closedBall x r).of_isClosed_subset
    (isClosed_le (mollifierConv_continuous_euclideanNorm_sub x) continuous_const) (fun y hy => ?_)
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (mollifier_norm_le_euclideanNorm (y - x)).trans hy

/-- An open set containing the closed Euclidean ball `B̄_ε(x)` contains `B̄_{ε+δ}(x)` for some
`δ > 0`. -/
theorem exists_pos_forall_euclideanNorm_le_mem {V : Set (Vec d)} (hV : IsOpen V) (hε : 0 < ε)
    {x : Vec d} (hx : ∀ y, euclideanNorm (y - x) ≤ ε → y ∈ V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y, euclideanNorm (y - x) ≤ ε + δ → y ∈ V := by
  obtain ⟨δ, hδ, hsub⟩ := (mollifierConv_isCompact_closedEuclideanBall x ε).exists_cthickening_subset_open
    hV (fun y hy => hx y hy)
  refine ⟨δ, hδ, fun y hy => hsub ?_⟩
  have hεδ : 0 < ε + δ := by linarith
  set t : ℝ := ε / (ε + δ) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one hεδ]
    linarith
  refine Metric.mem_cthickening_of_dist_le y (x + t • (y - x)) δ _ ?_ ?_
  · show euclideanNorm (x + t • (y - x) - x) ≤ ε
    rw [add_sub_cancel_left, mollifier_euclideanNorm_smul, abs_of_nonneg ht0]
    calc t * euclideanNorm (y - x) ≤ t * (ε + δ) := mul_le_mul_of_nonneg_left hy ht0
      _ = ε := by rw [ht]; field_simp
  · rw [dist_eq_norm]
    refine (mollifier_norm_le_euclideanNorm _).trans ?_
    have e : y - (x + t • (y - x)) = (1 - t) • (y - x) := by
      simp only [sub_smul, one_smul]
      abel
    rw [e, mollifier_euclideanNorm_smul, abs_of_nonneg (sub_nonneg.2 ht1)]
    calc (1 - t) * euclideanNorm (y - x) ≤ (1 - t) * (ε + δ) :=
          mul_le_mul_of_nonneg_left hy (sub_nonneg.2 ht1)
      _ = δ := by rw [ht]; field_simp; ring

/-- A function locally integrable on an open set `V` containing `B̄_ε(x)` agrees on `B_{ε+δ}(x)`
with a function locally integrable on `ℝ^d`. -/
theorem exists_locallyIntegrable_eqOn {V : Set (Vec d)} (hV : IsOpen V) {f : Vec d → ℝ}
    (hf : LocallyIntegrableOn f V volume) (hε : 0 < ε) {x : Vec d}
    (hx : ∀ y, euclideanNorm (y - x) ≤ ε → y ∈ V) :
    ∃ (g : Vec d → ℝ) (δ : ℝ), 0 < δ ∧ LocallyIntegrable g volume ∧
      ∀ y, euclideanNorm (y - x) < ε + δ → g y = f y := by
  obtain ⟨δ, hδ, hVδ⟩ := exists_pos_forall_euclideanNorm_le_mem hV hε hx
  have hK := mollifierConv_isCompact_closedEuclideanBall x (ε + δ)
  have hKm : MeasurableSet {y : Vec d | euclideanNorm (y - x) ≤ ε + δ} :=
    (isClosed_le (mollifierConv_continuous_euclideanNorm_sub x) continuous_const).measurableSet
  have hint : IntegrableOn f {y : Vec d | euclideanNorm (y - x) ≤ ε + δ} :=
    (hf.mono_set fun y hy => hVδ y hy).integrableOn_isCompact hK
  refine ⟨Set.indicator {y : Vec d | euclideanNorm (y - x) ≤ ε + δ} f, δ, hδ,
    ((integrable_indicator_iff hKm).2 hint).locallyIntegrable, fun y hy => ?_⟩
  exact Set.indicator_of_mem (show y ∈ {y : Vec d | euclideanNorm (y - x) ≤ ε + δ} from hy.le) f

/-- If `g = f` on `B_{ε+δ}(x)`, then `ζ_ε ∗ f = ζ_ε ∗ g` in a neighborhood of `x`. -/
theorem eventuallyEq_mollifierConv_of_eqOn (hε : 0 < ε) {x : Vec d} {f g : Vec d → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (h : ∀ y, euclideanNorm (y - x) < ε + δ → g y = f y) :
    mollifierConv ε f =ᶠ[𝓝 x] mollifierConv ε g := by
  have hopen : IsOpen {x' : Vec d | euclideanNorm (x' - x) < δ} :=
    isOpen_lt (mollifierConv_continuous_euclideanNorm_sub x) continuous_const
  have hmem : x ∈ {x' : Vec d | euclideanNorm (x' - x) < δ} := by
    show euclideanNorm (x - x) < δ
    simpa [euclideanNorm, euclideanSq, dot] using hδ
  filter_upwards [hopen.mem_nhds hmem] with x' hx'
  refine mollifierConv_congr_of_eqOn hε fun y hy => (h y ?_).symm
  have htri := euclideanNorm_add_le (y - x') (x' - x)
  rw [sub_add_sub_cancel] at htri
  exact lt_of_le_of_lt htri (add_lt_add hy hx')

/-- **Local smoothness**: if `f` is locally integrable on an open set `V` containing the closed
Euclidean ball `B̄_ε(x)`, then `ζ_ε ∗ f` is `C^∞` at `x`. -/
theorem contDiffAt_mollifierConv_of_locallyIntegrableOn (hε : 0 < ε) {V : Set (Vec d)}
    (hV : IsOpen V) {f : Vec d → ℝ} (hf : LocallyIntegrableOn f V volume) {x : Vec d}
    (hx : ∀ y, euclideanNorm (y - x) ≤ ε → y ∈ V) :
    ContDiffAt ℝ (⊤ : ℕ∞) (mollifierConv ε f) x := by
  obtain ⟨g, δ, hδ, hg, hgf⟩ := exists_locallyIntegrable_eqOn hV hf hε hx
  exact (contDiff_mollifierConv hε hg).contDiffAt.congr_of_eventuallyEq
    (eventuallyEq_mollifierConv_of_eqOn hε hδ hgf)

/-- **Local gradient formula**: if `f` is locally integrable on an open set `V` containing the
closed Euclidean ball `B̄_ε(x)`, then `∂_k (ζ_ε ∗ f) (x) = ∫ ∂_k ζ_ε (x - y) f(y) dy`. -/
theorem coordinateDerivative_mollifierConv_of_locallyIntegrableOn (hε : 0 < ε) {V : Set (Vec d)}
    (hV : IsOpen V) {f : Vec d → ℝ} (hf : LocallyIntegrableOn f V volume) {x : Vec d}
    (hx : ∀ y, euclideanNorm (y - x) ≤ ε → y ∈ V) (k : Fin d) :
    coordinateDerivative k (mollifierConv ε f) x =
      ∫ y, coordinateDerivative k (scaledMollifier ε) (x - y) * f y := by
  obtain ⟨g, δ, hδ, hg, hgf⟩ := exists_locallyIntegrable_eqOn hV hf hε hx
  have heq := (eventuallyEq_mollifierConv_of_eqOn hε hδ hgf).fderiv_eq (𝕜 := ℝ)
  have h1 : coordinateDerivative k (mollifierConv ε f) x =
      coordinateDerivative k (mollifierConv ε g) x := by
    unfold coordinateDerivative
    rw [heq]
  rw [h1, coordinateDerivative_mollifierConv hε hg k x]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : euclideanNorm (y - x) < ε
  · show coordinateDerivative k (scaledMollifier ε) (x - y) * g y =
      coordinateDerivative k (scaledMollifier ε) (x - y) * f y
    rw [hgf y (by linarith)]
  · show coordinateDerivative k (scaledMollifier ε) (x - y) * g y =
      coordinateDerivative k (scaledMollifier ε) (x - y) * f y
    rw [coordinateDerivative_scaledMollifier_sub_eq_zero_of_le hε (not_lt.1 hy), zero_mul,
      zero_mul]

/-- **Local `∂_k (ζ_ε ∗ u) = ζ_ε ∗ ∂_k u`**: if `u` has weak gradient `Du` in an open set `V`
containing the closed Euclidean ball `B̄_ε(x)`, then `∂_k (ζ_ε ∗ u) (x) = (ζ_ε ∗ ∂_k u)(x)`. -/
theorem coordinateDerivative_mollifierConv_apply_of_hasWeakGradient (hε : 0 < ε)
    {V : Set (Vec d)} (hV : IsOpen V) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hu : HasWeakGradient V u Du) {x : Vec d} (hx : ∀ y, euclideanNorm (y - x) ≤ ε → y ∈ V)
    (k : Fin d) :
    coordinateDerivative k (mollifierConv ε u) x = mollifierConv ε (fun y => Du y k) x := by
  rw [coordinateDerivative_mollifierConv_of_locallyIntegrableOn hε hV (hu k).1 hx k]
  exact integral_coordinateDerivative_scaledMollifier_sub_mul hε hu hx k

end QSH
