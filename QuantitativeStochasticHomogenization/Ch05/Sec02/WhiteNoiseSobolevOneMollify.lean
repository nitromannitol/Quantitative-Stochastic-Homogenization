import QuantitativeStochasticHomogenization.Ch05.Sec02.WhiteNoiseSobolevOneBridges
import QuantitativeStochasticHomogenization.AppB.SobolevQuotient
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma68a

/-!
# Proposition 5.14 on `W^{α,1}` tests: mollified tests

For `f ∈ W^{α,1}(ℝ^d)` with compact support, given with its weak derivatives `g l`
(`IsWAlphaOne α f g`), the mollified tests `ζ_ε ∗ f`:

* `mollifiedTest ε f`, a smooth compactly supported test (`coe_mollifiedTest`);
* supports: `tsupport (ζ_ε ∗ f) ⊆ {|x| ≤ ρ + ε}` when `f` vanishes off `{|x| ≤ ρ}`, so for
  `tsupport f ⊆ B_r` the mollified tests lie in `B_r` for small `ε`
  (`exists_tsupport_mollifierConv_subset_ball`);
* the classical derivatives of `ζ_ε ∗ f` along lists `l`, `|l| ≤ ⌊α⌋`, are `ζ_ε ∗ g l`
  (`listDerivative_mollifiedTest`, from the per-coordinate
  `coordinateDerivative_mollifierConv_of_hasWeakPartialDerivative`);
* the `W^{⌊α⌋,1}` part of the norm: `‖ζ_ε ∗ g − g‖_{W^{⌊α⌋,1}} → 0`
  (`tendsto_wkpNorm_mollifierConv_sub`) and `‖ζ_ε ∗ g‖_{W^{⌊α⌋,1}} ≤ ‖g‖_{W^{⌊α⌋,1}}`
  (`wkpNorm_mollifierConv_le`, Young's inequality).

Filled gap: the density of smooth functions (p. 466, stated without proof, citing [97])
in the case used here, W^{α,1}(ℝ^d) with compact support, by mollification (Young's inequality,
and continuity of translation in L¹ for the Gagliardo part). This module is the `W^{⌊α⌋,1}` part.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology Distributions

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ} {ε : ℝ}

/-! ## Weak derivatives under mollification -/

/-- **`∂_k (ζ_ε ∗ u) = ζ_ε ∗ v`** for a weak partial derivative `v = ∂_k u` in `ℝ^d` (the
per-coordinate form of `coordinateDerivative_mollifierConv_of_hasWeakGradient`). -/
theorem coordinateDerivative_mollifierConv_of_hasWeakPartialDerivative (hε : 0 < ε)
    {k : Fin d} {u v : Vec d → ℝ} (hu : HasWeakPartialDerivative univ k u v) :
    coordinateDerivative k (mollifierConv ε u) = mollifierConv ε v := by
  have hloc : LocallyIntegrable u volume := locallyIntegrableOn_univ.1 hu.1
  funext x
  rw [coordinateDerivative_mollifierConv hε hloc k x]
  have hdiff : Differentiable ℝ (scaledMollifier ε : Vec d → ℝ) :=
    contDiff_scaledMollifier.differentiable (by simp)
  have hd : ∀ y, coordinateDerivative k (fun y => scaledMollifier ε (x - y)) y =
      -coordinateDerivative k (scaledMollifier ε) (x - y) := fun y => by
    have h : HasFDerivAt (fun y : Vec d => scaledMollifier ε (x - y))
        ((fderiv ℝ (scaledMollifier ε) (x - y)).comp (0 - ContinuousLinearMap.id ℝ (Vec d))) y :=
      (hdiff (x - y)).hasFDerivAt.comp y ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
    unfold coordinateDerivative
    rw [h.fderiv]
    simp
  have htest : IsSpatialTest univ (fun y => scaledMollifier ε (x - y)) :=
    ⟨contDiff_scaledMollifier.comp (contDiff_const.sub contDiff_id),
      (hasCompactSupport_scaledMollifier hε).comp_homeomorph (Homeomorph.subLeft x),
      subset_univ _⟩
  have h := hu.2.2 _ htest
  simp only [Measure.restrict_univ, hd, mul_neg, integral_neg, neg_inj] at h
  calc ∫ y, coordinateDerivative k (scaledMollifier ε) (x - y) * u y
      = ∫ y, u y * coordinateDerivative k (scaledMollifier ε) (x - y) :=
        integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
    _ = ∫ y, v y * scaledMollifier ε (x - y) := h
    _ = mollifierConv ε v x :=
        integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)

/-- `IsWAlphaOne α f g` gives the `W^{⌊α⌋,1}(ℝ^d)` family. -/
theorem IsWAlphaOne.isWkp {α : ℝ} {f : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ}
    (h : IsWAlphaOne α f g) : IsWkp univ 1 ⌊α⌋₊ f g := by
  unfold IsWAlphaOne at h
  split_ifs at h
  exacts [h, h.1]

theorem _root_.QSH.IsWkp.integrable {k : ℕ} {f : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ}
    (hg : IsWkp univ 1 k f g) {l : List (Fin d)} (hl : l.length ≤ k) : Integrable (g l) := by
  have h := hg.memLp l hl
  rw [Measure.restrict_univ] at h
  exact memLp_one_iff_integrable.1 h

/-- **The derivatives of `ζ_ε ∗ f` along lists** `l`, `|l| ≤ k`, are `ζ_ε ∗ g l`. -/
theorem listDerivative_mollifierConv (hε : 0 < ε) {k : ℕ} {f : Vec d → ℝ}
    {g : List (Fin d) → Vec d → ℝ} (hg : IsWkp univ 1 k f g) :
    ∀ l : List (Fin d), l.length ≤ k → listDerivative l (mollifierConv ε f) = mollifierConv ε (g l)
  | [], _ => by rw [← hg.nil]; rfl
  | i :: l, hl => by
    have hl' : l.length < k := by simpa using hl
    change coordinateDerivative i (listDerivative l (mollifierConv ε f)) = _
    rw [listDerivative_mollifierConv hε hg l hl'.le]
    exact coordinateDerivative_mollifierConv_of_hasWeakPartialDerivative hε (hg.weak l i hl')

/-! ## Supports -/

/-- `ζ_ε ∗ f` vanishes off `{|x| ≤ ρ + ε}` when `f` vanishes off `{|x| ≤ ρ}`. -/
theorem tsupport_mollifierConv_subset (hε : 0 < ε) {f : Vec d → ℝ} {ρ : ℝ}
    (hf : ∀ y, f y ≠ 0 → euclideanNorm y ≤ ρ) :
    tsupport (mollifierConv ε f) ⊆ {x | euclideanNorm x ≤ ρ + ε} := by
  refine closure_minimal (fun x hx => ?_)
    (isClosed_le mollifier_continuous_euclideanNorm continuous_const)
  by_contra hlt
  refine hx ?_
  show ∫ y, scaledMollifier ε (x - y) * f y = 0
  refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans (integral_zero _ _)
  by_cases hy : f y = 0
  · simp [hy]
  have h1 := hf y hy
  have h2 := euclideanNorm_add_le (x - y) y
  rw [sub_add_cancel] at h2
  simp only [mem_ofPred_eq, not_le] at hlt
  rw [scaledMollifier_eq_zero_of_le hε (by linarith), zero_mul]

/-- A compactly supported `f` vanishes off some `{|x| ≤ ρ}`. -/
private theorem exists_euclideanNorm_le_of_ne_zero {f : Vec d → ℝ}
    (hf : HasCompactSupport f) : ∃ ρ : ℝ, ∀ y, f y ≠ 0 → euclideanNorm y ≤ ρ := by
  obtain ⟨C, hC⟩ := hf.isCompact.exists_bound_of_continuousOn
    mollifier_continuous_euclideanNorm.continuousOn
  exact ⟨C, fun y hy => (le_abs_self _).trans (hC y (subset_tsupport _ hy))⟩

theorem hasCompactSupport_mollifierConv (hε : 0 < ε) {f : Vec d → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (mollifierConv ε f) := by
  obtain ⟨ρ, hρ⟩ := exists_euclideanNorm_le_of_ne_zero hf
  refine (isCompact_closedBall (0 : Vec d) (ρ + ε)).of_isClosed_subset (isClosed_tsupport _)
    fun x hx => ?_
  rw [mem_closedBall_zero_iff]
  exact (mollifier_norm_le_euclideanNorm x).trans (tsupport_mollifierConv_subset hε hρ hx)

/-- **Mollified tests stay in the ball**: if `tsupport f ⊆ B_r` is compact, then
`tsupport (ζ_ε ∗ f) ⊆ B_r` for all small `ε > 0`. -/
theorem exists_tsupport_mollifierConv_subset_ball {f : Vec d → ℝ} (hf : HasCompactSupport f)
    {r : ℝ} (hfr : tsupport f ⊆ ball 0 r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ → tsupport (mollifierConv ε f) ⊆ ball 0 r := by
  obtain ⟨ρ, δ, hδ, hρ, hρr⟩ : ∃ ρ δ : ℝ, 0 < δ ∧ (∀ y, f y ≠ 0 → euclideanNorm y ≤ ρ) ∧
      ρ + δ ≤ r := by
    rcases (tsupport f).eq_empty_or_nonempty with he | hne
    · refine ⟨r - 1, 1, one_pos, fun y hy => ?_, by linarith⟩
      exact absurd (subset_tsupport f hy) (by rw [he]; exact notMem_empty y)
    obtain ⟨y₀, hy₀, hmax⟩ := hf.isCompact.exists_isMaxOn hne
      mollifier_continuous_euclideanNorm.continuousOn
    have hr : euclideanNorm y₀ < r := by simpa [ball] using hfr hy₀
    exact ⟨euclideanNorm y₀, r - euclideanNorm y₀, by linarith,
      fun y hy => hmax (subset_tsupport f hy), by linarith⟩
  refine ⟨δ, hδ, fun ε hε hεδ x hx => ?_⟩
  have := tsupport_mollifierConv_subset hε hρ hx
  simp only [ball, mem_ofPred_eq, sub_zero] at this ⊢
  linarith

/-! ## The mollified test -/

open Classical in
/-- **The mollified test** `ζ_ε ∗ f` of a locally integrable `f` with compact support, as a test
(`0` otherwise). -/
def mollifiedTest (ε : ℝ) (f : Vec d → ℝ) : NoiseTest d :=
  if h : 0 < ε ∧ LocallyIntegrable f volume ∧ HasCompactSupport f then
    { toFun := mollifierConv ε f
      contDiff' := contDiff_mollifierConv h.1 h.2.1
      hasCompactSupport' := hasCompactSupport_mollifierConv h.1 h.2.2
      tsupport_subset' := by simp }
  else 0

theorem coe_mollifiedTest (hε : 0 < ε) {f : Vec d → ℝ} (hf : LocallyIntegrable f volume)
    (hfc : HasCompactSupport f) : (mollifiedTest ε f : Vec d → ℝ) = mollifierConv ε f := by
  unfold mollifiedTest
  split_ifs with h
  · rfl
  · exact absurd ⟨hε, hf, hfc⟩ h

/-- **The derivatives of the mollified test** of `f ∈ W^{α,1}` with compact support along lists
`l`, `|l| ≤ ⌊α⌋`, are `ζ_ε ∗ g l`. -/
theorem listDerivative_mollifiedTest (hε : 0 < ε) {α : ℝ} {f : Vec d → ℝ}
    {g : List (Fin d) → Vec d → ℝ} (hg : IsWAlphaOne α f g) (hfc : HasCompactSupport f)
    {l : List (Fin d)} (hl : l.length ≤ ⌊α⌋₊) :
    listDerivative l (mollifiedTest ε f) = mollifierConv ε (g l) := by
  have hf : Integrable f := hg.isWkp.nil ▸ hg.isWkp.integrable (l := []) (Nat.zero_le _)
  rw [coe_mollifiedTest hε hf.locallyIntegrable hfc]
  exact listDerivative_mollifierConv hε hg.isWkp l hl

/-! ## The `W^{k,1}` part of the norm -/

/-- **Young's inequality on `W^{k,1}(ℝ^d)`**: `‖ζ_ε ∗ g‖_{W^{k,1}} ≤ ‖g‖_{W^{k,1}}`. -/
theorem wkpNorm_mollifierConv_le (hε : 0 < ε) {k : ℕ} {f : Vec d → ℝ}
    {g : List (Fin d) → Vec d → ℝ} (hg : IsWkp univ 1 k f g) :
    wkpNorm univ 1 k (fun l => mollifierConv ε (g l)) ≤ wkpNorm univ 1 k g := by
  refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun w _ => ?_
  have hl : (List.ofFn w).length ≤ k := by
    rw [List.length_ofFn]
    exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [Measure.restrict_univ]
  exact eLpNorm_mollifierConv_le_of_one_le hε (hg.integrable hl).aestronglyMeasurable le_rfl

/-- **`‖ζ_{ε_n} ∗ g − g‖_{W^{k,1}(ℝ^d)} → 0`** for `ε_n → 0`. Filled gap: the density of smooth
functions (p. 466, stated without proof, citing [97]) in the case used here,
W^{α,1}(ℝ^d) with compact support, by mollification (Young's inequality, and continuity of
translation in L¹ for the Gagliardo part); this is the `W^{⌊α⌋,1}` part. -/
theorem tendsto_wkpNorm_mollifierConv_sub {k : ℕ} {f : Vec d → ℝ}
    {g : List (Fin d) → Vec d → ℝ} (hg : IsWkp univ 1 k f g) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => wkpNorm univ 1 k (fun l x => mollifierConv (ε n) (g l) x - g l x))
      atTop (𝓝 0) := by
  have hterm : ∀ l : List (Fin d), l.length ≤ k → Tendsto (fun n =>
      eLpNorm (fun x => mollifierConv (ε n) (g l) x - g l x) 1 (volume.restrict univ))
      atTop (𝓝 0) := fun l hl => by
    have hi := hg.integrable hl
    have heq : ∀ n, eLpNorm (fun x => mollifierConv (ε n) (g l) x - g l x) 1
        (volume.restrict univ) =
        ENNReal.ofReal (∫ x, |mollifierConv (ε n) (g l) x - g l x|) := fun n => by
      have hsub : Integrable (fun x => mollifierConv (ε n) (g l) x - g l x) :=
        (integrable_mollifierConv (hε n) hi).sub hi
      rw [Measure.restrict_univ, eLpNorm_one_eq_lintegral_enorm,
        ← ofReal_integral_norm_eq_lintegral_enorm hsub]
      simp only [Real.norm_eq_abs]
      exact hsub.aestronglyMeasurable
    simp only [heq]
    simpa using ENNReal.tendsto_ofReal (tendsto_integral_abs_mollifierConv_sub hi hε hε0)
  have h := tendsto_finsetSum (Finset.range (k + 1)) fun j hj =>
    tendsto_finsetSum (Finset.univ : Finset (Fin j → Fin d)) fun w _ =>
      hterm (List.ofFn w) (by
        rw [List.length_ofFn]
        exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  unfold wkpNorm
  simpa only [Finset.sum_const_zero] using h

end QSH.WhiteNoise
