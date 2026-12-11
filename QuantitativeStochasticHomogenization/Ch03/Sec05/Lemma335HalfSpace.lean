import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem338Statements
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma330
import QuantitativeStochasticHomogenization.AppB.KadlecIdentitySign

/-!
# Half spaces: elementary facts for Lemma 3.35 and Lemma 3.37 (plan row H1)

Armstrong–Kuusi–Mourrat, Section 3.5 (AKM 7815-7916). Elementary facts used by the proofs of
Lemma 3.35 and Lemma 3.37 (statements in `Theorem338Statements.lean`):

* `H_e = halfSpace e` is open and convex; for `e ≠ 0` its frontier is the hyperplane
  `{x · e = 0}` (`frontier_halfSpace_eq`).
* **The divergence theorem on `H_e`** (`integral_halfSpace_div`): for a `C¹` field `W` with compact
  support, `∫_{H_e} ∇·W = -∫_{ℝ^{d-1}} (W · e)(M(y, 0)) dy`, `M` an orthonormal chart with
  `M(y, t) · e = t`. Filled gap (AKM 7856-7880 use integration by parts on `E_r` without comment):
  it is `kadlec_flat_divergence` (the flat case `γ = 0`) after the chart `kadlecChartCLM`.
* A `C¹` function vanishing on `∂H_e` has zero trace there in the sense of
  `VanishesOnFrontierWithin` (`vanishesOnFrontierWithin_of_eq_zero_on_hyperplane`).
* **The bridge `g ∘ π_e`** (plan gap G2): `π_e x = x - (x · e) e`; `g` and `g ∘ π_e` agree on
  `∂H_e`, and the gradient of `g ∘ π_e` is the tangential gradient of `g` at `π_e x`.
* For a polynomial `P` of degree at most `k`, `∇^k P` is constant, so
  `[∇^k (g - P)]_{C^{0,γ}} = [∇^k g]_{C^{0,γ}}` (`iteratedHolderSeminorm_sub_poly`).
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The half space and its frontier -/

private theorem continuous_dot_right (e : Vec d) : Continuous fun x : Vec d => dot x e :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const

theorem halfSpace_isOpen (e : Vec d) : IsOpen (halfSpace e) :=
  isOpen_lt continuous_const (continuous_dot_right e)

theorem halfSpace_measurableSet (e : Vec d) : MeasurableSet (halfSpace e) :=
  (halfSpace_isOpen e).measurableSet

theorem HalfSpace335.dot_add_smul_left (x y e : Vec d) (a b : ℝ) :
    dot (a • x + b • y) e = a * dot x e + b * dot y e := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

open HalfSpace335

theorem halfSpace_convex (e : Vec d) : Convex ℝ (halfSpace e) := by
  intro x hx y hy a b ha hb hab
  show 0 < dot (a • x + b • y) e
  rw [dot_add_smul_left]
  have hx' : 0 < dot x e := hx
  have hy' : 0 < dot y e := hy
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab; subst hab; simpa using hy'
  · nlinarith [mul_pos ha' hx', mul_nonneg hb hy'.le]

private theorem dot_self_pos {e : Vec d} (he : e ≠ 0) : 0 < dot e e := by
  have h0 : 0 ≤ dot e e := Finset.sum_nonneg fun i _ => mul_self_nonneg (e i)
  rcases h0.eq_or_lt with h | h
  · exfalso
    apply he
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (e j))).1 h.symm i
      (Finset.mem_univ i)
    simpa using this
  · exact h

/-- The frontier of `H_e` is the hyperplane `{x · e = 0}`. -/
theorem frontier_halfSpace_eq {e : Vec d} (he : e ≠ 0) :
    frontier (halfSpace e) = {x | dot x e = 0} := by
  ext x
  rw [(halfSpace_isOpen e).frontier_eq, Set.mem_sdiff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hc, hn⟩
    have h1 : 0 ≤ dot x e :=
      closure_lt_subset_le continuous_const (continuous_dot_right e) hc
    exact le_antisymm (not_lt.1 hn) h1
  · intro hx
    refine ⟨?_, fun h => by
      have h' : (0 : ℝ) < dot x e := h
      rw [hx] at h'
      exact lt_irrefl 0 h'⟩
    have ht : Tendsto (fun t : ℝ => x + t • e) (𝓝[>] 0) (𝓝 x) := by
      have : Tendsto (fun t : ℝ => x + t • e) (𝓝 0) (𝓝 (x + (0 : ℝ) • e)) :=
        (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with t (htp : 0 < t)
    show 0 < dot (x + t • e) e
    have e1 : dot (x + t • e) e = dot ((1 : ℝ) • x + t • e) e := by rw [one_smul]
    rw [e1, dot_add_smul_left, hx, mul_zero, zero_add]
    exact mul_pos htp (dot_self_pos he)

private theorem euclideanNorm_ne_zero_of_eq_one {e : Vec d} (he : euclideanNorm e = 1) : e ≠ 0 := by
  rintro rfl
  simp [euclideanNorm, euclideanSq, dot] at he

/-! ## The divergence theorem on `H_e` -/

section Divergence

variable {n : ℕ}

/-- The orthonormal frame of `H_e`: the Householder reflection `Q` of `exists_householder_of_unit`
with `Q y · e = y_0`. -/
def halfSpaceFrame {e : Vec (n + 1)} (he : euclideanNorm e = 1) : Mat (n + 1) :=
  Classical.choose (exists_householder_of_unit he 0)

theorem halfSpaceFrame_spec {e : Vec (n + 1)} (he : euclideanNorm e = 1) :
    (halfSpaceFrame he).transpose = halfSpaceFrame he ∧ halfSpaceFrame he * halfSpaceFrame he = 1 ∧
      ∀ y : Vec (n + 1), dot ((halfSpaceFrame he).mulVec y) e = y 0 :=
  Classical.choose_spec (exists_householder_of_unit he 0)

theorem halfSpaceFrame_mem_orthogonalGroup {e : Vec (n + 1)} (he : euclideanNorm e = 1) :
    halfSpaceFrame he ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ := by
  obtain ⟨hQt, hQQ, -⟩ := halfSpaceFrame_spec he
  rw [Matrix.mem_orthogonalGroup_iff']
  rw [hQt]; exact hQQ

/-- The chart `M(y, t)` of `ℝ^{n+1}` adapted to `H_e`: an isometry with `M(y, t) · e = t`. -/
def halfSpaceChart {e : Vec (n + 1)} (he : euclideanNorm e = 1) :
    ((Fin n → ℝ) × ℝ) →L[ℝ] Vec (n + 1) :=
  kadlecChartCLM (halfSpaceFrame he) 0

theorem dot_halfSpaceChart {e : Vec (n + 1)} (he : euclideanNorm e = 1)
    (z : (Fin n → ℝ) × ℝ) : dot (halfSpaceChart he z) e = z.2 := by
  obtain ⟨hQt, -, hdotQ⟩ := halfSpaceFrame_spec he
  rw [halfSpaceChart, kadlecChartCLM_apply, hQt, hdotQ, Fin.insertNth_apply_same]

/-- `(Q w)_0 = w · e`. -/
theorem halfSpaceFrame_mulVec_zero {e : Vec (n + 1)} (he : euclideanNorm e = 1)
    (w : Vec (n + 1)) : (halfSpaceFrame he).mulVec w 0 = dot w e := by
  obtain ⟨-, hQQ, hdotQ⟩ := halfSpaceFrame_spec he
  have h := hdotQ ((halfSpaceFrame he).mulVec w)
  rw [mulVec_mulVec_self_of_orth hQQ] at h
  exact h.symm

theorem HalfSpace335.hasCompactSupport_finset_sum' {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact HasCompactSupport.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **The divergence theorem on `H_e`.** For a field `W` with `C¹` components of compact support,
`∫_{H_e} ∇·W = -∫_{ℝⁿ} (W · e)(M(y, 0)) dy`, `M = halfSpaceChart`.
Filled gap (AKM 7856-7880): `kadlec_flat_divergence` with `γ = 0` after the chart. -/
theorem integral_halfSpace_div {e : Vec (n + 1)} (he : euclideanNorm e = 1)
    {W : Vec (n + 1) → Vec (n + 1)} (hW : ∀ k, ContDiff ℝ 1 fun x => W x k)
    (hWc : ∀ k, HasCompactSupport fun x => W x k) :
    ∫ x in halfSpace e, ∑ k, coordinateDerivative k (fun x => W x k) x =
      -∫ y, dot (W (halfSpaceChart he (y, 0))) e := by
  have hQ := halfSpaceFrame_mem_orthogonalGroup he
  set M := halfSpaceChart he with hMdef
  have hO : KadlecOrthCols (kadlecCoeff M) := kadlecOrthCols_kadlecChartCLM hQ 0
  set W' : Option (Fin n) → (Fin n → ℝ) × ℝ → ℝ :=
    fun a z => ∑ k, kadlecCoeff M a k * W (M z) k with hW'def
  have hW'd : ∀ a, ContDiff ℝ 1 (W' a) := fun a =>
    ContDiff.sum fun k _ => contDiff_const.mul ((hW k).comp M.contDiff)
  have hW'c : ∀ a, HasCompactSupport (W' a) := fun a =>
    hasCompactSupport_finset_sum' _ fun k _ =>
      HasCompactSupport.mul_left (hasCompactSupport_comp_kadlecChartCLM hQ 0 (hWc k))
  have hdiv : ∀ z, (halfSpace e).indicator
      (fun x => ∑ k, coordinateDerivative k (fun x => W x k) x) (M z) =
      {z : (Fin n → ℝ) × ℝ | (fun _ : Fin n → ℝ => (0 : ℝ)) z.1 < z.2}.indicator
        (fun z => ∑ a, kadlecPartial (W' a) a z) z := by
    intro z
    have hmem : M z ∈ halfSpace e ↔ 0 < z.2 := by
      show 0 < dot (M z) e ↔ _
      rw [dot_halfSpaceChart]
    by_cases hz : 0 < z.2
    · rw [indicator_of_mem (hmem.2 hz), indicator_of_mem (show z ∈ {z : (Fin n → ℝ) × ℝ |
        (fun _ : Fin n → ℝ => (0 : ℝ)) z.1 < z.2} from hz)]
      exact (sum_kadlecPartial_comp_clm (fun k => (hW k).differentiable one_ne_zero) hO z).symm
    · rw [indicator_of_notMem (fun h => hz (hmem.1 h)), indicator_of_notMem
        (show z ∉ {z : (Fin n → ℝ) × ℝ | (fun _ : Fin n → ℝ => (0 : ℝ)) z.1 < z.2} from hz)]
  have hflat := kadlec_flat_divergence (γ := fun _ : Fin n → ℝ => (0 : ℝ)) contDiff_const hW'd hW'c
  have hstep : ∫ x in halfSpace e, ∑ k, coordinateDerivative k (fun x => W x k) x =
      ∫ z in {z : (Fin n → ℝ) × ℝ | (fun _ : Fin n → ℝ => (0 : ℝ)) z.1 < z.2},
        ∑ a, kadlecPartial (W' a) a z := by
    rw [← integral_indicator (halfSpace_measurableSet e),
      ← integral_comp_kadlecChartCLM hQ 0,
      ← integral_indicator (measurableSet_lt measurable_const measurable_snd)]
    exact integral_congr_ae (Eventually.of_forall hdiv)
  rw [hstep, hflat]
  have hk0 : ∀ i y, kadlecPartial' (fun _ : Fin n → ℝ => (0 : ℝ)) i y = 0 := fun i y => by
    simp [kadlecPartial']
  simp only [hk0, zero_mul, Finset.sum_const_zero, zero_sub, integral_neg]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show ∑ k, kadlecCoeff M none k * W (M (y, 0)) k = dot (W (M (y, 0))) e
  rw [← halfSpaceFrame_mulVec_zero he]
  simp only [hMdef, halfSpaceChart, kadlecCoeff_kadlecChartCLM, kadlecDirIndex, Matrix.mulVec,
    dotProduct]

/-- **Integration by parts on `H_e` with zero boundary values**: for `h ∈ C¹` vanishing on
`∂H_e` and `ζ ∈ C¹_c`, `∫_{H_e} h ∂_j ζ = -∫_{H_e} ∂_j h ζ`. -/
theorem integral_halfSpace_mul_coordinateDerivative_succ {e : Vec (n + 1)}
    (he : euclideanNorm e = 1) {h ζ : Vec (n + 1) → ℝ} (hh : ContDiff ℝ 1 h)
    (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ) (h0 : ∀ x, dot x e = 0 → h x = 0)
    (j : Fin (n + 1)) :
    ∫ x in halfSpace e, h x * coordinateDerivative j ζ x =
      -∫ x in halfSpace e, coordinateDerivative j h x * ζ x := by
  classical
  set W : Vec (n + 1) → Vec (n + 1) := fun x => Pi.single j (h x * ζ x) with hWdef
  have hWk : ∀ k, (fun x => W x k) = fun x => if k = j then h x * ζ x else 0 := fun k => by
    funext x; simp [hWdef, Pi.single_apply]
  have hW : ∀ k, ContDiff ℝ 1 fun x => W x k := fun k => by
    rw [hWk]; split_ifs
    · exact hh.mul hζ
    · exact contDiff_const
  have hWc : ∀ k, HasCompactSupport fun x => W x k := fun k => by
    rw [hWk]; split_ifs
    · exact hζc.mul_left
    · exact HasCompactSupport.zero
  have hdiv := integral_halfSpace_div he hW hWc
  have hbd : ∀ y, dot (W (halfSpaceChart he (y, 0))) e = 0 := fun y => by
    have hz : h (halfSpaceChart he (y, 0)) = 0 := h0 _ (by rw [dot_halfSpaceChart])
    simp [hWdef, hz, dot]
  simp only [hbd, integral_zero, neg_zero] at hdiv
  have hsum : ∀ x, ∑ k, coordinateDerivative k (fun x => W x k) x =
      coordinateDerivative j h x * ζ x + h x * coordinateDerivative j ζ x := fun x => by
    rw [Finset.sum_eq_single j (fun k _ hk => by
      simp only [hWk k, hk, ↓reduceIte]; simp [coordinateDerivative]) (by simp)]
    simp only [hWk j, ↓reduceIte]
    exact coordinateDerivative_fun_mul_apply ((hh.differentiable one_ne_zero) x)
      ((hζ.differentiable one_ne_zero) x) j
  simp only [hsum] at hdiv
  have hcd : ∀ {f : Vec (n + 1) → ℝ}, ContDiff ℝ 1 f → Continuous (coordinateDerivative j f) :=
    fun hf => (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i1 : Integrable (fun x => coordinateDerivative j h x * ζ x)
      (volume.restrict (halfSpace e)) :=
    ((hcd hh).mul hζ.continuous).integrable_of_hasCompactSupport hζc.mul_left |>.integrableOn
  have i2 : Integrable (fun x => h x * coordinateDerivative j ζ x)
      (volume.restrict (halfSpace e)) :=
    (hh.continuous.mul (hcd hζ)).integrable_of_hasCompactSupport
      (hζc.fderiv_apply ℝ (unitVector j)).mul_left |>.integrableOn
  rw [integral_add i1 i2] at hdiv
  linarith

end Divergence

/-! ## Zero traces of `C¹` functions vanishing on `∂H_e` -/

/-- The integral over `V` of `1_H f · g` for `g` with support in `V` is the integral over `H`. -/
theorem setIntegral_indicator_mul_of_tsupport {V H : Set (Vec d)} (hH : MeasurableSet H)
    {f g : Vec d → ℝ} (hg : tsupport g ⊆ V) :
    ∫ x in V, H.indicator f x * g x = ∫ x in H, f x * g x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hg h)), mul_zero]]
  rw [← integral_indicator hH]
  congr 1
  funext x
  by_cases hx : x ∈ H <;> simp [hx]

/-- **A `C¹` function vanishing on `∂H_e` vanishes there in the sense of traces**: `1_{H_e} h` has
the weak gradient `1_{H_e} ∇h` in every set `V`. -/
theorem vanishesOnFrontierWithin_of_eq_zero_on_hyperplane (hd : 0 < d) {e : Vec d}
    (he : euclideanNorm e = 1) {h : Vec d → ℝ} (hh : ContDiff ℝ 1 h)
    (h0 : ∀ x, dot x e = 0 → h x = 0) (V : Set (Vec d)) :
    VanishesOnFrontierWithin V (halfSpace e) h (gradient h) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hHm := halfSpace_measurableSet e
  have hcd : ∀ j, Continuous (coordinateDerivative j h) := fun j =>
    (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
  intro j
  refine ⟨(hh.continuous.locallyIntegrable.indicator hHm).locallyIntegrableOn _, ?_, fun φ hφ => ?_⟩
  · have e : (fun x => (halfSpace e).indicator (gradient h) x j) =
        (halfSpace e).indicator (coordinateDerivative j h) := by
      funext x; by_cases hx : x ∈ halfSpace e <;> simp [hx, gradient]
    rw [e]
    exact ((hcd j).locallyIntegrable.indicator hHm).locallyIntegrableOn _
  · have e : (fun x => (halfSpace e).indicator (gradient h) x j) =
        (halfSpace e).indicator (coordinateDerivative j h) := by
      funext x; by_cases hx : x ∈ halfSpace e <;> simp [hx, gradient]
    have hsφ : tsupport (coordinateDerivative j φ) ⊆ V :=
      (tsupport_fderiv_apply_subset ℝ (unitVector j)).trans hφ.2.2
    rw [e, setIntegral_indicator_mul_of_tsupport (g := coordinateDerivative j φ) hHm hsφ,
      setIntegral_indicator_mul_of_tsupport (g := φ) hHm hφ.2.2]
    exact integral_halfSpace_mul_coordinateDerivative_succ he hh (hφ.1.of_le (by simp)) hφ.2.1
      h0 j

/-! ## The bridge `g ∘ π_e` (plan gap G2) -/

/-- `e · e = 1` for a Euclidean unit vector. -/
theorem HalfSpace335.dot_self_eq_one {e : Vec d} (he : euclideanNorm e = 1) : dot e e = 1 := by
  have h := he
  unfold euclideanNorm at h
  rw [Real.sqrt_eq_one] at h
  exact h

/-- The orthogonal projection `π_e x = x - (x · e) e` onto `∂H_e`. -/
def halfSpaceProj (e : Vec d) : Vec d →L[ℝ] Vec d :=
  ContinuousLinearMap.id ℝ (Vec d) -
    (ContinuousLinearMap.smulRight
      (∑ i, e i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) e)

theorem halfSpaceProj_apply (e x : Vec d) : halfSpaceProj e x = x - dot x e • e := by
  simp [halfSpaceProj, dot, mul_comm]

theorem dot_halfSpaceProj {e : Vec d} (he : euclideanNorm e = 1) (x : Vec d) :
    dot (halfSpaceProj e x) e = 0 := by
  have hee : dot e e = 1 := dot_self_eq_one he
  rw [halfSpaceProj_apply]
  have e1 : x - dot x e • e = (1 : ℝ) • x + (-dot x e) • e := by
    rw [one_smul, neg_smul, sub_eq_add_neg]
  rw [e1, dot_add_smul_left, hee]
  ring

theorem halfSpaceProj_of_dot_eq_zero {e x : Vec d} (hx : dot x e = 0) : halfSpaceProj e x = x := by
  rw [halfSpaceProj_apply, hx, zero_smul, sub_zero]

/-- `Dg(x) v = ∇g(x) · v`. -/
private theorem fderiv_apply_eq_dot_gradient_hs (g : Vec d → ℝ) (x v : Vec d) :
    fderiv ℝ g x v = dot (gradient g x) v := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  simp only [dot]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : Pi.single j (v j) = v j • unitVector j := by
    ext m; by_cases hm : m = j
    · subst hm; simp [unitVector]
    · simp [unitVector, hm]
  rw [this, map_smul, smul_eq_mul, mul_comm]
  rfl

/-- The gradient of `g ∘ π_e` is the tangential gradient of `g` at `π_e x`:
`∇(g ∘ π_e)(x) = ∇g(π_e x) - (∇g(π_e x) · e) e`. -/
theorem gradient_comp_halfSpaceProj {e : Vec d} {g : Vec d → ℝ}
    (hg : Differentiable ℝ g) (x : Vec d) :
    gradient (fun y => g (halfSpaceProj e y)) x =
      gradient g (halfSpaceProj e x) - dot (gradient g (halfSpaceProj e x)) e • e := by
  funext i
  have hfd : fderiv ℝ (fun y => g (halfSpaceProj e y)) x =
      (fderiv ℝ g (halfSpaceProj e x)).comp (halfSpaceProj e) :=
    ((hg _).hasFDerivAt.comp x (halfSpaceProj e).hasFDerivAt).fderiv
  show fderiv ℝ (fun y => g (halfSpaceProj e y)) x (unitVector i) = _
  rw [hfd, ContinuousLinearMap.comp_apply, halfSpaceProj_apply e (unitVector i), map_sub,
    map_smul, smul_eq_mul, fderiv_apply_eq_dot_gradient_hs g _ e]
  have hu : dot (unitVector i) e = e i := by simp [dot, unitVector, Pi.single_apply]
  have hg' : gradient g (halfSpaceProj e x) i =
      fderiv ℝ g (halfSpaceProj e x) (unitVector i) := rfl
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hu, hg']
  ring

/-- **The bridge**: for `g ∈ C¹`, `g` and `g ∘ π_e` agree on `∂H_e` in the sense of traces. -/
theorem vanishesOnFrontierWithin_sub_comp_halfSpaceProj (hd : 0 < d) {e : Vec d}
    (he : euclideanNorm e = 1) {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g) (V : Set (Vec d)) :
    VanishesOnFrontierWithin V (halfSpace e) (fun x => g x - g (halfSpaceProj e x))
      (fun x => gradient g x - gradient (fun y => g (halfSpaceProj e y)) x) := by
  have hc : ContDiff ℝ 1 fun x => g (halfSpaceProj e x) := hg.comp (halfSpaceProj e).contDiff
  have h := vanishesOnFrontierWithin_of_eq_zero_on_hyperplane hd he (hg.sub hc)
    (fun x hx => by simp [halfSpaceProj_of_dot_eq_zero hx]) V
  have hgr : gradient (fun x => g x - g (halfSpaceProj e x)) =
      fun x => gradient g x - gradient (fun y => g (halfSpaceProj e y)) x := by
    funext x; funext i
    simp only [gradient, coordinateDerivative, Pi.sub_apply]
    rw [fderiv_fun_sub ((hg.differentiable one_ne_zero) x) ((hc.differentiable one_ne_zero) x)]
    rfl
  rw [← hgr]
  exact h

/-! ## `∇^k` of a polynomial of degree at most `k` is constant -/

/-- Formal partial derivatives lower the total degree by one. -/
private theorem totalDegree_pderiv_le_sub_one (Q : MvPolynomial (Fin d) ℝ) (i : Fin d) :
    (MvPolynomial.pderiv i Q).totalDegree ≤ Q.totalDegree - 1 := by
  refine Finset.sup_le fun s hs => ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hs
  have hs' : s + Finsupp.single i 1 ∈ Q.support :=
    MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hs)
  have h := MvPolynomial.le_totalDegree hs'
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at h
  simp only [Finsupp.sum_single_index] at h
  omega

/-- `∂_L P` for a list `L` of coordinates, as a polynomial. -/
theorem tangentialDeriv_eval (L : List (Fin d)) (P : MvPolynomial (Fin d) ℝ) :
    tangentialDeriv L (fun x => MvPolynomial.eval x P) =
      fun x => MvPolynomial.eval x (L.foldr (fun i Q => MvPolynomial.pderiv i Q) P) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [tangentialDeriv_cons, ih]
    funext x
    exact coordinateDerivative_eval i _ x

theorem totalDegree_foldr_pderiv_le (L : List (Fin d)) (P : MvPolynomial (Fin d) ℝ) :
    (L.foldr (fun i Q => MvPolynomial.pderiv i Q) P).totalDegree ≤ P.totalDegree - L.length := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.foldr_cons, List.length_cons]
    exact (totalDegree_pderiv_le_sub_one _ i).trans (by omega)

/-- The coordinate entries of `∇^k P` for `deg P ≤ k` do not depend on the point. -/
theorem iteratedFDeriv_eval_single_eq {k : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hP : P.totalDegree ≤ k) (ι : Fin k → Fin d) (x y : Vec d) :
    iteratedFDeriv ℝ k (fun z => MvPolynomial.eval z P) x (fun l => Pi.single (ι l) 1) =
      iteratedFDeriv ℝ k (fun z => MvPolynomial.eval z P) y (fun l => Pi.single (ι l) 1) := by
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => MvPolynomial.eval z P) univ :=
    (PDE.contDiff_eval_mvPolynomial P).contDiffOn
  rw [iteratedFDeriv_single_eq_tangentialDeriv isOpen_univ hs k ι x (mem_univ _),
    iteratedFDeriv_single_eq_tangentialDeriv isOpen_univ hs k ι y (mem_univ _),
    tangentialDeriv_eval]
  have hdeg := totalDegree_foldr_pderiv_le (List.ofFn ι) P
  rw [List.length_ofFn] at hdeg
  have h0 : (List.foldr (fun i Q => MvPolynomial.pderiv i Q) P (List.ofFn ι)).totalDegree = 0 := by
    omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 h0]
  simp

/-- **`[∇^k (g - P)]_{C^{0,γ}(S)} = [∇^k g]_{C^{0,γ}(S)}`** for `g ∈ C^k` and a polynomial `P` of
degree at most `k`. -/
theorem iteratedHolderSeminorm_sub_poly {k : ℕ} {γ : ℝ} (S : Set (Vec d)) {g : Vec d → ℝ}
    (hg : ContDiff ℝ k g) {P : MvPolynomial (Fin d) ℝ} (hP : P.totalDegree ≤ k) :
    iteratedHolderSeminorm k γ S (fun x => g x - MvPolynomial.eval x P) =
      iteratedHolderSeminorm k γ S g := by
  have hPs : ContDiff ℝ k (fun z => MvPolynomial.eval z P) :=
    (PDE.contDiff_eval_mvPolynomial P).of_le (by exact_mod_cast le_top)
  have hsub : ∀ x, iteratedFDeriv ℝ k (fun x => g x - MvPolynomial.eval x P) x =
      iteratedFDeriv ℝ k g x - iteratedFDeriv ℝ k (fun z => MvPolynomial.eval z P) x :=
    fun x => iteratedFDeriv_sub_apply hg.contDiffAt hPs.contDiffAt
  unfold iteratedHolderSeminorm
  refine iSup_congr fun x => iSup_congr fun _ => iSup_congr fun y => iSup_congr fun _ =>
    iSup_congr fun _ => ?_
  congr 3
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [hsub, hsub, sub_apply, sub_apply,
    iteratedFDeriv_eval_single_eq hP ι x y]
  ring

end QSH
