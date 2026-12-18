import QuantitativeStochasticHomogenization.AppB.C11Flattening
import QuantitativeStochasticHomogenization.AppB.HalfSpaceReflectionH2
import QuantitativeStochasticHomogenization.AppB.LipschitzShear
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp
import QuantitativeStochasticHomogenization.Ch06.Sec02.CubeLattice

/-!
# The fractional seminorm under Lipschitz changes of variables and an even reflection

Tools for the chart step of Proposition B.13 on bounded Lipschitz domains (Appendix B): the
extension of `W^{α,p}(U)` to `W^{α,p}(ℝ^d)` through the flattening maps of Lipschitz charts.

* `measurePreserving_chartShear` from `AppB/LipschitzShear.lean`: the shear
  `y ↦ y + γ(y') e_i` preserves Lebesgue measure for every measurable `γ`;
* `measurePreserving_mulVec_of_mem_orthogonalGroup`: orthogonal matrices preserve Lebesgue
  measure (and Euclidean length, a private helper here);
* `euclideanNorm_chartShear_sub_le`, `euclideanNorm_chartFlatten_sub_le`,
  `euclideanNorm_chartUnflatten_sub_le`: for `γ` `L`-Lipschitz (sup norm on `ℝ^{d-1}`), the shear,
  the flattening map and its inverse are `(1 + L)`-Lipschitz for the Euclidean length;
  `measurePreserving_chartFlatten`, `measurePreserving_chartUnflatten` and the measurable
  embeddings;
* `fractionalSeminormOn_comp_le`, `eLpNorm_comp_restrict_preimage`: for `T` measure preserving,
  a measurable embedding and `K`-Lipschitz,
  `[g ∘ T]_{W^{α,p}(T⁻¹ V)} ≤ K^{(d + αp)/p} [g]_{W^{α,p}(V)}` and
  `‖g ∘ T‖_{L^p(T⁻¹ V)} = ‖g‖_{L^p(V)}`;
* `absCoord`, `fractionalSeminormOn_comp_absCoord_le`, `eLpNorm_comp_absCoord`: the even
  extension `g ∘ absCoord i` of `g` across the plane `{x_i = 0}` satisfies
  `[g ∘ absCoord i]_{W^{α,p}(ℝ^d)} ≤ 4^{1/p} [g]_{W^{α,p}({x_i > 0})}` and
  `‖g ∘ absCoord i‖_{L^p(ℝ^d)} = 2^{1/p} ‖g‖_{L^p({x_i > 0})}`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Euclidean lengths -/

theorem euclideanNorm_smul_single_one (i : Fin d) (c : ℝ) :
    euclideanNorm (c • Pi.single i (1 : ℝ)) = |c| := by
  have h : euclideanSq (c • Pi.single i (1 : ℝ)) = c ^ 2 := by
    simp [euclideanSq, dot, Pi.single_apply, sq]
  rw [euclideanNorm, h, Real.sqrt_sq_eq_abs]

theorem norm_coordsExcept_le_euclideanNorm (i : Fin d) (v : Vec d) :
    ‖coordsExcept i v‖ ≤ euclideanNorm v :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => by
    rw [Real.norm_eq_abs]
    exact abs_apply_le_euclideanNorm v j.1

/-! ## Orthogonal matrices -/

section Orthogonal

variable {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
include hQ

private theorem euclideanNorm_mulVec_of_mem_orthogonalGroup (v : Vec d) :
    euclideanNorm (Q *ᵥ v) = euclideanNorm v := by
  unfold euclideanNorm euclideanSq
  congr 1
  show (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ v
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, orthogonal_transpose_mulVec_mulVec hQ]

theorem measurePreserving_mulVec_of_mem_orthogonalGroup :
    MeasurePreserving (fun x : Vec d => Q *ᵥ x) volume volume := by
  have hf : (⇑(Matrix.toLin' Q) : Vec d → Vec d) = fun x => Q *ᵥ x :=
    funext fun x => Matrix.toLin'_apply Q x
  refine ⟨hf ▸ (LinearMap.continuous_of_finiteDimensional (Matrix.toLin' Q)).measurable, ?_⟩
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Vec d))
    (f := Matrix.toLin' Q)
    (by rw [LinearMap.det_toLin']; exact det_ne_zero_of_mem_orthogonalGroup hQ)
  rw [LinearMap.det_toLin', abs_inv, abs_det_of_mem_orthogonalGroup hQ, inv_one,
    ENNReal.ofReal_one, one_smul, hf] at h
  exact h

private theorem transpose_mem_orthogonalGroup : Qᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  exact (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 hQ

end Orthogonal

/-! ## The shear -/

theorem measurable_coordsExcept (i : Fin d) : Measurable (coordsExcept i : Vec d → _) :=
  (coordsExceptCLM i).continuous.measurable

theorem euclideanNorm_chartShear_sub_le {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ}
    {L : ℝ≥0} (hγ : LipschitzWith L γ) (x y : Vec d) :
    euclideanNorm (chartShear i γ x - chartShear i γ y) ≤ (1 + L) * euclideanNorm (x - y) := by
  have hxy : chartShear i γ x - chartShear i γ y =
      (x - y) + (γ (coordsExcept i x) - γ (coordsExcept i y)) • Pi.single i (1 : ℝ) := by
    simp only [chartShear, sub_smul]
    abel
  have hγxy : |γ (coordsExcept i x) - γ (coordsExcept i y)| ≤ L * euclideanNorm (x - y) := by
    have h := hγ.dist_le_mul (coordsExcept i x) (coordsExcept i y)
    rw [Real.dist_eq, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (norm_coordsExcept_le_euclideanNorm i (x - y))
      L.coe_nonneg)
  rw [hxy]
  refine (euclideanNorm_add_le_add _ _).trans ?_
  rw [euclideanNorm_smul_single_one]
  linarith

/-! ## The flattening map of a Lipschitz chart -/

section Flatten

variable {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d}
  {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ}
include hQ

theorem measurePreserving_chartFlatten (hγ : Measurable γ) :
    MeasurePreserving (chartFlatten Q i γ) volume volume :=
  (measurePreserving_chartShear (i := i) hγ.neg).comp
    (measurePreserving_mulVec_of_mem_orthogonalGroup hQ)

theorem measurePreserving_chartUnflatten (hγ : Measurable γ) :
    MeasurePreserving (chartUnflatten Q i γ) volume volume :=
  (measurePreserving_mulVec_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hQ)).comp
    (measurePreserving_chartShear (i := i) hγ)

/-- The flattening map of a chart as a measurable equivalence, inverse `chartUnflatten`. -/
def chartFlattenEquiv (hγ : Measurable γ) : Vec d ≃ᵐ Vec d where
  toFun := chartFlatten Q i γ
  invFun := chartUnflatten Q i γ
  left_inv := chartUnflatten_chartFlatten hQ i γ
  right_inv := chartFlatten_chartUnflatten hQ i γ
  measurable_toFun := (measurePreserving_chartFlatten hQ hγ).measurable
  measurable_invFun := (measurePreserving_chartUnflatten hQ hγ).measurable

theorem measurableEmbedding_chartFlatten (hγ : Measurable γ) :
    MeasurableEmbedding (chartFlatten Q i γ) :=
  (chartFlattenEquiv hQ hγ).measurableEmbedding

theorem measurableEmbedding_chartUnflatten (hγ : Measurable γ) :
    MeasurableEmbedding (chartUnflatten Q i γ) :=
  (chartFlattenEquiv hQ hγ).symm.measurableEmbedding

theorem euclideanNorm_chartFlatten_sub_le {L : ℝ≥0} (hγ : LipschitzWith L γ) (x y : Vec d) :
    euclideanNorm (chartFlatten Q i γ x - chartFlatten Q i γ y) ≤
      (1 + L) * euclideanNorm (x - y) := by
  have h := euclideanNorm_chartShear_sub_le (i := i) hγ.neg (Q *ᵥ x) (Q *ᵥ y)
  rw [← Matrix.mulVec_sub, euclideanNorm_mulVec_of_mem_orthogonalGroup hQ] at h
  exact h

theorem euclideanNorm_chartUnflatten_sub_le {L : ℝ≥0} (hγ : LipschitzWith L γ) (x y : Vec d) :
    euclideanNorm (chartUnflatten Q i γ x - chartUnflatten Q i γ y) ≤
      (1 + L) * euclideanNorm (x - y) := by
  rw [chartUnflatten, chartUnflatten, ← Matrix.mulVec_sub,
    euclideanNorm_mulVec_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hQ)]
  exact euclideanNorm_chartShear_sub_le hγ x y

end Flatten

/-! ## The fractional seminorm under a Lipschitz measure-preserving map -/

private theorem eq_of_euclideanNorm_sub_eq_zero {x y : Vec d} (h : euclideanNorm (x - y) = 0) :
    x = y := by
  rw [euclideanNorm_eq_norm_toLp, norm_eq_zero] at h
  exact sub_eq_zero.1 (by simpa using congrArg WithLp.ofLp h)

/-- The kernel comparison: if `a ≤ K b` and `N = 0` when `a = 0`, then
`N / b^s ≤ K^s N / a^s`. -/
theorem div_rpow_le_mul_div_rpow {N a b K s : ℝ} (hN : 0 ≤ N) (ha : 0 ≤ a) (hK : 0 < K)
    (hs : 0 ≤ s) (hab : a ≤ K * b) (hNa : a = 0 → N = 0) :
    N / b ^ s ≤ K ^ s * (N / a ^ s) := by
  rcases ha.eq_or_lt with h | h
  · rw [hNa h.symm]
    simp
  have hb : 0 < b := by
    by_contra hb
    have := not_lt.1 hb
    nlinarith
  have hab' : a / K ≤ b := by rwa [div_le_iff₀' hK]
  calc N / b ^ s ≤ N / (a / K) ^ s :=
        div_le_div_of_nonneg_left hN (Real.rpow_pos_of_pos (div_pos h hK) s)
          (Real.rpow_le_rpow (div_nonneg ha hK.le) hab' hs)
    _ = K ^ s * (N / a ^ s) := by
        rw [Real.div_rpow ha hK.le]
        have hKs : 0 < K ^ s := Real.rpow_pos_of_pos hK s
        have has : 0 < a ^ s := Real.rpow_pos_of_pos h s
        field_simp

private theorem eLpNorm_ofReal_eq_lintegral {μ : Measure (Vec d)} {p : ℝ} (hp : 0 < p)
    {g : Vec d → ℝ} (hg : AEStronglyMeasurable g μ) :
    eLpNorm g (ENNReal.ofReal p) μ = (∫⁻ x, ‖g x‖ₑ ^ p ∂μ) ^ (1 / p) := by
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hp.le]
  rfl

/-- **The `L^p` norm under a measure-preserving embedding**. -/
theorem eLpNorm_comp_restrict_preimage {T : Vec d → Vec d}
    (hT : MeasurePreserving T volume volume) (hTe : MeasurableEmbedding T) {p : ℝ} (hp : 0 < p)
    (V : Set (Vec d)) {g : Vec d → ℝ} (hg : Measurable g) :
    eLpNorm (g ∘ T) (ENNReal.ofReal p) (volume.restrict (T ⁻¹' V)) =
      eLpNorm g (ENNReal.ofReal p) (volume.restrict V) := by
  rw [eLpNorm_ofReal_eq_lintegral hp (hg.comp hT.measurable).aestronglyMeasurable,
    eLpNorm_ofReal_eq_lintegral hp hg.aestronglyMeasurable]
  congr 1
  exact hT.setLIntegral_comp_preimage_emb hTe (fun y => ‖g y‖ₑ ^ p) V

/-- **The fractional seminorm under a Lipschitz measure-preserving embedding**: if `T` preserves
Lebesgue measure and `|T x - T y| ≤ K |x - y|`, then
`[g ∘ T]_{W^{α,p}(T⁻¹ V)} ≤ K^{(d + αp)/p} [g]_{W^{α,p}(V)}`. -/
theorem fractionalSeminormOn_comp_le {T : Vec d → Vec d}
    (hT : MeasurePreserving T volume volume) (hTe : MeasurableEmbedding T) {K : ℝ} (hK : 0 < K)
    (hTK : ∀ x y, euclideanNorm (T x - T y) ≤ K * euclideanNorm (x - y)) {α p : ℝ}
    (hα : 0 ≤ α) (hp : 0 < p) (V : Set (Vec d)) (g : Vec d → ℝ) :
    fractionalSeminormOn α (ENNReal.ofReal p) (T ⁻¹' V) (g ∘ T) ≤
      ENNReal.ofReal (K ^ (((d : ℝ) + α * p) / p)) *
        fractionalSeminormOn α (ENNReal.ofReal p) V g := by
  rw [fractionalSeminormOn_of_ne_top ENNReal.ofReal_ne_top,
    fractionalSeminormOn_of_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  set s : ℝ := (d : ℝ) + α * p
  have hs : 0 ≤ s := by positivity
  set G : Vec d → Vec d → ℝ≥0∞ := fun a b =>
    ENNReal.ofReal (|g a - g b| ^ p / euclideanNorm (a - b) ^ s)
  have hpt : ∀ x y, ENNReal.ofReal (|(g ∘ T) x - (g ∘ T) y| ^ p / euclideanNorm (x - y) ^ s) ≤
      ENNReal.ofReal (K ^ s) * G (T x) (T y) := fun x y => by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hK.le s)]
    refine ENNReal.ofReal_le_ofReal (div_rpow_le_mul_div_rpow (by positivity)
      (Real.sqrt_nonneg _) hK hs (hTK x y) fun h0 => ?_)
    simp [Function.comp, eq_of_euclideanNorm_sub_eq_zero h0, Real.zero_rpow hp.ne']
  have hint : ∫⁻ x in T ⁻¹' V, ∫⁻ y in T ⁻¹' V, ENNReal.ofReal (K ^ s) * G (T x) (T y) =
      ENNReal.ofReal (K ^ s) * ∫⁻ a in V, ∫⁻ b in V, G a b := by
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    rw [← hT.setLIntegral_comp_preimage_emb hTe (fun a => ∫⁻ b in V, G a b) V]
    exact lintegral_congr fun x => hT.setLIntegral_comp_preimage_emb hTe (G (T x)) V
  calc _ ≤ (ENNReal.ofReal (1 - α) * ∫⁻ x in T ⁻¹' V, ∫⁻ y in T ⁻¹' V,
          ENNReal.ofReal (K ^ s) * G (T x) (T y)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left
          (lintegral_mono fun x => lintegral_mono fun y => hpt x y) zero_le) (by positivity)
    _ = _ := by
        rw [hint, mul_left_comm, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hK.le s) (by positivity),
          ← Real.rpow_mul hK.le, mul_one_div]

/-! ## The even reflection across a coordinate plane -/

/-- The point `x` with its coordinate `i` replaced by `|x_i|`: `g ∘ absCoord i` is the even
extension of `g` from `{x_i > 0}` across the plane `{x_i = 0}`. -/
def absCoord (i : Fin d) (x : Vec d) : Vec d := Function.update x i |x i|

theorem continuous_absCoord (i : Fin d) : Continuous (absCoord i) :=
  continuous_pi fun k => by
    by_cases hk : k = i
    · subst hk
      simpa [absCoord] using (continuous_apply k).abs
    · simpa [absCoord, hk] using continuous_apply k

theorem absCoord_of_pos {i : Fin d} {x : Vec d} (hx : 0 < x i) : absCoord i x = x := by
  rw [absCoord, abs_of_pos hx, Function.update_eq_self]

theorem absCoord_of_nonpos {i : Fin d} {x : Vec d} (hx : x i ≤ 0) :
    absCoord i x = halfSpaceScaling i (-1) x := by
  funext k
  rw [halfSpaceScaling_apply]
  by_cases hk : k = i
  · subst hk
    simp [absCoord, reflectionWeight, abs_of_nonpos hx]
  · simp [absCoord, reflectionWeight, hk]

theorem euclideanNorm_absCoord_sub_le (i : Fin d) (x y : Vec d) :
    euclideanNorm (absCoord i x - absCoord i y) ≤ euclideanNorm (x - y) := by
  unfold euclideanNorm euclideanSq dot
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => ?_)
  have h : |(absCoord i x - absCoord i y) k| ≤ |(x - y) k| := by
    by_cases hk : k = i
    · subst hk
      simpa [absCoord] using abs_abs_sub_abs_le_abs_sub (x k) (y k)
    · simp [absCoord, hk]
  rw [← abs_mul_abs_self ((absCoord i x - absCoord i y) k), ← abs_mul_abs_self ((x - y) k)]
  exact mul_self_le_mul_self (abs_nonneg _) h

/-- `∫ φ(absCoord_i x) dx = 2 ∫_{x_i > 0} φ`: the half `{x_i ≤ 0}` is the image of `{x_i ≥ 0}`
under the reflection, and the plane `{x_i = 0}` is null. -/
theorem lintegral_comp_absCoord (i : Fin d) (φ : Vec d → ℝ≥0∞) :
    ∫⁻ x, φ (absCoord i x) = 2 * ∫⁻ x in {x : Vec d | 0 < x i}, φ x := by
  set H := {x : Vec d | 0 < x i}
  have hH : MeasurableSet H := measurableSet_lt measurable_const (measurable_pi_apply i)
  set R := halfSpaceScaling i (-1)
  have hRR : ∀ x, R (R x) = x := halfSpaceScaling_cancel (by norm_num)
  have hRm : Measurable R := R.continuous.measurable
  have hRmp : MeasurePreserving R volume volume :=
    ⟨hRm, by rw [map_halfSpaceScaling_volume (by norm_num : (-1 : ℝ) ≠ 0)]; simp⟩
  have hRe : MeasurableEmbedding R :=
    ({ toFun := R, invFun := R, left_inv := hRR, right_inv := hRR, measurable_toFun := hRm
       measurable_invFun := hRm } : Vec d ≃ᵐ Vec d).measurableEmbedding
  have hHc : Hᶜ = R ⁻¹' {x | 0 ≤ x i} := by
    ext x
    simp [H, R, halfSpaceScaling_apply, reflectionWeight]
  have hae : {x : Vec d | 0 ≤ x i} =ᵐ[volume] H := by
    refine ae_eq_set.2 ⟨measure_mono_null (fun x hx => ?_) (volume_coordinatePlane i), ?_⟩
    · simp only [mem_sdiff, mem_ofPred_eq, H, not_lt] at hx
      exact le_antisymm hx.2 hx.1
    · have hsub : H ⊆ {x : Vec d | 0 ≤ x i} := fun x (hx : 0 < x i) => hx.le
      rw [sdiff_eq_empty.2 hsub]
      exact measure_empty
  have h1 : ∫⁻ x in H, φ (absCoord i x) = ∫⁻ x in H, φ x :=
    setLIntegral_congr_fun hH fun x hx => by rw [absCoord_of_pos hx]
  have h2 : ∫⁻ x in Hᶜ, φ (absCoord i x) = ∫⁻ x in Hᶜ, φ (R x) :=
    setLIntegral_congr_fun hH.compl fun x hx => by rw [absCoord_of_nonpos (not_lt.1 hx)]
  rw [← lintegral_add_compl _ hH, two_mul, h1, h2, hHc,
    hRmp.setLIntegral_comp_preimage_emb hRe φ, setLIntegral_congr hae]

/-- **The `L^p` norm of the even extension**:
`‖g ∘ absCoord i‖_{L^p} = 2^{1/p} ‖g‖_{L^p(x_i > 0)}`. -/
theorem eLpNorm_comp_absCoord (i : Fin d) {p : ℝ} (hp : 0 < p) {g : Vec d → ℝ}
    (hg : Measurable g) :
    eLpNorm (g ∘ absCoord i) (ENNReal.ofReal p) volume =
      2 ^ (1 / p) * eLpNorm g (ENNReal.ofReal p) (volume.restrict {x | 0 < x i}) := by
  rw [eLpNorm_ofReal_eq_lintegral hp
      (hg.comp (continuous_absCoord i).measurable).aestronglyMeasurable,
    eLpNorm_ofReal_eq_lintegral hp hg.aestronglyMeasurable,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  congr 1
  exact lintegral_comp_absCoord i fun x => ‖g x‖ₑ ^ p

/-- **The fractional seminorm of the even extension**:
`[g ∘ absCoord i]_{W^{α,p}(ℝ^d)} ≤ 4^{1/p} [g]_{W^{α,p}(x_i > 0)}`. Both points are folded to
`{x_i ≥ 0}`, which brings them closer. -/
theorem fractionalSeminormOn_comp_absCoord_le (i : Fin d) {α p : ℝ} (hα : 0 ≤ α) (hp : 0 < p)
    (g : Vec d → ℝ) :
    fractionalSeminormOn α (ENNReal.ofReal p) univ (g ∘ absCoord i) ≤
      4 ^ (1 / p) * fractionalSeminormOn α (ENNReal.ofReal p) {x | 0 < x i} g := by
  rw [fractionalSeminormOn_of_ne_top ENNReal.ofReal_ne_top,
    fractionalSeminormOn_of_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le,
    Measure.restrict_univ]
  set s : ℝ := (d : ℝ) + α * p
  have hs : 0 ≤ s := by positivity
  set H := {x : Vec d | 0 < x i}
  set G : Vec d → Vec d → ℝ≥0∞ := fun a b =>
    ENNReal.ofReal (|g a - g b| ^ p / euclideanNorm (a - b) ^ s)
  have hpt : ∀ x y, ENNReal.ofReal (|(g ∘ absCoord i) x - (g ∘ absCoord i) y| ^ p /
      euclideanNorm (x - y) ^ s) ≤ G (absCoord i x) (absCoord i y) := fun x y => by
    refine ENNReal.ofReal_le_ofReal ?_
    have h := div_rpow_le_mul_div_rpow (N := |g (absCoord i x) - g (absCoord i y)| ^ p)
      (a := euclideanNorm (absCoord i x - absCoord i y)) (b := euclideanNorm (x - y))
      (by positivity) (Real.sqrt_nonneg _) one_pos hs
      (by rw [one_mul]; exact euclideanNorm_absCoord_sub_le i x y) fun h0 => by
        rw [eq_of_euclideanNorm_sub_eq_zero h0, sub_self, abs_zero, Real.zero_rpow hp.ne']
    rwa [Real.one_rpow, one_mul] at h
  have hint : ∫⁻ x, ∫⁻ y, G (absCoord i x) (absCoord i y) =
      4 * ∫⁻ a in H, ∫⁻ b in H, G a b := by
    rw [lintegral_congr fun x => lintegral_comp_absCoord i (G (absCoord i x)),
      lintegral_const_mul' _ _ (by norm_num), lintegral_comp_absCoord i fun a => ∫⁻ b in H, G a b,
      ← mul_assoc, show (2 : ℝ≥0∞) * 2 = 4 by norm_num]
  calc _ ≤ (ENNReal.ofReal (1 - α) * ∫⁻ x, ∫⁻ y, G (absCoord i x) (absCoord i y)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left
          (lintegral_mono fun x => lintegral_mono fun y => hpt x y) zero_le) (by positivity)
    _ = _ := by rw [hint, mul_left_comm, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

end QSH
