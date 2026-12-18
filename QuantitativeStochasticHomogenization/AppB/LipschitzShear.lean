import QuantitativeStochasticHomogenization.AppB.LipschitzProduct
import QuantitativeStochasticHomogenization.AppB.C11FlatteningH01

/-!
# `W^{1,p}` under a Lipschitz shear

A step of Proposition B.11 (i) on bounded Lipschitz domains. For a
Lipschitz function `γ` of the coordinates `y' = (y_j)_{j ≠ i}`, the shear
`S(y) = y + γ(y') e_i` (`chartShear i γ`) is a bijection of `ℝ^d` with inverse
`y ↦ y − γ(y') e_i`. It transports `W^{1,p}`:

* `measurePreserving_chartShear`: `S` preserves Lebesgue measure (for each `y'` it is a
  translation in `y_i`; a skew product in the coordinates `(y', y_i)`);
* `HasWeakPartialDerivative.mul_comp_coordsExcept`: if `∂_i u = g` weakly, then
  `∂_i (c(x') u) = c(x') g` weakly for every bounded measurable `c` of the other coordinates
  (mollification of `c`);
* `HasWeakGradient.comp_chartShear_of_lipschitzWith`: if `∇u = g` weakly on an open `V`, then
  `u ∘ S` has weak gradient `DSᵀ (g ∘ S)` on `S⁻¹(V)`, where `DS(y)` is the Jacobian of `S` at the
  points where `γ` is differentiable at `y'` (almost every `y`, by Rademacher's theorem). The test
  function `φ` on `S⁻¹(V)` becomes the Lipschitz test `φ ∘ S⁻¹` on `V`;
* `IsW1p.comp_chartShear`: `u ∈ W^{1,p}(V)` gives `u ∘ S ∈ W^{1,p}(S⁻¹(V))`, with
  `|DSᵀ w| ≤ (2 (1 + d L²))^{1/2} |w|`, and the norms and averages of `u` are those of `u ∘ S`.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Convolution Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The shear preserves Lebesgue measure -/

/-- The splitting `y ↦ ((y_j)_{j ≠ i}, (y_j)_{j = i})`. -/
private abbrev splitEquiv (i : Fin d) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d => ℝ) (fun j => j ≠ i)

/-- **The shear preserves Lebesgue measure.** -/
theorem measurePreserving_chartShear {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ}
    (hγ : Measurable γ) : MeasurePreserving (chartShear i γ) volume volume := by
  set e := splitEquiv i
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piEquivPiSubtypeProd (fun _ : Fin d => ℝ) (fun j => j ≠ i)
  set T : ({j : Fin d // j ≠ i} → ℝ) × ({j : Fin d // ¬ j ≠ i} → ℝ) →
      ({j : Fin d // j ≠ i} → ℝ) × ({j : Fin d // ¬ j ≠ i} → ℝ) :=
    fun q => (q.1, q.2 + fun _ => γ q.1) with hTdef
  have hT : MeasurePreserving T volume volume :=
    (MeasurePreserving.id volume).skew_product (g := fun a b => b + fun _ => γ a)
      (measurable_snd.add (measurable_pi_iff.2 fun _ => hγ.comp measurable_fst))
      (Eventually.of_forall fun a => (measurePreserving_add_right volume _).map_eq)
  have key : ∀ y, T (e y) = e (chartShear i γ y) := fun y => by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · simp [hTdef, e, chartShear, Pi.single_apply, j.2]
    · have hj : j.1 = i := not_not.1 j.2
      simp [hTdef, e, chartShear, Pi.single_apply, hj]
      rfl
  have h := he.symm.comp (hT.comp he)
  have hS : (e.symm ∘ T ∘ e) = chartShear i γ := funext fun y => by
    simp only [Function.comp_apply, key, MeasurableEquiv.symm_apply_apply]
  rwa [hS] at h

/-- The projection `y ↦ y'` pulls null sets back to null sets. -/
theorem quasiMeasurePreserving_coordsExcept (i : Fin d) :
    Measure.QuasiMeasurePreserving (coordsExcept i) volume volume := by
  have he : MeasurePreserving (splitEquiv i) volume volume :=
    volume_preserving_piEquivPiSubtypeProd (fun _ : Fin d => ℝ) (fun j => j ≠ i)
  exact (Measure.quasiMeasurePreserving_fst).comp he.quasiMeasurePreserving

theorem continuous_chartShear {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ}
    (hγ : Continuous γ) : Continuous (chartShear i γ) :=
  continuous_id.add ((hγ.comp (continuous_coordsExcept i)).smul continuous_const)

/-- The shear as a homeomorphism, for continuous `γ`. -/
private def shearHomeomorph (i : Fin d) {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ}
    (hγ : Continuous γ) : Vec d ≃ₜ Vec d where
  toFun := chartShear i γ
  invFun := chartShear i (fun z => -γ z)
  left_inv := chartShear_neg_chartShear i γ
  right_inv := chartShear_chartShear_neg i γ
  continuous_toFun := continuous_chartShear hγ
  continuous_invFun := continuous_chartShear hγ.neg

theorem measurableEmbedding_chartShear {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ}
    (hγ : Continuous γ) : MeasurableEmbedding (chartShear i γ) :=
  (shearHomeomorph i hγ).measurableEmbedding

/-- The shear preserves the volume of every set: `|S⁻¹(V)| = |V|`. -/
theorem volume_preimage_chartShear {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ}
    (hγ : Continuous γ) (V : Set (Vec d)) : volume (chartShear i γ ⁻¹' V) = volume V :=
  (measurePreserving_chartShear hγ.measurable).measure_preimage_emb
    (measurableEmbedding_chartShear hγ) V

/-! ## The slopes -/

theorem measurable_shearSlope (i : Fin d) (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ) (k : Fin d) :
    Measurable (shearSlope i γ k) :=
  measurable_fderiv_apply_const ℝ γ _

theorem abs_shearSlope_le_of_lipschitzWith {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ}
    {L : ℝ≥0}
    (hγ : LipschitzWith L γ) (k : Fin d) (p : {j : Fin d // j ≠ i} → ℝ) :
    |shearSlope i γ k p| ≤ L := by
  have h1 : ‖coordsExcept i (Pi.single k (1 : ℝ))‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
      simp only [coordsExcept, Real.norm_eq_abs, Pi.single_apply]
      split_ifs <;> simp
  rw [← Real.norm_eq_abs, shearSlope]
  exact ((fderiv ℝ γ p).le_opNorm _).trans
    (mul_le_of_le_one_right L.2 h1 |>.trans' (mul_le_mul_of_nonneg_right
      (norm_fderiv_le_of_lipschitz ℝ hγ) (norm_nonneg _)))

theorem shearSlope_self (i : Fin d) (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ)
    (p : {j : Fin d // j ≠ i} → ℝ) : shearSlope i γ i p = 0 := by
  rw [shearSlope, coordsExcept_single_self, map_zero]

/-! ## A bounded factor of the other coordinates -/

/-- `w · h` is integrable on `V` when `w` is locally integrable on `V` and `h` is a bounded
measurable function vanishing off a compact `K ⊆ V`. -/
theorem integrableOn_mul_of_bounded {V K : Set (Vec d)} (hV : MeasurableSet V)
    {w h : Vec d → ℝ} (hw : LocallyIntegrableOn w V) (hK : IsCompact K) (hKV : K ⊆ V)
    (hh : AEStronglyMeasurable h volume) {B : ℝ} (hB : ∀ x, |h x| ≤ B)
    (h0 : ∀ x ∉ K, h x = 0) : IntegrableOn (fun x => w x * h x) V := by
  have h1 : IntegrableOn (fun x => w x * h x) K :=
    (hw.integrableOn_compact_subset hKV hK).mul_bdd hh.restrict
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hB x))
  exact h1.of_forall_sdiff_eq_zero hV fun x hx => by rw [h0 x hx.2, mul_zero]

/-- **A bounded measurable factor of the other coordinates** commutes with the weak derivative
`∂_i`: if `∂_i u = g` weakly on an open `V` and `c` is a bounded measurable function of
`x' = (x_j)_{j ≠ i}`, then `∂_i (c(x') u) = c(x') g` weakly on `V`. -/
theorem HasWeakPartialDerivative.mul_comp_coordsExcept {V : Set (Vec d)} (hV : IsOpen V)
    {i : Fin d} {u g : Vec d → ℝ} (h : HasWeakPartialDerivative V i u g)
    {c : ({j : Fin d // j ≠ i} → ℝ) → ℝ} (hc : Measurable c) {M : ℝ} (hM : ∀ p, |c p| ≤ M) :
    HasWeakPartialDerivative V i (fun x => c (coordsExcept i x) * u x)
      (fun x => c (coordsExcept i x) * g x) := by
  have hcπ : AEStronglyMeasurable (fun x => c (coordsExcept i x)) volume :=
    (hc.comp (continuous_coordsExcept i).measurable).aestronglyMeasurable
  have hloc : ∀ {w : Vec d → ℝ}, LocallyIntegrableOn w V →
      LocallyIntegrableOn (fun x => c (coordsExcept i x) * w x) V := fun {w} hw => by
    rw [locallyIntegrableOn_iff hV.isLocallyClosed]
    intro K hKV hK
    exact ((hw.integrableOn_compact_subset hKV hK).bdd_mul hcπ.restrict
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hM _)))
  refine ⟨hloc h.1, hloc h.2.1, fun φ hφ => ?_⟩
  -- the mollifiers on the space of the other coordinates
  let b : ℕ → ContDiffBump (0 : {j : Fin d // j ≠ i} → ℝ) := fun n =>
    ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity,
      div_lt_div_of_pos_left one_pos (by positivity) (by linarith)⟩
  set ρ : ℕ → ({j : Fin d // j ≠ i} → ℝ) → ℝ := fun n => (b n).normed volume with hρdef
  set cn : ℕ → ({j : Fin d // j ≠ i} → ℝ) → ℝ :=
    fun n => ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] c with hcndef
  have hcloc : LocallyIntegrable c volume :=
    locallyIntegrable_iff.2 fun K hK => Measure.integrableOn_of_bounded (M := M)
      hK.measure_lt_top.ne hc.aestronglyMeasurable
      (Eventually.of_forall fun p => (Real.norm_eq_abs _).trans_le (hM p))
  have hrOut : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := by
    show Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hcont : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (cn n) := fun n =>
    (b n).hasCompactSupport_normed.contDiff_convolution_left _ (b n).contDiff_normed hcloc
  have hcnb : ∀ n p, |cn n p| ≤ M := fun n p => by
    have e : cn n p = ∫ t, ρ n t * c (p - t) := by
      simp only [hcndef, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have h1 := norm_integral_le_of_norm_le (f := fun t => ρ n t * c (p - t))
      (((b n).integrable_normed (μ := volume)).const_mul M)
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((b n).nonneg_normed (μ := volume) t)]
        exact (mul_comm _ _).trans_le
          (mul_le_mul_of_nonneg_right (hM _) ((b n).nonneg_normed (μ := volume) t)))
    rw [integral_const_mul, (b n).integral_normed, mul_one, Real.norm_eq_abs] at h1
    rw [e]
    exact h1
  have hae : ∀ᵐ x ∂(volume : Measure (Vec d)),
      Tendsto (fun n => cn n (coordsExcept i x)) atTop (𝓝 (c (coordsExcept i x))) :=
    (quasiMeasurePreserving_coordsExcept i).ae
      (ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) hrOut
        (Eventually.of_forall fun n => le_of_eq (by
          show 1 / ((n : ℝ) + 1) = 2 * (1 / (2 * ((n : ℝ) + 1)))
          field_simp)) hcloc)
  -- the tests `c_n(x') φ(x)`
  set ψ : ℕ → Vec d → ℝ := fun n x => cn n (coordsExcept i x) * φ x with hψdef
  have hcnπ : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (fun x => cn n (coordsExcept i x)) := fun n =>
    (hcont n).comp (coordsExceptCLM i).contDiff
  have htest : ∀ n, IsSpatialTest V (ψ n) := fun n =>
    ⟨(hcnπ n).mul hφ.1, hφ.2.1.mul_left, (tsupport_mul_subset_right).trans hφ.2.2⟩
  have hder : ∀ n x, coordinateDerivative i (ψ n) x =
      cn n (coordsExcept i x) * coordinateDerivative i φ x := fun n x => by
    have hd1 : DifferentiableAt ℝ (fun x => cn n (coordsExcept i x)) x :=
      ((hcnπ n).differentiable (by simp)) x
    have hd2 : DifferentiableAt ℝ φ x := (hφ.1.differentiable (by simp)) x
    have hz : fderiv ℝ (fun x => cn n (coordsExcept i x)) x (unitVector i) = 0 := by
      have hc' : DifferentiableAt ℝ (cn n) (coordsExceptCLM i x) :=
        ((hcont n).differentiable (by simp)) _
      rw [show (fun x => cn n (coordsExcept i x)) = cn n ∘ coordsExceptCLM i from rfl,
        fderiv_comp x hc' (coordsExceptCLM i).differentiableAt, ContinuousLinearMap.fderiv,
        ContinuousLinearMap.comp_apply]
      show fderiv ℝ (cn n) _ (coordsExcept i (Pi.single i 1)) = 0
      rw [coordsExcept_single_self, map_zero]
    show fderiv ℝ (fun x => cn n (coordsExcept i x) * φ x) x (unitVector i) = _
    rw [show (fun x => cn n (coordsExcept i x) * φ x) = (fun x => cn n (coordsExcept i x)) * φ
      from rfl, (hd1.hasFDerivAt.mul hd2.hasFDerivAt).fderiv]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, hz, mul_zero, add_zero]
    rfl
  have hTc : IsCompact (tsupport φ) := hφ.2.1.isCompact
  have hDφ0 : ∀ x ∉ tsupport φ, coordinateDerivative i φ x = 0 := fun x hx =>
    coordinateDerivative_eq_zero_of_notMem_tsupport hx i
  have hφ0 : ∀ x ∉ tsupport φ, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  obtain ⟨Bφ, hBφ⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2.1
  obtain ⟨BD, hBD⟩ := (continuous_coordinateDerivative (hφ.1.of_le (by exact_mod_cast le_top))
    i).bounded_above_of_compact_support (hφ.2.1.fderiv_apply (𝕜 := ℝ) (unitVector i))
  -- the two limits, by dominated convergence
  have lim : ∀ (w F : Vec d → ℝ), LocallyIntegrableOn w V → Continuous F →
      (∀ x ∉ tsupport φ, F x = 0) → ∀ B, (∀ x, ‖F x‖ ≤ B) →
      Tendsto (fun n => ∫ x in V, w x * (cn n (coordsExcept i x) * F x)) atTop
        (𝓝 (∫ x in V, w x * (c (coordsExcept i x) * F x))) := by
    intro w F hw hF hF0 B hB
    have hwK : IntegrableOn w (tsupport φ) := hw.integrableOn_compact_subset hφ.2.2 hTc
    refine tendsto_integral_of_dominated_convergence ((tsupport φ).indicator
        fun x => M * B * ‖w x‖) (fun n => hw.aestronglyMeasurable.mul
        ((((hcnπ n).continuous.mul hF).aestronglyMeasurable).restrict))
      ((IntegrableOn.integrable_indicator (hwK.norm.const_mul _)
        (isClosed_tsupport φ).measurableSet).integrableOn) (fun n => ?_) ?_
    · refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ tsupport φ
      · rw [indicator_of_mem hx, norm_mul, norm_mul, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact mul_le_mul ((Real.norm_eq_abs _).trans_le (hcnb n _)) (hB x) (norm_nonneg _)
          ((abs_nonneg _).trans (hM (coordsExcept i x)))
      · rw [indicator_of_notMem hx, hF0 x hx, mul_zero, mul_zero, norm_zero]
    · exact ae_restrict_of_ae (hae.mono fun x hx => ((hx.mul_const (F x)).const_mul (w x)))
  have TL := lim u (coordinateDerivative i φ) h.1
    (continuous_coordinateDerivative (hφ.1.of_le (by exact_mod_cast le_top)) i) hDφ0 BD hBD
  have TR := lim g φ h.2.1 hφ.1.continuous hφ0 Bφ hBφ
  have hid : ∀ n, ∫ x in V, u x * (cn n (coordsExcept i x) * coordinateDerivative i φ x) =
      -∫ x in V, g x * (cn n (coordsExcept i x) * φ x) := fun n => by
    have := h.2.2 _ (htest n)
    simp only [hder] at this
    exact this
  have hlim := tendsto_nhds_unique TL (TR.neg.congr fun n => (hid n).symm)
  show ∫ x in V, c (coordsExcept i x) * u x * coordinateDerivative i φ x =
    -∫ x in V, c (coordsExcept i x) * g x * φ x
  have e1 : ∀ x, c (coordsExcept i x) * u x * coordinateDerivative i φ x =
      u x * (c (coordsExcept i x) * coordinateDerivative i φ x) := fun x => by ring
  have e2 : ∀ x, c (coordsExcept i x) * g x * φ x = g x * (c (coordsExcept i x) * φ x) :=
    fun x => by ring
  simp only [e1, e2]
  exact hlim


/-! ## The weak gradient of `u ∘ S` -/

private theorem norm_piSingle_one_le_shear (k : Fin d) : ‖(Pi.single k (1 : ℝ) : Vec d)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    rw [Pi.single_apply]
    split_ifs <;> simp

/-- The inverse shear `y ↦ y − γ(y') e_i` is Lipschitz with constant `1 + L`. -/
theorem lipschitzWith_chartShear_neg {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ}
    {L : ℝ≥0} (hγ : LipschitzWith L γ) : LipschitzWith (1 + L) (chartShear i fun z => -γ z) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hπ : dist (coordsExcept i x) (coordsExcept i y) ≤ dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j =>
      norm_le_pi_norm (x - y) j.1
  have he : ‖(Pi.single i (1 : ℝ) : Vec d)‖ ≤ 1 := norm_piSingle_one_le_shear i
  rw [dist_eq_norm, dist_eq_norm]
  calc ‖chartShear i (fun z => -γ z) x - chartShear i (fun z => -γ z) y‖ =
        ‖(x - y) - (γ (coordsExcept i x) - γ (coordsExcept i y)) • Pi.single i (1 : ℝ)‖ := by
        congr 1; simp only [chartShear, neg_smul, sub_smul]; abel
    _ ≤ ‖x - y‖ + |γ (coordsExcept i x) - γ (coordsExcept i y)| * 1 := by
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
    _ ≤ ‖x - y‖ + L * ‖x - y‖ := by
        rw [mul_one, ← Real.dist_eq, ← dist_eq_norm]
        exact add_le_add le_rfl ((hγ.dist_le_mul _ _).trans
          (mul_le_mul_of_nonneg_left hπ L.2))
    _ = ↑(1 + L) * ‖x - y‖ := by push_cast; ring

/-- **Weak gradients under a Lipschitz shear**: if `∇u = g` weakly on an open `V` and `γ` is
Lipschitz, then `u ∘ S` has weak gradient `DSᵀ (g ∘ S)` on `S⁻¹(V)`, `S = chartShear i γ`, with
`(DSᵀ w)_k = w_k + ∂_kγ(y') w_i` (`shearMatrix`; `∂_kγ = 0` where `γ` is not differentiable). -/
theorem HasWeakGradient.comp_chartShear_of_lipschitzWith {i : Fin d}
    {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {L : ℝ≥0} (hγ : LipschitzWith L γ) {V : Set (Vec d)}
    (hV : IsOpen V) {u : Vec d → ℝ} {g : Vec d → Vec d} (hu : HasWeakGradient V u g) :
    HasWeakGradient (chartShear i γ ⁻¹' V) (fun y => u (chartShear i γ y))
      (fun y => (shearMatrix i γ y)ᵀ *ᵥ g (chartShear i γ y)) := by
  set S := chartShear i γ with hSdef
  set O := S ⁻¹' V with hOdef
  have hSc : Continuous S := continuous_chartShear hγ.continuous
  have hOo : IsOpen O := hV.preimage hSc
  have hmp : MeasurePreserving S volume volume :=
    measurePreserving_chartShear hγ.continuous.measurable
  have hme : MeasurableEmbedding S := measurableEmbedding_chartShear hγ.continuous
  have hπS : ∀ y, coordsExcept i (S y) = coordsExcept i y := coordsExcept_chartShear i γ
  have hcv : ∀ G : Vec d → ℝ, ∫ y in O, G (S y) = ∫ x in V, G x := fun G =>
    hmp.setIntegral_preimage_emb hme G V
  have hli : ∀ {f : Vec d → ℝ}, LocallyIntegrableOn f V →
      LocallyIntegrableOn (fun y => f (S y)) O := by
    intro f hf
    rw [locallyIntegrableOn_iff hOo.isLocallyClosed]
    intro K hKO hKc
    have hSK : IsCompact (S '' K) := hKc.image hSc
    have hSKV : S '' K ⊆ V := (image_mono hKO).trans (image_preimage_subset S V)
    have h1 := (hmp.integrableOn_comp_preimage hme).2
      (hf.integrableOn_compact_subset hSKV hSK)
    rwa [hme.injective.preimage_image] at h1
  have hsl : ∀ k, Measurable (shearSlope i γ k) := measurable_shearSlope i γ
  have hslb : ∀ k p, |shearSlope i γ k p| ≤ L := abs_shearSlope_le_of_lipschitzWith hγ
  have hc : ∀ k, HasWeakPartialDerivative V i (fun x => shearSlope i γ k (coordsExcept i x) * u x)
      (fun x => shearSlope i γ k (coordsExcept i x) * g x i) := fun k =>
    (hu i).mul_comp_coordsExcept hV (hsl k) (hslb k)
  intro k
  refine ⟨hli (hu k).1, ?_, fun φ hφ => ?_⟩
  · have h := (hli (hu k).2.1).add (hli (hc k).2.1)
    have e : (fun y => ((shearMatrix i γ y)ᵀ *ᵥ g (S y)) k) = (fun y => g (S y) k) +
        fun y => shearSlope i γ k (coordsExcept i (S y)) * g (S y) i :=
      funext fun y => by rw [Pi.add_apply, shearMatrix_transpose_mulVec_apply, hπS]
    show LocallyIntegrableOn (fun y => ((shearMatrix i γ y)ᵀ *ᵥ g (S y)) k) O volume
    rw [e]
    exact h
  -- the Lipschitz test `χ = φ ∘ S⁻¹` on `V`
  set χ : Vec d → ℝ := fun x => φ (chartShear i (fun z => -γ z) x) with hχdef
  obtain ⟨Lφ, hLφ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφ.2.1 hφ.1 (by simp)
  have hχL : LipschitzWith (Lφ * (1 + L)) χ := hLφ.comp (lipschitzWith_chartShear_neg hγ)
  have hφχ : ∀ y, φ y = χ (S y) := fun y => by
    simp only [hχdef, hSdef, chartShear_neg_chartShear]
  have hTφ : IsCompact (tsupport φ) := hφ.2.1.isCompact
  have hχsupp : tsupport χ ⊆ S '' tsupport φ := by
    refine closure_minimal (fun x hx => ⟨chartShear i (fun z => -γ z) x,
      subset_tsupport _ hx, chartShear_chartShear_neg i γ x⟩) (hTφ.image hSc).isClosed
  have hTc : IsCompact (tsupport χ) := (hTφ.image hSc).of_isClosed_subset (isClosed_tsupport _)
    hχsupp
  have hχV : tsupport χ ⊆ V :=
    hχsupp.trans ((image_mono hφ.2.2).trans (image_preimage_subset S V))
  have hχc : HasCompactSupport χ := hTc
  set D : Fin d → Vec d → ℝ := fun j x => lineDeriv ℝ χ x (Pi.single j 1) with hDdef
  have hDm : ∀ j, Measurable (D j) := fun j => measurable_lineDeriv hχL.continuous
  have hDb : ∀ j x, |D j x| ≤ Lφ * (1 + L) := fun j x => abs_lineDerivGradient_le hχL x j
  have hD0 : ∀ j, ∀ x ∉ tsupport χ, D j x = 0 := fun j x hx => by
    have h0 : χ =ᶠ[𝓝 x] fun _ => 0 :=
      (isOpen_compl_iff.2 (isClosed_tsupport χ)).mem_nhds hx |> Filter.mem_of_superset <|
        fun z hz => image_eq_zero_of_notMem_tsupport hz
    simp only [hDdef, lineDeriv]
    rw [show (fun t : ℝ => χ (x + t • Pi.single j 1)) =
        χ ∘ fun t : ℝ => x + t • (Pi.single j 1 : Vec d) from rfl,
      Filter.EventuallyEq.deriv_eq (h0.comp_tendsto (Continuous.tendsto'
      (f := fun t : ℝ => x + t • (Pi.single j 1 : Vec d)) (by fun_prop) 0 x (by simp)))]
    exact deriv_const (0 : ℝ) (0 : ℝ)
  -- the chain rule at the points where `γ` is differentiable
  have hchain : ∀ y, DifferentiableAt ℝ γ (coordsExcept i y) →
      coordinateDerivative k φ y = D k (S y) + shearSlope i γ k (coordsExcept i y) * D i (S y) := by
    intro y hy
    have hx : DifferentiableAt ℝ (fun z => -γ z) (coordsExcept i (S y)) := by
      rw [hπS]; exact hy.neg
    have hder := hasFDerivAt_chartShear hx
    have hφd : DifferentiableAt ℝ φ (chartShear i (fun z => -γ z) (S y)) :=
      (hφ.1.differentiable (by simp)) _
    have hχd : DifferentiableAt ℝ χ (S y) := hφd.comp (S y) hder.differentiableAt
    have hgr := gradient_comp_of_hasFDerivAt hφd hder
    have hD : ∀ j, D j (S y) = coordinateDerivative j χ (S y) := fun j =>
      (hχd.hasFDerivAt.hasLineDerivAt _).lineDeriv
    have hk := congrFun hgr k
    have hi := congrFun hgr i
    have hSy : chartShear i (fun z => -γ z) (S y) = y := chartShear_neg_chartShear i γ y
    simp only [shearMatrix_transpose_mulVec_apply, shearSlope_neg, shearSlope_self, hπS,
      hSy] at hk hi
    rw [hD, hD]
    change coordinateDerivative k χ (S y) = _ at hk
    change coordinateDerivative i χ (S y) = _ at hi
    rw [hk, hi]
    simp only [gradient, neg_mul, zero_mul, add_zero]
    ring
  have hae : ∀ᵐ y ∂(volume : Measure (Vec d)), DifferentiableAt ℝ γ (coordsExcept i y) :=
    (quasiMeasurePreserving_coordsExcept i).ae hγ.ae_differentiableAt
  -- integrability on `V`
  have hDχm : ∀ j, AEStronglyMeasurable (D j) volume := fun j => (hDm j).aestronglyMeasurable
  have hslm : ∀ j, AEStronglyMeasurable (fun x => shearSlope i γ j (coordsExcept i x)) volume :=
    fun j => ((hsl j).comp (continuous_coordsExcept i).measurable).aestronglyMeasurable
  obtain ⟨Bχ, hBχ⟩ := hχL.continuous.bounded_above_of_compact_support hχc
  have hχ0 : ∀ x ∉ tsupport χ, χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have I1 := integrableOn_mul_of_bounded hV.measurableSet (hu k).1 hTc hχV (hDχm k)
    (hDb k) (hD0 k)
  have I2 := integrableOn_mul_of_bounded hV.measurableSet (hc k).1 hTc hχV (hDχm i)
    (hDb i) (hD0 i)
  have I3 := integrableOn_mul_of_bounded hV.measurableSet (hu k).2.1 hTc hχV
    hχL.continuous.aestronglyMeasurable (fun x => (Real.norm_eq_abs _).symm.trans_le (hBχ x))
    hχ0
  have I4 := integrableOn_mul_of_bounded hV.measurableSet (hc k).2.1 hTc hχV
    hχL.continuous.aestronglyMeasurable (fun x => (Real.norm_eq_abs _).symm.trans_le (hBχ x))
    hχ0
  have hp1 := (hu k).integral_lineDeriv_of_lipschitzWith hV hχL hχc hχV
  have hp2 := (hc k).integral_lineDeriv_of_lipschitzWith hV hχL hχc hχV
  have hLHS : ∫ y in O, u (S y) * coordinateDerivative k φ y =
      (∫ x in V, u x * D k x) +
        ∫ x in V, shearSlope i γ k (coordsExcept i x) * u x * D i x := by
    rw [← integral_add I1 I2, ← hcv]
    refine setIntegral_congr_ae hOo.measurableSet ?_
    filter_upwards [hae] with y hy _
    rw [hchain y hy, hπS]
    ring
  have hRHS : ∫ y in O, ((shearMatrix i γ y)ᵀ *ᵥ g (S y)) k * φ y =
      (∫ x in V, g x k * χ x) + ∫ x in V, shearSlope i γ k (coordsExcept i x) * g x i * χ x := by
    rw [← integral_add I3 I4, ← hcv]
    refine setIntegral_congr_fun hOo.measurableSet fun y _ => ?_
    rw [shearMatrix_transpose_mulVec_apply, hφχ y, hπS]
    ring
  show ∫ y in O, u (S y) * coordinateDerivative k φ y =
    -∫ y in O, ((shearMatrix i γ y)ᵀ *ᵥ g (S y)) k * φ y
  rw [hLHS, hRHS]
  simp only [hDdef] at hp1 hp2 ⊢
  rw [hp1, hp2]
  ring


/-! ## `W^{1,p}`, norms and averages -/

/-- `|DSᵀ w| ≤ (2 (1 + d L²))^{1/2} |w|` (Euclidean norms). -/
theorem euclideanNorm_shearMatrix_transpose_mulVec_le {i : Fin d}
    {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {L : ℝ≥0} (hγ : LipschitzWith L γ) (y w : Vec d) :
    euclideanNorm ((shearMatrix i γ y)ᵀ *ᵥ w) ≤
      Real.sqrt (2 * (1 + d * (L : ℝ) ^ 2)) * euclideanNorm w := by
  rw [euclideanNorm, euclideanNorm, ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt
    (euclideanSq_shearMatrix_transpose_mulVec_le
      (fun k => abs_shearSlope_le_of_lipschitzWith hγ k _) w)

/-- Measurability of the transported gradient `DSᵀ (g ∘ S)`. -/
theorem aestronglyMeasurable_shearGradient {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ}
    {L : ℝ≥0} (hγ : LipschitzWith L γ) (V : Set (Vec d)) {g : Vec d → Vec d}
    (hg : AEStronglyMeasurable g (volume.restrict V)) :
    AEStronglyMeasurable (fun y => (shearMatrix i γ y)ᵀ *ᵥ g (chartShear i γ y))
      (volume.restrict (chartShear i γ ⁻¹' V)) := by
  have hmp := (measurePreserving_chartShear (i := i) hγ.continuous.measurable
    ).restrict_preimage_emb (measurableEmbedding_chartShear hγ.continuous) V
  have hgm := hg.comp_measurePreserving hmp
  refine (AEMeasurable.of_eval (fun k => ?_)).aestronglyMeasurable
  have e : (fun y => ((shearMatrix i γ y)ᵀ *ᵥ g (chartShear i γ y)) k) = fun y =>
      g (chartShear i γ y) k + shearSlope i γ k (coordsExcept i y) * g (chartShear i γ y) i :=
    funext fun y => shearMatrix_transpose_mulVec_apply i γ y _ k
  rw [e]
  exact ((measurable_pi_apply k).comp_aemeasurable hgm.aemeasurable).add
    ((((measurable_shearSlope i γ k).comp (continuous_coordsExcept i).measurable
      ).aemeasurable).mul ((measurable_pi_apply i).comp_aemeasurable hgm.aemeasurable))

/-- **`W^{1,p}` under a Lipschitz shear**: `u ∈ W^{1,p}(V)` with weak gradient `g` gives
`u ∘ S ∈ W^{1,p}(S⁻¹(V))` with weak gradient `DSᵀ (g ∘ S)`. -/
theorem IsW1p.comp_chartShear {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {L : ℝ≥0}
    (hγ : LipschitzWith L γ) {V : Set (Vec d)} (hV : IsOpen V) {p : ℝ≥0∞} {u : Vec d → ℝ}
    {g : Vec d → Vec d} (hu : IsW1p V p u g) :
    IsW1p (chartShear i γ ⁻¹' V) p (fun y => u (chartShear i γ y))
      (fun y => (shearMatrix i γ y)ᵀ *ᵥ g (chartShear i γ y)) := by
  have hmp := (measurePreserving_chartShear (i := i) hγ.continuous.measurable
    ).restrict_preimage_emb (measurableEmbedding_chartShear hγ.continuous) V
  have hg := hu.2.1.comp_measurePreserving hmp
  refine ⟨hu.1.comp_measurePreserving hmp, hg.of_le_mul (c := 1 + L) ?_ ?_,
    hu.2.2.comp_chartShear_of_lipschitzWith hγ hV⟩
  · exact aestronglyMeasurable_shearGradient hγ V hu.2.1.aestronglyMeasurable
  · refine Eventually.of_forall fun y => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    set w := g (chartShear i γ y)
    rw [shearMatrix_transpose_mulVec_apply, Real.norm_eq_abs, Function.comp_apply]
    calc |w k + shearSlope i γ k (coordsExcept i y) * w i|
        ≤ |w k| + L * |w i| := (abs_add_le _ _).trans (add_le_add le_rfl (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_shearSlope_le_of_lipschitzWith hγ k _)
            (abs_nonneg _)))
      _ ≤ ‖w‖ + L * ‖w‖ := add_le_add (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm w k)
          (mul_le_mul_of_nonneg_left (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm w i)
            L.2)
      _ = (1 + L) * ‖w‖ := by ring

/-- The gradient bound in `L^p`: `‖DSᵀ (g ∘ S)‖_{L^p(S⁻¹V)} ≤ (2 (1 + d L²))^{1/2} ‖g‖_{L^p(V)}`
(Euclidean norms of the fields). -/
theorem eLpNorm_shearGradient_le {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {L : ℝ≥0}
    (hγ : LipschitzWith L γ) (V : Set (Vec d)) (p : ℝ≥0∞) {g : Vec d → Vec d}
    (hg : AEStronglyMeasurable g (volume.restrict V)) :
    eLpNorm (fun y => euclideanNorm ((shearMatrix i γ y)ᵀ *ᵥ g (chartShear i γ y))) p
        (volume.restrict (chartShear i γ ⁻¹' V)) ≤
      ENNReal.ofReal (Real.sqrt (2 * (1 + d * (L : ℝ) ^ 2))) *
        eLpNorm (fun x => euclideanNorm (g x)) p (volume.restrict V) := by
  have hmp := (measurePreserving_chartShear (i := i) hγ.continuous.measurable
    ).restrict_preimage_emb (measurableEmbedding_chartShear hγ.continuous) V
  have hgn : AEStronglyMeasurable (fun x => euclideanNorm (g x)) (volume.restrict V) :=
    (show Continuous fun x : Vec d => euclideanNorm x by
      unfold euclideanNorm euclideanSq dot; fun_prop).comp_aestronglyMeasurable hg
  rw [← eLpNorm_comp_measurePreserving hgn hmp]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ (Eventually.of_forall fun y => ?_) p
  · exact (show Continuous fun x : Vec d => euclideanNorm x by
      unfold euclideanNorm euclideanSq dot; fun_prop).comp_aestronglyMeasurable
      (aestronglyMeasurable_shearGradient hγ V hg)
  simp only [Real.norm_eq_abs, Function.comp_apply, abs_of_nonneg (Real.sqrt_nonneg _),
    euclideanNorm]
  exact euclideanNorm_shearMatrix_transpose_mulVec_le hγ y _

/-- **Averages and oscillations are transported exactly**: `(u ∘ S)_{S⁻¹V} = (u)_V` and
`‖u ∘ S − (u ∘ S)_{S⁻¹V}‖_{L^q(S⁻¹V)} = ‖u − (u)_V‖_{L^q(V)}`. -/
theorem eLpNorm_sub_setAverage_comp_chartShear {i : Fin d}
    {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} (hγ : Continuous γ) (V : Set (Vec d)) (q : ℝ≥0∞)
    {u : Vec d → ℝ} (hu : AEStronglyMeasurable u (volume.restrict V)) :
    eLpNorm (fun y => u (chartShear i γ y) - ⨍ z in chartShear i γ ⁻¹' V, u (chartShear i γ z)) q
        (volume.restrict (chartShear i γ ⁻¹' V)) =
      eLpNorm (fun x => u x - ⨍ z in V, u z) q (volume.restrict V) := by
  have hmp0 := measurePreserving_chartShear (i := i) hγ.measurable
  have hme := measurableEmbedding_chartShear (i := i) hγ
  have hmp := hmp0.restrict_preimage_emb hme V
  have havg : ⨍ z in chartShear i γ ⁻¹' V, u (chartShear i γ z) = ⨍ z in V, u z := by
    rw [setAverage_eq, setAverage_eq, measureReal_def, measureReal_def,
      volume_preimage_chartShear hγ V, hmp0.setIntegral_preimage_emb hme u V]
  rw [havg]
  exact eLpNorm_comp_measurePreserving (hu.sub aestronglyMeasurable_const) hmp

end QSH
