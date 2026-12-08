import QuantitativeStochasticHomogenization.AppB.C11FlatteningH2
import QuantitativeStochasticHomogenization.AppB.C11ChartCover
import QuantitativeStochasticHomogenization.AppB.HalfSpaceReflectionH2
import QuantitativeStochasticHomogenization.Ch03.Sec04.CutoffOpenSet
import QuantitativeStochasticHomogenization.Ch03.Sec03.WeakRestriction

/-!
# Proposition B.14 for `H²` on bounded `C^{1,1}` domains

Armstrong–Kuusi–Mourrat, Appendix B, Proposition B.14 (the extension theorem, cited from Stein,
Chapter VI) in the case `W^{2,2} = H²`, on a bounded `C^{1,1}` domain `U`, by the higher-order
reflection in charts.

Cover `∂U` by finitely many chart neighborhoods `P_j = Φ_j⁻¹(B_{r_j}(z_j))`, where `Φ_j` flattens
the boundary (`chartFlatten`), `z_j` lies on the plane `{y_i = 0}` and `B_{r_j}(z_j)` is a
Euclidean ball of the flat side; add an open `U₀` with compact closure in `U`, and take a smooth
partition of unity `ζ₀ + ∑_j ζ_j = 1` near `Ū` subordinate to `U₀, P_1, …`. With cutoffs `η_j`
equal to `1` on `tsupport ζ_j` and supported in `P_j`, the extension is

  `Ext u = ζ₀ u + ∑_j η_j · ((E (ζ_j u ∘ Ψ_j)) ∘ Φ_j)`,

where `Ψ_j = Φ_j⁻¹` and `E` is the reflection `halfSpaceExtension` across `{y_i = 0}`. It is
linear in `u` and is defined from `u` alone. On `U` it equals `ζ₀ u + ∑_j ζ_j u = u`; each piece is
in `H²` on an open set and vanishes near its boundary, hence is in `H²(ℝ^d)`.

* `HasWeakPartialDerivative.ae_eq`, `HasWeakGradient.ae_eq`: uniqueness of weak derivatives on an
  open set.
* `IsW2p.univ_of_forall_notMem_eq_zero`: a function of `W^{2,2}(O)`, `O` open, vanishing outside
  a compact subset of `O`, is in `W^{2,2}(ℝ^d)` with the same norm (derivatives extended by zero).
* `IsW2p.finset_sum`, `w2pNorm_finset_sum_le`: finite sums.
* `chartExtension`, `exists_isW2p_chartExtension`: the extension in one chart (flatten, reflect,
  come back, cut off), with an `H²(ℝ^d)` bound.
* `exists_c11ExtensionChart`: the chart neighborhood `Φ⁻¹(B_r(z))` at a boundary point.
* `proposition_B_14_H2_c11`: Proposition B.14 for `H²` on bounded `C^{1,1}` domains, with the
  conclusion of `proposition_B_14_H2_statement`. The hypothesis `2 ≤ d` is not needed.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Uniqueness of weak derivatives -/

/-- **Uniqueness of weak partial derivatives on open sets.** -/
theorem HasWeakPartialDerivative.ae_eq {U : Set (Vec d)} (hU : IsOpen U) {i : Fin d}
    {f g₁ g₂ : Vec d → ℝ} (H₁ : HasWeakPartialDerivative U i f g₁)
    (H₂ : HasWeakPartialDerivative U i f g₂) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ U → g₁ x = g₂ x := by
  have hloc : LocallyIntegrableOn (fun x => g₁ x - g₂ x) U volume := H₁.2.1.sub H₂.2.1
  have h0 := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun ψ hψ hψc hψU => by
    have htest : IsSpatialTest U ψ := ⟨hψ, hψc, hψU⟩
    have e1 := H₁.2.2 ψ htest
    have e2 := H₂.2.2 ψ htest
    have i1 : IntegrableOn (fun x => g₁ x * ψ x) U := integrableOn_mul_spatialTest H₁.2.1 htest
    have i2 : IntegrableOn (fun x => g₂ x * ψ x) U := integrableOn_mul_spatialTest H₂.2.1 htest
    have hsplit : ∫ x in U, g₁ x * ψ x = ∫ x in U, g₂ x * ψ x := by linarith
    have e0 : ∫ x, ψ x • (g₁ x - g₂ x) = ∫ x in U, (g₁ x - g₂ x) * ψ x := by
      rw [setIntegral_eq_integral_of_tsupport_subset hψU]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [smul_eq_mul]
      ring
    have e : ∫ x in U, (g₁ x - g₂ x) * ψ x = (∫ x in U, g₁ x * ψ x) - ∫ x in U, g₂ x * ψ x := by
      rw [← integral_sub i1 i2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      ring
    rw [e0, e, hsplit, sub_self]
  filter_upwards [h0] with x hx hxU
  linarith [hx hxU]

/-- **Uniqueness of weak gradients on open sets.** -/
theorem HasWeakGradient.ae_eq {U : Set (Vec d)} (hU : IsOpen U) {f : Vec d → ℝ}
    {g₁ g₂ : Vec d → Vec d} (H₁ : HasWeakGradient U f g₁) (H₂ : HasWeakGradient U f g₂) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ U → g₁ x = g₂ x := by
  filter_upwards [ae_all_iff.2 fun k => (H₁ k).ae_eq hU (H₂ k)] with x hx hxU
  funext k
  exact hx k hxU

private theorem hasWeakPartialDerivative_zero_ext (U : Set (Vec d)) (i : Fin d) :
    HasWeakPartialDerivative U i (fun _ => 0) (fun _ => 0) :=
  ⟨integrableOn_zero.locallyIntegrableOn, integrableOn_zero.locallyIntegrableOn, fun φ _ => by
    simp⟩

/-- The weak gradient of a function vanishing almost everywhere on an open set vanishes almost
everywhere there. -/
theorem HasWeakGradient.ae_eq_zero_of_ae_eq_zero {U : Set (Vec d)} (hU : IsOpen U)
    {f : Vec d → ℝ} {g : Vec d → Vec d} (h : HasWeakGradient U f g)
    (hf : f =ᵐ[volume.restrict U] fun _ => 0) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ U → g x = 0 :=
  HasWeakGradient.ae_eq (g₂ := fun _ => 0) hU (h.congr_ae hf EventuallyEq.rfl)
    (fun k => hasWeakPartialDerivative_zero_ext U k)

/-! ## Extension by zero -/

private theorem indicator_apply_eq (Q : Set (Vec d)) (G : Vec d → Vec d) (k : Fin d) :
    (fun x => Q.indicator G x k) = Q.indicator (fun x => G x k) := by
  funext x
  by_cases hx : x ∈ Q <;> simp [hx]

private theorem ae_restrict_gradient_eq_zero {Q K : Set (Vec d)} (hQ : IsOpen Q)
    (hK : IsCompact K) {f : Vec d → ℝ} {G : Vec d → Vec d} (h : HasWeakGradient Q f G)
    (hf0 : ∀ᵐ x ∂(volume.restrict Q), x ∉ K → f x = 0) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ Q \ K → G x = 0 := by
  have hQK : IsOpen (Q \ K) := hQ.sdiff hK.isClosed
  refine HasWeakGradient.ae_eq_zero_of_ae_eq_zero hQK (h.mono sdiff_subset) ?_
  have hle : volume.restrict (Q \ K) ≤ volume.restrict Q :=
    Measure.restrict_mono sdiff_subset le_rfl
  filter_upwards [ae_mono hle hf0, ae_restrict_mem hQK.measurableSet] with x hx hxm
  exact hx hxm.2

private theorem isW1p_univ_indicator {Q K : Set (Vec d)} (hQ : IsOpen Q) (hK : IsCompact K)
    (hKQ : K ⊆ Q) {f : Vec d → ℝ} {G : Vec d → Vec d} (h : IsW1p Q 2 f G)
    (hf0 : ∀ᵐ x ∂(volume.restrict Q), x ∉ K → f x = 0) :
    IsW1p Set.univ 2 (Q.indicator f) (Q.indicator G) := by
  have hQm := hQ.measurableSet
  have hG0 := ae_restrict_gradient_eq_zero hQ hK h.2.2 hf0
  obtain ⟨χ, hχ, -, hχQ, -, hχ1⟩ := exists_cutoff_of_isCompact hQ hK hKQ
  have hχK : ∀ x ∈ K, χ x = 1 := fun x hx => (hχ1 x hx).self_of_nhds
  have hfm : MemLp (Q.indicator f) 2 volume := (memLp_indicator_iff_restrict hQm).2 h.1
  have hGm : MemLp (Q.indicator G) 2 volume := (memLp_indicator_iff_restrict hQm).2 h.2.1
  refine ⟨by rw [Measure.restrict_univ]; exact hfm, by rw [Measure.restrict_univ]; exact hGm,
    fun i => ⟨(hfm.locallyIntegrable one_le_two).locallyIntegrableOn _,
    ((MemLp.eval hGm i).locallyIntegrable one_le_two).locallyIntegrableOn _, fun φ hφ => ?_⟩⟩
  show ∫ x in Set.univ, Q.indicator f x * coordinateDerivative i φ x =
    -(∫ x in Set.univ, Q.indicator G x i * φ x)
  have hχφ : IsSpatialTest Q (fun x => χ x * φ x) :=
    ⟨hχ.mul hφ.1, hφ.2.1.mul_left, tsupport_mul_subset_left.trans hχQ⟩
  have hw : ∫ x in Q, f x * coordinateDerivative i (fun y => χ y * φ y) x =
      -(∫ x in Q, G x i * (χ x * φ x)) := (h.2.2 i).2.2 _ hχφ
  have hd : ∀ x ∈ K, coordinateDerivative i (fun y => χ y * φ y) x =
      coordinateDerivative i φ x := fun x hx => by
    have hloc : (fun y => χ y * φ y) =ᶠ[𝓝 x] φ :=
      (hχ1 x hx).mono fun y hy => by
        show χ y * φ y = φ y
        rw [show χ y = 1 from hy, one_mul]
    simp only [coordinateDerivative]
    rw [hloc.fderiv_eq]
  have eB : ∫ x in Q, f x * coordinateDerivative i φ x =
      ∫ x in Q, f x * coordinateDerivative i (fun y => χ y * φ y) x := by
    refine integral_congr_ae ?_
    filter_upwards [hf0] with x hx
    by_cases hxK : x ∈ K
    · rw [hd x hxK]
    · rw [hx hxK, zero_mul, zero_mul]
  have eC : ∫ x in Q, G x i * (χ x * φ x) = ∫ x in Q, G x i * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hG0, ae_restrict_mem hQm] with x hx hxQ
    by_cases hxK : x ∈ K
    · rw [hχK x hxK, one_mul]
    · simp [hx ⟨hxQ, hxK⟩]
  have e1 : ∫ x in Set.univ, Q.indicator f x * coordinateDerivative i φ x =
      ∫ x in Q, f x * coordinateDerivative i φ x := by
    rw [Measure.restrict_univ, ← integral_indicator hQm]
    congr 1
    funext x
    by_cases hx : x ∈ Q <;> simp [hx]
  have e2 : ∫ x in Set.univ, Q.indicator G x i * φ x = ∫ x in Q, G x i * φ x := by
    rw [Measure.restrict_univ, ← integral_indicator hQm]
    congr 1
    funext x
    by_cases hx : x ∈ Q <;> simp [hx]
  rw [e1, e2, eB, hw, eC]

/-- **Extension by zero in `W^{2,2}`.** If `O` is open, `K ⊆ O` is compact and `f ∈ W^{2,2}(O)`
vanishes outside `K`, then `f ∈ W^{2,2}(ℝ^d)`, with its derivatives extended by zero outside `O`,
and the two norms agree. -/
theorem IsW2p.univ_of_forall_notMem_eq_zero {O K : Set (Vec d)} (hO : IsOpen O)
    (hK : IsCompact K) (hKO : K ⊆ O) {f : Vec d → ℝ} {G : Vec d → Vec d}
    {H : Fin d → Vec d → Vec d} (h : IsW2p O 2 f G H) (hf0 : ∀ x, x ∉ K → f x = 0) :
    IsW2p Set.univ 2 f (O.indicator G) (fun k => O.indicator (H k)) ∧
      w2pNorm Set.univ 2 f (O.indicator G) (fun k => O.indicator (H k)) = w2pNorm O 2 f G H := by
  have hOm := hO.measurableSet
  have hfO : O.indicator f = f := by
    funext x
    by_cases hx : x ∈ O
    · simp [hx]
    · rw [Set.indicator_of_notMem hx, hf0 x fun hxK => hx (hKO hxK)]
  have hf0' : ∀ᵐ x ∂(volume.restrict O), x ∉ K → f x = 0 := ae_of_all _ hf0
  have hG0 := ae_restrict_gradient_eq_zero hO hK h.1.2.2 hf0'
  have hGk : ∀ k, ∀ᵐ x ∂(volume.restrict O), x ∉ K → G x k = 0 := fun k => by
    filter_upwards [ae_restrict_of_ae hG0, ae_restrict_mem hOm] with x hx hxO hxK
    simp [hx ⟨hxO, hxK⟩]
  have h1 := isW1p_univ_indicator hO hK hKO h.1 hf0'
  rw [hfO] at h1
  refine ⟨⟨h1, fun k => ?_⟩, ?_⟩
  · have h2 := isW1p_univ_indicator hO hK hKO (h.2 k) (hGk k)
    rwa [← indicator_apply_eq O G k] at h2
  · have e0 : eLpNorm f 2 volume = eLpNorm f 2 (volume.restrict O) := by
      conv_lhs => rw [← hfO]
      exact eLpNorm_indicator_eq_eLpNorm_restrict hOm
    have e1 : ∀ k, eLpNorm (fun x => O.indicator G x k) 2 volume =
        eLpNorm (fun x => G x k) 2 (volume.restrict O) := fun k => by
      rw [indicator_apply_eq O G k]
      exact eLpNorm_indicator_eq_eLpNorm_restrict hOm
    have e2 : ∀ k j, eLpNorm (fun x => O.indicator (H k) x j) 2 volume =
        eLpNorm (fun x => H k x j) 2 (volume.restrict O) := fun k j => by
      rw [indicator_apply_eq O (H k) j]
      exact eLpNorm_indicator_eq_eLpNorm_restrict hOm
    simp only [w2pNorm, Measure.restrict_univ, e0, e1, e2]

/-! ## Finite sums -/

section Sums

variable {U : Set (Vec d)} {ι : Type*}

private theorem isW2p_zero (U : Set (Vec d)) (p : ℝ≥0∞) :
    IsW2p U p (fun _ => 0) (fun _ => 0) (fun _ _ => 0) :=
  ⟨⟨MemLp.zero', MemLp.zero', fun k => hasWeakPartialDerivative_zero_ext U k⟩,
    fun _ => ⟨MemLp.zero', MemLp.zero', fun k => hasWeakPartialDerivative_zero_ext U k⟩⟩

/-- A finite sum of functions of `W^{2,p}(U)`. -/
theorem IsW2p.finset_sum {p : ℝ≥0∞} (s : Finset ι) {f : ι → Vec d → ℝ}
    {G : ι → Vec d → Vec d} {H : ι → Fin d → Vec d → Vec d}
    (h : ∀ j ∈ s, IsW2p U p (f j) (G j) (H j)) :
    IsW2p U p (fun x => ∑ j ∈ s, f j x) (fun x => ∑ j ∈ s, G j x)
      (fun k x => ∑ j ∈ s, H j k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isW2p_zero U p
  | insert a s ha ih =>
    have h2 := (h a (Finset.mem_insert_self a s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine h2.congr_ae (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
      fun k => Eventually.of_forall fun x => ?_ <;> simp [Finset.sum_insert ha]

/-- Subadditivity of `w2pNorm` over finite sums. -/
theorem w2pNorm_finset_sum_le (s : Finset ι) (f : ι → Vec d → ℝ) (G : ι → Vec d → Vec d)
    (H : ι → Fin d → Vec d → Vec d) :
    w2pNorm U 2 (fun x => ∑ j ∈ s, f j x) (fun x => ∑ j ∈ s, G j x)
        (fun k x => ∑ j ∈ s, H j k x) ≤ ∑ j ∈ s, w2pNorm U 2 (f j) (G j) (H j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w2pNorm]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (w2pNorm_add_le one_le_two _ _ _ _ _ _).trans (add_le_add le_rfl ih)

end Sums

/-! ## The extension in one chart -/

private theorem continuous_euclideanNorm_ext : Continuous (euclideanNorm : Vec d → ℝ) := by
  have : Continuous fun v : Vec d => Real.sqrt (∑ k, v k * v k) :=
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun k _ =>
      (continuous_apply k).mul (continuous_apply k))
  exact this

private theorem isOpen_ball_ext (z : Vec d) (r : ℝ) : IsOpen (ball z r) :=
  isOpen_lt (continuous_euclideanNorm_ext.comp (continuous_id.sub continuous_const))
    continuous_const

private theorem ball_subset_metric_ball_ext (z : Vec d) (r : ℝ) :
    ball z r ⊆ Metric.ball z r := fun y hy => by
  rw [Metric.mem_ball, dist_eq_norm]
  refine lt_of_le_of_lt ?_ (show euclideanNorm (y - z) < r from hy)
  exact (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j =>
    norm_apply_le_euclideanNorm (y - z) j

/-- **The extension in one chart**: `η · ((E (v ∘ Ψ)) ∘ Φ)`, where `Φ` flattens the chart, `Ψ` is
its inverse and `E` is the reflection across `{y_i = 0}` (`halfSpaceExtension`). -/
def chartExtension (Q : Mat d) (i : Fin d) (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ)
    (η v : Vec d → ℝ) (x : Vec d) : ℝ :=
  η x * halfSpaceExtension i (fun y => v (chartUnflatten Q i γ y)) (chartFlatten Q i γ x)

section Chart

variable {Q : Mat d} {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ}

theorem chartExtension_mul_add (η ζ u v : Vec d → ℝ) (x : Vec d) :
    chartExtension Q i γ η (fun y => ζ y * (u y + v y)) x =
      chartExtension Q i γ η (fun y => ζ y * u y) x +
        chartExtension Q i γ η (fun y => ζ y * v y) x := by
  simp only [chartExtension, halfSpaceExtension, higherOrderReflection]
  split_ifs <;> ring

theorem chartExtension_mul_const_mul (η ζ u : Vec d → ℝ) (c : ℝ) (x : Vec d) :
    chartExtension Q i γ η (fun y => ζ y * (c * u y)) x =
      c * chartExtension Q i γ η (fun y => ζ y * u y) x := by
  simp only [chartExtension, halfSpaceExtension, higherOrderReflection]
  split_ifs <;> ring

/-- On the domain side of the chart the extension is `η v`. -/
theorem chartExtension_eq_of_mem (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {U P : Set (Vec d)}
    {η v : Vec d → ℝ} (hηP : tsupport η ⊆ P)
    (hUP : ∀ x ∈ P, x ∈ U → 0 < chartFlatten Q i γ x i) {x : Vec d} (hx : x ∈ U) :
    chartExtension Q i γ η v x = η x * v x := by
  by_cases hxP : x ∈ P
  · simp only [chartExtension, halfSpaceExtension]
    rw [higherOrderReflection_of_pos _ (hUP x hxP hx)]
    simp only [chartUnflatten_chartFlatten hQ]
  · rw [chartExtension, image_eq_zero_of_notMem_tsupport fun h => hxP (hηP h), zero_mul,
      zero_mul]

/-- **The extension in one chart is in `H²(ℝ^d)`.** Let `B_r(z)` be a Euclidean ball of the
flat side centered on the plane `{y_i = 0}`, with `P = Φ⁻¹(B_r(z))` the corresponding
neighborhood, on which `U` is the region `{(Φ x)_i > 0}`; let `η` be smooth with compact support
in `P`. Then for `v ∈ H²(U)` the function `chartExtension Q i γ η v` is in `H²(ℝ^d)`, its
derivatives vanish outside `P`, and its norm is at most `C ‖v‖_{H²(U)}` with `C` independent
of `v`. -/
theorem exists_isW2p_chartExtension {U : Set (Vec d)} (hU : IsOpen U)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {W : Set ({j : Fin d // j ≠ i} → ℝ)}
    (hW : IsOpen W) (hγ : ContDiffOn ℝ 1 γ W) {M L : ℝ≥0}
    (hM : ∀ k, ∀ p ∈ W, |shearSlope i γ k p| ≤ M)
    (hL : ∀ k, LipschitzOnWith L (shearSlope i γ k) W) {z : Vec d} (hz : z i = 0) {r : ℝ}
    (hzW : ball z r ⊆ chartFlatDomain i W)
    (hUP : ∀ x ∈ chartFlatten Q i γ ⁻¹' ball z r, x ∈ U ↔ 0 < chartFlatten Q i γ x i)
    {η : Vec d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηP : tsupport η ⊆ chartFlatten Q i γ ⁻¹' ball z r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Vec d → ℝ) (Dv : Vec d → Vec d) (D2v : Fin d → Vec d → Vec d),
      IsW2p U 2 v Dv D2v → ∃ (DE : Vec d → Vec d) (D2E : Fin d → Vec d → Vec d),
        IsW2p Set.univ 2 (chartExtension Q i γ η v) DE D2E ∧
        (∀ x, x ∉ chartFlatten Q i γ ⁻¹' ball z r → DE x = 0 ∧ ∀ k, D2E k x = 0) ∧
        w2pNorm Set.univ 2 (chartExtension Q i γ η v) DE D2E ≤
          ENNReal.ofReal C * w2pNorm U 2 v Dv D2v := by
  set P := chartFlatten Q i γ ⁻¹' ball z r
  have hball : IsOpen (ball z r) := isOpen_ball_ext z r
  have hPo : IsOpen P := isOpen_preimage_chartFlatten hW hγ.continuousOn hball hzW
  have hPW : P ⊆ chartDomain Q i W := preimage_chartFlatten_subset hzW
  obtain ⟨Cη, hCη, hηb⟩ := exists_w2pNorm_smooth_mul_le hη hηc
  have hC1 : (0 : ℝ) ≤ 1 + d ^ 2 * (1 + M) + d ^ 4 * (1 + M) ^ 2 + d ^ 3 * L := by positivity
  have hC2 : (0 : ℝ) ≤ 1 + d ^ 2 * (1 + M) + d ^ 4 * (1 + M) ^ 2 + d ^ 4 * L := by positivity
  refine ⟨Cη * ((1 + d ^ 2 * (1 + M) + d ^ 4 * (1 + M) ^ 2 + d ^ 4 * L) *
    (15 * (1 + d ^ 2 * (1 + M) + d ^ 4 * (1 + M) ^ 2 + d ^ 3 * L))), by positivity,
    fun v Dv D2v hv => ?_⟩
  -- transport to the flat side
  obtain ⟨D2w, hw, hwn⟩ := IsW2p.comp_chartUnflatten hQ hW hγ hM hL (hU.inter hPo)
    (inter_subset_right.trans hPW) (hv.mono inter_subset_left)
  have hsub : ball z r ∩ {y | 0 < y i} ⊆ chartUnflatten Q i γ ⁻¹' (U ∩ P) := fun y hy => by
    have hyP : chartUnflatten Q i γ y ∈ P := by
      show chartFlatten Q i γ (chartUnflatten Q i γ y) ∈ ball z r
      rw [chartFlatten_chartUnflatten hQ]
      exact hy.1
    refine Set.mem_preimage.2 (Set.mem_inter ((hUP _ hyP).2 ?_) hyP)
    rw [chartFlatten_chartUnflatten hQ]
    exact hy.2
  have hw' := hw.mono hsub
  -- reflect across the plane
  have he := isW2p_halfSpaceExtension hz hw'
  have hen := w2pNorm_halfSpaceExtension_le hz hw'
  -- come back to the physical side
  obtain ⟨D2f, hf, hfn⟩ := IsW2p.comp_chartFlatten hQ hW hγ hM hL hball hzW he
  -- cut off and extend by zero
  have hg := hf.smooth_mul hη hηc
  have hgn := hηb P 2 one_le_two _ _ _ hf
  obtain ⟨hG, hGn⟩ := IsW2p.univ_of_forall_notMem_eq_zero hPo
    (show IsCompact (tsupport η) from hηc) hηP hg fun x hx => by
      simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  refine ⟨_, _, hG, fun x hx => ⟨Set.indicator_of_notMem hx _,
    fun k => Set.indicator_of_notMem hx _⟩, hGn.le.trans ?_⟩
  have h3 := (w2pNorm_mono hsub _ _ _).trans (hwn.trans (mul_le_mul_of_nonneg_left
    (w2pNorm_mono (inter_subset_left : U ∩ P ⊆ U) v Dv D2v) zero_le))
  have h4 := hen.trans (mul_le_mul_of_nonneg_left h3 zero_le)
  have h5 := hfn.trans (mul_le_mul_of_nonneg_left h4 zero_le)
  refine hgn.trans ((mul_le_mul_of_nonneg_left h5 zero_le).trans (le_of_eq ?_))
  rw [ENNReal.ofReal_mul hCη, ENNReal.ofReal_mul hC2,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 15), ENNReal.ofReal_ofNat]
  ring

end Chart

/-! ## Chart neighborhoods at boundary points -/

/-- **A chart neighborhood at a boundary point** of a `C^{1,1}` domain: a flattening `Φ` with
slopes bounded by `M` and `L`-Lipschitz, a Euclidean ball `B_r(z)` of the flat side centered on
`{y_i = 0}` and inside the flat chart domain, such that on `P = Φ⁻¹(B_r(z))` the set `U` is
`{(Φ x)_i > 0}`; `P` contains the boundary point and is bounded. -/
theorem exists_c11ExtensionChart {U : Set (Vec d)} (hU : IsCkAlphaDomain 1 1 U) {x : Vec d}
    (hx : x ∈ frontier U) :
    ∃ (Q : Mat d) (i : Fin d) (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ)
      (W : Set ({j : Fin d // j ≠ i} → ℝ)) (M L : ℝ≥0) (z : Vec d) (r : ℝ),
      Q ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧ IsOpen W ∧ ContDiffOn ℝ 1 γ W ∧
      (∀ k, ∀ p ∈ W, |shearSlope i γ k p| ≤ M) ∧ (∀ k, LipschitzOnWith L (shearSlope i γ k) W) ∧
      z i = 0 ∧ ball z r ⊆ chartFlatDomain i W ∧
      (∀ y ∈ chartFlatten Q i γ ⁻¹' ball z r, y ∈ U ↔ 0 < chartFlatten Q i γ y i) ∧
      x ∈ chartFlatten Q i γ ⁻¹' ball z r ∧
      Bornology.IsBounded (chartFlatten Q i γ ⁻¹' ball z r) := by
  obtain ⟨M, L, ρ, Q, i, γ, W, hρ, hQ, hWo, hBW, hγa, -, hM, hL, hUB⟩ :=
    exists_c11ChartBall hU hx
  have hγ : ContDiffOn ℝ 1 γ W := by exact_mod_cast hγa.1
  have hBD : Metric.ball x ρ ⊆ chartDomain Q i W := fun y hy => hBW hy
  have hO : IsOpen (chartUnflatten Q i γ ⁻¹' Metric.ball x ρ) :=
    isOpen_preimage_chartUnflatten hQ hWo hγ.continuousOn Metric.isOpen_ball hBD
  have hzO : chartFlatten Q i γ x ∈ chartUnflatten Q i γ ⁻¹' Metric.ball x ρ := by
    rw [Set.mem_preimage, chartUnflatten_chartFlatten hQ]
    exact Metric.mem_ball_self hρ
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO _ hzO
  have hzr : ball (chartFlatten Q i γ x) r ⊆ chartUnflatten Q i γ ⁻¹' Metric.ball x ρ :=
    (ball_subset_metric_ball_ext _ r).trans hrO
  have hPB : chartFlatten Q i γ ⁻¹' ball (chartFlatten Q i γ x) r ⊆ Metric.ball x ρ :=
    fun y hy => by
      have h := hzr hy
      rwa [Set.mem_preimage, chartUnflatten_chartFlatten hQ] at h
  have hfr := chartFlatten_image_frontier_inter hU.1 Metric.isOpen_ball hQ hγ.continuousOn hBW hUB
  have hz : chartFlatten Q i γ x ∈ chartFlatten Q i γ '' (frontier U ∩ Metric.ball x ρ) :=
    ⟨x, ⟨hx, Metric.mem_ball_self hρ⟩, rfl⟩
  rw [hfr] at hz
  refine ⟨Q, i, γ, W, M, L, chartFlatten Q i γ x, r, hQ, hWo, hγ,
    fun k => abs_shearSlope_le_of_norm_fderiv_le hM k, fun k => lipschitzOnWith_shearSlope hL k,
    hz.2, hzr.trans (preimage_chartUnflatten_subset hQ hBD), fun y hy => ?_, ?_,
    Metric.isBounded_ball.subset hPB⟩
  · have hyB := hPB hy
    rw [chartFlatten_apply_self, sub_pos]
    constructor
    · intro hyU
      exact (hUB.subset ⟨hyU, hyB⟩).2
    · intro h
      exact (hUB.superset ⟨hyB, h⟩).1
  · show euclideanNorm (chartFlatten Q i γ x - chartFlatten Q i γ x) < r
    rw [sub_self]
    simpa [euclideanNorm, euclideanSq, dot] using hr

/-! ## Proposition B.14 for `H²` on `C^{1,1}` domains -/

private theorem euclideanNorm_lt_of_norm_lt {x : Vec d} {R : ℝ} (h : ‖x‖ < R) :
    euclideanNorm x < d * R + 1 := by
  have h2 : euclideanNorm x ≤ ∑ j, |x j| := euclideanNorm_le_sum_abs_apply x
  have h3 : ∑ j, |x j| ≤ ∑ _j : Fin d, ‖x‖ := Finset.sum_le_sum fun j _ => by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm x j
  have h4 : ∑ _j : Fin d, ‖x‖ = d * ‖x‖ := by simp
  have h5 : (d : ℝ) * ‖x‖ ≤ d * R := mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg d)
  linarith

/-- **Proposition B.14 for `H²` on bounded `C^{1,1}` domains** (the case `α = 2`, `p = 2`): the
conclusion of `proposition_B_14_H2_statement` for a bounded `C^{1,1}` domain `U`. There are `R`,
`C` and a linear operator `Ext` on functions such that every `u ∈ H²(U)` has `Ext u ∈ H²(ℝ^d)`,
equal to `u` on `U` with the same derivatives almost everywhere on `U`, vanishing with its
derivatives outside `B_R`, and `‖Ext u‖_{H²(ℝ^d)} ≤ C ‖u‖_{H²(U)}`. The proof is the
higher-order reflection in charts (see the module docstring); it does not use `2 ≤ d`. -/
theorem proposition_B_14_H2_c11 {U : Set (Vec d)} (hUb : Bornology.IsBounded U)
    (hU : IsCkAlphaDomain 1 1 U) :
    ∃ (R C : ℝ) (Ext : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ)), 0 ≤ C ∧
      ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
        IsW2p U 2 u Du D2u →
        ∃ (DΨ : Vec d → Vec d) (D2Ψ : Fin d → Vec d → Vec d),
          IsW2p Set.univ 2 (Ext u) DΨ D2Ψ ∧
          (∀ᵐ x ∂(volume.restrict U), Ext u x = u x ∧ DΨ x = Du x ∧ ∀ k, D2Ψ k x = D2u k x) ∧
          (∀ x, x ∉ originBall d R → Ext u x = 0 ∧ DΨ x = 0 ∧ ∀ k, D2Ψ k x = 0) ∧
          w2pNorm Set.univ 2 (Ext u) DΨ D2Ψ ≤ ENNReal.ofReal C * w2pNorm U 2 u Du D2u := by
  have hUo : IsOpen U := hU.1
  have hUm : MeasurableSet U := hUo.measurableSet
  have hK : IsCompact (frontier U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hUb.closure.subset frontier_subset_closure)
  -- chart neighborhoods at the boundary points
  choose Q i γ W M L z r hQ hW hγ hM hL hz hzW hUP hxP hPb using
    fun x : frontier U => exists_c11ExtensionChart hU x.2
  have hPo : ∀ x : frontier U, IsOpen (chartFlatten (Q x) (i x) (γ x) ⁻¹' ball (z x) (r x)) :=
    fun x => isOpen_preimage_chartFlatten (hW x) (hγ x).continuousOn (isOpen_ball_ext _ _)
      (hzW x)
  obtain ⟨t, hcov⟩ := hK.elim_nhds_subcover'
    (fun x hx => chartFlatten (Q ⟨x, hx⟩) (i ⟨x, hx⟩) (γ ⟨x, hx⟩) ⁻¹' ball (z ⟨x, hx⟩) (r ⟨x, hx⟩))
    fun x hx => (hPo ⟨x, hx⟩).mem_nhds (hxP ⟨x, hx⟩)
  set P : t → Set (Vec d) := fun j =>
    chartFlatten (Q j.1) (i j.1) (γ j.1) ⁻¹' ball (z j.1) (r j.1)
  have hcov' : frontier U ⊆ ⋃ j : t, P j := fun y hy => by
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcov hy)
    exact mem_iUnion.2 ⟨⟨x, hx⟩, hyx⟩
  have hVo : IsOpen (⋃ j : t, P j) := isOpen_iUnion fun j => hPo j.1
  -- the interior piece and the partition of unity
  obtain ⟨U₀, hU₀o, hcl, hcomp, hUU₀⟩ :=
    exists_isOpen_isCompact_closure_subset hUo hUb hVo hcov'
  set V : Option t → Set (Vec d) := fun o => Option.elim o U₀ P
  have hVo' : ∀ o, IsOpen (V o) := fun o => by
    cases o with
    | none => exact hU₀o
    | some j => exact hPo j.1
  have hKV : closure U ⊆ ⋃ o, V o := fun y hy => by
    by_cases hyU : y ∈ U
    · rcases hUU₀ hyU with h | h
      · exact mem_iUnion.2 ⟨none, h⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        exact mem_iUnion.2 ⟨some j, hj⟩
    · have hyfr : y ∈ frontier U := by rw [hUo.frontier_eq]; exact ⟨hy, hyU⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov' hyfr)
      exact mem_iUnion.2 ⟨some j, hj⟩
  obtain ⟨Z, δ, hδ, hZ, hZs, -, hZsum⟩ := exists_smooth_partition_of_isCompact
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hUb.closure) V hVo' hKV
  have hZc : ∀ o, HasCompactSupport (Z o) := fun o => by
    cases o with
    | none => exact hcomp.of_isClosed_subset (isClosed_tsupport _) ((hZs none).trans subset_closure)
    | some j =>
      exact (hPb j.1).isCompact_closure.of_isClosed_subset (isClosed_tsupport _)
        ((hZs (some j)).trans subset_closure)
  have hZ0U : tsupport (Z none) ⊆ U := (hZs none).trans (subset_closure.trans hcl)
  -- the cutoffs `η_j`
  choose η hη hηc hηP _ hη1 using fun j : t =>
    exists_cutoff_of_isCompact (hPo j.1) (show IsCompact (tsupport (Z (some j))) from hZc (some j))
      (hZs (some j))
  -- the constants
  choose Cc hCc hext using fun j : t => exists_isW2p_chartExtension hUo (hQ j.1) (hW j.1)
    (hγ j.1) (hM j.1) (hL j.1) (hz j.1) (hzW j.1) (hUP j.1) (hη j) (hηc j) (hηP j)
  choose Cz hCz hzb using fun o => exists_w2pNorm_smooth_mul_le (hZ o) (hZc o)
  -- the radius
  have hSb : Bornology.IsBounded (U ∪ ⋃ j : t, P j) :=
    hUb.union (Bornology.isBounded_iUnion.2 fun j => hPb j.1)
  obtain ⟨R₀, hR₀⟩ := hSb.subset_ball 0
  have hR : ∀ x, x ∉ originBall d (d * R₀ + 1) → x ∉ U ∧ ∀ j, x ∉ P j := fun x hx => by
    have hxS : x ∉ U ∪ ⋃ j : t, P j := fun hxS => hx (by
      have h := hR₀ hxS
      rw [Metric.mem_ball, dist_zero_right] at h
      exact euclideanNorm_lt_of_norm_lt h)
    exact ⟨fun h => hxS (Or.inl h), fun j h => hxS (Or.inr (mem_iUnion.2 ⟨j, h⟩))⟩
  -- the operator
  let Ext : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ) :=
    { toFun := fun u x => Z none x * u x +
        ∑ j : t, chartExtension (Q j.1) (i j.1) (γ j.1) (η j) (fun y => Z (some j) y * u y) x
      map_add' := fun u v => by
        funext x
        simp only [Pi.add_apply, chartExtension_mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c u => by
        funext x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, chartExtension_mul_const_mul,
          ← Finset.mul_sum]
        ring }
  have hExt : ∀ u, Ext u = fun x => Z none x * u x +
      ∑ j : t, chartExtension (Q j.1) (i j.1) (γ j.1) (η j) (fun y => Z (some j) y * u y) x :=
    fun u => rfl
  refine ⟨d * R₀ + 1, Cz none + ∑ j : t, Cc j * Cz (some j), Ext,
    add_nonneg (hCz none) (Finset.sum_nonneg fun j _ => mul_nonneg (hCc j) (hCz _)),
    fun u Du D2u hu => ?_⟩
  -- the interior piece in `H²(ℝ^d)`
  obtain ⟨h0, h0n⟩ := IsW2p.univ_of_forall_notMem_eq_zero hUo
    (show IsCompact (tsupport (Z none)) from hZc none) hZ0U (hu.smooth_mul (hZ none) (hZc none))
    fun x hx => by simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  -- the chart pieces
  choose DE D2E hE hEv hEn using fun j : t =>
    hext j _ _ _ (hu.smooth_mul (hZ (some j)) (hZc (some j)))
  have hS := IsW2p.finset_sum Finset.univ fun j _ => hE j
  have hT : IsW2p Set.univ 2 (Ext u) _ _ := h0.add hS
  refine ⟨_, _, hT, ?_, ?_, ?_⟩
  · -- agreement on `U`
    have hEq : ∀ x ∈ U, Ext u x = u x := fun x hx => by
      rw [hExt u]
      have hc : ∀ j : t, chartExtension (Q j.1) (i j.1) (γ j.1) (η j)
          (fun y => Z (some j) y * u y) x = Z (some j) x * u x := fun j => by
        rw [chartExtension_eq_of_mem (hQ j.1) (hηP j) (fun y hy => (hUP j.1 y hy).1) hx]
        by_cases hxs : x ∈ tsupport (Z (some j))
        · rw [(hη1 j x hxs).self_of_nhds, one_mul]
        · rw [image_eq_zero_of_notMem_tsupport hxs, zero_mul, mul_zero]
      simp only [hc]
      have hsum := hZsum x (Metric.self_subset_thickening hδ _ (subset_closure hx))
      rw [Fintype.sum_option] at hsum
      rw [← Finset.sum_mul, ← add_mul, hsum, one_mul]
    have hEqU : (Ext u : Vec d → ℝ) =ᵐ[volume.restrict U] u := ae_restrict_of_forall_mem hUm hEq
    have hD := HasWeakGradient.ae_eq hUo ((hT.1.2.2.mono (subset_univ U)).congr_ae hEqU
      EventuallyEq.rfl) hu.1.2.2
    have hDU := (ae_restrict_iff' hUm).2 hD
    have hD2 := fun k =>
      HasWeakGradient.ae_eq hUo (((hT.2 k).2.2.mono (subset_univ U)).congr_ae
        (hDU.mono fun x hx => congrFun hx k) EventuallyEq.rfl) (hu.2 k).2.2
    refine (ae_restrict_iff' hUm).2 ?_
    filter_upwards [hD, ae_all_iff.2 hD2] with x h1 h2 hxU
    exact ⟨hEq x hxU, h1 hxU, fun k => h2 k hxU⟩
  · -- vanishing outside the ball
    intro x hx
    obtain ⟨hxU, hxP⟩ := hR x hx
    have hz0 : Z none x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxU (hZ0U h)
    have hη0 : ∀ j, η j x = 0 := fun j => image_eq_zero_of_notMem_tsupport fun h => hxP j (hηP j h)
    refine ⟨?_, ?_, fun k => ?_⟩
    · rw [hExt u]
      simp only [chartExtension, hη0, zero_mul, hz0, Finset.sum_const_zero, add_zero]
    · simp only [Set.indicator_of_notMem hxU, fun j => (hEv j x (hxP j)).1, Finset.sum_const_zero,
        add_zero]
    · simp only [Set.indicator_of_notMem hxU, fun j => (hEv j x (hxP j)).2 k,
        Finset.sum_const_zero, add_zero]
  · -- the bound
    set N := w2pNorm U 2 u Du D2u
    have hb0 := hzb none U 2 one_le_two u Du D2u hu
    have hbj : ∀ j : t, w2pNorm Set.univ 2
        (chartExtension (Q j.1) (i j.1) (γ j.1) (η j) (fun y => Z (some j) y * u y))
        (DE j) (D2E j) ≤ ENNReal.ofReal (Cc j) * (ENNReal.ofReal (Cz (some j)) * N) := fun j =>
      (hEn j).trans (mul_le_mul_of_nonneg_left (hzb (some j) U 2 one_le_two u Du D2u hu) zero_le)
    rw [hExt u]
    refine (w2pNorm_add_le one_le_two _ _ _ _ _ _).trans
      ((add_le_add (h0n.trans_le hb0) ((w2pNorm_finset_sum_le Finset.univ _ _ _).trans
        (Finset.sum_le_sum fun j _ => hbj j))).trans (le_of_eq ?_))
    rw [ENNReal.ofReal_add (hCz none)
      (Finset.sum_nonneg fun j _ => mul_nonneg (hCc j) (hCz _)),
      ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (hCc j) (hCz _)), add_mul,
      Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_mul (hCc j), mul_assoc]

end QSH
