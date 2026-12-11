import QuantitativeStochasticHomogenization.AppB.SteinExtensionConvexDensity
import QuantitativeStochasticHomogenization.AppB.SteinExtensionConvexH2
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatSelectedFluxPotential
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoordinateNormBound
import QuantitativeStochasticHomogenization.Front.BallBasics

/-!
# Proposition B.14 on bounded convex domains: the closure

Armstrong–Kuusi–Mourrat, Appendix B, Proposition B.14 (AKM 28493-28505), the extension theorem,
cited from Stein, Chapter VI. Filled gap: the print gives no proof. Plan row X5, step 2 (the
closure step of rows X4/X5): Stein's operator `Ext` (`exists_steinExtension`) is bounded from the
smooth compactly supported functions, with the norm of `H²(U)`, to `H²(ℝ^d)`
(`exists_steinExt_isW2p`), and these functions are dense in `H²(U)`
(`exists_contDiff_w2pNorm_sub_lt_of_convex`). So for `u ∈ H²(U)` and smooth `φ_n → u` in `H²(U)`,
the derivatives of `Ext φ_n` converge in `L²(ℝ^d)`, `Ext φ_n → Ext u` in `L²(ℝ^d)`, and the limits
are the weak derivatives of `Ext u`.

* `opNorm_le_sum_norm_apply_single`, `steinH2Energy_le_w2pNorm_sq`: the energy `steinH2Energy`
  (operator norms of `Dφ` and `D²φ`) is at most the square of the norm (B.1) `w2pNorm`
  (coordinate derivatives).
* `exists_steinExt_eLpNorm_le`: the `L²` norms of the derivatives of `Ext φ` are bounded by
  `K ‖φ‖_{H²(U)}`, for `φ ∈ C²` with compact support.
* `steinExt_sub`, `exists_steinExt_sub_eLpNorm_le`: linearity, and the bound of the differences
  by the distances of `φ` and `ψ` to `u` in `H²(U)`.
* `aestronglyMeasurable_steinPre`, `exists_eLpNorm_steinPre_le`: `S u ∈ L²(ℝ^d)` with
  `‖S u‖_{L²(ℝ^d)} ≤ K ‖u‖_{L²(U)}`.
* `proposition_B_14_H2_convex`: the conclusion of `proposition_B_14_H2_statement` on a bounded
  convex open nonempty `U`; `proposition_B_14_H2`: the statement, with
  `proposition_B_14_H2_c11` for the `C^{1,1}` case.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Norms -/

private theorem eLpNorm_two_sq_eq_b14 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → ℝ} (hF : AEStronglyMeasurable F μ) :
    eLpNorm F 2 μ ^ 2 = ∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂μ := by
  have h : eLpNorm F 2 μ = (∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂μ) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hF,
      ENNReal.toReal_ofNat]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [h, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem lintegral_ofReal_sq_le_sq_sum_b14 {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {F : α → ℝ} {g : ι → α → ℝ}
    (hg : ∀ i, AEStronglyMeasurable (g i) μ) (hF : ∀ x, |F x| ≤ ∑ i ∈ s, ‖g i x‖) :
    ∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂μ ≤ (∑ i ∈ s, eLpNorm (g i) 2 μ) ^ 2 := by
  set S : α → ℝ := ∑ i ∈ s, fun x => ‖g i x‖ with hS
  have hSx : ∀ x, S x = ∑ i ∈ s, ‖g i x‖ := fun x => by rw [hS, Finset.sum_apply]
  have hSm : AEStronglyMeasurable S μ := by
    rw [hS]
    exact Finset.aestronglyMeasurable_sum s fun i _ => (hg i).norm
  calc ∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (S x ^ 2) ∂μ :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (by
          rw [← sq_abs (F x), hSx]
          exact pow_le_pow_left₀ (abs_nonneg _) (hF x) 2)
    _ = eLpNorm S 2 μ ^ 2 := (eLpNorm_two_sq_eq_b14 hSm).symm
    _ ≤ (∑ i ∈ s, eLpNorm (fun x => ‖g i x‖) 2 μ) ^ 2 := by
        gcongr
        exact eLpNorm_sum_le one_le_two
    _ = (∑ i ∈ s, eLpNorm (g i) 2 μ) ^ 2 := by
        congr 1
        exact Finset.sum_congr rfl fun i _ => eLpNorm_norm _ (hg i)

/-- A continuous linear map on `ℝ^d` (sup norm) has operator norm at most the sum of the norms of
its values on the coordinate vectors. -/
theorem opNorm_le_sum_norm_apply_single {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Vec d →L[ℝ] F) : ‖L‖ ≤ ∑ k, ‖L (Pi.single k 1)‖ := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun k _ => norm_nonneg _) fun v => ?_
  have hv : v = ∑ k, v k • (Pi.single k 1 : Vec d) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc ‖L v‖ = ‖∑ k, v k • L (Pi.single k 1)‖ := by
        conv_lhs => rw [hv]
        rw [map_sum]
        simp only [map_smul]
    _ ≤ ∑ k, ‖v k • L (Pi.single k 1)‖ := norm_sum_le _ _
    _ ≤ ∑ k, ‖v‖ * ‖L (Pi.single k 1)‖ := Finset.sum_le_sum fun k _ => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (norm_le_pi_norm v k) (norm_nonneg _)
    _ = (∑ k, ‖L (Pi.single k 1)‖) * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]

private theorem sq_add_sq_add_sq_le_b14 (a b c : ℝ≥0∞) :
    a ^ 2 + b ^ 2 + c ^ 2 ≤ (a + b + c) ^ 2 := by
  have h : ∀ x y : ℝ≥0∞, x ^ 2 + y ^ 2 ≤ (x + y) ^ 2 := fun x y => by
    rw [add_sq]
    exact add_le_add (le_add_right le_rfl) le_rfl
  exact (add_le_add (h a b) le_rfl).trans (h _ _)

/-- **The energy of `exists_steinExt_isW2p` and the norm (B.1)**: for `φ ∈ C²`,
`∫_U (φ² + ‖Dφ‖² + ‖D²φ‖²) ≤ ‖φ‖²_{H²(U)}`. The operator norms of `Dφ` and `D²φ` are at most
the sums of the absolute values of the coordinate derivatives
(`opNorm_le_sum_norm_apply_single`), and Minkowski's inequality applies to these sums. -/
theorem steinH2Energy_le_w2pNorm_sq (U : Set (Vec d)) {φ : Vec d → ℝ} (hφ : ContDiff ℝ 2 φ) :
    steinH2Energy U φ ≤ w2pNorm U 2 φ (gradient φ) (smoothHess φ) ^ 2 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (m := 1) (by norm_num)
  have hc1 : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
  have hc2 : Continuous (fderiv ℝ (fderiv ℝ φ)) := h1.continuous_fderiv (by norm_num)
  have hHe : ∀ k j x, smoothHess φ k x j =
      fderiv ℝ (fderiv ℝ φ) x (Pi.single j 1) (Pi.single k 1) := fun k j x => by
    show fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single k 1)) x (Pi.single j 1) = _
    rw [fderiv_clm_apply ((h1.differentiable (by norm_num)) x) (differentiableAt_const _)]
    simp
  have hGm : ∀ k, AEStronglyMeasurable (fun x => gradient φ x k) (volume.restrict U) :=
    fun k => (hc1.clm_apply continuous_const).aestronglyMeasurable
  have hHm : ∀ p : Fin d × Fin d,
      AEStronglyMeasurable (fun x => smoothHess φ p.1 x p.2) (volume.restrict U) := fun p => by
    have hc : Continuous fun x => fderiv ℝ (fderiv ℝ φ) x (Pi.single p.2 1) (Pi.single p.1 1) :=
      (hc2.clm_apply continuous_const).clm_apply continuous_const
    simp only [hHe]
    exact hc.aestronglyMeasurable
  have T1 : ∫⁻ y in U, ENNReal.ofReal (φ y ^ 2) = eLpNorm φ 2 (volume.restrict U) ^ 2 :=
    (eLpNorm_two_sq_eq_b14 hφ.continuous.aestronglyMeasurable).symm
  have T2 : ∫⁻ y in U, ENNReal.ofReal (‖fderiv ℝ φ y‖ ^ 2) ≤
      (∑ k, eLpNorm (fun x => gradient φ x k) 2 (volume.restrict U)) ^ 2 :=
    lintegral_ofReal_sq_le_sq_sum_b14 Finset.univ hGm fun x => by
      rw [abs_norm]
      exact opNorm_le_sum_norm_apply_single _
  have T3 : ∫⁻ y in U, ENNReal.ofReal (‖fderiv ℝ (fderiv ℝ φ) y‖ ^ 2) ≤
      (∑ k, ∑ j, eLpNorm (fun x => smoothHess φ k x j) 2 (volume.restrict U)) ^ 2 := by
    have h := lintegral_ofReal_sq_le_sq_sum_b14 (μ := volume.restrict U)
      (Finset.univ ×ˢ Finset.univ) (F := fun y => ‖fderiv ℝ (fderiv ℝ φ) y‖) hHm fun x => by
        refine (abs_norm (fderiv ℝ (fderiv ℝ φ) x)).trans_le ?_
        rw [Finset.sum_product]
        calc ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ ∑ j, ‖fderiv ℝ (fderiv ℝ φ) x (Pi.single j 1)‖ :=
              opNorm_le_sum_norm_apply_single _
          _ ≤ ∑ j, ∑ k, ‖fderiv ℝ (fderiv ℝ φ) x (Pi.single j 1) (Pi.single k 1)‖ :=
              Finset.sum_le_sum fun j _ => opNorm_le_sum_norm_apply_single _
          _ = ∑ k, ∑ j, ‖smoothHess φ k x j‖ := by
              rw [Finset.sum_comm]
              simp only [hHe]
    rwa [Finset.sum_product] at h
  unfold steinH2Energy w2pNorm
  rw [T1]
  calc _ ≤ eLpNorm φ 2 (volume.restrict U) ^ 2 +
        (∑ k, eLpNorm (fun x => gradient φ x k) 2 (volume.restrict U)) ^ 2 +
        (∑ k, ∑ j, eLpNorm (fun x => smoothHess φ k x j) 2 (volume.restrict U)) ^ 2 := by
        gcongr
    _ ≤ _ := sq_add_sq_add_sq_le_b14 _ _ _

/-! ## The bound on smooth functions -/

variable {U : Set (Vec d)} {a : Vec d} {r : ℝ}

/-- **Stein's extension is bounded on smooth functions for the norm (B.1)**: with `K = √C`,
`C` of `exists_steinExt_isW2p`, the first and second derivatives of `E = steinExt θ φ` satisfy
`‖∂_k E‖_{L²(ℝ^d)}, ‖∂_j ∂_k E‖_{L²(ℝ^d)} ≤ K ‖φ‖_{H²(U)}` for `φ ∈ C²` with compact support. -/
theorem exists_steinExt_eLpNorm_le (hU : Convex ℝ U) (hUo : IsOpen U) (hne : U.Nonempty)
    (hr : 0 < r) (ha : ball a r ⊆ U) {R₀ : ℝ} (hR : U ⊆ ball a R₀) {θ : Vec d → ℝ}
    (hθ : ContDiff ℝ 2 θ) (hθ1 : EqOn θ 1 (closure U))
    (hθ0 : EqOn θ 0 {x | r / 16 ≤ euclideanInfDist U x}) (hθI : ∀ x, θ x ∈ Icc (0 : ℝ) 1)
    (hθs : HasCompactSupport θ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ φ : Vec d → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      IsW2p univ 2 (steinExt U a r θ φ) (steinExtGrad U a r θ φ) (steinExtHess U a r θ φ) ∧
      (∀ x ∈ U, steinExtGrad U a r θ φ x = gradient φ x ∧
        ∀ k, steinExtHess U a r θ φ k x = smoothHess φ k x) ∧
      (∀ k, eLpNorm (fun x => steinExtGrad U a r θ φ x k) 2 volume ≤
        ENNReal.ofReal K * w2pNorm U 2 φ (gradient φ) (smoothHess φ)) ∧
      ∀ k j, eLpNorm (fun x => steinExtHess U a r θ φ k x j) 2 volume ≤
        ENNReal.ofReal K * w2pNorm U 2 φ (gradient φ) (smoothHess φ) := by
  obtain ⟨C, hC, hE⟩ := exists_steinExt_isW2p hU hUo hne hr ha hR hθ hθ1 hθ0 hθI hθs
  refine ⟨Real.sqrt C, Real.sqrt_nonneg C, fun φ hφ hφs => ?_⟩
  obtain ⟨M₀, hM₀⟩ := hφ.continuous.bounded_above_of_compact_support hφs
  obtain ⟨M₁, hM₁⟩ :=
    (hφ.continuous_fderiv (by norm_num)).bounded_above_of_compact_support (hφs.fderiv (𝕜 := ℝ))
  obtain ⟨M, hM⟩ := ((hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv
    (by norm_num)).bounded_above_of_compact_support ((hφs.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  obtain ⟨hW, hid, -, hg, hh⟩ := hE φ hφ M₀ M₁ M (fun y => by
    rw [← Real.norm_eq_abs]
    exact hM₀ y) hM₁ hM
  have hsq : ENNReal.ofReal C * steinH2Energy U φ ≤
      (ENNReal.ofReal (Real.sqrt C) * w2pNorm U 2 φ (gradient φ) (smoothHess φ)) ^ 2 := by
    rw [mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg C), Real.sq_sqrt hC]
    exact mul_le_mul_right (steinH2Energy_le_w2pNorm_sq U hφ) _
  have hconv : ∀ f : Vec d → ℝ, AEStronglyMeasurable f volume →
      ∫⁻ x, ENNReal.ofReal (f x ^ 2) ≤ ENNReal.ofReal C * steinH2Energy U φ →
      eLpNorm f 2 volume ≤
        ENNReal.ofReal (Real.sqrt C) * w2pNorm U 2 φ (gradient φ) (smoothHess φ) :=
    fun f hf h => by
      rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, eLpNorm_two_sq_eq_b14 hf]
      exact h.trans hsq
  have hGm : MemLp (steinExtGrad U a r θ φ) 2 volume := by
    simpa only [Measure.restrict_univ] using hW.1.2.1
  have hHm : ∀ k, MemLp (steinExtHess U a r θ φ k) 2 volume := fun k => by
    simpa only [Measure.restrict_univ] using (hW.2 k).2.1
  refine ⟨hW, fun x hx => ⟨(hid x hx).2.1, (hid x hx).2.2⟩, fun k => ?_, fun k j => ?_⟩
  · exact hconv _ (hGm.eval k).aestronglyMeasurable (hg k)
  · exact hconv _ ((hHm k).eval j).aestronglyMeasurable (hh k j)

/-! ## Linearity -/

/-- `E = θ W` is linear on the functions integrable on `U`: on `Ū` it is `θ u`, and outside `Ū`,
where `θ ≠ 0` forces `δ ≤ r/8`, Stein's combination is linear (`steinRaw_add`). -/
theorem steinExt_sub (hU : Convex ℝ U) (hUo : IsOpen U) (hne : U.Nonempty) (hr : 0 < r)
    (ha : ball a r ⊆ U) {θ : Vec d → ℝ} (hθ : ∀ x, θ x ≠ 0 → euclideanInfDist U x ≤ r / 8)
    {φ ψ : Vec d → ℝ} (hφ : IntegrableOn φ U) (hψ : IntegrableOn ψ U) :
    steinExt U a r θ (φ - ψ) = fun x => steinExt U a r θ φ x - steinExt U a r θ ψ x := by
  funext x
  simp only [steinExt, steinGlue]
  split_ifs with hx
  · simp only [Pi.sub_apply]
    ring
  · by_cases hθx : θ x = 0
    · rw [hθx]
      ring
    · have h := steinRaw_add hU hUo hne hr ha hx (hθ x hθx)
        (hφ.sub hψ : IntegrableOn (φ - ψ) U) hψ
      rw [sub_add_cancel] at h
      rw [h]
      ring

private theorem gradient_sub_b14 {φ ψ : Vec d → ℝ} (hφ : Differentiable ℝ φ)
    (hψ : Differentiable ℝ ψ) : gradient (φ - ψ) = fun x => gradient φ x - gradient ψ x := by
  funext x k
  show fderiv ℝ (φ - ψ) x (unitVector k) =
    fderiv ℝ φ x (unitVector k) - fderiv ℝ ψ x (unitVector k)
  rw [fderiv_sub (hφ x) (hψ x), _root_.sub_apply]

private theorem smoothHess_sub_b14 {φ ψ : Vec d → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hψ : ContDiff ℝ 2 ψ) :
    smoothHess (φ - ψ) = fun k x => smoothHess φ k x - smoothHess ψ k x := by
  have hd : ∀ {f : Vec d → ℝ}, ContDiff ℝ 2 f → ∀ k,
      Differentiable ℝ (coordinateDerivative k f) := fun hf k =>
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      (by norm_num)
  have hc : ∀ k, coordinateDerivative k (φ - ψ) =
      coordinateDerivative k φ - coordinateDerivative k ψ := fun k => by
    funext y
    show fderiv ℝ (φ - ψ) y (unitVector k) =
      fderiv ℝ φ y (unitVector k) - fderiv ℝ ψ y (unitVector k)
    rw [fderiv_sub (hφ.differentiable (by norm_num) y) (hψ.differentiable (by norm_num) y),
      _root_.sub_apply]
  funext k x j
  show fderiv ℝ (coordinateDerivative k (φ - ψ)) x (unitVector j) =
    fderiv ℝ (coordinateDerivative k φ) x (unitVector j) -
      fderiv ℝ (coordinateDerivative k ψ) x (unitVector j)
  rw [hc k, fderiv_sub (hd hφ k x) (hd hψ k x), _root_.sub_apply]

private theorem w2pNorm_sub_comm_b14 (U : Set (Vec d)) (f g : Vec d → ℝ) (F G : Vec d → Vec d)
    (P Q : Fin d → Vec d → Vec d) :
    w2pNorm U 2 (fun x => f x - g x) (fun x => F x - G x) (fun k x => P k x - Q k x) =
      w2pNorm U 2 (fun x => g x - f x) (fun x => G x - F x) (fun k x => Q k x - P k x) := by
  have h : ∀ h₁ h₂ : Vec d → ℝ, eLpNorm (fun x => h₁ x - h₂ x) 2 (volume.restrict U) =
      eLpNorm (fun x => h₂ x - h₁ x) 2 (volume.restrict U) := fun h₁ h₂ => by
    rw [← eLpNorm_neg]
    congr 1
    funext x
    simp
  unfold w2pNorm
  simp only [Pi.sub_apply]
  rw [h f g, Finset.sum_congr rfl fun k _ => h (fun x => F x k) (fun x => G x k),
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
      h (fun x => P k x j) (fun x => Q k x j)]

/-- **The differences**: for `φ, ψ ∈ C²` with compact support, the derivatives of
`Ext φ - Ext ψ = Ext (φ - ψ)` are bounded in `L²(ℝ^d)` by `K` times the sum of the distances of
`φ` and `ψ` to `u` in `H²(U)`. -/
theorem exists_steinExt_sub_eLpNorm_le (hU : Convex ℝ U) (hUo : IsOpen U) (hne : U.Nonempty)
    (hr : 0 < r) (ha : ball a r ⊆ U) {R₀ : ℝ} (hR : U ⊆ ball a R₀) {θ : Vec d → ℝ}
    (hθ : ContDiff ℝ 2 θ) (hθ1 : EqOn θ 1 (closure U))
    (hθ0 : EqOn θ 0 {x | r / 16 ≤ euclideanInfDist U x}) (hθI : ∀ x, θ x ∈ Icc (0 : ℝ) 1)
    (hθs : HasCompactSupport θ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ φ ψ : Vec d → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      ContDiff ℝ 2 ψ → HasCompactSupport ψ → ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d)
      (D2u : Fin d → Vec d → Vec d),
      (∀ k, eLpNorm (fun x => steinExtGrad U a r θ φ x k - steinExtGrad U a r θ ψ x k) 2
          volume ≤ ENNReal.ofReal K *
        (w2pNorm U 2 (fun x => φ x - u x) (fun x => gradient φ x - Du x)
            (fun k x => smoothHess φ k x - D2u k x) +
          w2pNorm U 2 (fun x => ψ x - u x) (fun x => gradient ψ x - Du x)
            (fun k x => smoothHess ψ k x - D2u k x))) ∧
      ∀ k j, eLpNorm (fun x => steinExtHess U a r θ φ k x j - steinExtHess U a r θ ψ k x j) 2
          volume ≤ ENNReal.ofReal K *
        (w2pNorm U 2 (fun x => φ x - u x) (fun x => gradient φ x - Du x)
            (fun k x => smoothHess φ k x - D2u k x) +
          w2pNorm U 2 (fun x => ψ x - u x) (fun x => gradient ψ x - Du x)
            (fun k x => smoothHess ψ k x - D2u k x)) := by
  obtain ⟨K, hK, hB⟩ := exists_steinExt_eLpNorm_le hU hUo hne hr ha hR hθ hθ1 hθ0 hθI hθs
  refine ⟨K, hK, fun φ ψ hφ hφs hψ hψs u Du D2u => ?_⟩
  have hθ8 : ∀ x, θ x ≠ 0 → euclideanInfDist U x ≤ r / 8 := fun x hx => by
    by_contra h
    exact hx (hθ0 (show r / 16 ≤ euclideanInfDist U x by push Not at h; linarith))
  have hφi : IntegrableOn φ U := (hφ.continuous.integrable_of_hasCompactSupport hφs).integrableOn
  have hψi : IntegrableOn ψ U := (hψ.continuous.integrable_of_hasCompactSupport hψs).integrableOn
  obtain ⟨hWd, -, hgd, hhd⟩ := hB (φ - ψ) (hφ.sub hψ) (hφs.sub hψs)
  obtain ⟨hWφ, -, -, -⟩ := hB φ hφ hφs
  obtain ⟨hWψ, -, -, -⟩ := hB ψ hψ hψs
  have hsub := hWφ.sub hWψ
  rw [steinExt_sub hU hUo hne hr ha hθ8 hφi hψi] at hWd
  have hG := HasWeakGradient.ae_eq isOpen_univ hWd.1.2.2 hsub.1.2.2
  have hH := fun k => IsW2p.ae_eq_hessian isOpen_univ hWd hsub EventuallyEq.rfl k
  simp only [Measure.restrict_univ] at hH
  have hw : w2pNorm U 2 (φ - ψ) (gradient (φ - ψ)) (smoothHess (φ - ψ)) ≤
      w2pNorm U 2 (fun x => φ x - u x) (fun x => gradient φ x - Du x)
          (fun k x => smoothHess φ k x - D2u k x) +
        w2pNorm U 2 (fun x => ψ x - u x) (fun x => gradient ψ x - Du x)
          (fun k x => smoothHess ψ k x - D2u k x) := by
    rw [gradient_sub_b14 (hφ.differentiable (by norm_num)) (hψ.differentiable (by norm_num)),
      smoothHess_sub_b14 hφ hψ, ← w2pNorm_sub_comm_b14 U u ψ Du (gradient ψ) D2u (smoothHess ψ)]
    exact w2pNorm_sub_le_add U φ u ψ (gradient φ) Du (gradient ψ) (smoothHess φ) D2u
      (smoothHess ψ)
  refine ⟨fun k => ?_, fun k j => ?_⟩
  · calc eLpNorm (fun x => steinExtGrad U a r θ φ x k - steinExtGrad U a r θ ψ x k) 2 volume
          = eLpNorm (fun x => steinExtGrad U a r θ (φ - ψ) x k) 2 volume :=
            eLpNorm_congr_ae (by
              filter_upwards [hG] with x hx
              simp [hx (mem_univ x)])
      _ ≤ _ := hgd k
      _ ≤ _ := mul_le_mul_right hw _
  · calc eLpNorm (fun x => steinExtHess U a r θ φ k x j - steinExtHess U a r θ ψ k x j) 2 volume
          = eLpNorm (fun x => steinExtHess U a r θ (φ - ψ) k x j) 2 volume :=
            eLpNorm_congr_ae (by
              filter_upwards [hH k] with x hx
              simp [hx])
      _ ≤ _ := hhd k j
      _ ≤ _ := mul_le_mul_right hw _

/-! ## The operator `S` on `L²(U)` -/

/-- `S u` is almost everywhere strongly measurable when `u` is so on `U`: it agrees almost
everywhere with `S` of a measurable representative (`steinAvg_congr_ae`). -/
theorem aestronglyMeasurable_steinPre (hU : Convex ℝ U) (hUo : IsOpen U) (hne : U.Nonempty)
    (hr : 0 < r) (ha : ball a r ⊆ U) {θ : Vec d → ℝ} (hθc : Continuous θ)
    (hθ : ∀ x, θ x ≠ 0 → euclideanInfDist U x ≤ r / 8) {u : Vec d → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict U)) :
    AEStronglyMeasurable (steinPre U a r θ u) volume := by
  set v := hu.mk u with hvdef
  have hvm : Measurable v := hu.stronglyMeasurable_mk.measurable
  have huv : u =ᵐ[volume.restrict U] v := hu.ae_eq_mk
  have hUm := hUo.measurableSet
  have hm : Measurable (steinPre U a r θ v) := by
    have hraw : Measurable (steinRaw U a r v) :=
      ((measurable_steinAvg U a r 1 hvm).const_mul 2).sub (measurable_steinAvg U a r 2 hvm)
    exact (hvm.indicator hUm).add
      ((hθc.measurable.mul hraw).indicator isClosed_closure.isOpen_compl.measurableSet)
  refine hm.aestronglyMeasurable.congr ?_
  have hU' : ∀ᵐ y ∂volume, y ∈ U → u y = v y := (ae_restrict_iff' hUm).1 huv
  filter_upwards [hU'] with x hx
  by_cases hxU : x ∈ U
  · rw [steinPre_of_mem hxU, steinPre_of_mem hxU, hx hxU]
  · by_cases hxc : x ∈ closure U
    · have hxc' : x ∉ (closure U)ᶜ := fun h => h hxc
      simp only [steinPre, Pi.add_apply, Set.indicator_of_notMem hxU,
        Set.indicator_of_notMem hxc', add_zero]
    · rw [steinPre_of_notMem_closure hxc, steinPre_of_notMem_closure hxc]
      by_cases hθx : θ x = 0
      · rw [hθx, zero_mul, zero_mul]
      · have hT : x ∈ steinRegion U r := ⟨hxc, hθ x hθx⟩
        rw [steinRaw, steinRaw,
          steinAvg_congr_ae hU hUo hne hr ha hT le_rfl one_le_two huv.symm,
          steinAvg_congr_ae hU hUo hne hr ha hT one_le_two le_rfl huv.symm]

/-- **The `L²` bound of `S`**: `‖S u‖_{L²(ℝ^d)} ≤ K ‖u‖_{L²(U)}`, from `S u = u` on `U`,
`|S u| ≤ |2 A_1 u - A_2 u|` on `{x ∉ Ū, δ(x) ≤ r/8}`, `S u = 0` where `δ > r/8` and the
`L²` bound `exists_lintegral_steinRegion_sq_steinRaw_le`. -/
theorem exists_eLpNorm_steinPre_le (hU : Convex ℝ U) (hUo : IsOpen U) (hne : U.Nonempty)
    (hr : 0 < r) (ha : ball a r ⊆ U) {R₀ : ℝ} (hR : U ⊆ ball a R₀) {θ : Vec d → ℝ}
    (hθc : Continuous θ) (hθI : ∀ x, θ x ∈ Icc (0 : ℝ) 1)
    (hθ : ∀ x, θ x ≠ 0 → euclideanInfDist U x ≤ r / 8) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : Vec d → ℝ, AEStronglyMeasurable u (volume.restrict U) →
      eLpNorm (steinPre U a r θ u) 2 volume ≤
        ENNReal.ofReal K * eLpNorm u 2 (volume.restrict U) := by
  obtain ⟨CW, hCW, hW⟩ := exists_lintegral_steinRegion_sq_steinRaw_le hU hUo hne hr ha hR
  refine ⟨Real.sqrt (1 + 3 * CW), Real.sqrt_nonneg _, fun u hu => ?_⟩
  set S : Set (Vec d) := (closure U)ᶜ ∩ {x | r / 8 < euclideanInfDist U x} with hSdef
  have hcov : ∀ x, x ∈ U ∨ x ∈ steinRegion U r ∨ x ∈ S ∨ x ∈ frontier U := fun x => by
    by_cases hxU : x ∈ U
    · exact Or.inl hxU
    · by_cases hxc : x ∈ closure U
      · refine Or.inr (Or.inr (Or.inr ?_))
        show x ∈ closure U \ interior U
        rw [hUo.interior_eq]
        exact ⟨hxc, hxU⟩
      · rcases le_or_gt (euclideanInfDist U x) (r / 8) with h | h
        · exact Or.inr (Or.inl ⟨hxc, h⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hxc, h⟩))
  have hSm : MeasurableSet S := isClosed_closure.isOpen_compl.measurableSet.inter
    (measurableSet_lt measurable_const (continuous_euclideanInfDist U).measurable)
  have hpt : ∀ᵐ x, (x ∈ U → |steinPre U a r θ u x| ≤ |u x|) ∧
      (x ∈ steinRegion U r → |steinPre U a r θ u x| ≤
        |steinRaw U a r u x| + (fun _ : Vec d => (0 : ℝ)) x + (fun _ : Vec d => (0 : ℝ)) x) ∧
      (x ∈ S → steinPre U a r θ u x = 0) := Eventually.of_forall fun x => by
    refine ⟨fun hx => by rw [steinPre_of_mem hx], fun hx => ?_, fun hx => ?_⟩
    · rw [steinPre_of_notMem_closure hx.1, abs_mul, add_zero, add_zero]
      have h1 : |θ x| ≤ 1 := abs_le.2 ⟨by linarith [(hθI x).1], (hθI x).2⟩
      exact mul_le_of_le_one_left (abs_nonneg _) h1
    · have hθx : θ x = 0 := by
        by_contra h
        have h1 := hθ x h
        have h2 : r / 8 < euclideanInfDist U x := hx.2
        linarith
      rw [steinPre_of_notMem_closure hx.1, hθx, zero_mul]
  have h := lintegral_sq_le_of_regions hU hUo hcov (measurableSet_steinRegion U r) hSm hpt
    aemeasurable_const aemeasurable_const
  simp only [sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    ENNReal.ofReal_zero, lintegral_zero, mul_zero, add_zero] at h
  have hL : ∫⁻ x, ENNReal.ofReal (steinPre U a r θ u x ^ 2) ≤
      ENNReal.ofReal (1 + 3 * CW) * ∫⁻ y in U, ENNReal.ofReal (u y ^ 2) := by
    refine h.trans ?_
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, add_mul, one_mul, mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_right (hW u hu) 3)
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow,
    eLpNorm_two_sq_eq_b14 (aestronglyMeasurable_steinPre hU hUo hne hr ha hθc hθ hu),
    eLpNorm_two_sq_eq_b14 hu, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]
  exact hL

/-- Outside `∂U`, `E = θ W` is `S`: both are `u` on `U` (`θ = 1` on `Ū`) and
`θ (2 A_1 u - A_2 u)` outside `Ū`. -/
theorem steinExt_eq_steinPre_of_notMem_frontier (hUo : IsOpen U) {θ u : Vec d → ℝ}
    (hθ1 : EqOn θ 1 (closure U)) {x : Vec d} (hx : x ∉ frontier U) :
    steinExt U a r θ u x = steinPre U a r θ u x := by
  by_cases hxU : x ∈ U
  · rw [steinPre_of_mem hxU]
    have hθx : θ x = 1 := hθ1 (subset_closure hxU)
    simp [steinExt, steinGlue, subset_closure hxU, hθx]
  · have hxc : x ∉ closure U := fun h => hx (by
      show x ∈ closure U \ interior U
      rw [hUo.interior_eq]
      exact ⟨h, hxU⟩)
    rw [steinPre_of_notMem_closure hxc]
    simp [steinExt, steinGlue, hxc]

/-! ## Limits -/

private theorem tendsto_of_le_mul_inv_two_pow_b14 {c : ℝ≥0∞} (hc : c ≠ ⊤) {f : ℕ → ℝ≥0∞}
    (hf : ∀ n, f n ≤ c * 2⁻¹ ^ n) : Tendsto f atTop (𝓝 0) := by
  have h2 : Tendsto (fun n : ℕ => (2⁻¹ : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_iff.2 (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)
  have h := ENNReal.Tendsto.const_mul h2 (Or.inr hc)
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) hf

private theorem ae_eq_of_tendsto_eLpNorm_sub_b14 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℕ → α → ℝ} {f g : α → ℝ}
    (h1 : Tendsto (fun n => eLpNorm (fun x => F n x - f x) 2 μ) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (fun x => F n x - g x) 2 μ) atTop (𝓝 0)) :
    f =ᵐ[μ] g := by
  have hle : ∀ n, eLpNorm (fun x => f x - g x) 2 μ ≤
      eLpNorm (fun x => F n x - g x) 2 μ + eLpNorm (fun x => F n x - f x) 2 μ := fun n => by
    calc eLpNorm (fun x => f x - g x) 2 μ =
          eLpNorm ((fun x => F n x - g x) - fun x => F n x - f x) 2 μ := by
          congr 1
          funext x
          simp
      _ ≤ _ := eLpNorm_sub_le one_le_two
  have hlim : Tendsto (fun n => eLpNorm (fun x => F n x - g x) 2 μ +
      eLpNorm (fun x => F n x - f x) 2 μ) atTop (𝓝 0) := by
    rw [← add_zero (0 : ℝ≥0∞)]
    exact h2.add h1
  have h0 : eLpNorm (fun x => f x - g x) 2 μ = 0 :=
    le_antisymm (ge_of_tendsto' hlim hle) zero_le
  filter_upwards [(eLpNorm_eq_zero_iff two_ne_zero).1 h0] with x hx
  have hx' : f x - g x = 0 := hx
  exact sub_eq_zero.1 hx'

private theorem le_of_le_add_tendsto_b14 {x c W : ℝ≥0∞} (hc : c ≠ ⊤) {t : ℕ → ℝ≥0∞}
    (ht : Tendsto t atTop (𝓝 0)) (h : ∀ n, x ≤ c * (2⁻¹ ^ n + W) + t n) : x ≤ c * W := by
  have h2 : Tendsto (fun n : ℕ => (2⁻¹ : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_iff.2 (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)
  have hlim : Tendsto (fun n => c * (2⁻¹ ^ n + W) + t n) atTop (𝓝 (c * (0 + W) + 0)) :=
    (ENNReal.Tendsto.const_mul (h2.add tendsto_const_nhds) (Or.inr hc)).add ht
  have := ge_of_tendsto' hlim h
  rwa [zero_add, add_zero] at this

private theorem norm_le_euclideanNorm_b14 (v : Vec d) : ‖v‖ ≤ euclideanNorm v :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
    rw [Real.norm_eq_abs]
    exact coordinate_abs_le_euclideanNorm v i

private theorem euclideanNorm_le_mul_norm_b14 (v : Vec d) : euclideanNorm v ≤ d * ‖v‖ := by
  have h2 : euclideanNorm v ≤ ∑ j, |v j| := euclideanNorm_le_sum_abs_apply v
  have h3 : ∑ j, |v j| ≤ ∑ _j : Fin d, ‖v‖ := Finset.sum_le_sum fun j _ => by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm v j
  have h4 : ∑ _j : Fin d, ‖v‖ = d * ‖v‖ := by simp
  linarith

private theorem euclideanNorm_le_sub_add_b14 (x a : Vec d) :
    euclideanNorm x ≤ euclideanNorm (x - a) + euclideanNorm a := by
  have h := euclideanNorm_add_le (x - a) a
  rwa [sub_add_cancel] at h

/-! ## The convex case -/

/-- **Proposition B.14 for `H²` on bounded convex domains** (plan row X5, step 2): the conclusion
of `proposition_B_14_H2_statement` for a bounded convex open nonempty `U`. `Ext` is Stein's
operator (`exists_steinExtension`). For `u ∈ H²(U)` take smooth compactly supported `φ_n` with
`‖φ_n - u‖_{H²(U)} < 2^{-n}` (`exists_contDiff_w2pNorm_sub_lt_of_convex`). The derivatives of
`E_n = θ W[φ_n]` are Cauchy in `L²(ℝ^d)` (`exists_steinExt_sub_eLpNorm_le`), `E_n → Ext u` in
`L²(ℝ^d)` (`exists_eLpNorm_steinPre_le`), and the limits are the weak derivatives of `Ext u`
(`hasWeakPartialDerivative_of_tendsto`), equal to `Du`, `D²u` on `U` and to `0` outside a ball. -/
theorem proposition_B_14_H2_convex {U : Set (Vec d)} (hUb : Bornology.IsBounded U)
    (hUo : IsOpen U) (hne : U.Nonempty) (hU : Convex ℝ U) :
    ∃ (R C : ℝ) (Ext : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ)), 0 ≤ C ∧
      ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
        IsW2p U 2 u Du D2u →
        ∃ (DΨ : Vec d → Vec d) (D2Ψ : Fin d → Vec d → Vec d),
          IsW2p Set.univ 2 (Ext u) DΨ D2Ψ ∧
          (∀ᵐ x ∂(volume.restrict U), Ext u x = u x ∧ DΨ x = Du x ∧ ∀ k, D2Ψ k x = D2u k x) ∧
          (∀ x, x ∉ originBall d R → Ext u x = 0 ∧ DΨ x = 0 ∧ ∀ k, D2Ψ k x = 0) ∧
          w2pNorm Set.univ 2 (Ext u) DΨ D2Ψ ≤ ENNReal.ofReal C * w2pNorm U 2 u Du D2u := by
  -- the geometry: `B_ε(a) ⊆ U ⊆ B_{R₀}(a)`, the cutoff `θ`, the operator
  obtain ⟨a, haU⟩ := hne
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hUo a haU
  have hball : ball a ε ⊆ U := fun x hx => hεU (by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_le_euclideanNorm_b14 (x - a)).trans_lt hx)
  obtain ⟨ρ, hρ⟩ := hUb.subset_closedBall a
  set R₀ : ℝ := d * |ρ| + 1 with hR₀def
  have hR : U ⊆ ball a R₀ := fun x hx => by
    have hxρ : ‖x - a‖ ≤ |ρ| := by
      have := hρ hx
      rw [Metric.mem_closedBall, dist_eq_norm] at this
      exact this.trans (le_abs_self ρ)
    show euclideanNorm (x - a) < R₀
    have h1 := euclideanNorm_le_mul_norm_b14 (x - a)
    have h2 : (d : ℝ) * ‖x - a‖ ≤ d * |ρ| := mul_le_mul_of_nonneg_left hxρ (Nat.cast_nonneg d)
    linarith
  have hne : U.Nonempty := ⟨a, haU⟩
  obtain ⟨θ, hθ, hθ1, hθ0, hθI, hθs⟩ := exists_steinCutoff hU hne hε hR
  have hθ8 : ∀ x, θ x ≠ 0 → euclideanInfDist U x ≤ ε / 8 := fun x hx => by
    by_contra h
    exact hx (hθ0 (show ε / 16 ≤ euclideanInfDist U x by push Not at h; linarith))
  have hθc : Continuous θ := hθ.continuous
  obtain ⟨Ext, hExt⟩ := exists_steinExtension hU hUo hne hε hball hθ8
  obtain ⟨K, hK, hKb⟩ := exists_steinExt_eLpNorm_le hU hUo hne hε hball hR hθ hθ1 hθ0 hθI hθs
  obtain ⟨K', hK', hKd⟩ :=
    exists_steinExt_sub_eLpNorm_le hU hUo hne hε hball hR hθ hθ1 hθ0 hθI hθs
  obtain ⟨Kc, hKc, hKcb⟩ := exists_eLpNorm_steinPre_le hU hUo hne hε hball hR hθc hθI hθ8
  set R : ℝ := euclideanNorm a + R₀ + ε + 1 with hRdef
  refine ⟨R, Kc + d * K + d * d * K, Ext, by positivity, fun u Du D2u hu => ?_⟩
  -- `u` is in `L²(U) ⊆ L¹(U)` and `Ext u = S u`
  have hUm : MeasurableSet U := hUo.measurableSet
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hUb.measure_lt_top⟩
  have huL2 : MemLp u 2 (volume.restrict U) := hu.1.1
  have huI : IntegrableOn u U := huL2.integrable one_le_two
  have hExtu : Ext u = steinPre U a ε θ u := hExt u huI
  set W := w2pNorm U 2 u Du D2u with hWdef
  -- the approximants
  have hφex : ∀ n : ℕ, ∃ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      w2pNorm U 2 (fun x => φ x - u x) (fun x => gradient φ x - Du x)
        (fun k x => smoothHess φ k x - D2u k x) < (2⁻¹ : ℝ≥0∞) ^ n := fun n =>
    exists_contDiff_w2pNorm_sub_lt_of_convex hU hUo hUb haU hu
      (ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) n)
  choose φ hφs hφc hφu using hφex
  have hφ2 : ∀ n, ContDiff ℝ 2 (φ n) := fun n => (hφs n).of_le (by simp)
  set e : ℕ → ℝ≥0∞ := fun n => w2pNorm U 2 (fun x => φ n x - u x)
    (fun x => gradient (φ n) x - Du x) (fun k x => smoothHess (φ n) k x - D2u k x) with hedef
  have he : ∀ n, e n ≤ 2⁻¹ ^ n := fun n => (hφu n).le
  have heN : ∀ N n, N ≤ n → e n ≤ 2⁻¹ ^ N := fun N n hNn =>
    (he n).trans (pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.2 ENNReal.one_lt_two.le) hNn)
  set G : ℕ → Vec d → Vec d := fun n => steinExtGrad U a ε θ (φ n) with hGdef
  set H : ℕ → Fin d → Vec d → Vec d := fun n => steinExtHess U a ε θ (φ n) with hHdef
  have hB := fun n => hKb (φ n) (hφ2 n) (hφc n)
  have hGm : ∀ n k, MemLp (fun x => G n x k) 2 volume := fun n k => by
    have h := (hB n).1.1.2.1
    rw [Measure.restrict_univ] at h
    exact h.eval k
  have hHm : ∀ n k j, MemLp (fun x => H n k x j) 2 volume := fun n k j => by
    have h := ((hB n).1.2 k).2.1
    rw [Measure.restrict_univ] at h
    exact h.eval j
  have hEm : ∀ n, MemLp (steinExt U a ε θ (φ n)) 2 volume := fun n => by
    have h := (hB n).1.1.1
    rwa [Measure.restrict_univ] at h
  -- the Cauchy bound
  set B : ℕ → ℝ≥0∞ := fun N => (2 * ENNReal.ofReal K' + 1) * 2⁻¹ ^ N with hBdef
  have hBs : ∑' N, B N ≠ ⊤ := by
    rw [hBdef, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    exact ENNReal.mul_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩)
      ENNReal.ofNat_ne_top
  have hcau : ∀ {X : ℝ≥0∞} (N n m : ℕ), N ≤ n → N ≤ m →
      X ≤ ENNReal.ofReal K' * (e n + e m) → X < B N := fun {X} N n m hn hm hX => by
    have hpos : (2⁻¹ : ℝ≥0∞) ^ N ≠ 0 :=
      (ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) N).ne'
    have hfin : 2 * ENNReal.ofReal K' * 2⁻¹ ^ N ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 two_ne_zero))
    calc X ≤ ENNReal.ofReal K' * (e n + e m) := hX
      _ ≤ ENNReal.ofReal K' * (2⁻¹ ^ N + 2⁻¹ ^ N) :=
          mul_le_mul_right (add_le_add (heN N n hn) (heN N m hm)) _
      _ = 2 * ENNReal.ofReal K' * 2⁻¹ ^ N := by ring
      _ < 2 * ENNReal.ofReal K' * 2⁻¹ ^ N + 2⁻¹ ^ N := ENNReal.lt_add_right hfin hpos
      _ = B N := by rw [hBdef]; ring
  -- the limits of the derivatives
  have hGlim : ∀ k, ∃ g : Vec d → ℝ, MemLp g 2 volume ∧
      Tendsto (fun n => eLpNorm ((fun x => G n x k) - g) 2 volume) atTop (𝓝 0) := fun k =>
    Lp.cauchy_complete_eLpNorm one_le_two (fun n => hGm n k) hBs fun N n m hn hm =>
      hcau N n m hn hm ((hKd (φ n) (φ m) (hφ2 n) (hφc n) (hφ2 m) (hφc m) u Du D2u).1 k)
  have hHlim : ∀ k j, ∃ h : Vec d → ℝ, MemLp h 2 volume ∧
      Tendsto (fun n => eLpNorm ((fun x => H n k x j) - h) 2 volume) atTop (𝓝 0) := fun k j =>
    Lp.cauchy_complete_eLpNorm one_le_two (fun n => hHm n k j) hBs fun N n m hn hm =>
      hcau N n m hn hm ((hKd (φ n) (φ m) (hφ2 n) (hφc n) (hφ2 m) (hφc m) u Du D2u).2 k j)
  choose g hgm hgt using hGlim
  choose h hhm hht using hHlim
  -- `E_n → Ext u` in `L²(ℝ^d)`
  have hExtm : MemLp (Ext u) 2 volume := by
    rw [hExtu]
    exact memLp_iff.2 ((hKcb u huL2.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memLp_iff.1 huL2)))
  have hfr : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ frontier U :=
    measure_eq_zero_iff_ae_notMem.1 (hU.addHaar_frontier volume)
  have hEconv : Tendsto (fun n => eLpNorm (fun x => steinExt U a ε θ (φ n) x - Ext u x) 2
      volume) atTop (𝓝 0) := by
    refine tendsto_of_le_mul_inv_two_pow_b14 (c := ENNReal.ofReal Kc) ENNReal.ofReal_ne_top
      fun n => ?_
    have hφi : IntegrableOn (φ n) U :=
      ((hφs n).continuous.integrable_of_hasCompactSupport (hφc n)).integrableOn
    have hlin : steinPre U a ε θ (φ n - u) + steinPre U a ε θ u = steinPre U a ε θ (φ n) := by
      rw [← steinPre_add hU hUo hne hε hball hθ8
        (hφi.sub huI : IntegrableOn (φ n - u) U) huI, sub_add_cancel]
    have hae : (fun x => steinExt U a ε θ (φ n) x - Ext u x) =ᵐ[volume]
        steinPre U a ε θ (φ n - u) := by
      filter_upwards [hfr] with x hx
      rw [steinExt_eq_steinPre_of_notMem_frontier hUo hθ1 hx, hExtu, ← hlin, Pi.add_apply,
        add_sub_cancel_right]
    have hm : AEStronglyMeasurable (φ n - u) (volume.restrict U) :=
      (hφs n).continuous.aestronglyMeasurable.sub huL2.aestronglyMeasurable
    have hun : eLpNorm (φ n - u) 2 (volume.restrict U) ≤ e n :=
      le_self_add.trans le_self_add
    rw [eLpNorm_congr_ae hae]
    exact (hKcb _ hm).trans (mul_le_mul_right (hun.trans (he n)) _)
  -- the weak derivatives of `Ext u`
  have hball_conv : ∀ {F : ℕ → Vec d → ℝ} {f : Vec d → ℝ},
      Tendsto (fun n => eLpNorm (F n - f) 2 volume) atTop (𝓝 0) → ∀ R' : ℝ,
      Tendsto (fun n => eLpNorm (fun x => F n x - f x) 2 (volume.restrict (ball 0 R')))
        atTop (𝓝 0) := fun {F f} hF R' =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hF (fun _ => zero_le)
      fun n => eLpNorm_mono_measure _ Measure.restrict_le_self
  have hD1 : ∀ i, HasWeakPartialDerivative univ i (Ext u) (g i) := fun i =>
    hasWeakPartialDerivative_of_tendsto i (fun n => (hB n).1.1.2.2 i)
      (fun R' => hExtm.restrict _) (fun R' => (hgm i).restrict _)
      (fun n R' => (hEm n).restrict _) (fun n R' => (hGm n i).restrict _)
      (hball_conv (F := fun n => steinExt U a ε θ (φ n)) hEconv) (hball_conv (hgt i))
  have hD2 : ∀ k j, HasWeakPartialDerivative univ j (g k) (h k j) := fun k j =>
    hasWeakPartialDerivative_of_tendsto j (fun n => ((hB n).1.2 k).2.2 j)
      (fun R' => (hgm k).restrict _) (fun R' => (hhm k j).restrict _)
      (fun n R' => (hGm n k).restrict _) (fun n R' => (hHm n k j).restrict _)
      (hball_conv (hgt k)) (hball_conv (hht k j))
  set g' : Vec d → Vec d := fun x k => g k x with hg'def
  set h' : Fin d → Vec d → Vec d := fun k x j => h k j x with hh'def
  have hIs : IsW2p univ 2 (Ext u) g' h' := by
    refine ⟨⟨?_, ?_, fun i => hD1 i⟩, fun k => ⟨?_, ?_, fun j => hD2 k j⟩⟩
    · rw [Measure.restrict_univ]; exact hExtm
    · rw [Measure.restrict_univ]; exact MemLp.of_eval fun k => hgm k
    · rw [Measure.restrict_univ]; exact hgm k
    · rw [Measure.restrict_univ]; exact MemLp.of_eval fun j => hhm k j
  -- outside `B_{R₀ + ε}(a)`, `Ext u = 0`
  set O : Set (Vec d) := {x | R₀ + ε < euclideanNorm (x - a)} with hOdef
  have hOo : IsOpen O :=
    isOpen_lt continuous_const (euclideanNorm_continuous.comp (continuous_id.sub continuous_const))
  have hO0 : ∀ x ∈ O, Ext u x = 0 := fun x hx => by
    rw [hExtu]
    exact steinPre_eq_zero_of_le hU hne hε hR hθ8 u (le_of_lt hx)
  have hIsO := hIs.mono (subset_univ O)
  have hg'0 : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ O → g' x = 0 :=
    HasWeakGradient.ae_eq_zero_of_ae_eq_zero hOo hIsO.1.2.2
      ((ae_restrict_iff' hOo.measurableSet).2 (Eventually.of_forall hO0))
  have hh'0 : ∀ k, ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ O → h' k x = 0 := fun k =>
    HasWeakGradient.ae_eq_zero_of_ae_eq_zero hOo (hIsO.2 k).2.2
      ((ae_restrict_iff' hOo.measurableSet).2 (hg'0.mono fun x hx hxO => by
        show g' x k = 0
        rw [hx hxO]
        rfl))
  have hsubO : ∀ x, x ∉ originBall d R → x ∈ O := fun x hx => by
    have hx' : R ≤ euclideanNorm x := not_lt.1 hx
    have := euclideanNorm_le_sub_add_b14 x a
    show R₀ + ε < euclideanNorm (x - a)
    linarith
  have hUB : ∀ x ∈ U, x ∈ originBall d R := fun x hx => by
    have h1 : euclideanNorm (x - a) < R₀ := hR hx
    have := euclideanNorm_le_sub_add_b14 x a
    show euclideanNorm x < R
    linarith
  set DΨ : Vec d → Vec d := (originBall d R).indicator g' with hDΨdef
  set D2Ψ : Fin d → Vec d → Vec d := fun k => (originBall d R).indicator (h' k) with hD2Ψdef
  have hDg : g' =ᵐ[volume.restrict univ] DΨ := by
    rw [Measure.restrict_univ]
    filter_upwards [hg'0] with x hx
    by_cases hxB : x ∈ originBall d R
    · rw [hDΨdef, indicator_of_mem hxB]
    · rw [hDΨdef, indicator_of_notMem hxB, hx (hsubO x hxB)]
  have hDh : ∀ k, h' k =ᵐ[volume.restrict univ] D2Ψ k := fun k => by
    rw [Measure.restrict_univ]
    filter_upwards [hh'0 k] with x hx
    by_cases hxB : x ∈ originBall d R
    · simp only [hD2Ψdef, indicator_of_mem hxB]
    · simp only [hD2Ψdef, indicator_of_notMem hxB]
      exact hx (hsubO x hxB)
  have hIsΨ : IsW2p univ 2 (Ext u) DΨ D2Ψ := hIs.congr_ae EventuallyEq.rfl hDg hDh
  -- on `U`: the limits are `Du` and `D²u`
  have hgU : ∀ k, g k =ᵐ[volume.restrict U] fun x => Du x k := fun k => by
    refine ae_eq_of_tendsto_eLpNorm_sub_b14 (F := fun n x => G n x k) ?_ ?_
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hgt k)
        (fun _ => zero_le) fun n => eLpNorm_mono_measure _ Measure.restrict_le_self
    · refine tendsto_of_le_mul_inv_two_pow_b14 (c := 1) ENNReal.one_ne_top fun n => ?_
      rw [one_mul]
      refine le_trans (le_of_eq ?_) ((le_add_right (le_add_left
        (Finset.single_le_sum (f := fun k => eLpNorm (fun x => gradient (φ n) x k - Du x k) 2
          (volume.restrict U)) (fun _ _ => zero_le) (Finset.mem_univ k)))).trans (he n))
      refine eLpNorm_congr_ae ((ae_restrict_iff' hUm).2 (Eventually.of_forall fun x hx => ?_))
      show steinExtGrad U a ε θ (φ n) x k - Du x k = gradient (φ n) x k - Du x k
      rw [((hB n).2.1 x hx).1]
  have hhU : ∀ k j, h k j =ᵐ[volume.restrict U] fun x => D2u k x j := fun k j => by
    refine ae_eq_of_tendsto_eLpNorm_sub_b14 (F := fun n x => H n k x j) ?_ ?_
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hht k j)
        (fun _ => zero_le) fun n => eLpNorm_mono_measure _ Measure.restrict_le_self
    · refine tendsto_of_le_mul_inv_two_pow_b14 (c := 1) ENNReal.one_ne_top fun n => ?_
      rw [one_mul]
      refine le_trans (le_of_eq ?_) ((le_add_left ((Finset.single_le_sum
        (f := fun j => eLpNorm (fun x => smoothHess (φ n) k x j - D2u k x j) 2
          (volume.restrict U)) (fun _ _ => zero_le) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun k => ∑ j, eLpNorm
          (fun x => smoothHess (φ n) k x j - D2u k x j) 2 (volume.restrict U))
          (fun _ _ => zero_le) (Finset.mem_univ k)))).trans (he n))
      refine eLpNorm_congr_ae ((ae_restrict_iff' hUm).2 (Eventually.of_forall fun x hx => ?_))
      show steinExtHess U a ε θ (φ n) k x j - D2u k x j = smoothHess (φ n) k x j - D2u k x j
      rw [((hB n).2.1 x hx).2 k]
  have hUid : ∀ᵐ x ∂(volume.restrict U),
      Ext u x = u x ∧ DΨ x = Du x ∧ ∀ k, D2Ψ k x = D2u k x := by
    filter_upwards [ae_restrict_mem hUm, ae_all_iff.2 hgU, ae_all_iff.2 fun k => ae_all_iff.2
      (hhU k)] with x hxU hg hh
    refine ⟨by rw [hExtu, steinPre_of_mem hxU], ?_, fun k => ?_⟩
    · rw [hDΨdef, indicator_of_mem (hUB x hxU)]
      funext k
      exact hg k
    · simp only [hD2Ψdef, indicator_of_mem (hUB x hxU)]
      funext j
      exact hh k j
  have hsupp : ∀ x, x ∉ originBall d R → Ext u x = 0 ∧ DΨ x = 0 ∧ ∀ k, D2Ψ k x = 0 :=
    fun x hx => ⟨hO0 x (hsubO x hx), by rw [hDΨdef, indicator_of_notMem hx],
      fun k => by simp only [hD2Ψdef, indicator_of_notMem hx]⟩
  -- the bound
  have hW0 : ∀ n, w2pNorm U 2 (φ n) (gradient (φ n)) (smoothHess (φ n)) ≤ 2⁻¹ ^ n + W :=
    fun n => by
      have h := w2pNorm_sub_le_add U (φ n) u (fun _ => 0) (gradient (φ n)) Du (fun _ => 0)
        (smoothHess (φ n)) D2u (fun _ _ => 0)
      simp only [sub_zero] at h
      exact h.trans (add_le_add (he n) le_rfl)
  have hgb : ∀ k, eLpNorm (g k) 2 volume ≤ ENNReal.ofReal K * W := fun k =>
    le_of_le_add_tendsto_b14 ENNReal.ofReal_ne_top (hgt k) fun n => by
      calc eLpNorm (g k) 2 volume = eLpNorm ((fun x => G n x k) -
            ((fun x => G n x k) - g k)) 2 volume := by rw [sub_sub_cancel]
        _ ≤ eLpNorm (fun x => G n x k) 2 volume +
            eLpNorm ((fun x => G n x k) - g k) 2 volume := eLpNorm_sub_le one_le_two
        _ ≤ _ := add_le_add (((hB n).2.2.1 k).trans (mul_le_mul_right (hW0 n) _)) le_rfl
  have hhb : ∀ k j, eLpNorm (h k j) 2 volume ≤ ENNReal.ofReal K * W := fun k j =>
    le_of_le_add_tendsto_b14 ENNReal.ofReal_ne_top (hht k j) fun n => by
      calc eLpNorm (h k j) 2 volume = eLpNorm ((fun x => H n k x j) -
            ((fun x => H n k x j) - h k j)) 2 volume := by rw [sub_sub_cancel]
        _ ≤ eLpNorm (fun x => H n k x j) 2 volume +
            eLpNorm ((fun x => H n k x j) - h k j) 2 volume := eLpNorm_sub_le one_le_two
        _ ≤ _ := add_le_add (((hB n).2.2.2 k j).trans (mul_le_mul_right (hW0 n) _)) le_rfl
  have hExtb : eLpNorm (Ext u) 2 volume ≤ ENNReal.ofReal Kc * W := by
    rw [hExtu]
    exact (hKcb u huL2.aestronglyMeasurable).trans
      (mul_le_mul_right (le_self_add.trans le_self_add) _)
  have hDb : ∀ k, eLpNorm (fun x => DΨ x k) 2 volume ≤ ENNReal.ofReal K * W := fun k => by
    rw [Measure.restrict_univ] at hDg
    rw [← eLpNorm_congr_ae (hDg.mono fun x hx => congrFun hx k)]
    exact hgb k
  have hD2b : ∀ k j, eLpNorm (fun x => D2Ψ k x j) 2 volume ≤ ENNReal.ofReal K * W :=
    fun k j => by
      have hk := hDh k
      rw [Measure.restrict_univ] at hk
      rw [← eLpNorm_congr_ae (hk.mono fun x hx => congrFun hx j)]
      exact hhb k j
  refine ⟨DΨ, D2Ψ, hIsΨ, hUid, hsupp, ?_⟩
  unfold w2pNorm
  rw [Measure.restrict_univ]
  calc _ ≤ ENNReal.ofReal Kc * W + ∑ _k : Fin d, ENNReal.ofReal K * W +
        ∑ _k : Fin d, ∑ _j : Fin d, ENNReal.ofReal K * W := by
        exact add_le_add (add_le_add hExtb (Finset.sum_le_sum fun k _ => hDb k))
          (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => hD2b k j)
    _ = ENNReal.ofReal (Kc + d * K + d * d * K) * W := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add hKc (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg d),
          ENNReal.ofReal_natCast]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Proposition B.14 for `H²`** (`proposition_B_14_H2_statement`): the convex case
(`proposition_B_14_H2_convex`) and the `C^{1,1}` case (`proposition_B_14_H2_c11`). -/
theorem proposition_B_14_H2 : proposition_B_14_H2_statement := by
  intro d _ U hUb hU
  rcases hU with ⟨hUo, hne, hUc⟩ | hU
  · exact proposition_B_14_H2_convex hUb hUo hne hUc
  · exact proposition_B_14_H2_c11 hUb hU

end QSH
