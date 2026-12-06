import QuantitativeStochasticHomogenization.AppC.GlobalReverseHolderDual

/-!
# Corollary C.9: the global representer of `h` and the restricted dual norm

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix C, Corollary C.9. For `h ∈ H^{-1}(U)` on a bounded open set `U`, Remark B.6 writes
`h = ∇·H` with `H ∈ L²(U; ℝ^d)` (`exists_representer_of_negativeSobolevNorm_ne_top`). The
normalized dual norm of the restriction of `h` to the tests of a subset `V ⊆ U` is the dual norm
`‖H‖_{H̲^{-1}(V)}` of `H` (`negativeSobolevNorm_restrict_eq`), which is the right-hand side of
`reverseHolder_eighth_global_dual`.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The integral of `H · ∇ψ` over `U` is the integral over `V` for a test `ψ` of `V ⊆ U`. -/
theorem integral_dot_gradient_eq_of_subset {V U : Set (Vec d)} (hVU : V ⊆ U)
    (hUm : MeasurableSet U) (H : Vec d → Vec d) {ψ : Vec d → ℝ} (hψ : IsSpatialTest V ψ) :
    ∫ x in U, dot (H x) (gradient ψ x) = ∫ x in V, dot (H x) (gradient ψ x) := by
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hUm hVU fun x hx => ?_
  have hg : gradient ψ x = 0 := by
    funext i
    by_contra hne
    have hf : fderiv ℝ ψ x ≠ 0 := fun h0 => hne (by simp [gradient, coordinateDerivative, h0])
    exact hx.2 (hψ.2.2 (support_fderiv_subset (𝕜 := ℝ) hf))
  simp [hg, dot]

/-- **The restricted functional is represented by the restriction of `H`.** If
`h φ = -∫_U H · ∇φ` on the tests of `U`, then for `V ⊆ U` and a test `φ` of `V` the normalized
pairing of `H` with `φ` on `V` is the normalized pairing of `h` with `φ`. -/
theorem distributionPairing_eq_restrict {V U : Set (Vec d)} (hVU : V ⊆ U)
    (hUm : MeasurableSet U) {H : Vec d → Vec d} (h : PDE.WeakTestFunction U →ₗ[ℝ] ℝ)
    (hrep : ∀ φ : PDE.WeakTestFunction U, h φ = -∫ x in U, dot (H x) (gradient φ.toFun x))
    (φ : PDE.WeakTestFunction V) :
    distributionPairing V (fun _ => 0) H φ.toFun =
      (volume.real V)⁻¹ * (h ∘ₗ restrictTests hVU) φ := by
  have hφ : IsSpatialTest V φ.toFun := ⟨φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩
  have e : ∫ x in V, ((fun _ : Vec d => (0 : ℝ)) x * φ.toFun x -
      dot (H x) (gradient φ.toFun x)) = -∫ x in V, dot (H x) (gradient φ.toFun x) := by
    simp only [zero_mul, zero_sub]
    exact integral_neg _
  rw [distributionPairing, setAverage_eq, smul_eq_mul, e, LinearMap.comp_apply,
    hrep (restrictTests hVU φ), restrictTests_toFun,
    integral_dot_gradient_eq_of_subset hVU hUm H hφ]

/-- **The restricted dual norm is the dual norm of the representer.** Under the representation
`h φ = -∫_U H · ∇φ`, the normalized dual norm of the restriction of `h` to the tests of `V ⊆ U` is
`‖H‖_{H̲^{-1}(V)}`. -/
theorem negativeSobolevNorm_restrict_eq {V U : Set (Vec d)} (hVU : V ⊆ U)
    (hUm : MeasurableSet U) {H : Vec d → Vec d} (h : PDE.WeakTestFunction U →ₗ[ℝ] ℝ)
    (hrep : ∀ φ : PDE.WeakTestFunction U, h φ = -∫ x in U, dot (H x) (gradient φ.toFun x))
    (s : ℝ) :
    negativeSobolevNorm s V (h ∘ₗ restrictTests hVU) =
      negativeSobolevOneNorm s V (fun _ => 0) H := by
  unfold negativeSobolevOneNorm negativeSobolevNorm
  refine le_antisymm (iSup_le fun ψ => ?_) (iSup_le fun ψ => ?_)
  · obtain ⟨φ, hT⟩ := ψ
    refine le_iSup_of_le ⟨φ.toFun, ⟨φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩, hT⟩
      (le_of_eq ?_)
    rw [distributionPairing_eq_restrict hVU hUm h hrep φ]
  · obtain ⟨ψ, htest, hT⟩ := ψ
    refine le_iSup_of_le ⟨⟨ψ, htest.1, htest.2.1, htest.2.2⟩, hT⟩ (le_of_eq ?_)
    rw [← distributionPairing_eq_restrict hVU hUm h hrep ⟨ψ, htest.1, htest.2.1, htest.2.2⟩]

/-- **Remark B.6 for `h ∈ H^{-1}(U)`.** On an open set `U ⊆ B_R(0)` with `volume U ≠ 0`, a linear
functional `h` of finite normalized `H^{-1}` norm is `h φ = -∫_U H · ∇φ` for some `H` with
coordinates in `L²(U)`. -/
theorem exists_representer_of_negativeSobolevNorm_ne_top (hd : 0 < d) {U : Set (Vec d)}
    (hUo : IsOpen U) (hU0 : volume U ≠ 0) {R : ℝ} (hR : 0 < R) (hUR : U ⊆ ball 0 R)
    (h : PDE.WeakTestFunction U →ₗ[ℝ] ℝ) (hfin : negativeSobolevNorm 2 U h ≠ ⊤) :
    ∃ H : Vec d → Vec d, (∀ i, MemLp (fun x => H x i) 2 (volume.restrict U)) ∧
      ∀ φ : PDE.WeakTestFunction U, h φ = -∫ x in U, dot (H x) (gradient φ.toFun x) := by
  have hUt : volume U ≠ ⊤ := ((isBounded_ball (0 : Vec d) R).subset hUR).measure_lt_top.ne
  set N := (negativeSobolevNorm 2 U h).toReal with hNdef
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hN : negativeSobolevNorm 2 U h ≤ ENNReal.ofReal N := (ENNReal.ofReal_toReal hfin).ge
  obtain ⟨H, hHm, hrep, -⟩ := exists_divergence_representation_of_functional hd (s := 2)
    (by norm_num) hUo hU0 0 hR hUR (((volume.real U)⁻¹) • h) hN0 (fun φ => by
      simpa only [LinearMap.smul_apply, smul_eq_mul] using
        abs_mul_le_of_negativeSobolevNorm_le hN0 hN φ)
  have hvr : (volume.real U)⁻¹ ≠ 0 := by
    rw [measureReal_def]
    exact inv_ne_zero (ENNReal.toReal_pos hU0 hUt).ne'
  refine ⟨H, fun i => by simpa using hHm i, fun φ => ?_⟩
  have h3 := hrep φ
  rw [LinearMap.smul_apply, smul_eq_mul, ← mul_neg] at h3
  exact mul_left_cancel₀ hvr h3

/-- **Interior density at points of `U`.** If `U` is open with boundary density `c ≤ 1` up to
the scale `R₀`, then `(c / 2^d) |B_ρ(j)| ≤ |B_ρ(j) ∩ U|` for `j ∈ U` and `0 < ρ ≤ R₀`. -/
theorem volume_real_ball_inter_ge_of_mem {U : Set (Vec d)} (hUo : IsOpen U) {c R₀ : ℝ}
    (hc1 : c ≤ 1) (hden : HasBoundaryDensity U c R₀) {j : Vec d} (hj : j ∈ U) {ρ : ℝ}
    (hρ : 0 < ρ) (hρR : ρ ≤ R₀) :
    c / 2 ^ d * volume.real (ball j ρ) ≤ volume.real (ball j ρ ∩ U) := by
  have hρ2 : 0 < ρ / 2 := by linarith
  have hω := PDE.volume_euclideanBall_toReal_pos (0 : Vec d) one_pos
  have hhalf : volume.real (ball j (ρ / 2)) = volume.real (ball j ρ) / 2 ^ d := by
    rw [volume_real_ball_eq_unit j hρ, volume_real_ball_eq_unit j hρ2, div_pow]
    field_simp
  have hmono : ∀ {x : Vec d}, euclideanNorm (x - j) < ρ / 2 → ball x (ρ / 2) ⊆ ball j ρ :=
    fun hx => ball_subset_ball_of_norm (by linarith)
  have hBt : volume (ball j ρ) ≠ ⊤ := volume_ball_ne_top' j ρ
  have h0 : euclideanNorm (j - j) = 0 := by simp [euclideanNorm, euclideanSq, dot]
  by_cases hI : ball j (ρ / 2) ⊆ U
  · have h1 : volume.real (ball j (ρ / 2)) ≤ volume.real (ball j ρ ∩ U) :=
      measureReal_mono (subset_inter (ball_subset_ball_of_norm (by linarith [h0])) hI)
        (ne_top_of_le_ne_top hBt (measure_mono inter_subset_left))
    rw [hhalf] at h1
    refine le_trans ?_ h1
    rw [div_mul_eq_mul_div]
    gcongr
    nlinarith [measureReal_nonneg (μ := volume) (s := ball j ρ)]
  · have hne : (ball j (ρ / 2) ∩ U).Nonempty := ⟨j, mem_ball_self_of_pos j hρ2, hj⟩
    obtain ⟨z', hz', hz'B⟩ := exists_mem_frontier_of_not_subset hUo (isPreconnected_ball j hρ2)
      hne hI
    have hzj : euclideanNorm (z' - j) < ρ / 2 := hz'B
    obtain ⟨hdenI, -⟩ := hden z' hz' (ρ / 2) hρ2 (by linarith)
    have h1 : volume.real (ball z' (ρ / 2) ∩ U) ≤ volume.real (ball j ρ ∩ U) :=
      measureReal_mono (inter_subset_inter_left U (hmono hzj))
        (ne_top_of_le_ne_top hBt (measure_mono inter_subset_left))
    have hz'half : volume.real (ball z' (ρ / 2)) = volume.real (ball j ρ) / 2 ^ d := by
      rw [volume_real_ball_eq_unit z' hρ2, volume_real_ball_eq_unit j hρ, div_pow]
      field_simp
    rw [hz'half] at hdenI
    refine le_trans (le_of_eq ?_) (hdenI.trans h1)
    ring

end QSH
